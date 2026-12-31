import Daemon.Renew

namespace Daemon

open AuthRouter Tsp Files

structure Mem where
  state : State := {}
  seen : List (String × String × Nat) := []
  snap : Snapshot := ⟨[], [], [], [], [], [], ""⟩

def number (s : Snapshot) (held : List Cred × List (String × String × Nat) × Nat) (c : Cred) :
    List Cred × List (String × String × Nat) × Nat :=
  let (out, seen, next) := held
  let token := refreshToken s c
  if token == "" then (c :: out, seen, next)
  else
    let mark := hash token
    match seen.find? fun x => x.1 == c.id && x.2.1 == mark with
    | some x => ({ c with gen := x.2.2 } :: out, seen, next)
    | none => ({ c with gen := next } :: out, (c.id, mark, next) :: seen, next + 1)

def reload (dir : String) (m : Mem) : IO Mem := do
  let s ← load dir
  let (creds, seen, next) := (← pool dir s).foldl (number s) ([], m.seen, m.state.nextGen)
  let creds := creds.reverse
  let refused := s.refused.filterMap fun (id, mark) =>
    if creds.any fun c => c.id == id && hash (refreshToken s c) == mark then some id else none
  return { snap := s, seen,
           state := { m.state with pool := creds, holds := s.holds, missing := s.missing, refused, nextGen := next } }

def persist (dir : String) (s : Snapshot) (old new : World) (by_ : String) (now : Int) : IO Unit := do
  if new.holds != old.holds then
    saveHolds dir new.holds
    if !old.holds.any Hold.lasting then
      if let some h := new.holds.find? Hold.lasting then saveNote dir h.id by_ now
  if new.missing != old.missing then saveMissing dir new.missing
  if new.refused != old.refused then
    saveRefused dir (new.refused.eraseDups.filterMap fun id =>
      (new.pool.find? (·.id == id)).map fun c => (id, hash (refreshToken s c)))

def event (dir : String) (m : Mem) (e : Event) (by_ : String := "") (waiting : List (String × Nat) := []) :
    IO (Mem × List Output) :=
  locked dir "logins.lock" do
    let m ← reload dir m
    let now := Int.ofNat (← Files.now)
    let before := { m.state with renewing := waiting ++ m.state.renewing }
    let (state, out) := step before now e
    persist dir m.snap before.toWorld state.toWorld by_ now
    return ({ m with state }, out)

def target (c : Cred) : Target := { kind := c.kind, name := c.name, id := c.id, provider := c.provider }

def lockFor (m : Mem) (id : String) (gen : Nat) : Option (Cred × Target) :=
  (m.state.pool.find? (fun c => c.id == id && c.gen == gen)).map fun c => (c, target c)

def prepare (dir : String) (m : Mem) (id : String) (t : Target) (lock : UInt32) (ahead : Int) : IO (Mem × Step) := do
  let m ← reload dir m
  let settled : Option Renewal :=
    if m.state.refused.contains id then some .refused
    else if googleId id && (googleOff m.state.toWorld).isSome then some (.renewed none)
    else none
  match settled with
  | some result => pure (m, .done { result })
  | none => pure (m, ← renew dir t lock (Int.ofNat (← Files.now)) ahead)

def conclude (dir : String) (m : Mem) (id : String) (gen : Nat) (r : Renewed) : IO (Mem × List Output) := do
  let m := match r.token with
    | some (_, new) => if new == "" then m else { m with seen := (id, hash new, gen) :: m.seen }
    | none => m
  let (m, out) ← event dir m (.renewed id gen r.result) "invalid_grant"
  if let some journal := r.journal then Disk.remove journal
  return (m, out)

def settleFlights (dir : String) : Nat → Step → IO Renewed
  | _, .done r => pure r
  | 0, .flying _ => Disk.fail "too many token requests for one renewal"
  | n + 1, .flying f => do settleFlights dir n (← arrive dir f)

def renewOne (dir : String) (m : Mem) (id : String) (gen : Nat) : IO (Mem × List Output × String) := do
  let some (_, t) := lockFor m id gen
    | do
      let (m, out) ← event dir m (.renewed id gen .failed)
      return (m, out, "the credential is gone")
  let lock ← takeLock s!"{dir}/{lockName t}" (6 * 60 * 50)
  try
    let (m, step_) ← prepare dir m id t lock 0
    let r ← settleFlights dir 2 step_
    let (m, out) ← conclude dir m id gen r
    return (m, out, r.why)
  finally Sys.closeFd lock

def renewals (dir : String) : Nat → Mem → List Output → List Output → String → IO (Mem × List Output × String)
  | 0, _, _, _, _ => Disk.fail "too many renewals for one request"
  | _ + 1, m, [], done, why => pure (m, done, why)
  | fuel + 1, m, o :: rest, done, why =>
    match o with
    | .renew id gen => do
      let (m, more, failure) ← renewOne dir m id gen
      renewals dir fuel m (rest ++ more) done (if failure == "" then why else failure)
    | o => renewals dir fuel m rest (done ++ [o]) why

def recoverOne (dir : String) (m : Mem) (c : Cred) : IO Mem := do
  let token := refreshToken m.snap c
  if token == "" then return m
  let t := target c
  let journal := s!"{dir}/{journalName t token}"
  if !(← Disk.there journal) then return m
  let some lock ← Disk.tryLock s!"{dir}/{lockName t}" | return m
  try
    if !(← Disk.there journal) then return m
    let m ← match ← applyReply dir t token none false with
      | .refused => pure (← event dir m (.renewed c.id c.gen .refused) "invalid_grant" [(c.id, c.gen)]).1
      | _ => pure m
    Disk.remove journal
    return m
  finally Sys.closeFd lock

def sweep (dir : String) (m : Mem) : IO Unit := do
  let wanted := m.state.pool.filterMap fun c =>
    let token := refreshToken m.snap c
    if token == "" then none else some (journalName (target c) token)
  for entry in ← System.FilePath.readDir dir do
    let name := entry.fileName
    if name.startsWith "renew-" && !wanted.contains name then
      if let [_, kind, owner, _] := name.splitOn "-" then
        if let some lock ← Disk.tryLock s!"{dir}/refresh-{kind}-{owner}.lock" then
          try Disk.remove s!"{dir}/{name}" finally Sys.closeFd lock

def recover (dir : String) : IO Mem := do
  makeFolders dir
  let m ← reload dir {}
  let m ← m.state.pool.foldlM (recoverOne dir) m
  let m ← reload dir m
  sweep dir m
  return m

end Daemon
