import blocks.Signin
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
  let now := Int.ofNat (← Files.now)
  let settled : Option Renewal :=
    if m.state.refused.contains id then some .refused
    else if googleId id && (googleStop m.state.toWorld now []).isSome then some (.renewed none)
    else none
  match settled with
  | some result => pure (m, .done { result })
  | none => pure (m, ← renew dir t lock now ahead)

def conclude (dir : String) (m : Mem) (id : String) (gen : Nat) (r : Renewed) : IO (Mem × List Output) := do
  let m := match r.token with
    | some (_, new) => if new == "" then m else { m with seen := (id, hash new, gen) :: m.seen }
    | none => m
  let (m, out) ← event dir m (.renewed id gen r.result)
  if let some journal := r.journal then discard journal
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
      | .refused => pure (← event dir m (.renewed c.id c.gen .refused) "" [(c.id, c.gen)]).1
      | _ => pure m
    discard journal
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

open AuthRouter

private theorem bind_ok {α β : Type} {x : IO α} {f : α → IO β} {w v : Void IO.RealWorld} {b : β} (ran : (x >>= f) w = .ok b v) :
    ∃ a u, x w = .ok a u ∧ f a u = .ok b v := by
  change EST.bind x f w = _ at ran
  unfold EST.bind at ran
  split at ran
  · exact ⟨_, _, ‹_›, ran⟩
  · cases ran

private theorem finally_ok {α : Type} {x : IO α} {last : IO Unit} {w v : Void IO.RealWorld} {a : α} (ran : (try x finally last) w = .ok a v) :
    ∃ u, x w = .ok a u := by
  obtain ⟨⟨b, c⟩, u, ran, is⟩ := bind_ok ran
  cases is
  simp only [tryFinally', instMonadFinallyEIO._aux_1] at ran
  split at ran
  · split at ran <;> cases ran; exact ⟨_, ‹_›⟩
  · split at ran <;> cases ran

theorem Daemon.what_it_hands_out_is_a_step {dir : String} {m after : Mem} {e : Event} {by_ : String} {waiting : List (String × Nat)}
    {out : List Output} {w v : Void IO.RealWorld} (ran : event dir m e by_ waiting w = .ok (after, out) v) :
    ∃ before, ∃ now : Nat, (after.state, out) = step before now e ∧ ∃ u u', Files.now u = .ok now u' := by
  obtain ⟨_, _, _, ran⟩ := bind_ok ran
  obtain ⟨_, ran⟩ := finally_ok ran
  obtain ⟨loaded, _, _, ran⟩ := bind_ok ran
  obtain ⟨now, _, clock, ran⟩ := bind_ok ran
  obtain ⟨_, _, _, ran⟩ := bind_ok ran
  cases ran
  exact ⟨_, now, rfl, _, _, clock⟩

theorem Daemon.what_it_hands_out_is_free {dir : String} {m after : Mem} {e : Event} {by_ : String} {waiting : List (String × Nat)}
    {out : List Output} {w v : Void IO.RealWorld} {tag c f p n}
    (ran : event dir m e by_ waiting w = .ok (after, out) v) (given : .reply tag (.give c f p n) ∈ out) :
    c.cred.id ∉ after.state.refused ∧
    (∀ h ∈ after.state.holds, h.lasting = true → countsForGoogle after.state.toWorld h.id = true → googleLogin c.cred = false) ∧
    ∃ u u' : Void IO.RealWorld, ∃ now, Files.now u = .ok now u' ∧ ∀ h ∈ after.state.holds, h.id = c.cred.id →
      (h.model = "" ∨ h.model = c.route.model) → h.ends ≤ lookTime e now := by
  obtain ⟨before, now, is, u, u', clock⟩ := what_it_hands_out_is_a_step ran
  obtain ⟨state, rfl⟩ : after.state = (step before now e).1 ∧ out = (step before now e).2 := ⟨congrArg Prod.fst is, congrArg Prod.snd is⟩
  rw [state]
  exact ⟨refused_login_never_handed_out given, fun h mem lasting counts => no_google_login_while_switched_off ⟨h, mem, lasting, rfl⟩ counts given,
    u, u', now, clock, held_login_never_handed_out given⟩
