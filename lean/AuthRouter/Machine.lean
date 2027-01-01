import AuthRouter.Decide

namespace AuthRouter

inductive Caller | full | restricted
  deriving DecidableEq, Repr

inductive Cmd
  | ask (tag : Nat) (req : Req) (at_ : Option Int)
  | limit (id model : String) (status : Nat) (reset : Option Int) (cooldown : Int)
  | disable (id model : String) (cooldown : Int)
  | orgRefused (id : String) (cooldown : Int)
  | noModel (id model : String)
  | forget (id : String)
  | enableGoogle
  | save (cred : Cred)
  | remove (name : String)
  | reorder (names : List String)
  | rotate (provider : String)

def allowed : Caller → Cmd → Bool
  | .full, _ => true
  | .restricted, .ask .. => true
  | .restricted, .limit .. => true
  | .restricted, .disable .. => true
  | .restricted, .orgRefused .. => true
  | .restricted, .noModel .. => true
  | .restricted, _ => false

def lookAt : Caller → Option Int → Int → Int
  | .full, some t, _ => t
  | _, _, now => now

inductive Renewal
  | renewed (staleAt : Option Int)
  | refused
  | failed
  deriving DecidableEq, Repr

def classify (status : Nat) (error : String) (logout : Bool) (staleAt : Option Int) : Renewal :=
  if logout || (status < 500 && error == "invalid_grant") then .refused
  else if 200 ≤ status ∧ status < 300 then .renewed staleAt
  else .failed

structure Grant where
  access : String
  refresh : String
  expires : Int
  deriving DecidableEq

def afterReply (started now reply : Grant) : Grant :=
  if now = started then reply
  else if now.refresh = started.refresh then { now with refresh := reply.refresh }
  else now

inductive Event
  | call (who : Caller) (cmd : Cmd)
  | renewed (id : String) (gen : Nat) (result : Renewal)
  | early (id : String)

structure Ask where
  tag : Nat
  req : Req
  waits : String := ""

structure State extends World where
  renewing : List (String × Nat) := []
  pending : List Ask := []
  nextGen : Nat := 1

inductive Output
  | reply (tag : Nat) (answer : Answer)
  | renew (id : String) (gen : Nat)
  | renewFailed (tag : Nat) (id : String)
  | signInAgain (id : String)
  | denied
  | signInFirst (id : String)
  deriving Repr, DecidableEq

def holdOf (id model : String) (ends : Int) (kind : HoldKind) : Hold :=
  if kind == .disabled && googleId id then ⟨id, "", untilEnabled, .disabled⟩
  else if kind == .stop then ⟨id, "", ends, .stop⟩
  else ⟨id, model, ends, kind⟩

def alive (now : Int) (h : Hold) : Bool := h.lasting || decide (h.ends > now)

def sameSlot (a b : Hold) : Bool :=
  a.id == b.id && a.model == b.model && (a.kind == .disabled) == (b.kind == .disabled)

def outranks (new old : Hold) : Bool :=
  sameSlot old new &&
    (old.kind == .stop && new.kind != .disabled || new.kind != .reset && decide (old.ends > new.ends))

def disabledThere (new old : Hold) : Bool :=
  old.kind == .disabled && old.id == new.id && old.model == new.model

def stretched (holds : List Hold) (new : Hold) : Hold :=
  { new with ends := (holds.filter (sameSlot · new)).foldl (fun m h => max m h.ends) new.ends }

def placed (holds : List Hold) (new : Hold) : List Hold := new :: holds.filter fun h => !sameSlot h new

def record (holds : List Hold) (now : Int) (new : Hold) : List Hold :=
  let live := holds.filter (alive now)
  if new.kind == .stop then
    if live.any (disabledThere new) then live else placed live (stretched live new)
  else if live.any (outranks new) then live
  else placed live new

def dropHolds (holds : List Hold) (now : Int) (id : String) : List Hold :=
  holds.filter fun h => h.lasting || (decide (h.ends > now) && h.id != id)

def enable (holds : List Hold) (now : Int) : List Hold :=
  if holds.any Hold.lasting then holds.filter fun h => !h.lasting && decide (h.ends > now)
  else holds

def resolve (pool : List Cred) (id : String) : String :=
  if pool.any (·.id == id) then id
  else ((pool.find? (·.name == id)).map (·.id)).getD id

def inRange (cooldown : Int) : Bool := decide (0 ≤ cooldown ∧ cooldown ≤ maxCooldownMs)

def limitEnd (now : Int) (reset : Option Int) (cooldown : Int) : Int :=
  min ((reset.filter fun t => decide (t > now)).getD (now + cooldown)) (now + maxCooldownMs)

def limitKind (now : Int) (reset : Option Int) : HoldKind :=
  if (reset.filter fun t => decide (t > now)).isSome then .reset else .cool

def waitsFor (s : State) : Option String :=
  (s.pool.find? fun c => refusedLogin s.toWorld c || signedOut c).map (·.id)

def forgetId (s : State) (now : Int) (id : String) : State :=
  { s with
    holds := dropHolds s.holds now id
    missing := s.missing.filter (·.id != id)
    refused := s.refused.filter (· != id) }

def entry (name : String) (signIn : Bool) (c : Cred) : Bool :=
  c.name == name && (c.kind == .login) == signIn

def upsert (pool : List Cred) (c : Cred) : List Cred :=
  if pool.any (entry c.name (c.kind == .login)) then
    pool.map fun x => if entry c.name (c.kind == .login) x then c else x
  else pool ++ [c]

def named (pool : List Cred) (name : String) : Cred → Bool :=
  entry name (pool.any (entry name true))

def pickOrder : List String → List Cred → List Cred
  | [], pool => pool
  | n :: ns, pool =>
    match pool.find? (·.name == n) with
    | some c => c :: pickOrder ns (pool.erase c)
    | none => pickOrder ns pool

def rotate (provider : String) (pool : List Cred) : List Cred :=
  match pool.find? fun c => provider == "" || c.provider == provider with
  | some c => pool.erase c ++ [c]
  | none => pool

def needsRenew (now : Int) (c : Cred) : Bool :=
  (c.kind == .login || c.kind == .oauth) && c.staleAt.any fun t => decide (t ≤ now)

def settle (look now : Int) (fresh : Option String) (s : State) (a : Ask) : State × List Output :=
  match answer s.toWorld look a.req with
  | .give c f p n =>
    if fresh != some c.cred.id && needsRenew now c.cred then
      if s.renewing.any (·.1 == c.cred.id) then
        ({ s with pending := s.pending ++ [{ a with waits := c.cred.id }] }, [])
      else
        ({ s with
            pending := s.pending ++ [{ a with waits := c.cred.id }]
            renewing := (c.cred.id, c.cred.gen) :: s.renewing },
          [.renew c.cred.id c.cred.gen])
    else (s, [.reply a.tag (.give c f p n)])
  | other => (s, [.reply a.tag other])

def settleAll (now : Int) (fresh : Option String) : State → List Ask → State × List Output
  | s, [] => (s, [])
  | s, a :: rest =>
    let one := settle now now fresh s a
    let more := settleAll now fresh one.1 rest
    (more.1, one.2 ++ more.2)

def holding (s : State) (now : Int) (h : Hold) : State :=
  { s with holds := record s.holds now h }

def orgKind (id : String) : HoldKind := if googleId id then .stop else .cool

def run1 (s : State) (who : Caller) (now : Int) : Cmd → State × List Output
  | .ask tag req at_ => settle (lookAt who at_ now) now none s { tag, req }
  | .limit id model status reset cooldown =>
    if inRange cooldown && (status == 429 || status == 402) then
      let login := resolve s.pool id
      let kind := if status == 402 && googleId login then .stop else limitKind now reset
      (holding s now (holdOf login model (limitEnd now reset cooldown) kind), [])
    else (s, [])
  | .disable id model cooldown =>
    if inRange cooldown && decide (0 < cooldown) then
      (holding s now (holdOf (resolve s.pool id) model (now + cooldown) .disabled), [])
    else (s, [])
  | .orgRefused id cooldown =>
    if inRange cooldown then
      (holding s now (holdOf (resolve s.pool id) "" (now + cooldown) (orgKind (resolve s.pool id))), [])
    else (s, [])
  | .noModel id model =>
    if model == "" || s.missing.contains ⟨resolve s.pool id, model⟩ then (s, [])
    else ({ s with missing := ⟨resolve s.pool id, model⟩ :: s.missing }, [])
  | .forget id => ({ forgetId s now id with refused := s.refused.filter fun x => x != id || googleId x }, [])
  | .enableGoogle =>
    match waitsFor s with
    | some id => (s, [.signInFirst id])
    | none => ({ s with holds := enable s.holds now }, [])
  | .save c =>
    let t := forgetId s now c.id
    ({ t with pool := upsert s.pool { c with gen := s.nextGen }, nextGen := s.nextGen + 1 }, [])
  | .remove name =>
    let t := (s.pool.filter (named s.pool name)).foldl (fun t c => forgetId t now c.id) s
    ({ t with pool := s.pool.filter fun c => !named s.pool name c }, [])
  | .reorder names => ({ s with pool := pickOrder names s.pool }, [])
  | .rotate provider => ({ s with pool := rotate provider s.pool }, [])

def current (s : State) (id : String) (gen : Nat) : Bool :=
  s.pool.any fun c => c.id == id && c.gen == gen

def waitingOn (s : State) (id : String) : List Ask := s.pending.filter (·.waits == id)

def closed (s : State) (id : String) : State :=
  { s with
    renewing := s.renewing.filter (·.1 != id)
    pending := s.pending.filter (·.waits != id) }

def restale (id : String) (staleAt : Option Int) (pool : List Cred) : List Cred :=
  pool.map fun c => if c.id == id then { c with staleAt } else c

def finish (s : State) (now : Int) (id : String) (gen : Nat) (result : Renewal) : State × List Output :=
  let waiting := waitingOn s id
  let t := closed s id
  if result == .refused && googleId id then
    ({ t with refused := if current s id gen then id :: t.refused else t.refused },
      (if current s id gen then [.signInAgain id] else []) ++ waiting.map fun a => .renewFailed a.tag id)
  else if current s id gen then
    match result with
    | .renewed staleAt => settleAll now (some id) { t with pool := restale id staleAt t.pool } waiting
    | .refused =>
      let done := settleAll now none { t with refused := id :: t.refused } waiting
      (done.1, .signInAgain id :: done.2)
    | .failed => (t, waiting.map fun a => .renewFailed a.tag id)
  else settleAll now none t waiting

def renewEarly (s : State) (now : Int) (id : String) : State × List Output :=
  match s.pool.find? (·.id == id) with
  | some c =>
    if s.renewing.any (·.1 == id) || s.refused.contains id || (googleLogin c && (googleStop s.toWorld now []).isSome) then (s, [])
    else ({ s with renewing := (id, c.gen) :: s.renewing }, [.renew id c.gen])
  | none => (s, [])

def step (s : State) (now : Int) : Event → State × List Output
  | .call who cmd => if allowed who cmd then run1 s who now cmd else (s, [.denied])
  | .renewed id gen result =>
    if s.renewing.contains (id, gen) then finish s now id gen result else (s, [])
  | .early id => renewEarly s now id

def run (s : State) : List (Int × Event) → State
  | [] => s
  | (now, e) :: rest => run (step s now e).1 rest

end AuthRouter
