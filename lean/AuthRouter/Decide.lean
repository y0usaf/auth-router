namespace AuthRouter

def acp : String := "antigravity-acp"
def untilEnabled : Int := 253402300799000
def maxCooldownMs : Int := 86400000

def googleProviders : List String := [acp, "google-antigravity", "google-gemini-cli"]
def google (provider : String) : Bool := googleProviders.contains provider
def googleId (id : String) : Bool := googleProviders.any fun p => id == p || id.startsWith (p ++ ":")

inductive Kind | login | oauth | apiKey | acp
  deriving DecidableEq, Repr, Inhabited

inductive SignIn | on | out | never
  deriving DecidableEq, Repr, Inhabited

structure Cred where
  name : String
  provider : String
  id : String
  kind : Kind
  sign : SignIn := .on
  gen : Nat := 0
  staleAt : Option Int := none
  deriving DecidableEq, Repr, Inhabited

def Cred.signed (c : Cred) : Bool := c.sign == .on

inductive Marker | unreadable | unconfirmed | confirmed
  deriving DecidableEq, Repr

inductive TokenFile | absent | unusable | present
  deriving DecidableEq, Repr

def signOf : Marker → TokenFile → SignIn
  | .confirmed, .present => .on
  | .unconfirmed, .absent => .never
  | _, _ => .out

def googleLogin (c : Cred) : Bool := google c.provider && c.kind != .apiKey

def signedOut (c : Cred) : Bool := googleLogin c && c.sign == .out

inductive HoldKind | cool | reset | disabled | stop
  deriving DecidableEq, Repr, Inhabited

structure Hold where
  id : String
  model : String
  ends : Int
  kind : HoldKind
  deriving DecidableEq, Repr, Inhabited

def Hold.lasting (h : Hold) : Bool := h.kind == .disabled && googleId h.id

structure Miss where
  id : String
  model : String
  deriving DecidableEq, Repr

structure World where
  pool : List Cred := []
  holds : List Hold := []
  missing : List Miss := []
  refused : List String := []

structure Route where
  rank : Int
  provider : String
  model : String
  deriving DecidableEq, Repr, Inhabited

structure Req where
  routes : List Route
  exclude : String := ""
  prefer : String := ""
  top : String := ""
  rotateFrom : String := ""
  only : String := ""
  chain : Bool := false
  deriving Repr, Inhabited

structure Cand where
  route : Route
  cred : Cred
  pos : Nat
  deriving DecidableEq, Repr, Inhabited

inductive Login
  | signedOut
  | refused
  | noModel
  | held (ends : Int)
  | ready
  deriving DecidableEq, Repr

inductive Why | disabled | refused | signedOut | paused | noModel
  deriving DecidableEq, Repr

structure Stop where
  why : Why
  id : String
  ends : Int := 0
  deriving DecidableEq, Repr

def refusedLogin (w : World) (c : Cred) : Bool := googleLogin c && w.refused.contains c.id

def countsForGoogle (w : World) (id : String) : Bool :=
  googleId id && !w.pool.any fun c => c.id == id && !googleLogin c

def switchedOff (w : World) : Option String :=
  (w.holds.find? fun h => h.lasting && countsForGoogle w h.id).map (·.id)

def pause (w : World) (now : Int) : Option Hold :=
  w.holds.find? fun h => h.kind == .stop && decide (h.ends > now) && countsForGoogle w h.id

def missingFor (w : World) (models : List String) : Option String :=
  models.findSome? fun model =>
    (w.missing.find? fun m => model != "" && m.model == model && countsForGoogle w m.id).map (·.id)

def googleStop (w : World) (now : Int) (models : List String) : Option Stop :=
  ((switchedOff w).map fun id => ⟨.disabled, id, 0⟩).or <|
  ((w.pool.find? (refusedLogin w)).map fun c => ⟨.refused, c.id, 0⟩).or <|
  ((w.pool.find? signedOut).map fun c => ⟨.signedOut, c.id, 0⟩).or <|
  ((pause w now).map fun h => ⟨.paused, h.id, h.ends⟩).or <|
  (missingFor w models).map fun id => ⟨.noModel, id, 0⟩

def applies (id model : String) (h : Hold) : Bool :=
  h.id == id && (h.model == "" || h.model == model)

def holdEnd (holds : List Hold) (id model : String) (now : Int) : Int :=
  holds.foldl (fun m h => if applies id model h && decide (h.ends > now) then max m h.ends else m) 0

def usable (w : World) (c : Cred) : Bool := c.signed && !w.refused.contains c.id

def lacks (w : World) (c : Cred) (model : String) : Bool :=
  model != "" && w.missing.any fun m => m.model == model && m.id == c.id

def loginState (w : World) (now : Int) (model : String) (c : Cred) : Login :=
  if !c.signed then .signedOut
  else if w.refused.contains c.id then .refused
  else if lacks w c model then .noModel
  else if holdEnd w.holds c.id model now > now then .held (holdEnd w.holds c.id model now)
  else .ready

def admits (w : World) (only : String) (c : Cred) : Bool :=
  only == "" || c.id == only || !w.pool.any fun x => x.id == only && x.provider == c.provider

def excluded (req : Req) (r : Route) : Bool :=
  req.exclude != "" && r.provider == req.exclude

def stopFor (w : World) (now : Int) (req : Req) : Option Stop :=
  if req.routes.any (google ·.provider) then
    googleStop w now ((req.routes.filter (google ·.provider)).map (·.model))
  else none

def shut (w : World) (now : Int) (req : Req) (c : Cred) : Bool := googleLogin c && (stopFor w now req).isSome

def routeCands (w : World) (req : Req) (r : Route) : List Cand :=
  (w.pool.zipIdx.filter fun x => x.1.provider == r.provider && usable w x.1 && admits w req.only x.1).map
    fun x => ⟨r, x.1, x.2⟩

def openRoutes (req : Req) : List Route := req.routes.filter fun r => !excluded req r

def cands (w : World) (now : Int) (req : Req) : List Cand :=
  (openRoutes req).flatMap fun r => (routeCands w req r).filter fun c => !shut w now req c.cred

def bucket (req : Req) (c : Cand) : Nat :=
  (if req.prefer != "" && c.cred.name == req.prefer then 0 else 4) +
  (if req.top != "" && c.cred.name == req.top then 0 else 2) +
  (if req.rotateFrom != "" && c.cred.name == req.rotateFrom && !googleLogin c.cred then 1 else 0)

def before (req : Req) (a b : Cand) : Bool :=
  decide (a.route.rank < b.route.rank ∨ (a.route.rank = b.route.rank ∧
    (bucket req a < bucket req b ∨ (bucket req a = bucket req b ∧ a.pos < b.pos))))

def best (req : Req) : List Cand → Option Cand
  | [] => none
  | x :: xs => some (xs.foldl (fun m y => if before req y m then y else m) x)

def listed (w : World) (req : Req) : List Cand :=
  req.routes.flatMap fun r =>
    (w.pool.zipIdx.filter fun x => x.1.provider == r.provider && x.1.sign != .never && admits w req.only x.1).map
      fun x => ⟨r, x.1, x.2⟩

def ahead (w : World) (req : Req) (d : Cand) (id : String) : Bool :=
  d.cred.id != id && (listed w req).all fun x => x.cred.id != id || before req d x

def limited (w : World) (now : Int) (c : Cand) : Bool :=
  usable w c.cred && !lacks w c.cred c.route.model &&
    w.holds.any fun h => (h.kind == .cool || h.kind == .reset) && applies c.cred.id c.route.model h && decide (h.ends > now)

def inTurn (w : World) (now : Int) (req : Req) (c : Cand) : Bool :=
  !googleLogin c.cred ||
    (listed w req).all fun d => !googleLogin d.cred || !ahead w req d c.cred.id || limited w now d

def readyCands (w : World) (now : Int) (req : Req) : List Cand :=
  (cands w now req).filter fun c => loginState w now c.route.model c.cred == .ready

def waits (w : World) (now : Int) (l : List Cand) : List Int :=
  l.filterMap fun c =>
    match loginState w now c.route.model c.cred with
    | .held ends => some (ends - now)
    | _ => none

def primaryRank (req : Req) : Option Int := ((openRoutes req).map (·.rank)).min?

def offered (w : World) (now : Int) (req : Req) : List Cand := (cands w now req).filter (inTurn w now req)

def picks (w : World) (now : Int) (req : Req) : List Cand := (readyCands w now req).filter (inTurn w now req)

def primaryWait (w : World) (now : Int) (req : Req) : Int :=
  ((waits w now ((offered w now req).filter fun c => some c.route.rank == primaryRank req)).min?).getD 0

inductive Answer
  | give (pick : Cand) (fallback : Bool) (primaryRetry : Int) (ready : Nat)
  | wait (retry : Int) (primaryRetry : Int)
  | disabled (held : String) (retry : Int) (primaryRetry : Int)
  | notSignedIn
  | signIn (id : String)
  | refusedCall (held : String) (retry : Int) (primaryRetry : Int)
  | noModel (held : String)
  | nothing
  | unknownOnly (name : String) (asked : String)
  deriving Repr, DecidableEq, Inhabited

def stopped (now : Int) (s : Stop) : Answer :=
  match s.why with
  | .disabled => .disabled s.id maxCooldownMs 0
  | .refused | .signedOut => .signIn s.id
  | .paused => .refusedCall s.id (s.ends - now) 0
  | .noModel => .noModel s.id

def refusal (w : World) (now : Int) (req : Req) : Answer :=
  if (openRoutes req).isEmpty then .nothing
  else
    match stopFor w now req with
    | some s => stopped now s
    | none =>
      if (openRoutes req).any (·.provider == acp) && !(cands w now req).any (·.cred.kind == .acp) then .notSignedIn
      else .nothing

def choose (w : World) (now : Int) (req : Req) : Answer :=
  match best req (picks w now req) with
  | some c =>
    let fallback := (primaryRank req).any fun p => decide (c.route.rank > p)
    .give c fallback (if fallback then primaryWait w now req else 0) (readyCands w now req).length
  | none =>
    match (waits w now (offered w now req)).min? with
    | some retry => .wait retry (primaryWait w now req)
    | none => refusal w now req

def disabledEnd (holds : List Hold) (id : String) (now : Int) : Int :=
  holds.foldl (fun m h => if h.kind == .disabled && h.id == id && decide (h.ends > now) then max m h.ends else m) 0

def asFallback (rank : Nat) : Answer → Answer
  | .give c f p n => .give c (f || decide (rank > 0)) p n
  | a => a

def retryOf : Answer → Int
  | .wait r _ => r
  | .refusedCall _ r _ => r
  | _ => 0

def sooner (held : Option Answer) (next : Answer) : Answer :=
  match held with
  | some first => if retryOf next < retryOf first then next else first
  | none => next

def primaryOf : Answer → Int
  | .wait _ p => p
  | .refusedCall _ _ p => p
  | _ => 0

def waiting : Answer → Bool
  | .wait .. | .refusedCall .. => true
  | _ => false

def walk (w : World) (now : Int) (req : Req) : List String → Nat → Option Answer → Answer
  | [], _, held => held.getD .nothing
  | id :: rest, rank, held =>
    match choose w now { req with only := id } with
    | .give c f p n => asFallback rank (.give c f p n)
    | .disabled h r p => .disabled h r p
    | .signIn x => .signIn x
    | a =>
      if disabledEnd w.holds id now > now then
        .disabled id (disabledEnd w.holds id now - now) (primaryOf a)
      else if waiting a then walk w now req rest (rank + 1) (some (sooner held a))
      else if w.refused.contains id && !googleId id then walk w now req rest (rank + 1) held
      else a

def ordered (only : String) : Bool := only.toList.contains ','

def order (only : String) : List String := (only.splitOn ",").filter (· != "")

def wanted (only : String) : List String :=
  if only == "" then [] else if ordered only then order only else [only]

def names (w : World) (req : Req) (id : String) : Bool :=
  w.pool.any fun c => c.id == id && !(c.kind == .login && c.sign == .never) &&
    (req.chain || req.routes.head?.any (·.provider == c.provider))

def unmatched (w : World) (req : Req) : Option String :=
  if req.only != "" && (wanted req.only).isEmpty then some req.only
  else (wanted req.only).find? fun id => !names w req id

def answer (w : World) (now : Int) (req : Req) : Answer :=
  match unmatched w req with
  | some name => .unknownOnly name ((req.routes.head?.filter fun _ => !req.chain).elim "such" (·.provider))
  | none => if ordered req.only then walk w now req (order req.only) 0 none else choose w now req

end AuthRouter
