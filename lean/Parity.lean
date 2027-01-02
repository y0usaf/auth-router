import blocks.Signin.Machine

open AuthRouter

def int (s : String) : Int := s.toInt?.getD 0
def nat (s : String) : Nat := s.toNat?.getD 0
def optInt (s : String) : Option Int := if s == "-" then none else s.toInt?

def kind : String → Kind
  | "login" => .login
  | "oauth" => .oauth
  | "acp" => .acp
  | _ => .apiKey

def holdKind : String → HoldKind
  | "disabled" => .disabled
  | "reset" => .reset
  | "stop" => .stop
  | _ => .cool

def bit (b : Bool) : String := if b then "1" else "0"

def row (status : Nat) (c : Option Cand) (fallback : Bool) (primary retry : Int) (ready : Nat)
    (unsigned disabled : Bool) (held : String) (stop : Nat) : String :=
  let pick := match c with
    | some c => ["1", c.cred.name, c.route.provider, c.route.model, toString c.route.rank]
    | none => ["0", "", "", "", "-1"]
  let seconds := if retry > 0 then (retry + 999) / 1000 else 0
  "\t".intercalate ([toString status] ++ pick ++
    [bit fallback, toString primary, toString retry, toString seconds, toString ready,
     bit unsigned, bit disabled, held, toString stop])

def show_ : Answer → String
  | .give c f p n => row 200 (some c) f p 0 n false false "" 0
  | .wait r p => row 429 none false p r 0 false false "" 0
  | .disabled h r p => row 429 none false p r 0 false true h 1
  | .notSignedIn => row 404 none false 0 0 0 true false "" 0
  | .signIn id => row 404 none false 0 0 0 false false id 2
  | .refusedCall id r p => row 429 none false p r 0 false false id 4
  | .noModel id => row 404 none false 0 0 0 false false id 5
  | .nothing => row 404 none false 0 0 0 false false "" 0
  | .unknownOnly .. => row 400 none false 0 0 0 false false "" 0

def output : Output → String
  | .reply tag a => s!"reply\t{tag}\t{show_ a}"
  | .renew id gen => s!"renew\t{id}\t{gen}"
  | .renewFailed tag id => s!"renewFailed\t{tag}\t{id}"
  | .signInAgain id => s!"signInAgain\t{id}"
  | .denied => "denied"
  | .signInFirst id => s!"signInFirst\t{id}"

def holdRow (h : Hold) : String :=
  let kind := match h.kind with
    | .disabled => "disabled"
    | .reset => "reset"
    | .cool => "cool"
    | .stop => "stop"
  s!"{h.id}\t{h.model}\t{h.ends}\t{kind}"

structure Run where
  state : State := {}
  routes : List Route := []
  tag : Nat := 0

def cred (name provider id k signed staleAt : String) : Cred :=
  { name, provider, id, kind := kind k, staleAt := optInt staleAt,
    sign := if signed == "1" then .on else if signed == "x" then .out else .never }

def request (routes : List Route) (exclude prefer top rotateFrom only chain : String) : Req :=
  { routes, exclude, prefer, top, rotateFrom, only, chain := chain == "1" }

def command (r : Run) : List String → Option Cmd
  | ["ask", look, exclude, prefer, top, rotateFrom, only, chain] =>
    some (.ask r.tag (request r.routes exclude prefer top rotateFrom only chain) (optInt look))
  | ["limit", id, model, status, reset, cooldown] =>
    some (.limit id model (nat status) (optInt reset) (int cooldown))
  | ["disable", id, model, cooldown] => some (.disable id model (int cooldown))
  | ["org", id, cooldown] => some (.orgRefused id (int cooldown))
  | ["nomodel", id, model] => some (.noModel id model)
  | ["forget", id] => some (.forget id)
  | ["enable"] => some .enableGoogle
  | ["save", name, provider, id, k, signed, staleAt] => some (.save (cred name provider id k signed staleAt))
  | ["remove", name] => some (.remove name)
  | "reorder" :: names => some (.reorder names)
  | ["rotate", provider] => some (.rotate provider)
  | _ => none

def event (r : Run) : String → List String → Option Event
  | "full", args => (command r args).map (.call .full)
  | "restricted", args => (command r args).map (.call .restricted)
  | "daemon", ["renewed", id, gen, result, staleAt] =>
    some (.renewed id (nat gen) (match result with
      | "ok" => .renewed (optInt staleAt)
      | "refused" => .refused
      | _ => .failed))
  | _, _ => none

def apply (r : Run) : List String → Run × List String
  | ["reset"] => ({}, [])
  | ["cred", name, provider, id, k, signed, staleAt] =>
    ({ r with state := { r.state with pool := r.state.pool ++ [cred name provider id k signed staleAt] } }, [])
  | ["hold", id, model, ends, k] =>
    ({ r with state := { r.state with holds := r.state.holds ++ [⟨id, model, int ends, holdKind k⟩] } }, [])
  | ["holds"] => (r, r.state.holds.map holdRow ++ ["."])
  | ["misses"] => (r, r.state.missing.map (fun m => s!"{m.id}\t{m.model}") ++ ["."])
  | ["miss", id, model] =>
    ({ r with state := { r.state with missing := r.state.missing ++ [⟨id, model⟩] } }, [])
  | ["route", rank, provider, model] =>
    ({ r with routes := r.routes ++ [⟨int rank, provider, model⟩] }, [])
  | ["refused", id] => ({ r with state := { r.state with refused := id :: r.state.refused } }, [])
  | ["choose", now, exclude, prefer, top, rotateFrom, only, chain] =>
    ({ r with routes := [] },
      [show_ (answer r.state.toWorld (int now) (request r.routes exclude prefer top rotateFrom only chain))])
  | "ev" :: now :: who :: args =>
    match event r who args with
    | some e =>
      let (state, out) := step r.state (int now) e
      ({ state, routes := [], tag := r.tag + 1 }, out.map output ++ ["."])
    | none => (r, ["bad", "."])
  | _ => (r, ["bad"])

partial def loop (input output_ : IO.FS.Stream) (r : Run) : IO Unit := do
  let line ← input.getLine
  if line.isEmpty then return
  let (r, out) := apply r ((line.dropEndWhile (· == '\n')).toString.splitOn "\t")
  for l in out do output_.putStrLn l
  output_.flush
  loop input output_ r

def main : IO Unit := do loop (← IO.getStdin) (← IO.getStdout) {}
