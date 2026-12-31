import Daemon.Serve

namespace Daemon

open AuthRouter Tsp Files

def direct (dir : String) (req : Json) : IO (List (String × Json)) := do
  try
    let m ← recover dir
    let (m, next) ← handle dir m .full {} req
    match next with
    | .reply fields => pure fields
    | .ask ask at_ =>
      let (m, out) ← event dir m (.call .full (.ask 0 ask at_))
      let (m, out, why) ← renewals dir (4 * m.state.pool.length + 4) m out [] ""
      for o in out do
        match o with
        | .signInAgain id => complain s!"{id} was refused; sign it in again"
        | .reply _ answer => return ← answerFields dir m answer
        | .renewFailed _ id => Disk.fail s!"{id} refresh: {why}"
        | _ => pure ()
      Disk.fail "no reply"
  catch e => pure (failure (toString e))

def answerWait : Nat := 30000
def maxAnswer : Nat := 1024 * 1024

def trusted (fd : UInt32) : IO Bool := Sys.withPage fun page => do
  Sys.poke page (Sys.zeros 12 ++ Sys.le 4 12)
  let r ← Posix.syscall6 55 fd.toUSize 1 17 page (page + 12) 0
  let got ← Sys.peek page 16
  pure (!Sys.failed r && Sys.readLe got 12 4 == 12 && Sys.readLe got 4 4 == (← uid))

partial def heard (fd : UInt32) (deadline : Nat) (held : ByteArray) : IO ByteArray := do
  if held.data.contains 10 then return held
  if held.size > maxAnswer then Disk.fail "daemon response exceeds maximum size"
  let now ← IO.monoMsNow
  if now ≥ deadline then Disk.fail "daemon response timeout"
  if (← Sys.poll [fd] (some (min 1000 (deadline - now)))).isEmpty then heard fd deadline held
  else
    match ← Sys.readSome fd with
    | .data bytes => heard fd deadline (held ++ bytes)
    | .later => heard fd deadline held
    | .closed => pure held

def remote (path : String) (req : Json) (wait : Nat := answerWait) : IO (Option (List (String × Json))) := do
  if path.utf8ByteSize ≥ 108 then Disk.fail "socket path too long"
  match ← Sys.connectUnix path with
  | .error n =>
    if n == 2 || n == 111 then return none
    Disk.fail s!"connect {path}: {Disk.errorName n}"
  | .ok fd =>
    try
      if !(← trusted fd) then Disk.fail s!"untrusted daemon socket: {path}"
      if !(← Sys.writeAll fd (req.text true ++ "\n").toUTF8) then Disk.fail "daemon write failed"
      let bytes ← heard fd ((← IO.monoMsNow) + wait) .empty
      let line := bytes.extract 0 ((bytes.findIdx? (· == 10)).getD bytes.size)
      match Json.readBytes line with
      | some (.obj fields) => pure (some fields)
      | _ => Disk.fail "invalid daemon JSON response"
    finally Sys.closeFd fd

structure Options where
  socket : String
  dir : String
  direct : Bool

def ask (o : Options) (req : Json) : IO (List (String × Json)) := do
  if !o.direct then
    if let some reply ← remote o.socket req then return reply
  direct o.dir req

def wire (op : String) (fields : List (String × Json)) : Json :=
  .obj (("v", num 1) :: ("op", enc op) :: fields)

def print (fields : List (String × Json)) : IO Unit := IO.println ((Json.obj fields).text true)

def echo (j : Json) : IO Unit := IO.println (j.text true)

def okay (fields : List (String × Json)) : Bool := (Json.obj fields).getBool "ok"

def checked (o : Options) (req : Json) : IO Json := do
  let reply ← ask o req
  let j := Json.obj reply
  if !okay reply then Disk.fail (if j.getStr "error" == "" then "operation failed" else j.getStr "error")
  pure j

def usage : String :=
  "usage: auth-router [--socket PATH] [--state-dir PATH] [--direct] <command> [args]\ncommands:\n" ++
  "  daemon [--socket PATH] [--restricted-socket PATH] [--restricted-mode OCTAL] [--state-dir PATH] [--no-bg-refresh]\n" ++
  "  ping | status [--json] | list [--json]\n" ++
  "  add <provider> [name] <key> | remove <name> | order <name...> | top <name> | rotate [provider]\n" ++
  "  cool <id> [model] <duration|ms> [--status N] [--reason disabled]\n" ++
  "  enable google           ends the disabled hold on every Google account. No bot runs it without y0usaf's explicit yes.\n" ++
  "  token <provider> [model] [--prefer ID] [--top ID] [--rotate-from ID] [--only ID[,ID...]] [--now-ms MS] [--json]\n" ++
  "  route <provider:model ...> [--exclude-provider P] [--prefer ID] [--top ID] [--rotate-from ID] [--only ID] [--now-ms MS] [--json]\n" ++
  "  json <subcommand> [args]\n" ++
  "sign-in (login, acp-confirm) and quota are not in auth-router-lean yet"

structure Picks where
  fields : List (String × Json) := []
  words : List String := []
  json : Bool := false

def pickFlags : List (String × String) :=
  [("--prefer", "prefer"), ("--top", "top"), ("--rotate-from", "rotate_from"), ("--only", "only"),
   ("--exclude-provider", "exclude_provider")]

def picking (excludes : Bool) : List String → Picks → Picks
  | [], p => p
  | "--json" :: rest, p => picking excludes rest { p with json := true }
  | flag :: value :: rest, p =>
    if flag == "--now-ms" then
      picking excludes rest { p with fields := match value.toNat? with
        | some n => p.fields ++ [("now_ms", num n)]
        | none => p.fields }
    else match pickFlags.find? (·.1 == flag) with
      | some (_, key) =>
        if key == "exclude_provider" && !excludes then picking excludes (value :: rest) { p with words := p.words ++ [flag] }
        else picking excludes rest { p with fields := if value == "" then p.fields else p.fields ++ [(key, enc value)] }
      | none => picking excludes (value :: rest) { p with words := p.words ++ [flag] }
  | word :: rest, p => picking excludes rest { p with words := p.words ++ [word] }

def routeSpec (arg : String) : IO (String × String) := do
  let sep := if arg.contains ':' then ":" else "/"
  match arg.splitOn sep with
  | [provider] => pure (provider, "")
  | provider :: rest =>
    if provider == "" then Disk.fail "invalid route candidate (expected provider:model)"
    pure (provider, sep.intercalate rest)
  | [] => Disk.fail "invalid route candidate (expected provider:model)"

def refused (j : Json) (what : String) : IO Unit :=
  complain s!"no ready {what} (http {(whole j "http_status").getD 404}, retry_s={(whole j "retry_s").getD 0})"

def httpStatus (s : String) : Option Nat :=
  if s.length == 3 && s.toList.all Char.isDigit then s.toNat?.filter fun n => 100 ≤ n && n < 600 else none

def coolArgs : List String → IO (List (String × Json))
  | [id] => pure [("id", enc id), ("model", enc ""), ("status", num 429)]
  | [id, duration] => pure [("id", enc id), ("model", enc ""), ("duration", enc duration)]
  | id :: model :: third :: rest => do
    let base := [("id", enc id), ("model", enc model)]
    if rest.isEmpty && (httpStatus third).isNone then return base ++ [("duration", enc third)]
    let some status := httpStatus third | Disk.fail s!"invalid HTTP status: {third}"
    let mut headers : List Json := []
    let mut body : List (String × Json) := []
    let mut left := rest
    for _ in [0:rest.length] do
      match left with
      | [] => break
      | "--body" :: value :: more =>
        body := [("body", enc value)]
        left := more
      | ["--body"] => Disk.fail "--body requires a value"
      | word :: more =>
        headers := enc word :: headers
        left := more
    pure (base ++ [("status", num status), ("headers", .arr headers.reverse)] ++ body)
  | [] => Disk.fail "cool requires an id"

def jsonCommand (o : Options) (args : List String) : IO UInt32 := do
  let added (provider name key : String) : Json :=
    wire "add" [("provider", enc provider), ("name", enc name), ("key", enc key)]
  let req ← match args with
    | ["list"] => pure (wire "list" [])
    | ["status"] => pure (wire "status" [])
    | ["top", name] => pure (wire "top" [("name", enc name)])
    | "order" :: first :: more => pure (wire "order" [("names", .arr ((first :: more).map fun n => enc n))])
    | ["logout", name] | ["remove", name] | ["key-rm", name] => pure (wire "remove" [("name", enc name)])
    | ["add", provider, key] | ["key-set", provider, key] => pure (added provider provider key)
    | ["add", provider, name, key] | ["key-set", provider, name, key] => pure (added provider name key)
    | ["rotate"] => pure (wire "rotate" [])
    | ["rotate", provider] => pure (wire "rotate" [("provider", enc provider)])
    | "cool" :: rest => pure (wire "cool" (← coolArgs rest))
    | ["token", provider] => pure (wire "token" [("provider", enc provider), ("model", enc "")])
    | ["token", provider, model] => pure (wire "token" [("provider", enc provider), ("model", enc model)])
    | ["antigravity", name] =>
      let entry := (← loadAuth o.dir).find? fun e => e.1 == name && e.2.getStr "type" == "acp" && providerOf name e.2 == acp
      if entry.isNone then Disk.fail s!"{name} is not an Antigravity ACP account"
      echo (.obj [("name", enc name), ("dir", enc (← acpDir o.dir name))])
      return 0
    | [] => Disk.fail "json requires a subcommand"
    | sub :: _ => Disk.fail s!"unknown json subcommand: {sub}"
  let reply ← ask o req
  let good := okay reply
  if good || args.head? == some "token" then print reply
  if good then return 0
  complain ((Json.obj reply).getStr "error")
  return 1

def octal (s : String) : Option Nat :=
  if s.isEmpty || !s.toList.all (fun c => '0' ≤ c && c ≤ '7') then none
  else
    let n := s.toList.foldl (fun n c => n * 8 + (c.toNat - 48)) 0
    if n == 0 || n > 0o777 then none else some n

def daemonArgs : List String → DaemonConfig → IO DaemonConfig
  | [], c => pure c
  | "--socket" :: v :: rest, c => daemonArgs rest { c with socket := v }
  | "--restricted-socket" :: v :: rest, c => daemonArgs rest { c with restricted := v }
  | "--state-dir" :: v :: rest, c => daemonArgs rest { c with dir := v }
  | "--restricted-mode" :: v :: rest, c => do
    let some mode := octal v | Disk.fail s!"invalid octal mode for --restricted-mode: {v}"
    daemonArgs rest { c with restrictedMode := mode }
  | "--no-bg-refresh" :: rest, c => daemonArgs rest { c with refreshes := false }
  | flag :: _, _ => Disk.fail s!"unknown daemon flag: {flag}"

def listed (o : Options) (command : String) (rest : List String) : IO UInt32 := do
  let reply ← checked o (wire (if command == "status" then "status" else "list") [])
  if rest.contains "--json" then
    echo reply
    return 0
  for it in reply.items "credentials" do
    if command == "keys" && it.getStr "kind" == "login" then continue
    IO.println s!"{it.getStr "name"}\t{it.getStr "provider"}\t{it.getStr "kind"}\t{it.getStr "health"}"
  if command == "status" then
    for h in reply.items "holds" do
      let spanned := if whole h "until" == some untilEnabled then enableNote else span ((whole h "remaining_ms").getD 0)
      let model := if h.getStr "model" == "" then "*" else h.getStr "model"
      IO.println s!"hold\t{h.getStr "id"}\t{model}\t{spanned}"
  return 0

def run (o : Options) (command : String) (rest : List String) : IO UInt32 := do
  match command with
  | "daemon" =>
    daemon (← daemonArgs rest { dir := o.dir, socket := o.socket,
                                restricted := (← env "AUTH_ROUTER_RESTRICTED_SOCKET").getD "" })
    return 0
  | "ping" =>
    let some reply ← remote o.socket (wire "ping" []) 5000 | Disk.fail s!"daemon unavailable at {o.socket}"
    if !okay reply then Disk.fail ((Json.obj reply).getStr "error")
    print reply
    return 0
  | "status" | "list" | "keys" => listed o command rest
  | "add" | "key" =>
    let (provider, name, key) ← match rest with
      | [p, k] => pure (p, p, k)
      | [p, n, k] => pure (p, n, k)
      | _ => Disk.fail "usage: auth-router add <provider> [name] <key>"
    let _ ← checked o (wire "add" [("provider", enc provider), ("name", enc name), ("key", enc key)])
    IO.println s!"{name}\t{provider}\tapi_key\tready"
    return 0
  | "remove" | "logout" | "unkey" =>
    let [name] := rest | Disk.fail "usage: auth-router remove <name>"
    let _ ← checked o (wire "remove" [("name", enc name)])
    IO.println s!"removed {name}"
    return 0
  | "order" | "top" =>
    let first :: _ := rest | Disk.fail "order/top requires at least one name"
    let _ ← checked o (if command == "top" then wire "top" [("name", enc first)]
      else wire "order" [("names", .arr (rest.map fun n => enc n))])
    return 0
  | "rotate" =>
    let reply ← checked o (wire "rotate" (match rest with | p :: _ => [("provider", enc p)] | [] => []))
    if reply.getStr "rotated" != "" then IO.println s!"rotated {reply.getStr "rotated"}"
    return 0
  | "enable" =>
    if rest != ["google"] then Disk.fail "usage: auth-router enable google (no bot runs it without y0usaf's explicit yes)"
    let reply ← checked o (wire "enable" [("provider", enc "google")])
    let ids := (reply.items "enabled").filterMap Json.str?
    if ids.isEmpty then IO.println "no Google account is held as disabled"
    for id in ids do IO.println s!"enabled\t{id}"
    return 0
  | "cool" =>
    let mut status : Nat := 429
    let mut reason := ""
    let mut words : List String := []
    let mut left := rest
    for _ in [0:rest.length] do
      match left with
      | [] => break
      | "--status" :: v :: more =>
        status := v.toNat?.getD 429
        left := more
      | "--reason" :: v :: more =>
        reason := v
        left := more
      | word :: more =>
        words := word :: words
        left := more
    let (id, model, duration) ← match words.reverse with
      | [id, d] => pure (id, "", d)
      | [id, m, d] => pure (id, m, d)
      | _ => Disk.fail "usage: auth-router cool <id> [model] <duration|ms> [--status N] [--reason disabled]"
    let reply ← checked o (wire "cool" ([("id", enc id), ("model", enc model), ("duration", enc duration),
      ("status", num status)] ++ if reason == "" then [] else [("reason", enc reason)]))
    echo reply
    return 0
  | "token" =>
    let p := picking false rest {}
    let provider :: more := p.words | Disk.fail "usage: auth-router token <provider> [model]"
    let reply ← checked o (wire "token" ([("provider", enc provider), ("model", enc (more.head?.getD ""))] ++ p.fields))
    let status := (whole reply "http_status").getD 404
    if p.json then echo reply
    else if status == 200 then
      let secret := ["access", "api_key", "acp_dir"].map reply.getStr |>.find? (· != "")
      IO.println (secret.getD "")
    else refused reply "credential"
    return if status == 200 then 0 else 1
  | "route" =>
    let p := picking true rest {}
    if p.words.isEmpty then Disk.fail "usage: auth-router route <provider:model ...>"
    let routes ← p.words.zipIdx.mapM fun (word, rank) => do
      let (provider, model) ← routeSpec word
      pure (Json.obj [("rank", num rank), ("provider", enc provider), ("model", enc model)])
    let reply ← checked o (wire "route" (("routes", .arr routes) :: p.fields))
    let status := (whole reply "http_status").getD 404
    if p.json then echo reply
    else if status == 200 then
      IO.println s!"{reply.getStr "provider"}\t{reply.getStr "model"}\t{reply.getStr "login_id"}\tfallback={reply.getBool "is_fallback"}\tprimary_retry_ms={(whole reply "primary_retry_ms").getD 0}"
    else refused reply "route"
    return if status == 200 then 0 else 1
  | "json" => jsonCommand o rest
  | "login" | "acp-confirm" | "quota" => Disk.fail s!"{command} is not in auth-router-lean yet"
  | _ => Disk.fail s!"unknown command: {command}"

def globals : List String → Options → Options × List String
  | "--socket" :: v :: rest, o => globals rest { o with socket := v }
  | "--state-dir" :: v :: rest, o => globals rest { o with dir := v }
  | "--direct" :: rest, o => globals rest { o with direct := true }
  | rest, o => (o, rest)

def cli (args : List String) : IO UInt32 := do
  try
    let (o, rest) := globals args { socket := ← defaultSocket, dir := ← stateDir, direct := false }
    match rest with
    | [] => IO.println usage; return 1
    | "--help" :: _ | "-h" :: _ | "help" :: _ => IO.println usage; return 0
    | "--version" :: _ | "version" :: _ => IO.println "auth-router 0.1.0"; return 0
    | command :: more => run o command more
  catch e =>
    complain (toString e)
    return 1

end Daemon
