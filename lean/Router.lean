import Daemon.Core

open AuthRouter Daemon Tsp Files

def answerFields (dir : String) (m : Mem) : Answer → IO (List (String × Json))
  | .give c fallback primary ready => do
    let name := c.cred.name
    let secret ← match c.cred.kind with
      | .login => do
        let some l := m.snap.logins.find? (·.name == name) | Disk.fail s!"login {name} not found"
        pure [("access", enc l.access), ("expires", .num l.expires)]
      | .oauth => do
        let some (_, e) := m.snap.auth.find? (·.1 == name) | Disk.fail s!"oauth credential {name} not found"
        pure [("access", enc (e.getStr "access")), ("expires", .num (intAt e "expires"))]
      | .apiKey => do
        let key := ((m.snap.auth.find? (·.1 == name)).map (·.2.getStr "key")).getD ""
        pure [("api_key", enc key), ("key", enc key)]
      | .acp => do
        let email := (← acpMarker dir name).getStr "email"
        pure ([("id", enc c.cred.id), ("acp_dir", enc (← acpDir dir name))] ++ if email == "" then [] else [("email", enc email)])
    pure ([("http_status", enc (200 : Nat)), ("login_id", enc name), ("provider", enc c.route.provider),
      ("model", enc c.route.model), ("route_rank", .num c.route.rank), ("is_fallback", enc fallback),
      ("primary_retry_ms", .num primary), ("retry_ms", enc (0 : Nat)), ("ready_cnt", enc ready),
      ("kind", enc (match c.cred.kind with | .login => "login" | .oauth => "oauth" | .apiKey => "api_key" | .acp => "acp")),
      ("credential_id", enc c.cred.id)] ++ secret)
  | .wait retry primary => pure [("http_status", enc (429 : Nat)), ("retry_ms", .num retry), ("primary_retry_ms", .num primary)]
  | .disabled held retry primary =>
    let noted := m.state.holds.any fun h => h.lasting && h.id == m.snap.noted
    let held := if googleId held && noted then m.snap.noted else held
    pure [("http_status", enc (429 : Nat)), ("retry_ms", .num retry),
      ("primary_retry_ms", .num primary), ("reason", enc "disabled"), ("held_id", enc held)]
  | .notSignedIn => pure [("http_status", enc (404 : Nat)), ("reason", enc "not_signed_in")]
  | .nothing => pure [("http_status", enc (404 : Nat))]
  | .unknownOnly name => Disk.fail s!"--only {name} names no login of the asked provider; write it as provider:name"

def call (dir : String) (m : Mem) (cmd : Cmd) (by_ : String := "") : IO Mem := do
  pure (← event dir m (.call .full cmd) by_).1

def handle (dir : String) (req : Json) : IO (List (String × Json)) := do
  let text := req.getStr
  let whole (key : String) (fallback : Int) : Int := ((req.get? key).bind Json.dec?).map (·.floor) |>.getD fallback
  let m ← recover dir
  match text "op" with
  | "token" | "route" =>
    let routes : List Route :=
      if text "op" == "token" then [⟨0, text "provider", text "model"⟩]
      else (req.items "routes").zipIdx.map fun (r, i) =>
        ⟨((r.get? "rank").bind Json.dec?).map (·.floor) |>.getD i, r.getStr "provider", r.getStr "model"⟩
    if routes.isEmpty then Disk.fail "route requires non-empty routes array"
    if routes.any (·.provider == "") then Disk.fail s!"{text "op"} requires provider"
    if text "op" == "route" && ordered (text "only") then Disk.fail "an ordered only list is for token, not route"
    let ask : Req := { routes, only := text "only", exclude := text "exclude_provider",
                       prefer := text "prefer", top := text "top", rotateFrom := text "rotate_from" }
    let (m, out) ← event dir m (.call .full (.ask 0 ask none))
    let (m, out, why) ← renewals dir (4 * m.state.pool.length + 4) m out [] ""
    for o in out do
      match o with
      | .signInAgain id => IO.eprintln s!"{id} was refused; sign it in again"
      | .reply _ answer => return ← answerFields dir m answer
      | .renewFailed _ id => Disk.fail s!"{id} refresh: {why}"
      | _ => pure ()
    Disk.fail "no reply"
  | "cool" =>
    if !(req.items "headers").isEmpty || (req.get? "duration").isSome then
      Disk.fail "this driver does not read reset headers or duration yet; send cooldown_ms"
    let id := text "id"
    let model := text "model"
    if id == "" || id.toList.any (fun c => c == '\t' || c == '\r' || c == '\n') then Disk.fail "invalid credential id"
    if model.toList.any fun c => c == '\t' || c == '\r' || c == '\n' then Disk.fail "a model id has no tab or newline"
    let status := (whole "status" 429).toNat
    let cooldown := whole "cooldown_ms" 60000
    if !inRange cooldown then Disk.fail "cooldown_ms out of range"
    if text "reason" == "disabled" then
      if (req.get? "cooldown_ms").isNone || cooldown == 0 then Disk.fail "a disabled hold needs a duration"
      let _ ← call dir m (.disable id model cooldown) (text "by")
      return [("disabled", enc true)]
    let mut m ← call dir m (.limit id model status none cooldown) (if status == 402 then "payment required" else "")
    let body := (Json.readBytes (text "body").toUTF8).getD .null
    let error := (body.get? "error").getD body
    if status == 404 && error.getStr "code" == "model_not_found" then m ← call dir m (.noModel id model)
    if status == 403 && ((error.get? "details").getD .null).getStr "error_code" == "oauth_not_allowed_for_organization" then
      let _ ← call dir m (.orgRefused id (if (req.get? "cooldown_ms").isSome then cooldown else 3600000)) "organisation"
    return []
  | "enable" =>
    if text "provider" != "google" then Disk.fail "enable takes: google"
    let (m, out) ← event dir m (.call .full .enableGoogle)
    for o in out do
      if let .stillRefused id := o then
        let name := ((m.state.pool.find? (·.id == id)).map (·.name)).getD id
        Disk.fail s!"Google stays stopped: {id} was refused. Sign {name} in again, or remove it with 'remove {name}', then enable google"
    return []
  | "unavail" =>
    if text "id" == "" || text "model" == "" then Disk.fail "unavail requires id and model"
    let _ ← call dir m (.noModel (text "id") (text "model"))
    return []
  | "forget" =>
    if text "id" == "" then Disk.fail "forget requires id"
    let _ ← call dir m (.forget (text "id"))
    return []
  | "add" =>
    let provider := text "provider"
    let name := if text "name" == "" then provider else text "name"
    putKey dir provider name (text "key")
    let _ ← call dir m (.forget (credId provider name))
    return []
  | "remove" =>
    let name := text "name"
    let id ← removeStored dir name
    let _ ← call dir m (.forget id)
    dropName dir name
    return []
  | "order" =>
    setOrder dir ((req.items "names").filterMap Json.str?)
    return []
  | "top" =>
    setOrder dir [text "name"]
    return []
  | "rotate" =>
    rotateOrder dir (text "provider")
    return []
  | _ => Disk.fail "unknown op"

def main (args : List String) : IO UInt32 := do
  let (reply, code) ← try
    let some req := (args.head?.bind fun line => Json.readBytes line.toUTF8) | Disk.fail "give one JSON request"
    pure (("ok", enc true) :: (← handle (← stateDir) req), (0 : UInt32))
  catch e => pure ([("ok", enc false), ("error", enc (toString e))], 1)
  IO.println ((Json.obj reply).text true)
  return code
