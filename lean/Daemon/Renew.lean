import Daemon.Store

namespace Daemon

open AuthRouter Tsp Files

structure Target where
  kind : Kind
  name : String
  id : String
  provider : String

inductive Answered
  | granted (grant : Grant)
  | refused
  | failed (why : String)
  | rescope

def kindWord (k : Kind) : String := if k == .login then "login" else "oauth"

def lockName (t : Target) : String := s!"refresh-{kindWord t.kind}-{hash t.name}.lock"

def journalName (t : Target) (sent : String) : String :=
  s!"renew-{kindWord t.kind}-{hash t.name}-{(hash sent).take 32}.json"

def urlOr (name fallback : String) : IO String := do pure ((← env name).getD fallback)

def tokenUrl (provider : String) : IO String := do
  match provider with
  | "xai" => urlOr "XAI_OAUTH_TOKEN_URL" "https://auth.x.ai/oauth/token"
  | "kimi-coding" => urlOr "KIMI_OAUTH_TOKEN_URL" "https://auth.kimi.com/api/oauth/token"
  | "github-copilot" => urlOr "COPILOT_OAUTH_TOKEN_URL" "https://github.com/login/oauth/access_token"
  | "meta" => urlOr "META_OAUTH_TOKEN_URL" "https://auth.meta.com/oauth/token"
  | "qwen-oauth" => urlOr "QWEN_OAUTH_TOKEN_URL" "https://chat.qwen.ai/api/v1/oauth2/token"
  | "nous" => urlOr "NOUS_OAUTH_TOKEN_URL" "https://portal.nousresearch.com/api/oauth/token"
  | "minimax" => urlOr "MINIMAX_OAUTH_TOKEN_URL" "https://api.minimax.io/oauth/token"
  | "openai-codex" => urlOr "CODEX_OAUTH_TOKEN_URL" "https://auth.openai.com/oauth/token"
  | "google-gemini-cli" | "google-antigravity" => urlOr "GOOGLE_OAUTH_TOKEN_URL" "https://oauth2.googleapis.com/token"
  | "cursor" => urlOr "CURSOR_OAUTH_TOKEN_URL" "https://api2.cursor.sh/oauth/token"
  | "stencil" =>
    let base := (← urlOr "STENCIL_AUTH_URL" "https://auth.stencil.so").dropEndWhile (· == '/')
    pure s!"{base}/oauth/token"
  | _ => pure ""

def clientId (provider : String) : String :=
  match provider with
  | "xai" => "xai-cli"
  | "kimi-coding" => "17e5f671-d194-4dfb-9706-5516cb48c098"
  | "github-copilot" => "Iv1.b507a08c87ecfe98"
  | "qwen-oauth" => "f0304373b74a44d2b584a3fb70ca9e56"
  | "openai-codex" => "app_EMoamEEZ73f0CkXaXp7hrann"
  | "cursor" => "KbZUR41cY7W6zRSdpSUJ7I7mLYBKOCmB"
  | _ => provider

def encoded (s : String) : String :=
  let digit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (55 + n)
  String.ofList (s.toUTF8.toList.flatMap fun b =>
    let c := Char.ofNat b.toNat
    if b < 128 && (c.isAlphanum || "-_.~".contains c) then [c]
    else ['%', digit (b.toNat / 16), digit (b.toNat % 16)])

def form (fields : List (String × String)) : String :=
  "&".intercalate (fields.map fun (k, v) => s!"{k}={encoded v}")

structure Request where
  url : String
  agent : String
  type : String
  body : String

def request (t : Target) (token : String) (withScope : Bool) : IO Request := do
  let json (client : String) : String :=
    (Json.obj [("grant_type", .str "refresh_token"), ("client_id", .str client), ("refresh_token", .str token)]).text true
  if t.kind == .login then
    return { url := ← urlOr "CREST_AUTH_TOKEN_URL" "https://platform.claude.com/v1/oauth/token",
             agent := "claude-cli/2.1.280", type := "application/json",
             body := json "9d1c250a-e61b-44d9-88ed-5944d1962f5e" }
  let url ← tokenUrl t.provider
  if url == "" then Disk.fail s!"{t.provider}: token refresh URL not configured"
  let made (type body : String) : Request := { url, agent := "auth-router/0.1", type, body }
  if t.provider == "cursor" then return made "application/json" (json (clientId "cursor"))
  let urlencoded := "application/x-www-form-urlencoded"
  if t.provider == "stencil" then
    let client := (← env "STENCIL_CLIENT_ID").getD "omp"
    return made urlencoded (form ([("grant_type", "refresh_token"), ("refresh_token", token), ("client_id", client)] ++
      if withScope then [("scope", "openid profile email offline_access")] else []))
  return made urlencoded (form [("grant_type", "refresh_token"), ("client_id", clientId t.provider), ("refresh_token", token)])

def quoted (value : String) : IO String := do
  if value.toList.any (·.toNat < 32) then Disk.fail "invalid token request: it holds a control character"
  pure ("\"" ++ (value.replace "\\" "\\\\" |>.replace "\"" "\\\"") ++ "\"")

def config (r : Request) (journal : String) : IO String := do
  let set (key value : String) : IO String := do pure s!"{key} = {← quoted value}\n"
  let mut text := "silent\nshow-error\nproto = \"=http,https\"\nnoproxy = \"*\"\nconnect-timeout = 20\nmax-time = 120\nwrite-out = \"%{http_code}\"\n"
  for (key, value) in [("url", r.url), ("output", journal), ("user-agent", r.agent), ("header", s!"Content-Type: {r.type}"),
      ("header", "Accept: application/json"), ("header", "expect:"), ("data-raw", r.body)] do
    text := text ++ (← set key value)
  if let some ca ← env "AUTH_ROUTER_CA_FILE" then text := text ++ (← set "cacert" ca)
  pure text

def memory : IO UInt32 := Sys.withPage fun page => do
  Sys.poke page (ByteArray.mk #[109, 0])
  let fd ← Posix.memfd page 1
  if Sys.narrowFailed fd then Disk.fail "cannot make a memory file"
  pure fd

def point (std fd : UInt32) : IO Unit := do let _ ← Disk.check "redirect" (← Sys.call 33 fd.toUSize std.toUSize)

def inherited (fd : UInt32) (yes : Bool) : IO Unit := do
  let _ ← Sys.call 72 fd.toUSize 2 (if yes then 0 else 1)

abbrev Curl := IO.Process.Child { stdin := .inherit, stdout := .inherit, stderr := .inherit }

structure Running where
  child : Curl
  out : UInt32
  err : UInt32

def spawnPiped (cmd : String) (args : Array String) (input : ByteArray) (keep : Option UInt32) : IO Running := do
  let inp ← memory
  let out ← memory
  let err ← memory
  if !(← Sys.writeAll inp input) then Disk.fail s!"cannot prepare input for {cmd}"
  let _ ← Sys.call 8 inp.toUSize 0 0
  let old ← [0, 1, 2].mapM fun (std : USize) => do
    pure (std.toNat.toUInt32, (← Disk.check "keep a stream" (← Sys.call 72 std 1030 10)).toUInt32)
  try
    point 0 inp
    point 1 out
    point 2 err
    if let some fd := keep then inherited fd true
    let child ← IO.Process.spawn
      { cmd, args, stdin := .inherit, stdout := .inherit, stderr := .inherit, setsid := true }
    pure { child, out, err }
  catch e =>
    Sys.closeFd out
    Sys.closeFd err
    throw e
  finally
    if let some fd := keep then inherited fd false
    for (std, fd) in old do
      point std fd
      Sys.closeFd fd
    Sys.closeFd inp

def spawnCurl (text : String) (keep : Option UInt32) : IO Running :=
  spawnPiped "curl" #["-q", "-K", "-"] text.toUTF8 keep

def drained (fd : UInt32) : IO ByteArray := do
  let _ ← Sys.call 8 fd.toUSize 0 0
  let bytes ← Files.Disk.readAll fd .empty
  Sys.closeFd fd
  pure bytes

def taken (fd : UInt32) : IO String := do
  pure ((String.fromUTF8? (← drained fd)).getD "")

def finishCurl (r : Running) : IO (UInt32 × Nat × String) := do
  let code ← r.child.wait
  let status ← taken r.out
  let said ← taken r.err
  pure (code, status.toNat?.getD 0, said.trimAscii.toString)

def curlTrouble (code : UInt32) (said : String) : String :=
  let what := if code == 60 then "TLS certificate verification failed, "
    else if code == 18 || (code == 56 && (said.splitOn "unexpected eof").length > 1) then "truncated reply, "
    else if (said.splitOn "chunk").length > 1 then "bad chunked reply, " else ""
  s!"no reply from the token server ({what}curl exit {code}){if said == "" then "" else ": " ++ said}"

def base64 (s : String) : ByteArray :=
  let value (c : Char) : Option Nat :=
    if c.isUpper then some (c.toNat - 65) else if c.isLower then some (c.toNat - 71)
    else if c.isDigit then some (c.toNat + 4) else if c == '-' || c == '+' then some 62
    else if c == '_' || c == '/' then some 63 else none
  (s.toList.filterMap value |>.foldl (init := (ByteArray.empty, 0, 0)) fun (out, acc, bits) v =>
    let acc := acc * 64 + v
    let bits := bits + 6
    if bits ≥ 8 then (out.push (UInt8.ofNat (acc >>> (bits - 8))), acc % 2 ^ (bits - 8), bits - 8)
    else (out, acc, bits)).1

def cursorExpiry (access : String) (received : Int) : Int :=
  let exp := match access.splitOn "." with
    | [_, claims, _] => ((Json.readBytes (base64 claims)).bind (·.get? "exp")).bind Json.dec?
    | _ => none
  match exp with
  | some d => if 0 ≤ d.floor && d.floor ≤ 253402300799 then d.scaled 1000 - 300000 else received + 3600000
  | none => received + 3600000

def wholeAt (j : Json) (key : String) : Option Int :=
  ((j.get? key).bind Json.dec?).bind fun d => if d.scale == 0 then some d.mant else none

def errorWord (j : Json) : String :=
  let inner := (j.get? "error").getD .null
  if inner.getStr "code" == "invalid_grant" || inner.getStr "type" == "invalid_grant" then "invalid_grant"
  else j.getStr "error"

def answered (t : Target) (status : Option Nat) (body : ByteArray) (received : Int) (sent : String) (withScope : Bool) : Answered :=
  match Json.readBytes body with
  | some j =>
    let access := j.getStr "access_token"
    let refresh := j.getStr "refresh_token"
    let error := errorWord j
    let logout := t.provider == "cursor" && j.getBool "shouldLogout"
    let code := status.getD (if access != "" then 200 else if error == "invalid_grant" then 400 else 0)
    if t.provider == "stencil" && withScope && code == 400 && error == "invalid_scope" then .rescope
    else match classify code error logout none with
      | .refused => .refused
      | .failed => .failed s!"HTTP {code} {error}"
      | .renewed _ =>
        if code != 200 && t.provider != "cursor" then .failed s!"HTTP {code}"
        else if access == "" then .failed "the token reply has no access_token"
        else if t.kind == .login then
          match wholeAt j "expires_in" with
          | some seconds =>
            if refresh == "" then .failed "the token reply has no refresh_token"
            else .granted { access, refresh, expires := received + seconds * 1000 }
          | none => .failed "the token reply has no whole-number expires_in"
        else
          .granted {
            access, refresh := if refresh == "" then sent else refresh,
            expires := if t.provider == "cursor" then cursorExpiry access received
              else received + (wholeAt j "expires_in").getD 3600 * 1000 }
  | none => .failed s!"HTTP {status.getD 0}: invalid JSON"

def grantOf (j : Json) : Grant := { access := j.getStr "access", refresh := j.getStr "refresh", expires := intAt j "expires" }

def withGrant (fields : List (String × Json)) (g : Grant) : Json :=
  .obj (put (put (put fields "access" (.str g.access)) "refresh" (.str g.refresh)) "expires" (.num g.expires))

def stored (dir : String) (t : Target) : IO (Option Grant) := do
  if t.kind == .login then pure (((← loadLogins dir).find? (·.name == t.name)).map (·.toGrant))
  else pure (((← loadAuth dir).find? (·.1 == t.name)).map fun (_, e) => grantOf e)

def startedFrom (journal sent : String) : IO Grant := do
  let noted := (← Disk.read s!"{journal}.from").bind Json.readBytes
  pure ((noted.map grantOf).getD { access := "", refresh := sent, expires := 0 })

def discard (journal : String) : IO Unit := do
  Disk.remove journal
  Disk.remove s!"{journal}.from"

def save (dir : String) (t : Target) (started g : Grant) : IO Bool := do
  if t.kind == .login then
    locked dir "logins.lock" do
      let logins ← loadLogins dir
      if !logins.any (·.name == t.name) then return false
      saveLogins dir (logins.map fun l =>
        if l.name == t.name then { l with toGrant := afterReply started l.toGrant g } else l)
      return true
  else
    locked dir "auth.json.lock" do
      let auth ← loadAuth dir
      let some (_, entry) := auth.find? (·.1 == t.name) | return false
      let .obj fields := entry | return false
      let next := afterReply started (grantOf entry) g
      if next != grantOf entry then saveAuth dir (put auth t.name (withGrant fields next))
      return true

def received (path : String) : IO Int := do
  let at_ := (← (System.FilePath.mk path).metadata).modified
  pure (at_.sec * 1000 + Int.ofNat (at_.nsec.toNat / 1000000))

def applyReply (dir : String) (t : Target) (sent : String) (status : Option Nat) (withScope : Bool) : IO Answered := do
  let journal := s!"{dir}/{journalName t sent}"
  let some body ← Disk.read journal | return .failed "no reply from the token server"
  let started ← startedFrom journal sent
  match answered t status body (← received journal) sent withScope with
  | .refused => pure (((← stored dir t).filter (· != started)).elim .refused .granted)
  | .granted g =>
    if ← save dir t started g then pure (.granted g)
    else pure (.failed s!"{t.name} was removed while refreshing")
  | other => pure other

def launch (dir : String) (t : Target) (sent : String) (lock : UInt32) (withScope : Bool) : IO Running := do
  let journal := s!"{dir}/{journalName t sent}"
  let text ← config (← request t sent withScope) journal
  Disk.withFile journal 0x241 fun _ => pure ()
  spawnCurl text (some lock)

def land (dir : String) (t : Target) (sent : String) (withScope : Bool) (running : Running) : IO Answered := do
  let journal := s!"{dir}/{journalName t sent}"
  let (code, status, said) ← finishCurl running
  if ← Disk.there journal then
    Disk.withFile journal 0 (Disk.sync journal)
    Disk.syncFolder journal
  if status == 0 then return .failed (curlTrouble code said)
  if code != 0 then return .failed (curlTrouble code said)
  applyReply dir t sent (some status) withScope

structure Renewed where
  result : Renewal
  why : String := ""
  token : Option (String × String) := none
  journal : Option String := none

def outcome (dir : String) (t : Target) (sent : String) (a : Answered) : Renewed :=
  let journal := some s!"{dir}/{journalName t sent}"
  match a with
  | .granted g =>
    { result := .renewed (staleAt t.provider t.kind g.access g.expires), token := some (sent, g.refresh), journal }
  | .refused => { result := .refused, why := "invalid_grant, the refresh token was refused", journal }
  | .failed why => { result := .failed, why, journal }
  | .rescope => { result := .failed, why := "invalid_scope", journal }

structure Flight where
  target : Target
  sent : String
  lock : UInt32
  withScope : Bool
  running : Running

inductive Step
  | done (renewed : Renewed)
  | flying (flight : Flight)

def fly (dir : String) (t : Target) (sent : String) (lock : UInt32) (withScope : Bool) : IO Step := do
  pure (.flying { target := t, sent, lock, withScope, running := ← launch dir t sent lock withScope })

def renew (dir : String) (t : Target) (lock : UInt32) (now : Int) (ahead : Int := 0) : IO Step := do
  let gone : Step := .done { result := .failed, why := s!"{t.name} was removed while waiting to refresh" }
  let some first ← stored dir t | return gone
  if ← Disk.there s!"{dir}/{journalName t first.refresh}" then
    match ← applyReply dir t first.refresh none false with
    | .refused => return .done (outcome dir t first.refresh .refused)
    | _ => discard s!"{dir}/{journalName t first.refresh}"
  let some have_ ← stored dir t | return gone
  let stale := staleAt t.provider t.kind have_.access have_.expires
  if !(stale.any (· ≤ now + ahead)) then
    return .done { result := .renewed stale, token := some (first.refresh, have_.refresh) }
  if have_.refresh == "" then return .done { result := .failed, why := s!"{t.name} has expired and has no refresh token" }
  writeText s!"{dir}/{journalName t have_.refresh}.from" ((withGrant [] have_).text true)
  fly dir t have_.refresh lock true

def arrive (dir : String) (f : Flight) : IO Step := do
  match ← land dir f.target f.sent f.withScope f.running with
  | .rescope =>
    if f.withScope then fly dir f.target f.sent f.lock false
    else pure (.done (outcome dir f.target f.sent .rescope))
  | a => pure (.done (outcome dir f.target f.sent a))

end Daemon
