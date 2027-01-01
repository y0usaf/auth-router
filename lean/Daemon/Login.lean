import Daemon.Http
import Daemon.Handle

namespace Daemon

open AuthRouter Tsp Files

def say (text : String) : IO Unit := do
  let _ ← Sys.writeAll 1 (text ++ "\n").toUTF8

def knownFlows : List String :=
  ["openai-codex", "xai", "kimi-coding", "github-copilot", "openrouter", "meta", "qwen-oauth", "nous", "minimax",
   "openai", "google-gemini-cli", "google-antigravity", "cursor", "stencil"]

def deviceFlows : List String := ["xai", "kimi-coding", "github-copilot", "meta", "qwen-oauth", "nous", "minimax"]

def loopbackPage : String :=
  "<!doctype html><meta charset=utf-8><title>Signed in</title><p>Signed in. You can close this tab.</p>"

def loginWaitMs : Nat := 5 * 60 * 1000

def hexDigitValue (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 55)
  else none

def unescaped : List Char → ByteArray → ByteArray
  | [], out => out
  | '+' :: rest, out => unescaped rest (out.push 32)
  | '%' :: a :: b :: rest, out =>
    match hexDigitValue a, hexDigitValue b with
    | some high, some low => unescaped rest (out.push (UInt8.ofNat (high * 16 + low)))
    | _, _ => unescaped (a :: b :: rest) (out.push 37)
  | c :: rest, out => unescaped rest (out ++ c.toString.toUTF8)

def urlDecoded (s : String) : String := (String.fromUTF8? (unescaped s.toList .empty)).getD ""

def queryGet (query key : String) : Option String :=
  (query.splitOn "&").findSome? fun pair =>
    match pair.splitOn "=" with
    | k :: v :: more => if k == key then some (urlDecoded ("=".intercalate (v :: more))) else none
    | _ => none

def base64Url (b : ByteArray) : String :=
  let digit (n : Nat) : Char :=
    if n < 26 then Char.ofNat (65 + n) else if n < 52 then Char.ofNat (71 + n)
    else if n < 62 then Char.ofNat (n - 4) else if n == 62 then '-' else '_'
  let (out, acc, bits) := b.toList.foldl (init := (([] : List Char), 0, 0)) fun (out, acc, bits) byte =>
    let acc := acc * 256 + byte.toNat
    let bits := bits + 8
    let (out, bits) :=
      if bits ≥ 12 then (digit ((acc >>> (bits - 12)) % 64) :: digit ((acc >>> (bits - 6)) % 64) :: out, bits - 12)
      else (digit ((acc >>> (bits - 6)) % 64) :: out, bits - 6)
    (out, acc % 2 ^ bits, bits)
  let out := if bits == 0 then out else digit ((acc <<< (6 - bits)) % 64) :: out
  String.ofList out.reverse

def unhex (s : String) : ByteArray :=
  let rec pairs : List Char → ByteArray → ByteArray
    | a :: b :: rest, out => pairs rest (out.push (UInt8.ofNat ((hexDigitValue a).getD 0 * 16 + (hexDigitValue b).getD 0)))
    | _, out => out
  pairs s.toList .empty

def challengeOf (verifier : String) : String := base64Url (unhex (hash verifier))

def randomWord (bytes : Nat) : IO String := do pure (base64Url (← IO.getRandomBytes (USize.ofNat bytes)))

def randomHex (bytes : Nat) : IO String := do pure (Json.hex (← IO.getRandomBytes (USize.ofNat bytes)))

def nowMs : IO Int := do pure (Int.ofNat (← Files.now))

def parseObject (body : ByteArray) : Option Json := Json.readBytes body

def authorizeLink (redirect challenge state : String) : String :=
  "https://claude.ai/oauth/authorize?code=true&client_id=9d1c250a-e61b-44d9-88ed-5944d1962f5e&response_type=code&redirect_uri=" ++
  encoded redirect ++ "&scope=" ++
  encoded "org:create_api_key user:profile user:inference user:sessions:claude_code user:mcp_servers user:file_upload" ++
  "&code_challenge=" ++ encoded challenge ++ "&code_challenge_method=S256&state=" ++ encoded state

def afterQuestion (s : String) : String :=
  match s.splitOn "?" with
  | _ :: rest@(_ :: _) => "?".intercalate rest
  | _ => s

def parsedCode (heard verifier : String) : IO (String × String) := do
  let none_ : IO (String × String) := Disk.fail "the callback had no authorization code"
  let s := heard.trimAscii.toString
  if s == "" then none_
  else
    let s := afterQuestion s
    if s.contains '#' && !s.contains '=' then
      match s.splitOn "#" with
      | code :: rest => pure (code, "#".intercalate rest)
      | [] => none_
    else if s.contains '=' then
      if let some e := queryGet s "error" then
        if e != "" then Disk.fail s!"the sign-in was refused: {e}"
      let code := (queryGet s "code").getD ""
      if code == "" then none_
      else pure (code, (queryGet s "state").getD verifier)
    else pure (s, verifier)

def storeLogin (dir name : String) (next : Option Login → Login) : IO Unit :=
  locked dir "logins.lock" do
    let logins ← loadLogins dir
    saveLogins dir (logins.filter (·.name != name) ++ [next (logins.find? (·.name == name))])

def forgetLogin (dir id : String) : IO Unit := do
  let m ← recover dir
  let _ ← call dir m .full (.forget id)

def orderLast (dir name : String) : IO Unit := changeOrder dir fun current => do
  return current.filter (· != name) ++ [name]

def exchangeCode (name verifier code redirect : String) : IO Unit := do
  let what := s!"login {name}"
  let payload := Json.obj [("grant_type", .str "authorization_code"),
    ("client_id", .str "9d1c250a-e61b-44d9-88ed-5944d1962f5e"), ("code", .str code), ("state", .str verifier),
    ("redirect_uri", .str redirect), ("code_verifier", .str verifier)]
  let url ← urlOr "CREST_AUTH_TOKEN_URL" "https://platform.claude.com/v1/oauth/token"
  let headers := ["Content-Type: application/json", "Accept: application/json", "User-Agent: claude-cli/2.1.280"]
  let .ok reply ← http url headers (some (payload.text true)) | Disk.fail s!"{what}: no reply from the token server"
  if reply.status != 200 then Disk.fail s!"{what}: HTTP {reply.status}: {bodyText reply}"
  let some j := parseObject reply.body | Disk.fail s!"{what}: invalid JSON response"
  let access := j.getStr "access_token"
  let refresh := j.getStr "refresh_token"
  if access == "" then Disk.fail "the token reply has no access_token"
  if refresh == "" then Disk.fail "the token reply has no refresh_token"
  let some seconds := wholeAt j "expires_in" | Disk.fail "the token reply has no whole-number expires_in"
  let dir ← stateDir
  let login : Login := { name, access, refresh, expires := (← nowMs) + seconds * 1000, verifier := "" }
  storeLogin dir name fun _ => login
  forgetLogin dir s!"anthropic:{name}"
  orderLast dir name
  let m ← reload dir {}
  let now ← nowMs
  say s!"{name}\t{signInNote m.state.toWorld now s!"anthropic:{name}"}\texpires in {span (login.expires - now)}"

def port (name : String) (fallback : Nat) : IO Nat := do
  pure ((((← env name).bind (·.toNat?)).filter (· ≤ 65535)).getD fallback)

def ipv4 (host : String) : Option ByteArray :=
  if host == "localhost" then some (ByteArray.mk #[127, 0, 0, 1])
  else
    let parts := (host.splitOn ".").filterMap fun p => p.toNat?.filter (· ≤ 255)
    if parts.length == 4 && (host.splitOn ".").length == 4 then some (ByteArray.mk (parts.map UInt8.ofNat).toArray)
    else none

def bigEndian (n : Nat) : ByteArray := ByteArray.mk #[UInt8.ofNat (n / 256), UInt8.ofNat (n % 256)]

def listenTcp (host : String) (port : Nat) : IO (Except String (UInt32 × Nat)) := do
  let some address := ipv4 host | return .error s!"invalid callback host: {host}"
  let fd ← Sys.call 41 2 0x80001 0
  if Sys.failed fd then return .error s!"socket: {Disk.errorName (Sys.errno fd)}"
  let fd := fd.toUInt32
  let outcome ← Sys.withPage fun page => do
    Sys.poke page (Sys.le 4 1)
    let _ ← Posix.syscall6 54 fd.toUSize 1 2 page 4 0
    Sys.poke page (Sys.le 2 2 ++ bigEndian port ++ address ++ Sys.zeros 8)
    let bound ← Sys.call 49 fd.toUSize page 16
    if Sys.failed bound then return .error s!"bind {host}:{port}: {Disk.errorName (Sys.errno bound)}"
    let heard ← Sys.call 50 fd.toUSize 8
    if Sys.failed heard then return .error s!"listen: {Disk.errorName (Sys.errno heard)}"
    Sys.poke page (Sys.zeros 16 ++ Sys.le 4 16)
    let _ ← Sys.call 51 fd.toUSize page (page + 16)
    let got ← Sys.peek (page + 2) 2
    return Except.ok ((got.get! 0).toNat * 256 + (got.get! 1).toNat)
  match outcome with
  | .ok bound => return .ok (fd, bound)
  | .error e =>
    Sys.closeFd fd
    return .error e

def socketTimeouts (fd : UInt32) : IO Unit := Sys.withPage fun page => do
  Sys.poke page (Sys.le 8 5 ++ Sys.le 8 0)
  let _ ← Posix.syscall6 54 fd.toUSize 1 20 page 16 0
  let _ ← Posix.syscall6 54 fd.toUSize 1 21 page 16 0

def answerBrowser (fd : UInt32) (path : String) : IO (Option String) := do
  let client ← Sys.call 288 fd.toUSize 0 0 0x80000
  if Sys.failed client then return none
  let client := client.toUInt32
  try
    socketTimeouts client
    let .data bytes ← Sys.readSome client | return none
    let request := (String.fromUTF8? (bytes.extract 0 4095)).getD ""
    let target := match request.splitOn " " with
      | _ :: target :: _ :: _ => some target
      | _ => none
    let matched : Option String := target.bind fun t =>
      match t.splitOn "?" with
      | p :: rest => if p == path then some ("?".intercalate rest) else none
      | [] => none
    let body := if matched.isSome then loopbackPage else "Not found"
    let status := if matched.isSome then "200 OK" else "404 Not Found"
    let _ ← Sys.writeAll client
      s!"HTTP/1.1 {status}\r\nContent-Type: text/html; charset=utf-8\r\nContent-Length: {body.utf8ByteSize}\r\nConnection: close\r\n\r\n{body}".toUTF8
    return matched
  finally Sys.closeFd client

partial def callbackWait (fd : UInt32) (path : String) (deadline : Nat) (listenStdin : Bool) (typed : ByteArray) :
    IO (Option String) := do
  let now ← IO.monoMsNow
  if now ≥ deadline then return none
  let fds := if listenStdin then [fd, 0] else [fd]
  let ready ← Sys.poll fds (some (min 1000 (deadline - now)))
  let mut listenStdin := listenStdin
  let mut typed := typed
  if ready.any (·.fd == 0) then
    match ← Sys.readSome 0 with
    | .data bytes => typed := typed ++ bytes
    | .later => pure ()
    | .closed =>
      listenStdin := false
      if !typed.isEmpty then return some ((String.fromUTF8? typed).getD "").trimAscii.toString
    if let some end_ := typed.findIdx? (· == 10) then
      return some ((String.fromUTF8? (typed.extract 0 end_)).getD "").trimAscii.toString
  if ready.any fun r => r.fd == fd then
    if let some query ← answerBrowser fd path then return some query
  callbackWait fd path deadline listenStdin typed

def validName (name : String) : IO Unit := do
  if name == "" || name.toList.any (fun c => c == ' ' || c == '\t' || c == '\n') then
    Disk.fail "a login name is not empty and has no space, tab or newline"

def anthropicLogin (name : String) : IO Unit := do
  validName name
  let dir ← stateDir
  makeFolders dir
  if !(← loadLogins dir).any (·.name == name) && (← loadAuth dir).any (·.1 == name) then Disk.fail s!"a provider credential already uses {name}"
  let verifier ← randomWord 32
  let challenge := challengeOf verifier
  match ← listenTcp "127.0.0.1" (← port "CREST_AUTH_PORT" 53692) with
  | .error why =>
    storeLogin dir name fun old =>
      { old.getD { name, access := "", refresh := "", expires := 0, verifier } with verifier }
    say s!"The browser cannot call back here ({why}), so sign in by copying the code instead."
    say (authorizeLink "https://platform.claude.com/oauth/code/callback" challenge verifier)
    say s!"Open the link, sign in, then run: crest-auth login {name} CODE"
  | .ok (fd, bound) =>
    let redirect := s!"http://localhost:{bound}/callback"
    say (authorizeLink redirect challenge verifier)
    say "Open the link to sign in. If the browser is on another machine, paste the address it ends on here."
    let heard ← try callbackWait fd "/callback" ((← IO.monoMsNow) + loginWaitMs) true .empty
      finally Sys.closeFd fd
    let some query := heard
      | Disk.fail s!"nothing arrived in {loginWaitMs / 60000} minutes; run crest-auth login {name} again"
    let (code, state) ← parsedCode query verifier
    if state != verifier then Disk.fail "OAuth state mismatch; run crest-auth login again and use the newest link"
    exchangeCode name verifier code redirect

def saveOAuth (provider name access refresh : String) (expires : Int) (extra : List (String × Json)) : IO Unit := do
  let dir ← stateDir
  makeFolders dir
  locked dir "auth.json.lock" do
    saveAuth dir (put (← loadAuth dir) name (.obj ([("provider", .str provider), ("type", .str "oauth"),
      ("access", .str access), ("refresh", .str refresh), ("expires", .num expires)] ++
      if extra.isEmpty then [] else [("extra", .obj extra)])))

def loadFlows : IO (List (String × Json)) := do
  let text := (← readText s!"{← stateDir}/flows.json").trimAscii.toString
  match Json.readBytes text.toUTF8 with
  | some (.obj fields) => pure fields
  | _ => pure []

def saveFlows (flows : List (String × Json)) : IO Unit := do
  let dir ← stateDir
  makeFolders dir
  writeText s!"{dir}/flows.json" ((Json.obj flows).text true ++ "\n")

def changeFlows (change : List (String × Json) → List (String × Json)) : IO Unit := do
  let dir ← stateDir
  makeFolders dir
  locked dir "flows.json.lock" do saveFlows (change (← loadFlows))

def dropFlow (name : String) : IO Unit := changeFlows fun flows => flows.filter (·.1 != name)

def keepFlow (name : String) (flow : Json) : IO Unit := changeFlows fun flows => put flows name flow

def deviceUrl (provider : String) : IO String := do
  match provider with
  | "xai" => urlOr "XAI_OAUTH_DEVICE_URL" "https://auth.x.ai/oauth/device/code"
  | "kimi-coding" => urlOr "KIMI_OAUTH_DEVICE_URL" "https://auth.kimi.com/api/oauth/device_authorization"
  | "github-copilot" => urlOr "COPILOT_OAUTH_DEVICE_URL" "https://github.com/login/device/code"
  | "meta" => urlOr "META_OAUTH_DEVICE_URL" "https://auth.meta.com/oauth/device/code"
  | "qwen-oauth" => urlOr "QWEN_OAUTH_DEVICE_URL" "https://chat.qwen.ai/api/v1/oauth2/device/code"
  | "nous" => urlOr "NOUS_OAUTH_DEVICE_URL" "https://portal.nousresearch.com/api/oauth/device"
  | "minimax" => urlOr "MINIMAX_OAUTH_DEVICE_URL" "https://api.minimax.io/oauth/code"
  | _ => pure ""

def formHeaders : List String :=
  ["Content-Type: application/x-www-form-urlencoded", "Accept: application/json", "User-Agent: auth-router/0.1"]

structure Device where
  user : String
  url : String

def cursorStart (name : String) : IO Device := do
  let verifier ← randomWord 96
  let raw ← IO.getRandomBytes 16
  let raw := patched raw 6 (UInt8.ofNat ((raw.get! 6).toNat % 16 + 64))
  let raw := patched raw 8 (UInt8.ofNat ((raw.get! 8).toNat % 64 + 128))
  let hex := (Json.hex raw).toList
  let cut (from_ count : Nat) := String.ofList ((hex.drop from_).take count)
  let uuid := s!"{cut 0 8}-{cut 8 4}-{cut 12 4}-{cut 16 4}-{cut 20 12}"
  let base ← urlOr "CURSOR_LOGIN_URL" "https://cursor.com/loginDeepControl"
  let url := s!"{base}?challenge={encoded (challengeOf verifier)}&uuid={encoded uuid}&mode=login&redirectTarget=cli"
  keepFlow name (.obj [("provider", .str "cursor"), ("code", .str uuid), ("verifier", .str verifier),
    ("url", .str url), ("delay_ms", num 1000), ("attempts", num 0), ("errors", num 0)])
  return { user := "", url }

def flowStart (provider name : String) : IO Device := do
  if provider == "cursor" then return ← cursorStart name
  let url ← deviceUrl provider
  if url == "" then Disk.fail s!"{provider}: no frontend sign-in flow yet; run crest-auth login {provider}"
  let reply ← match ← http url formHeaders (some (form [("client_id", clientId provider)])) with
    | .ok r => pure r
    | .error e => Disk.fail s!"{provider}: {e}"
  if reply.status != 200 then Disk.fail s!"{provider}: HTTP {reply.status}: {bodyText reply}"
  let some j := parseObject reply.body | Disk.fail s!"{provider}: invalid JSON from device endpoint"
  let complete := j.getStr "verification_uri_complete"
  let uri := if complete != "" then complete else j.getStr "verification_uri"
  let interval := (wholeAt j "interval").getD 5
  let interval := if interval > 0 then interval else 5
  let expires := (← nowMs) + (wholeAt j "expires_in").getD 600 * 1000
  keepFlow name (.obj [("provider", .str provider), ("code", .str (j.getStr "device_code")),
    ("user", .str (j.getStr "user_code")), ("url", .str uri), ("interval", num interval), ("expires", num expires)])
  return { user := j.getStr "user_code", url := uri }

inductive Polled
  | done
  | wait (ms : Nat)

def cursorPoll (name : String) (flow : Json) : IO Polled := do
  let attempts := (wholeAt flow "attempts").getD 0
  if attempts ≥ 150 then
    dropFlow name
    Disk.fail s!"Cursor sign-in for {name} timed out"
  let base ← urlOr "CURSOR_POLL_URL" "https://api2.cursor.sh/auth/poll"
  let url := s!"{base}?uuid={encoded (flow.getStr "code")}&verifier={encoded (flow.getStr "verifier")}"
  let answer ← http url ["Accept: application/json", "User-Agent: auth-router/0.1"] none 30000
  let delay := (wholeAt flow "delay_ms").getD 1000
  let errors := (wholeAt flow "errors").getD 0
  let keep (delay errors : Int) : IO Polled := do
    let fields := fieldsOf (some flow)
    keepFlow name (.obj (put (put (put fields "delay_ms" (num delay)) "attempts" (num (attempts + 1))) "errors" (num errors)))
    return .wait delay.toNat
  match answer with
  | .ok r =>
    if r.status == 404 then
      keep (min (delay * 6 / 5) 10000) 0
    else
      let j := if 200 ≤ r.status && r.status ≤ 299 then parseObject r.body else none
      match j.map fun j => (j.getStr "accessToken", j.getStr "refreshToken") with
      | some (access, refresh) =>
        if access != "" then
          saveOAuth "cursor" name access refresh (cursorExpiry access (← nowMs)) []
          dropFlow name
          return .done
        else failed s!"HTTP {r.status}" errors (keep delay)
      | none => failed s!"HTTP {r.status}" errors (keep delay)
  | .error e => failed e errors (keep delay)
where
  failed (why : String) (errors : Int) (keep : Int → IO Polled) : IO Polled := do
    if errors + 1 ≥ 3 then
      dropFlow name
      Disk.fail s!"too many consecutive errors during Cursor sign-in polling (last: {why})"
    keep (errors + 1)

def flowPoll (name : String) : IO Polled := do
  let some (_, flow) := (← loadFlows).find? (·.1 == name) | Disk.fail s!"no pending sign-in for {name}"
  let provider := flow.getStr "provider"
  if provider == "cursor" then return ← cursorPoll name flow
  let interval := (wholeAt flow "interval").getD 5
  let expires := (wholeAt flow "expires").getD 0
  if expires > 0 && (← nowMs) > expires then
    dropFlow name
    Disk.fail s!"sign-in for {name} expired"
  let body := s!"grant_type=urn%3Aietf%3Aparams%3Aoauth%3Agrant-type%3Adevice_code&client_id={encoded (clientId provider)}&device_code={encoded (flow.getStr "code")}"
  let reply ← match ← http (← tokenUrl provider) formHeaders (some body) with
    | .ok r => pure r
    | .error e => Disk.fail e
  let some j := parseObject reply.body | Disk.fail s!"HTTP {reply.status}: invalid JSON"
  let error := j.getStr "error"
  if error == "authorization_pending" then return .wait (interval * 1000).toNat
  if error == "slow_down" then
    keepFlow name (.obj (put (fieldsOf (some flow)) "interval" (num (interval + 5))))
    return .wait ((interval + 5) * 1000).toNat
  if error != "" || reply.status != 200 || j.getStr "access_token" == "" then
    dropFlow name
    Disk.fail (if error != "" then error else "token poll failed")
  let expires := (← nowMs) + (wholeAt j "expires_in").getD 3600 * 1000
  try saveOAuth provider name (j.getStr "access_token") (j.getStr "refresh_token") expires []
  finally dropFlow name
  return .done

partial def flowFinish (name : String) (delay : Nat) : IO Unit := do
  if delay > 0 then IO.sleep (UInt32.ofNat delay)
  match ← flowPoll name with
  | .done => pure ()
  | .wait ms => flowFinish name ms

def loopbackRedirect (uri : String) : Option (String × Nat × String) := do
  if !uri.startsWith "http://" then none
  let rest := (uri.drop 7).toString
  let authority := (rest.splitOn "/").head?.getD ""
  let path := (rest.drop authority.length).toString
  let host := (authority.splitOn ":").head?.getD ""
  let number := (authority.drop (host.length + 1)).toString
  if !authority.contains ':' || host == "" then none
  let port ← number.toNat?.filter (· ≤ 65535)
  pure (host, port, if path == "" then "/" else path)

def stencilUrl (path : String) : IO String := do
  pure (((← urlOr "STENCIL_AUTH_URL" "https://auth.stencil.so").dropEndWhile (· == '/')).toString ++ path)

def stencilScope : String := "openid profile email offline_access"

def stencilCode (heard state : String) : IO String := do
  let none_ : IO String := Disk.fail "stencil: callback had no authorization code"
  let s := heard.trimAscii.toString
  if s == "" then none_
  else
    let s := ((afterQuestion s).splitOn "#").head?.getD ""
    if let some e := queryGet s "error" then
      if e != "" then
        let described := (queryGet s "error_description").getD ""
        if described != "" then Disk.fail s!"stencil: sign-in refused: {e} ({described})"
        else Disk.fail s!"stencil: sign-in refused: {e}"
    let code := (queryGet s "code").getD ""
    if code == "" then none_
    else
      let got := (queryGet s "state").getD ""
      if got == "" then Disk.fail "stencil: callback missing OAuth state"
      if got != state then Disk.fail "stencil: OAuth state mismatch"
      pure code

def stencilProfile (access : String) : IO (List (String × Json)) := do
  if access == "" then return []
  let mut extra : List (String × Json) := []
  let headers := [s!"Authorization: Bearer {access}", "Accept: application/json", "User-Agent: auth-router/0.1"]
  if let .ok r ← http (← stencilUrl "/oauth/userinfo") headers none 10000 then
    if r.status == 200 then
      if let some j@(.obj _) := parseObject r.body then
        if j.getStr "email" != "" then extra := put extra "email" (.str (j.getStr "email"))
        if j.getStr "sub" != "" then extra := put extra "account_id" (.str (j.getStr "sub"))
  if !extra.any (·.1 == "account_id") then
    let claimed := match access.splitOn "." with
      | [_, claims, _] => ((Json.readBytes (base64 claims)).map (·.getStr "sub")).getD ""
      | _ => ""
    if claimed != "" then extra := put extra "account_id" (.str claimed)
  return extra

def stencilLogin (name : String) : IO Unit := do
  validName name
  let dir ← stateDir
  makeFolders dir
  if (← loadLogins dir).any (·.name == name) then Disk.fail s!"a login already uses {name}"
  if let some (_, e) := (← loadAuth dir).find? (·.1 == name) then
    if e.getStr "type" != "oauth" || providerOf name e != "stencil" then
      Disk.fail s!"a provider credential already uses {name}"
  let state ← randomHex 16
  let verifier ← randomWord 32
  let configured ← env "STENCIL_REDIRECT_URI"
  let (host, port, path) ← match configured with
    | some uri =>
      let some parts := loopbackRedirect uri | Disk.fail s!"stencil: invalid STENCIL_REDIRECT_URI: {uri}"
      pure parts
    | none => pure ("127.0.0.1", 54547, "/callback")
  let (fd, bound) ← match ← listenTcp host port with
    | .ok got => pure got
    | .error why =>
      if configured.isSome || port == 0 then Disk.fail s!"stencil: {why}"
      match ← listenTcp host 0 with
      | .ok got => pure got
      | .error why => Disk.fail s!"stencil: {why}"
  let redirect := match configured with
    | some uri => if port != 0 then uri else s!"http://{host}:{bound}{path}"
    | none => s!"http://{host}:{bound}{path}"
  let client := (← env "STENCIL_CLIENT_ID").getD "omp"
  let heard ← try
      say ((← stencilUrl "/oauth/authorize") ++ s!"?client_id={encoded client}&response_type=code&redirect_uri={encoded redirect}&scope={encoded stencilScope}&code_challenge={encoded (challengeOf verifier)}&code_challenge_method=S256&state={encoded state}")
      say "Open the link to sign in to Stencil. If the browser is on another machine, paste the address it ends on here."
      callbackWait fd path ((← IO.monoMsNow) + loginWaitMs) true .empty
    finally Sys.closeFd fd
  let some query := heard
    | Disk.fail s!"stencil: nothing arrived in {loginWaitMs / 60000} minutes; run auth-router login stencil {name} again"
  let code ← stencilCode query state
  let body := form [("grant_type", "authorization_code"), ("client_id", client), ("code", code),
    ("redirect_uri", redirect), ("code_verifier", verifier)]
  let reply ← match ← http (← stencilUrl "/oauth/token") formHeaders (some body) with
    | .ok r => pure r
    | .error e => Disk.fail s!"stencil token exchange: {e}"
  if reply.status < 200 || reply.status > 299 then
    Disk.fail s!"stencil token exchange: HTTP {reply.status}: {bodyText reply}"
  let some j@(.obj _) := parseObject reply.body | Disk.fail "stencil token exchange: invalid JSON response"
  let access := j.getStr "access_token"
  if access == "" then Disk.fail "stencil token exchange: missing access_token"
  let expires := (← nowMs) + (wholeAt j "expires_in").getD 3600 * 1000
  saveOAuth "stencil" name access (j.getStr "refresh_token") expires (← stencilProfile access)

def providerLogin (provider name : String) : IO Unit := do
  if provider == "stencil" then stencilLogin name
  else
    if provider != "cursor" && !deviceFlows.contains provider then
      Disk.fail s!"{provider}: interactive browser login not implemented in this build"
    let device ← flowStart provider name
    if provider == "cursor" then say s!"Open {device.url} to sign in, then wait here."
    else say s!"Open {device.url} and enter code: {device.user}"
    flowFinish name (if provider == "cursor" then 1000 else 0)

def signedProvider (provider name : String) : IO Unit := do
  providerLogin provider name
  forgetLogin (← stateDir) (credId provider name)
  say s!"{name}\toauth\tready\tprovider {provider}"

def acpNameOk (name : String) : Bool :=
  name != "" && !name.startsWith "." && !name.toList.any fun c => c == ':' || c == '/' || c.isWhitespace

def acpFree (dir name : String) : IO Unit := do
  if !acpNameOk name then
    Disk.fail "an Antigravity account name may not be empty, start with '.', or hold ':', '/' or spaces"
  if let some (_, e) := (← loadAuth dir).find? (·.1 == name) then
    if !(e.getStr "type" == "acp" && providerOf name e == acp) then
      Disk.fail s!"{name} belongs to {providerOf name e}"

def chmod (path : String) (mode : Nat) : IO Unit := do
  let r ← Disk.withName path fun page => Sys.call 90 page (USize.ofNat mode)
  if Sys.failed r then Disk.fail s!"{path}: {Disk.errorName (Sys.errno r)}"

def acpAdd (dir name : String) : IO Unit := do
  acpFree dir name
  let folder ← acpDir dir name
  makeFolders folder
  let marker := s!"{folder}/crest-login.json"
  if !(← Disk.there marker) then writeText marker "{\"version\":2}\n"
  locked dir "auth.json.lock" do
    saveAuth dir (put (← loadAuth dir) name (.obj [("provider", .str acp), ("type", .str "acp")]))

def acpEmailOk (email : String) : Bool :=
  email.contains '@' && !email.toList.any fun c => c == '"' || c == '\\' || c.isWhitespace

def acpConfirm (name email : String) : IO Unit := do
  let dir ← stateDir
  makeFolders dir
  acpFree dir name
  let real := acpEmailOk email
  if !real && email != name then Disk.fail s!"'{email}' is not a Google account; {name} is not active"
  acpAdd dir name
  let marker := Json.obj ([("version", num 2), ("provider", .str "antigravity-cli"), ("signed", enc true)] ++
    if real then [("email", .str email)] else [])
  writeText s!"{← acpDir dir name}/crest-login.json" (marker.text true ++ "\n")
  changeOrder dir fun current => pure (name :: current.filter (· != name))

def emailOfToken (path fallback : String) : IO String := do
  let some bytes ← Disk.read path | return fallback
  let some j@(.obj _) := Json.readBytes bytes | return fallback
  let direct := j.getStr "id_token_email"
  if direct != "" then return direct
  let nested := ((j.get? "token").map (·.getStr "id_token")).getD ""
  let idToken := if j.getStr "id_token" != "" then j.getStr "id_token" else nested
  let claimed := match idToken.splitOn "." with
    | [_, claims, _] => ((Json.readBytes (base64 claims)).map (·.getStr "email")).getD ""
    | _ => ""
  return if claimed != "" then claimed else fallback

def runAgy (folder : String) : IO Unit := do
  let bin := (← env "AGY_BIN").getD "agy"
  let dropped := ["GOOGLE_APPLICATION_CREDENTIALS", "GOOGLE_CLOUD_PROJECT", "GOOGLE_CLOUD_QUOTA_PROJECT",
    "GEMINI_API_KEY", "GOOGLE_API_KEY"]
  let code ← try
      let child ← IO.Process.spawn
        { cmd := bin, args := #["acp", "--gemini-dir", folder, "--login"],
          env := (("SSH_TTY", some "agy-acp-file-auth") :: dropped.map fun k => (k, none)).toArray }
      child.wait
    catch e =>
      complain s!"{bin}: {e}"
      pure 127
  if code != 0 then Disk.fail s!"{bin} acp --login exited with status {code}"

def acpSignIn (name : String) : IO Unit := do
  if !acpNameOk name then Disk.fail s!"invalid Antigravity account name: {name}"
  let dir ← stateDir
  makeFolders dir
  acpAdd dir name
  let folder ← acpDir dir name
  let inner := s!"{folder}/antigravity-cli"
  makeFolders inner
  chmod folder 0o700
  chmod inner 0o700
  let token ← acpTokenPath dir name
  say s!"Signing {name} in with agy acp --gemini-dir {folder} --login"
  try runAgy folder
  catch e => Disk.fail s!"Google sign-in for {name} did not finish ({e})"
  if (← tokenFile token) != .present then Disk.fail s!"agy exited without writing {token}; {name} is not signed in"
  chmod token 0o600
  let label ← emailOfToken token name
  let label ← try
      acpConfirm name label
      pure label
    catch e =>
      if label == name then throw e
      acpConfirm name name
      pure name
  say s!"{name} is signed in as {label} and is the active Antigravity account."

def loginCommand : List String → IO Unit
  | [name] => do
    let dir ← stateDir
    if (← loadLogins dir).any (·.name == name) then anthropicLogin name
    else match (← loadAuth dir).find? (·.1 == name) with
      | some (_, e) =>
        match e.getStr "type" with
        | "acp" => acpSignIn name
        | "oauth" => signedProvider (providerOf name e) name
        | _ => Disk.fail s!"{name} is an API key"
      | none =>
        if name == acp then Disk.fail s!"name an Antigravity account: auth-router login {acp} NAME"
        else if knownFlows.contains name then signedProvider name name
        else anthropicLogin name
  | [provider, name] =>
    if provider == acp then acpSignIn name
    else if provider == "anthropic" then anthropicLogin name
    else if knownFlows.contains provider then signedProvider provider name
    else Disk.fail s!"unknown provider: {provider}"
  | _ => Disk.fail "usage: auth-router login [provider] <name>"

end Daemon
