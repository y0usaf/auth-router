import Daemon.Core
import Files.Zone

namespace Daemon

open AuthRouter Tsp Files

def num (n : Int) : Json := .num n

def success (fields : List (String × Json)) : List (String × Json) := ("v", num 1) :: ("ok", enc true) :: fields

def failure (why : String) : List (String × Json) := [("v", num 1), ("ok", enc false), ("error", enc why)]

def whole (j : Json) (key : String) : Option Int :=
  ((j.get? key).bind Json.dec?).bind fun d => if d.scale == 0 then some d.mant else none

def restrictedOps : List String := ["ping", "status", "list", "token", "route", "cool"]

def reject (who : Caller) (req : Json) : Option String :=
  if whole req "v" != some 1 then some "unsupported wire version"
  else if req.getStr "op" == "" then some "missing op"
  else if who == .restricted && !restrictedOps.contains (req.getStr "op") then
    some "restricted socket: operation not permitted"
  else none

inductive Next
  | reply (fields : List (String × Json))
  | ask (req : Req) (at_ : Option Int)
  | quota

structure Info where
  pid : Nat := 0
  uptime : Nat := 0
  refreshes : Bool := false

def routesOf (req : Json) : IO (List Route) := do
  let check (provider model : String) : IO Unit := do
    if provider.utf8ByteSize ≥ 128 || model.utf8ByteSize ≥ 128 then Disk.fail "route provider/model too long"
  if req.getStr "op" == "token" then
    let provider := req.getStr "provider"
    if provider == "" then Disk.fail "token requires provider"
    check provider (req.getStr "model")
    return [⟨0, provider, req.getStr "model"⟩]
  let items := req.items "routes"
  if items.isEmpty then Disk.fail "route requires non-empty routes array"
  items.zipIdx.mapM fun (r, i) => do
    let .obj _ := r | Disk.fail "invalid route entry"
    let provider := r.getStr "provider"
    if provider == "" then Disk.fail "route entry missing provider"
    check provider (r.getStr "model")
    pure ⟨(whole r "rank").getD i, provider, r.getStr "model"⟩

def routeAsk (req : Json) : IO Next := do
  let ask : Req := { routes := ← routesOf req, only := req.getStr "only", exclude := req.getStr "exclude_provider",
                     prefer := req.getStr "prefer", top := req.getStr "top", rotateFrom := req.getStr "rotate_from",
                     chain := req.getStr "op" == "route" }
  match req.get? "only" with
  | none | some .null | some (.str _) => pure ()
  | _ => Disk.fail "only must be a string"
  if req.getStr "op" == "route" && ordered ask.only then Disk.fail "an ordered only list is for token, not route"
  return .ask ask ((whole req "now_ms").filter (· > 0))

def coreKeys : List String :=
  ["v", "ok", "access", "expires", "provider", "login", "login_id", "kind", "credential_id", "model", "http_status",
   "retry_ms", "retry_s", "primary_retry_ms", "is_fallback", "route_rank", "ready_cnt", "error", "retry", "status",
   "refresh", "refresh_token"]

def fieldsOf : Option Json → List (String × Json)
  | some (.obj fields) => fields
  | _ => []

def extras (entry : Json) : List (String × Json) :=
  let nested : List (String × Json) := (fieldsOf (entry.get? "extra")).filter fun f => f.1 != ""
  let flat : List (String × Json) := (fieldsOf (some entry)).filter fun f =>
    !["type", "provider", "access", "refresh", "expires", "extra"].contains f.1 && f.2.str?.isSome &&
    !nested.any (·.1 == f.1)
  (nested ++ flat).filter fun f => !coreKeys.contains f.1

def googleNote (dir : String) : IO (String × String × Int) := do
  match (rows (← readText s!"{dir}/disabled")).head? with
  | some [id, by_, at_] => pure (id, by_, at_.toInt?.getD 0)
  | _ => pure ("", "", 0)

def noted (dir : String) (m : Mem) : IO (Option (String × String × Int)) := do
  let note ← googleNote dir
  let now := Int.ofNat (← Files.now)
  if googleId note.1 && m.state.holds.any (fun h => h.kind == .disabled && h.id == note.1 && h.ends > now)
  then pure (some note) else pure none

def seconds (ms : Int) : Int := if ms > 0 then (ms + 999) / 1000 else 0

def timing (status retry primary : Int) (fallback : Bool) (rank ready : Int) : List (String × Json) :=
  [("http_status", num status), ("retry_ms", num retry), ("retry_s", num (seconds retry)),
   ("primary_retry_ms", num primary), ("is_fallback", enc fallback), ("route_rank", num rank), ("ready_cnt", num ready)]

def unserved (status retry primary : Int) (more : List (String × Json))
    (why : String := "no login can serve the call") : List (String × Json) :=
  success (timing status retry primary false (-1) 0 ++
    [("provider", enc ""), ("model", enc ""), ("login_id", enc ""), ("error", enc why),
     ("retry", num (seconds retry)), ("status", num status)] ++ more)

def answerFields (dir : String) (m : Mem) : Answer → IO (List (String × Json))
  | .give c fallback primary ready => do
    let name := c.cred.name
    let secret ← match c.cred.kind with
      | .login => do
        let some l := m.snap.logins.find? (·.name == name) | Disk.fail s!"login {name} not found"
        pure [("access", enc l.access), ("expires", num l.expires)]
      | .oauth => do
        let some (_, e) := m.snap.auth.find? (·.1 == name) | Disk.fail s!"oauth credential {name} not found"
        pure ([("access", enc (e.getStr "access")), ("expires", num (intAt e "expires"))] ++ extras e)
      | .apiKey => do
        let key := ((m.snap.auth.find? (·.1 == name)).map (·.2.getStr "key")).getD ""
        pure [("api_key", enc key), ("key", enc key)]
      | .acp => do
        let email := (← acpMarker dir name).getStr "email"
        pure ([("id", enc c.cred.id), ("acp_dir", enc (← acpDir dir name))] ++ if email == "" then [] else [("email", enc email)])
    let kind := match c.cred.kind with | .login => "login" | .oauth => "oauth" | .apiKey => "api_key" | .acp => "acp"
    pure (success (timing 200 0 primary fallback c.route.rank ready ++
      [("provider", enc c.route.provider), ("model", enc c.route.model), ("login_id", enc name), ("login", enc name),
       ("kind", enc kind), ("credential_id", enc c.cred.id)] ++ secret))
  | .wait retry primary => pure (unserved (if retry > 0 then 429 else 404) retry primary [])
  | .disabled held retry primary => do
    let note ← if googleId held then noted dir m else pure none
    let who := match note with
      | some (id, by_, at_) => [("held_id", enc id), ("held_by", enc by_), ("held_at", num at_)]
      | none => [("held_id", enc held)]
    pure (unserved 429 retry primary (("reason", enc "disabled") :: who))
  | .notSignedIn =>
    pure (failure s!"no signed-in {acp} account; run: auth-router login {acp} <name>" ++
      [("reason", enc "not_signed_in"), ("provider", enc acp), ("http_status", num 404), ("retry_ms", num 0),
       ("retry", num 0)])
  | .signIn id =>
    let why := if m.state.refused.contains id then "Google refused this login (invalid_grant), which can mean a ban"
      else "needs sign-in (signed out)"
    pure (failure s!"{id}: {why}; no other Google account is used until it is signed in again or removed" ++
      [("reason", enc "sign_in"), ("held_id", enc id), ("http_status", num 404), ("retry_ms", num 0),
       ("retry", num 0)])
  | .refusedCall held retry primary =>
    pure (unserved 429 retry primary [("reason", enc "refused_call"), ("held_id", enc held)]
      s!"{held}: Google refused the call (402/403); no other Google account is used")
  | .noModel held =>
    pure (unserved 404 0 0 [("reason", enc "model_not_found"), ("held_id", enc held)]
      s!"{held}: Google answered model_not_found; no other Google account is used")
  | .nothing => pure (unserved 404 0 0 [])
  | .unknownOnly name asked =>
    Disk.fail (if (wanted name).isEmpty then "--only names no login; use <provider>:<name>"
      else s!"--only: no {asked} login '{name}'; use <provider>:<name>")

def mask (key : String) : String :=
  let chars := key.toList
  if chars.length ≤ 4 then "****" else "****" ++ String.ofList (chars.drop (chars.length - 4))

def span (ms : Int) : String :=
  let mins := (ms + 59999) / 60000
  if mins ≥ 120 then s!"{mins / 60}h{mins % 60}m" else s!"{mins}m"

def enableNote : String := "disabled, until: auth-router enable google"

def rest (h : Hold) (now : Int) : String :=
  if h.ends == untilEnabled then enableNote
  else (match h.kind with
    | .stop => "stopped: call refused (402/403), ends in "
    | .reset => "limited, resets in "
    | _ => "cooling ") ++ span (h.ends - now)

def holdsNote (w : World) (now : Int) (id : String) : String :=
  let mine := w.holds.filter fun h => h.id == id && h.ends > now
  let base := (mine.filter (·.model == "")).foldl (fun (best : Option Hold) h =>
    if best.any (·.ends ≥ h.ends) then best else some h) none
  let parts := (base.map (rest · now)).toList ++
    (mine.filter (·.model != "")).map fun h => s!"{h.model} {rest h now}"
  if parts.isEmpty then "ready" else "; ".intercalate parts

def signInNote (w : World) (now : Int) (id : String) : String :=
  if !w.refused.contains id then holdsNote w now id
  else if googleId id then "needs sign-in (all Google accounts are stopped)"
  else "needs sign-in"

def googleNoteFor (w : World) (now : Int) (id note : String) : Option String := do
  let c ← w.pool.find? (·.id == id)
  if !googleLogin c then none
  else if c.kind == .acp && !c.signed then
    some ("needs sign-in" ++ if signedOut c then " (all Google accounts are stopped)" else "")
  else
    let stop ← googleStop w now (w.missing.map (·.model))
    if refusedLogin w c then some note
    else some <| match stop.why with
      | .disabled =>
        if disabledEnd w.holds id now > now then s!"stopped: {enableNote}" else s!"stopped: {stop.id} is {enableNote}"
      | .refused | .signedOut => s!"stopped: {stop.id} needs sign-in"
      | .paused =>
        let whose := if stop.id == id then "" else stop.id ++ " "
        s!"stopped: {whose}call refused (402/403), ends in {span (stop.ends - now)}"
      | .noModel =>
        "; ".intercalate ((if note == "ready" then [] else [note]) ++
          (w.missing.filter (countsForGoogle w ·.id)).map fun m => s!"{m.model} stopped: model_not_found on {m.id}")

def health (w : World) (now : Int) (id : String) : String × Bool :=
  let note := signInNote w now id
  match googleNoteFor w now id note with
  | some stopped => (stopped, true)
  | none => (note, false)

def acpNote (dir name : String) : IO String := do
  if !(← acpSigned dir name) then return "not signed in"
  let email := (← acpMarker dir name).getStr "email"
  return if email == "" then "signed in" else s!"signed in as {email}"

def listing (w : World) (id stored : String) (stopped : Bool) : String :=
  if w.refused.contains id then "needs-sign-in"
  else if stopped then "stopped"
  else stored

def inventory (dir : String) (m : Mem) (now : Int) : IO (List Json × List Json) := do
  let w := m.state.toWorld
  let row (name provider kind : String) (more : List (String × Json)) : Json :=
    .obj ([("name", enc name), ("provider", enc provider), ("kind", enc kind)] ++ more)
  let signed := m.snap.logins.filter (·.access != "")
  let named := m.snap.order.filterMap fun n =>
    if m.snap.auth.any (·.1 == n) then none else signed.find? (·.name == n)
  let ranked := named ++ signed.filter fun l => !named.any (·.name == l.name)
  let mut creds : List Json := []
  let mut logins : List Json := []
  for l in ranked do
    let id := s!"anthropic:{l.name}"
    let said := signInNote w now id
    creds := row l.name "anthropic" "login" [("id", enc id), ("expires", num l.expires), ("health", enc said)] :: creds
    let state := if l.expires > now then "ok" else if l.refresh != "" then "expired-refreshable" else "expired"
    logins := row l.name "anthropic" "login" [("state", enc (listing w id state false)), ("note", enc said)] :: logins
  for (name, entry) in m.snap.auth do
    let .obj _ := entry | continue
    let provider := providerOf name entry
    let kind := if entry.getStr "type" == "" then "api_key" else entry.getStr "type"
    let id := credId provider name
    let (said, stopped) := health w now id
    let mut more : List (String × Json) := [("id", enc id), ("health", enc said)]
    if stopped then more := more ++ [("stopped", enc said)]
    if kind == "api_key" then
      let masked := mask (entry.getStr "key")
      more := more ++ [("masked", enc masked)]
      logins := row name provider "key" [("state", enc "ok"), ("note", enc masked)] :: logins
    else if kind == "oauth" then
      let expires := intAt entry "expires"
      more := more ++ [("expires", num expires)]
      let state := if entry.getStr "access" != "" && (expires == 0 || expires > now) then "ok"
        else if entry.getStr "refresh" != "" then "expired-refreshable" else "expired"
      logins := row name provider "oauth" [("state", enc (listing w id state stopped)), ("note", enc said)] :: logins
    else if kind == "acp" then
      more := more ++ [("note", enc (← acpNote dir name))]
    creds := row name provider kind more :: creds
  return (creds.reverse, logins.reverse)

def overview (dir : String) (m : Mem) (holds : Bool) : IO (List (String × Json)) := do
  let now := Int.ofNat (← Files.now)
  let (creds, logins) ← inventory dir m now
  let base := [("now_ms", num now), ("credentials", .arr creds), ("logins", .arr logins), ("count", num creds.length)]
  if !holds then return success base
  let note := match ← noted dir m with
    | some (id, by_, at_) => [("disabled_id", enc id), ("disabled_by", enc by_), ("disabled_at", num at_)]
    | none => []
  let held := (m.state.holds.filter (·.ends > now)).map fun h =>
    Json.obj [("id", enc h.id), ("model", enc h.model), ("until", num h.ends), ("remaining_ms", num (h.ends - now)),
      ("reason", enc (match h.kind with | .disabled => "disabled" | .stop => "stop" | _ => "limit"))]
  let missing := m.state.missing.map fun x => Json.obj [("id", enc x.id), ("model", enc x.model)]
  return success (base ++ note ++ [("holds", .arr held), ("unavailable", .arr missing)])

def digits (s : List Char) : Nat × Nat × List Char :=
  let run := s.takeWhile Char.isDigit
  (run.foldl (fun n c => n * 10 + (c.toNat - 48)) 0, run.length, s.drop run.length)

def unitMs : String → Option Nat
  | "ms" => some 1
  | "s" | "sec" | "secs" | "second" | "seconds" => some 1000
  | "m" | "min" | "mins" | "minute" | "minutes" => some 60000
  | "h" | "hr" | "hrs" | "hour" | "hours" => some 3600000
  | "d" | "day" | "days" => some 86400000
  | _ => none

def durationMs (text : String) : Option Nat := do
  if text.utf8ByteSize > 200 then none
  let blank (c : Char) : Bool := c == ' ' || c == '\t'
  let start := text.toList.dropWhile fun c => blank c || c == '~'
  if start.isEmpty then none
  let (plain, count, after) := digits start
  if count > 0 && after.isEmpty then return plain
  let mut rest := start
  let mut total : Nat := 0
  let mut scale : Nat := 1
  let mut any := false
  for _ in [0:start.length] do
    rest := rest.dropWhile fun c => blank c || c == ','
    if rest.isEmpty then break
    if rest.head? == some '+' then rest := rest.drop 1
    let (int, intCount, afterInt) := digits rest
    let (frac, fracCount, afterFrac) := if afterInt.head? == some '.' then digits (afterInt.drop 1) else (0, 0, afterInt)
    if intCount + fracCount == 0 then none
    rest := afterFrac
    let mut up : Nat := 0
    let mut down : Nat := fracCount
    if rest.head? == some 'e' || rest.head? == some 'E' then
      let tail := rest.drop 1
      let minus := tail.head? == some '-'
      let tail := if minus || tail.head? == some '+' then tail.drop 1 else tail
      let (power, powerCount, afterPower) := digits tail
      if powerCount > 0 then
        if power > 400 then none
        if minus then down := down + power else up := power
        rest := afterPower
    rest := rest.dropWhile blank
    let unit := rest.takeWhile Char.isAlpha
    rest := rest.drop unit.length
    let mult ← unitMs (String.ofList (unit.map Char.toLower))
    let term := (int * 10 ^ fracCount + frac) * mult * 10 ^ up
    let next := 10 ^ down
    total := total * next + term * scale
    scale := scale * next
    any := true
  if !any || total > 4000000000000000000 * scale then none
  return (total * 2 + scale) / (scale * 2)

def wholeText (v : String) : Option Int :=
  let t := ((v.trimAscii.toString.splitOn ".").head?.getD "").toList
  let (sign, t) : Int × List Char := match t with
    | '-' :: r => (-1, r)
    | '+' :: r => (1, r)
    | r => (1, r)
  let (n, count, after) := digits t
  if count == 0 || !after.isEmpty || count > 18 then none else some (sign * n)

def isoMs (s : String) : Option Int := do
  let c := s.toList.toArray
  if c.size < 20 || c[10]? != some 'T' || c.back? != some 'Z' then none
  let field (at_ width : Nat) : Option Int := wholeText (String.ofList (c.extract at_ (at_ + width)).toList)
  let y ← field 0 4
  let mo ← field 5 2
  let d ← field 8 2
  let h ← field 11 2
  let mi ← field 14 2
  let sec ← field 17 2
  return (Files.Zone.dayOf y mo d * 86400 + h * 3600 + mi * 60 + sec) * 1000

def whenMs (name value : String) (now : Int) : Option Int :=
  match wholeText value with
  | some n =>
    some (if n ≥ 100000000000 then n else if n ≥ 1000000000 then n * 1000
      else now + n * (if name.endsWith "-ms" then 1 else 1000))
  | none => isoMs value.trimAscii.toString

def header (headers : List (String × String)) (name : String) : Option String :=
  (headers.find? (·.1 == name)).map (·.2)

def spent (headers : List (String × String)) (stem tail : String) : Bool :=
  let value (key : String) : Option Int := (header headers key).bind wholeText
  (value s!"{stem}remaining{tail}").any (· ≤ 0) || (value s!"{stem}used-percent").any (· ≥ 100) ||
    (value s!"{stem}utilization").any (· ≥ 1) || header headers s!"{stem}status" == some "rejected"

def resetAt (headers : List (String × String)) (now : Int) : Option Int :=
  let asked (name : String) : Option Int := ((header headers name).bind (whenMs name · now)).filter (· > now)
  match asked "retry-after-ms" <|> asked "retry-after" with
  | some t => some t
  | none =>
    let best := headers.foldl (fun best (k, v) =>
      match k.splitOn "reset" with
      | [stem, tail] => if spent headers stem tail then max best ((whenMs k v now).getD 0) else best
      | _ => best) 0
    if best > now then some best else none

def headersOf (req : Json) : IO (List (String × String)) := do
  let some value := req.get? "headers" | return []
  let .arr items := value | Disk.fail "headers must be a JSON array"
  if items.length > 128 then Disk.fail "too many headers"
  let pairs ← items.mapM fun item => do
    let .str line := item | Disk.fail "header entry must be a string"
    if line.utf8ByteSize > 2048 then Disk.fail "header entry too long"
    match line.splitOn "=" with
    | key :: first :: more =>
      pure (if key == "" then none else some (String.ofList (key.toList.map Char.toLower), "=".intercalate (first :: more)))
    | _ => pure none
  return pairs.filterMap id

def hasText (hay needle : String) : Bool := needle != "" && (hay.splitOn needle).length > 1

def modelMissing (model : String) (error : Json) : Bool :=
  let said := (error.getStr "message").toLower
  error.getStr "code" == "model_not_found" ||
    hasText said model.toLower &&
      ["model:", "unknown model", "model not found", "does not exist", "not available"].any (hasText said)

def call (dir : String) (m : Mem) (who : Caller) (cmd : Cmd) (by_ : String := "") : IO (Mem × List Output) := do
  let (m, out) ← event dir m (.call who cmd) by_
  if out.contains .denied then Disk.fail "restricted socket: operation not permitted"
  return (m, out)

def plain (s : String) : Bool := !s.toList.any fun c => c == '\t' || c == '\r' || c == '\n'

def cool (dir : String) (m : Mem) (who : Caller) (req : Json) : IO (Mem × List (String × Json)) := do
  let given := req.getStr "id"
  let model := req.getStr "model"
  if given == "" || !plain given then Disk.fail "invalid credential id"
  if !plain model then Disk.fail "a model id has no tab or newline"
  let m ← reload dir m
  let id := resolve m.state.pool given
  let status := (whole req "status").getD 429
  let asked ← do
    if req.getStr "duration" != "" then
      let some ms := durationMs (req.getStr "duration") | Disk.fail "invalid cooldown duration"
      pure (some (Int.ofNat ms))
    else pure (whole req "cooldown_ms")
  let cooldown := asked.getD 60000
  let base := [("id", enc id), ("model", enc model)]
  if req.getStr "reason" != "" then
    if req.getStr "reason" != "disabled" then Disk.fail "cool reason must be disabled"
    if asked.isNone || cooldown == 0 then Disk.fail "a disabled hold needs a duration"
    if !inRange cooldown then Disk.fail "cooldown_ms out of range"
    let (m, _) ← call dir m who (.disable id model cooldown) (req.getStr "by")
    return (m, success (base ++ [("disabled", enc true), ("retry", enc false), ("cooldown_ms", num cooldown)]))
  let headers ← headersOf req
  if !inRange cooldown then Disk.fail "cooldown_ms out of range"
  let limited := status == 429 || status == 402
  let mut m := m
  if limited then
    let now := Int.ofNat (← Files.now)
    let (next, _) ← call dir m who (.limit id model status.toNat (resetAt headers now) cooldown)
    m := next
  let mut missing := false
  let mut disallowed := false
  let mut shown := cooldown
  let body := req.getStr "body"
  if body != "" then
    let parsed := (Json.readBytes body.toUTF8).getD .null
    let error := (parsed.get? "error").getD parsed
    if status == 404 && model != "" && modelMissing model error then
      let (next, _) ← call dir m who (.noModel id model)
      m := next
      missing := true
    if status == 403 && (((parsed.get? "error").bind (·.get? "details")).getD .null).getStr "error_code" ==
        "oauth_not_allowed_for_organization" then
      let held := asked.getD 3600000
      let (next, _) ← call dir m who (.orgRefused id held)
      m := next
      disallowed := true
      shown := held
  return (m, success (base ++ [("limited", enc limited), ("retry", enc (limited || missing || disallowed)),
    ("cooldown_ms", num shown)]))

def handle (dir : String) (m : Mem) (who : Caller) (info : Info) (req : Json) : IO (Mem × Next) := do
  let text := req.getStr
  let done (m : Mem) (more : List (String × Json)) : IO (Mem × Next) := pure (m, .reply (success more))
  match text "op" with
  | "ping" =>
    done m [("pid", num info.pid), ("uptime_ms", num info.uptime), ("bg_refresh", enc info.refreshes)]
  | "token" | "route" => return (m, ← routeAsk req)
  | "status" | "list" =>
    let m ← reload dir m
    return (m, .reply (← overview dir m (text "op" == "status")))
  | "cool" =>
    let (m, fields) ← cool dir m who req
    return (m, .reply fields)
  | "enable" =>
    if text "provider" != "google" then Disk.fail "enable takes: google"
    let m ← reload dir m
    let ended := ((m.state.holds.filter Hold.lasting).map (·.id)).eraseDups
    let (m, out) ← call dir m who .enableGoogle
    for o in out do
      if let .signInFirst id := o then
        let held := m.state.pool.find? (·.id == id)
        let name := (held.map (·.name)).getD id
        let provider := (held.map (·.provider)).getD acp
        let why := if m.state.refused.contains id then "Google refused this login (invalid_grant)"
          else "this login needs sign-in (signed out)"
        let how := if provider == acp then s!"(auth-router login {provider} {name})" else "with the program that first signed it in"
        Disk.fail (s!"{id}: {why}, so Google stays stopped; sign it in again {how} " ++
          s!"or remove it (auth-router remove {name})")
    done m [("enabled", .arr (ended.map fun id => enc id))]
  | "unavail" =>
    if text "id" == "" || text "model" == "" then Disk.fail "unavail requires id and model"
    if !plain (text "id") || !plain (text "model") then Disk.fail "invalid model id"
    let (m, _) ← call dir m who (.noModel (text "id") (text "model"))
    done m [("marked", enc true)]
  | "forget" =>
    if text "id" == "" then Disk.fail "forget requires id"
    let (m, _) ← call dir m who (.forget (text "id"))
    done m []
  | "add" =>
    let provider := text "provider"
    let name := if text "name" == "" then provider else text "name"
    if provider == "" then Disk.fail "add requires provider"
    if text "key" == "" then Disk.fail "add requires key"
    putKey dir provider name (text "key")
    let id := credId provider name
    let (m, _) ← call dir m who (.forget id)
    done m [("name", enc name), ("provider", enc provider), ("id", enc id)]
  | "remove" =>
    let name := text "name"
    if name == "" then Disk.fail "remove requires name"
    let id ← removeStored dir name
    let (m, _) ← call dir m who (.forget id)
    dropName dir name
    done m [("removed", enc name)]
  | "order" =>
    let items := req.items "names"
    if items.isEmpty then Disk.fail "order requires names array"
    let names ← items.mapM fun item => do
      let .str s := item | Disk.fail "order contains invalid credential name"
      if s == "" || !plain s then Disk.fail "order contains invalid credential name"
      pure s
    setOrder dir names
    done m []
  | "top" =>
    let name := text "name"
    if name == "" || !plain name || !(← known dir).any (·.name == name) then Disk.fail "top requires a known credential name"
    setOrder dir [name]
    done m []
  | "rotate" =>
    let provider := text "provider"
    let first := (← known dir).find? fun c => provider == "" || c.provider == provider
    rotateOrder dir provider
    done m (match first with | some c => [("rotated", enc c.name)] | none => [])
  | "export" =>
    let logins := (← loadLogins dir).map fun l =>
      Json.obj [("name", enc l.name), ("access", enc l.access), ("refresh", enc l.refresh), ("expires", num l.expires)]
    done m [("logins", .arr logins), ("keys", .obj (← loadAuth dir))]
  | "quota" => return (m, .quota)
  | _ => Disk.fail "unknown op"

end Daemon
