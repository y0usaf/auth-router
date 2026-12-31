import Daemon.Login

namespace Daemon

open AuthRouter Tsp Files

def quotaLimit : Nat := 32

structure QuotaError where
  text : String := ""
  retry : Int := 0
  limited : Bool := false

abbrev Fields := List (String × Json)

def decimal? : Json → Option Dec
  | .num d => some d
  | .str s =>
    match Json.readBytes s.toUTF8 with
    | some (.num d) => some d
    | _ => none
  | _ => none

def rounded (d : Dec) : Int :=
  let unit : Int := (10 ^ d.scale : Nat)
  let half := (2 * d.mant.natAbs + unit.natAbs) / (2 * unit.natAbs)
  if d.mant < 0 then -(Int.ofNat half) else Int.ofNat half

def under (d : Dec) (most : Nat) : Bool := 0 ≤ d.mant && d.mant ≤ Int.ofNat (most * 10 ^ d.scale)

def positive (d : Dec) : Bool := 0 < d.mant

def percent? (v : Option Json) : Option Dec := (v.bind decimal?).filter (under · 1000)

def fixedPoint (d : Dec) (places : Nat) : String :=
  let top := d.mant.natAbs * 10 ^ places
  let unit := 10 ^ d.scale
  let whole := top / unit
  let rest := top % unit
  let whole := if 2 * rest > unit || (2 * rest == unit && whole % 2 == 1) then whole + 1 else whole
  let digits := toString whole
  let digits := String.ofList (List.replicate (places + 1 - digits.length) '0') ++ digits
  let sign := if d.mant < 0 && whole != 0 then "-" else ""
  if places == 0 then sign ++ digits
  else sign ++ (digits.take (digits.length - places)).toString ++ "." ++ (digits.drop (digits.length - places)).toString

def epochMs (n : Int) : Int := if n ≤ 0 then 0 else if n < 1000000000000 then n * 1000 else n

def digitsAt (c : Array Char) (from_ count : Nat) : Option Int :=
  (List.range count).foldl (init := some (0 : Int)) fun acc i => do
    let v ← acc
    let ch ← c[from_ + i]?
    if ch.isDigit then some (v * 10 + Int.ofNat (ch.toNat - 48)) else none

def isoFlexible (s : String) : Int := Id.run do
  let c := s.toList.toArray
  if c.size < 19 || c[4]? != some '-' || c[7]? != some '-' || (c[10]? != some 'T' && c[10]? != some ' ') ||
      c[13]? != some ':' || c[16]? != some ':' then return 0
  let some y := digitsAt c 0 4 | return 0
  let some mo := digitsAt c 5 2 | return 0
  let some d := digitsAt c 8 2 | return 0
  let some h := digitsAt c 11 2 | return 0
  let some mi := digitsAt c 14 2 | return 0
  let some se := digitsAt c 17 2 | return 0
  if mo < 1 || mo > 12 || d < 1 || d > 31 || h > 23 || mi > 59 || se > 60 then return 0
  let mut rest := c.toList.drop 19
  let mut frac : Int := 0
  if rest.head? == some '.' then
    let run := (rest.drop 1).takeWhile Char.isDigit
    if run.isEmpty then return 0
    frac := ((run.take 3) ++ List.replicate (3 - run.length) '0').foldl (fun n ch => n * 10 + Int.ofNat (ch.toNat - 48)) 0
    rest := rest.drop (1 + run.length)
  let mut off : Int := 0
  match rest with
  | 'Z' :: more => rest := more
  | 'z' :: more => rest := more
  | sign :: more =>
    if sign == '+' || sign == '-' then
      let a := more.toArray
      let some oh := digitsAt a 0 2 | return 0
      let skip := if a[2]? == some ':' then 3 else 2
      let some om := digitsAt a skip 2 | return 0
      off := (oh * 60 + om) * 60 * (if sign == '-' then -1 else 1)
      rest := more.drop (skip + 2)
  | [] => pure ()
  if !rest.isEmpty then return 0
  let ms := ((Files.Zone.dayOf y mo d * 86400 + h * 3600 + mi * 60 + se) - off) * 1000 + frac
  return if ms > 0 then ms else 0

def integer? (s : String) : Option Int :=
  if s.startsWith "-" then (s.drop 1).toString.toNat?.map fun n => -(Int.ofNat n)
  else s.toNat?.map Int.ofNat

def resetValue : Option Json → Int
  | some (.num d) =>
    if d.scale == 0 then epochMs d.mant
    else if positive d && d.floor < 1000000000000000 then epochMs d.floor else 0
  | some (.str s) =>
    match integer? s with
    | some n => epochMs n
    | none => isoFlexible s
  | _ => 0

def window (label : String) (used : Option Int) (reset : Int) : Json :=
  .obj ([("label", .str label)] ++ (used.map fun u => [("used", num u)]).getD [] ++
    if reset > 0 then [("resets_ms", num reset)] else [])

def putWindow (wins : List Json) (label : String) (used : Option Int) (reset : Int) : List Json :=
  let new := window label used reset
  if wins.any (·.getStr "label" == label) then wins.map fun w => if w.getStr "label" == label then new else w
  else wins ++ [new]

def member (j : Json) (key : String) : Json := (j.get? key).getD .null

def isObject : Json → Bool
  | .obj _ => true
  | _ => false

def startsNamed (s head : String) : Bool := s.startsWith head && s.utf8ByteSize > head.utf8ByteSize

def clipped (s : String) (n : Nat) : String := String.ofList (s.toList.take n)

def windowReset (w : Json) (now : Int) : Int :=
  let reset := resetValue (w.get? "reset_at")
  if reset != 0 then reset
  else match (w.get? "reset_after_seconds").bind decimal? with
    | some after => if positive after && under after 999999999 then now + after.floor * 1000 else 0
    | none => 0

def anthropicWindow (wins : List Json) (label : String) (o : Json) : List Json :=
  match o.get? "utilization" with
  | some u => putWindow wins label ((percent? (some u)).map rounded) (resetValue (o.get? "resets_at"))
  | none => wins

def anthropicScoped (wins : List Json) (o : Json) : List Json :=
  if !isObject o then wins else
  let used := (percent? (o.get? "percent") <|> percent? (o.get? "utilization")).map rounded
  let reset := resetValue (o.get? "resets_at" <|> o.get? "resetsAt")
  match o.getStr "kind" with
  | "session" => putWindow wins "5h" used reset
  | "weekly_all" => putWindow wins "7d" used reset
  | "weekly_scoped" =>
    let name := match member (member o "scope") "model" with
      | .str s => s
      | m => if m.getStr "display_name" != "" then m.getStr "display_name" else m.getStr "id"
    if name == "" then wins else putWindow wins s!"7d {clipped name 120}" used reset
  | _ => wins

def parseAnthropic (body : ByteArray) : Except String Fields := do
  let some j@(.obj fields) := Json.readBytes body | throw "the usage response was not JSON"
  let known := ["five_hour", "seven_day", "limits", "spend", "extra_usage"]
  if !fields.any (fun f => known.contains f.1 || f.1.startsWith "seven_day_") then
    throw "the usage response had an unexpected shape"
  let mut wins : List Json := []
  for (k, v) in fields do
    if k == "five_hour" then wins := anthropicWindow wins "5h" v
    else if k == "seven_day" then wins := anthropicWindow wins "7d" v
    else if startsNamed k "seven_day_" then wins := anthropicWindow wins s!"7d {clipped (k.drop 10).toString 120}" v
  if let some (.arr limits) := j.get? "limits" then
    for l in limits do wins := anthropicScoped wins l
  let extra := member j "extra_usage"
  let mut note : Fields := []
  if let some xu := percent? (extra.get? "utilization") then
    if extra.getBool "is_enabled" then
      wins := putWindow wins "monthly" (some (rounded xu)) 0
      let places := (wholeAt extra "decimal_places").getD 2
      if 0 ≤ places && places ≤ 6 then
        if let (some used, some most) := ((extra.get? "used_credits").bind decimal?, (extra.get? "monthly_limit").bind decimal?) then
          let shrink (d : Dec) : Dec := ⟨d.mant, d.scale + places.toNat⟩
          note := [("note", .str s!"{clipped (extra.getStr "currency") 12} {fixedPoint (shrink used) 2}/{fixedPoint (shrink most) 2}")]
  let plan := if j.getStr "subscription_type" != "" then [("plan", .str (j.getStr "subscription_type"))] else []
  return note ++ plan ++ [("windows", .arr wins)]

def spanLabel (secs : Int) : String :=
  if secs % 86400 == 0 then s!"{secs / 86400}d" else if secs % 3600 == 0 then s!"{secs / 3600}h" else s!"{secs / 60}m"

def parseCodex (body : ByteArray) (now : Int) : Except String Fields := do
  let some j@(.obj fields) := Json.readBytes body | throw "the usage response was not JSON"
  let known := ["rate_limit", "plan_type", "credits", "spend_control", "additional_rate_limits"]
  if !fields.any (fun f => known.contains f.1) then throw "the usage response had an unexpected shape"
  let mut wins : List Json := []
  let limit := member j "rate_limit"
  for (key, fallback) in [("primary_window", "primary"), ("secondary_window", "secondary")] do
    let w := member limit key
    if !isObject w then continue
    let secs := match (w.get? "limit_window_seconds").bind decimal? with
      | some d => if positive d && under d 999999999 then d.floor else 0
      | none => 0
    let label := if secs ≥ 60 then spanLabel secs else fallback
    wins := putWindow wins label ((percent? (w.get? "used_percent")).map rounded) (windowReset w now)
  let control := member j "spend_control"
  let own := member control "individual_limit"
  let mut note : Fields := []
  if isObject own then
    let used := (own.get? "used").bind decimal?
    let most := (own.get? "limit").bind decimal?
    let both : Option (Dec × Dec) := match used, most with
      | some u, some l => if positive l then some (u, l) else none
      | _, _ => none
    let mut pct := (percent? (own.get? "used_percent")).map rounded
    if pct.isNone then
      if let some (u, l) := both then
        if 0 ≤ u.mant then
          let top := u.mant.natAbs * 10 ^ l.scale
          let bottom := l.mant.natAbs * 10 ^ u.scale
          if top ≤ 10 * bottom then pct := some (Int.ofNat ((2 * top * 100 + bottom) / (2 * bottom)))
    wins := putWindow wins "spend" pct (windowReset own now)
    let hit := control.getBool "reached"
    match both with
    | some (u, l) =>
      let unit := own.getStr "unit"
      let shown := clipped (if unit != "" then unit else "credit") 16
      let plural := if unit != "" && unit != "credit" then "" else "s"
      note := [("note", .str s!"{fixedPoint u 0}/{fixedPoint l 0} {shown}{plural}{if hit then " · limit reached" else ""}")]
    | none => if hit then note := [("note", .str "limit reached")]
  let plan := if j.getStr "plan_type" != "" then [("plan", .str (j.getStr "plan_type"))] else []
  return note ++ plan ++ [("windows", .arr wins)]

def parseCredits (body : ByteArray) : Except String Fields := do
  let some j@(.obj _) := Json.readBytes body | throw "the credits response had an unexpected shape"
  if (j.get? "balance").isNone && (j.get? "total_used").isNone then
    throw "the credits response had an unexpected shape"
  let money (key : String) : Fields :=
    match (j.get? key).bind decimal? with
    | some d => [(key, .str (fixedPoint d 2))]
    | none => []
  return money "balance" ++ money "total_used" ++ [("windows", .arr [])]

def parseStencil (body : ByteArray) : Except String Fields := do
  let some j@(.obj _) := Json.readBytes body | throw "the usage response was not JSON"
  let windows := member j "windows"
  let plan := member j "plan"
  if !isObject windows && !isObject plan then throw "the usage response had an unexpected shape"
  let mut wins : List Json := []
  let mut exhausted := false
  for (key, label) in [("rolling5h", "5h"), ("weekly7d", "7d")] do
    let w := member windows key
    if !isObject w then continue
    let used := ((w.get? "usedFraction").bind decimal?).filter (under · 10)
    wins := putWindow wins label (used.map fun d => rounded ⟨d.mant * 100, d.scale⟩) (resetValue (w.get? "resetsAt"))
    if w.getStr "state" == "exhausted" then exhausted := true
  let mut out : Fields := []
  let mut note : List String := []
  if isObject plan then
    let name := (["name", "tier", "status"].map plan.getStr).find? (· != "")
    if let some name := name then out := out ++ [("plan", .str name)]
    if plan.getBool "exempt" then note := note ++ ["unmetered"]
  let available := (wholeAt (member j "resets") "available").getD 0
  if available > 0 then note := note ++ [s!"{available} reset{if available == 1 then "" else "s"} available"]
  if exhausted then note := note ++ ["limit reached"]
  if !note.isEmpty then out := out ++ [("note", .str (" · ".intercalate note))]
  return out ++ [("windows", .arr wins)]

def monthNames : List String :=
  ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"]

def retryAfterSeconds (value : String) (now : Int) : Int := Id.run do
  if value == "" then return 0
  if let some n := integer? value then return if n > 0 && n < 31536000 then n else 0
  let [_, day, month, year, time, "GMT"] := (value.splitOn " ").filter (· != "") | return 0
  let some month := monthNames.idxOf? month | return 0
  let [hh, mm, ss] := time.splitOn ":" | return 0
  let (some dd, some yy) := (day.toNat?, year.toNat?) | return 0
  let (some hh, some mm, some ss) := (hh.toNat?, mm.toNat?, ss.toNat?) | return 0
  if dd < 1 || dd > 31 || hh > 23 || mm > 59 || ss > 60 then return 0
  let at_ := Files.Zone.dayOf yy (month + 1) dd * 86400 + hh * 3600 + mm * 60 + ss
  let left := at_ - now / 1000
  return if left > 0 && left < 31536000 then left else 0

def envMs (name : String) (fallback : Nat) : IO Nat := do
  pure (((← env name).bind (·.toNat?)).getD fallback)

def quotaGet (url : String) (headers : List String) : IO (Except QuotaError ByteArray) := do
  let reply ← match ← http url headers none (← envMs "AUTH_ROUTER_QUOTA_HTTP_MS" 15000) with
    | .ok r => pure r
    | .error e => return .error { text := e }
  if reply.status == 200 then return .ok reply.body
  let after := retryAfterSeconds reply.retryAfter (← nowMs)
  let why := if reply.status == 401 || reply.status == 403 then " (token rejected)"
    else if reply.status == 429 then " (rate limited)" else ""
  let more := if after > 0 then s!", retry after {after}s" else ""
  return .error { text := s!"HTTP {reply.status}{why}{more}", retry := after, limited := reply.status == 429 }

def fetchUsage (url : String) (headers : List String) (parse : ByteArray → Except String Fields) :
    IO (Except QuotaError Fields) := do
  match ← quotaGet url headers with
  | .error e => return .error e
  | .ok body =>
    match parse body with
    | .ok fields => return .ok fields
    | .error text => return .error { text }

def refreshed (dir id : String) : IO (Except String Mem) := do
  let m ← recover dir
  if m.state.refused.contains id then return .error s!"refresh failed: {id} was refused; sign it in again"
  let (m, out) ← event dir m (.early id)
  let (m, _, why) ← renewals dir (4 * m.state.pool.length + 4) m out [] ""
  let m ← reload dir m
  if m.state.refused.contains id then return .error s!"refresh failed: {id} was refused; sign it in again"
  if why != "" then return .error s!"refresh failed: {clipped why 200}"
  return .ok m

def bearer (token : String) : String := s!"Authorization: Bearer {token}"

def base (name fallback : String) : IO String := do
  pure ((← urlOr name fallback).dropEndWhile (· == '/')).toString

def plainFailure (text : String) : IO (Except QuotaError Fields) := pure (.error { text })

def oauthSecret (dir : String) (c : Cred) : IO (Except String (String × Json)) := do
  match ← refreshed dir c.id with
  | .error e => return .error e
  | .ok m =>
    let some (_, e) := m.snap.auth.find? (·.1 == c.name) | return .error "no OAuth credential stored"
    return .ok (e.getStr "access", e)

def storedKey (dir name : String) : IO String := do
  pure (((← loadAuth dir).find? (·.1 == name)).map (·.2.getStr "key") |>.getD "")

def probeAnthropic (dir : String) (c : Cred) : IO (Except QuotaError Fields) := do
  let some login := (← loadLogins dir).find? (·.name == c.name) | plainFailure "login not found"
  if login.access == "" && login.refresh == "" then plainFailure "the login was never finished"
  else match ← refreshed dir c.id with
    | .error e => plainFailure e
    | .ok m =>
      let some login := m.snap.logins.find? (·.name == c.name) | plainFailure "login not found"
      fetchUsage (← urlOr "AUTH_ROUTER_ANTHROPIC_USAGE_URL" "https://api.anthropic.com/api/oauth/usage")
        [bearer login.access, "anthropic-beta: oauth-2025-04-20", "Accept: application/json",
         "Content-Type: application/json", "User-Agent: claude-cli/2.1.280"] parseAnthropic

def probeCodex (dir : String) (c : Cred) : IO (Except QuotaError Fields) := do
  match ← oauthSecret dir c with
  | .error e => plainFailure e
  | .ok (access, entry) =>
    let nested := (member entry "extra").getStr "account_id"
    let account := if nested != "" then nested else entry.getStr "account_id"
    let root ← base "CODEX_BASE_URL" "https://chatgpt.com/backend-api/codex"
    let root := if root.endsWith "/codex" then (root.dropEnd 6).toString else root
    let now ← nowMs
    fetchUsage (root ++ "/wham/usage")
      ([bearer access] ++ (if account != "" then [s!"chatgpt-account-id: {account}"] else []) ++
        ["originator: pi", "User-Agent: pi (crest)", "OpenAI-Beta: responses=experimental", "Accept: application/json"])
      (parseCodex · now)

def probeVercel (dir : String) (c : Cred) : IO (Except QuotaError Fields) := do
  let key ← storedKey dir c.name
  if key == "" then plainFailure "no API key stored"
  else
    let root ← urlOr "AUTH_ROUTER_VERCEL_BASE" "https://ai-gateway.vercel.sh"
    fetchUsage (root ++ "/v1/credits")
      [bearer key, "ai-gateway-auth-method: api-key", "ai-gateway-protocol-version: 0.0.1",
       "Accept: application/json", "User-Agent: auth-router/0.1"] parseCredits

def probeStencil (dir : String) (c : Cred) : IO (Except QuotaError Fields) := do
  let token ← if c.kind == .oauth then
      match ← oauthSecret dir c with
      | .error e => return ← plainFailure e
      | .ok (access, _) => pure access
    else
      let key ← storedKey dir c.name
      if key == "" then return ← plainFailure "no API key stored"
      pure key
  let arch := if System.Platform.numBits == 64 then "linux-x64" else "linux"
  fetchUsage ((← base "STENCIL_CLOUD_URL" "https://cloud.stencil.so") ++ "/v1/usage")
    [bearer token, "Accept: application/json", s!"X-Stencil-Client: omp/19.8.2 ({arch})", "User-Agent: omp/19.8.2"]
    parseStencil

def rowIdentity (c : Cred) : Fields :=
  let kind := match c.kind with | .login => "login" | .oauth => "oauth" | .apiKey => "api_key" | .acp => "acp"
  [("id", .str c.id), ("name", .str c.name), ("provider", .str c.provider), ("kind", .str kind)]

def backoff (least : Int) : Nat → Int → Int
  | 0, back => min back 3600000
  | n + 1, back => if back < 3600000 then backoff least n (back * 2) else 3600000

def waitAfter (provider status : String) (e : QuotaError) (fails : Nat) (override : Option Nat) : Int :=
  let least : Int := match override with
    | some n => Int.ofNat n
    | none => if provider == "anthropic" then 300000 else 120000
  if status == "unsupported" then 3600000
  else if status != "error" then least
  else
    let wait := backoff least (min (fails - 1) 5) least
    let wait := if e.limited && e.retry == 0 && wait < 600000 then 600000 else wait
    if e.retry * 1000 > wait then e.retry * 1000 else wait

def finishRow (c : Cred) (fields : Fields) (status : String) (e : QuotaError) (previous : Nat) : IO Json := do
  let now ← nowMs
  let fails := if status == "error" then previous + 1 else 0
  let wait := waitAfter c.provider status e fails ((← env "AUTH_ROUTER_QUOTA_MIN_MS").bind (·.toNat?))
  return .obj (rowIdentity c ++ fields ++ [("status", .str status)] ++
    (if e.text != "" then [("error", .str e.text)] else []) ++
    (if e.retry > 0 then [("retry_after_s", num e.retry)] else []) ++
    (if fields.any (·.1 == "windows") then [] else [("windows", .arr [])]) ++
    [("fetched_ms", num now), ("next_ms", num (now + wait)), ("fails", num fails)])

def failedRow (c : Cred) (why : String) (previous : Nat) : IO Json := finishRow c [] "error" { text := why } previous

def probe (dir id : String) (previous : Nat) : IO Json := do
  let some c := (← pool dir (← load dir)).find? (·.id == id) | Disk.fail "credential not found"
  let unsupported (why : String) := finishRow c [] "unsupported" { text := why } previous
  let outcome ← try
      if c.kind == .login then some <$> probeAnthropic dir c
      else if c.kind == .oauth && c.provider == "openai-codex" then some <$> probeCodex dir c
      else if c.kind == .apiKey && c.provider == "vercel-ai-gateway" then some <$> probeVercel dir c
      else if c.provider == "stencil" && (c.kind == .oauth || c.kind == .apiKey) then some <$> probeStencil dir c
      else pure none
    catch e => pure (some (.error { text := toString e }))
  match outcome with
  | some (.ok fields) => finishRow c fields "ok" {} previous
  | some (.error e) => finishRow c [] "error" e previous
  | none =>
    if c.kind == .acp then unsupported "Antigravity direct quota probe disabled"
    else unsupported s!"no quota endpoint for {c.provider} {(rowIdentity c |> Json.obj).getStr "kind"}"

structure Probe where
  cred : Cred
  fails : Nat
  row : Option Json := none
  child : Option (Running × UInt32) := none

def openPidfd (pid : Nat) : IO UInt32 := do
  let fd ← Sys.call 434 (USize.ofNat pid) 0
  if Sys.failed fd then Disk.fail s!"pidfd: {Disk.errorName (Sys.errno fd)}"
  pure fd.toUInt32

def spawnSelf (args : Array String) (input : ByteArray) : IO (Running × UInt32) := do
  let self := (← IO.appPath).toString
  let running ← spawnPiped self args input none
  return (running, ← openPidfd running.child.pid.toNat)

def collectOutput (r : Running × UInt32) : IO ByteArray := do
  let _ ← r.1.child.wait
  Sys.closeFd r.2
  let out ← drained r.1.out
  Sys.closeFd r.1.err
  pure out

def startProbe (dir : String) (cached : Fields) (now : Int) (c : Cred) : IO Probe := do
  let entry := (cached.find? (·.1 == c.id)).map (·.2)
  let fails := ((entry.bind (wholeAt · "fails")).getD 0).toNat
  if let some (.obj row) := entry then
    if now < (wholeAt (.obj row) "next_ms").getD 0 then
      return { cred := c, fails, row := some (.obj (put row "cached" (enc true))) }
  try
    let child ← spawnSelf #["--state-dir", dir, "__probe", c.id, toString fails] .empty
    return { cred := c, fails, child := some child }
  catch _ => return { cred := c, fails, row := some (← failedRow c "could not start the probe" fails) }

partial def awaitProbes (probes : Array Probe) (deadline : Nat) : IO (Array Probe) := do
  let fds := probes.toList.filterMap fun p => if p.row.isNone then p.child.map (·.2) else none
  let now ← IO.monoMsNow
  if fds.isEmpty || now ≥ deadline then return probes
  let ready ← Sys.poll fds (some (min 1000 (deadline - now)))
  let probes ← probes.mapM fun p => do
    let some child := p.child | return p
    if p.row.isSome || !ready.any (·.fd == child.2) then return p
    let out ← collectOutput child
    let row := (Json.readBytes out).filter fun r => r.getStr "id" == p.cred.id
    let row ← match row with
      | some r => pure r
      | none => failedRow p.cred "the probe exited without a result" p.fails
    return { p with row := some row, child := none }
  awaitProbes probes deadline

def quotaCollect (dir : String) (cached : Fields) : IO Fields := do
  let creds ← try (some <$> do makeFolders dir; pool dir (← load dir))
    catch e => return failure (toString e)
  let now ← nowMs
  let probes ← ((creds.getD []).take quotaLimit).mapM (startProbe dir cached now)
  let limit ← envMs "AUTH_ROUTER_QUOTA_TIMEOUT_MS" 20000
  let probes ← awaitProbes probes.toArray ((← IO.monoMsNow) + limit)
  let rows ← probes.toList.mapM fun p => do
    match p.row with
    | some r => pure r
    | none => failedRow p.cred s!"timed out after {(limit + 999) / 1000}s" p.fails
  return success [("now_ms", num (← nowMs)), ("accounts", .arr rows)]

def absorb (old : Fields) (result : Json) : Fields :=
  if !result.getBool "ok" then old else
  match result.get? "accounts" with
  | some (.arr rows) =>
    let kept := rows.foldl (init := ([] : Fields)) fun kept row =>
      let id := row.getStr "id"
      if id == "" || kept.any (·.1 == id) then kept
      else if row.getBool "cached" then kept ++ (old.find? (·.1 == id)).toList
      else kept ++ [(id, .obj ((fieldsOf (some row)).filter (·.1 != "cached")))]
    kept.take quotaLimit
  | _ => old

end Daemon
