import AuthRouter.Machine
import Board.Sha256
import Files.Disk
import Files.Shell

namespace Daemon

open AuthRouter Tsp Files

structure Login where
  name : String
  access : String
  refresh : String
  expires : Int
  verifier : String

structure Snapshot where
  logins : List Login
  auth : List (String × Json)
  order : List String
  holds : List Hold
  missing : List Miss
  refused : List (String × String)
  noted : String

def hash (s : String) : String := Board.Sha256.hex s.toUTF8

def env (name : String) : IO (Option String) := do
  pure (((← IO.getEnv name).map fun v => v.trimAscii.toString).filter (· != ""))

def stateDir : IO String := do
  if let some d ← env "AUTH_ROUTER_STATE_DIR" then return d
  if let some d ← env "CREST_AUTH_HOME" then return d
  if let some d ← env "XDG_STATE_HOME" then return d ++ "/crest-auth"
  return (← env "HOME").getD "" ++ "/.local/state/crest-auth"

def makeFolders (dir : String) : IO Unit := do
  let mut at_ := ""
  for part in dir.splitOn "/" do
    at_ := at_ ++ part
    if part != "" then Disk.makeFolder at_
    at_ := at_ ++ "/"

def readText (path : String) : IO String := do
  let some bytes ← Disk.read path | return ""
  let some text := String.fromUTF8? bytes | Disk.fail s!"{path} is not UTF-8"
  return text

def writeText (path text : String) : IO Unit := do
  Disk.swap s!"{path}.tmp.{(← Sys.call 39).toNat}" path text.toUTF8

def takeLock (path : String) : Nat → IO UInt32
  | 0 => Disk.fail s!"{path}: another process has held the lock for too long"
  | tries + 1 => do
    if let some fd ← Disk.tryLock path then return fd
    IO.sleep 20
    takeLock path tries

def locked {α : Type} (dir name : String) (act : IO α) : IO α := do
  let fd ← takeLock s!"{dir}/{name}" (6 * 60 * 50)
  try act finally Sys.closeFd fd

def rows (text : String) : List (List String) :=
  ((text.splitOn "\n").filter (· != "")).map (·.splitOn "\t")

def loadLogins (dir : String) : IO (List Login) := do
  (rows (← readText s!"{dir}/logins")).mapM fun
    | [name, access, refresh, expires, _, verifier] =>
      match expires.toInt? with
      | some expires => pure { name, access, refresh, expires, verifier }
      | none => Disk.fail "/logins: a row has no number in its expires field"
    | _ => Disk.fail "/logins: a row does not have 6 tab-separated fields"

def saveLogins (dir : String) (logins : List Login) : IO Unit :=
  writeText s!"{dir}/logins" ("\n".intercalate (logins.map fun l =>
    s!"{l.name}\t{l.access}\t{l.refresh}\t{l.expires}\t0\t{l.verifier}") ++ "\n")

def loadAuth (dir : String) : IO (List (String × Json)) := do
  let text := (← readText s!"{dir}/auth.json").trimAscii.toString
  if text.isEmpty then return []
  match Json.readBytes text.toUTF8 with
  | some (.obj fields) => return fields
  | _ => Disk.fail "/auth.json must be a JSON object"

def saveAuth (dir : String) (auth : List (String × Json)) : IO Unit :=
  writeText s!"{dir}/auth.json" ((Json.obj auth).text true ++ "\n")

def put (fields : List (String × Json)) (key : String) (value : Json) : List (String × Json) :=
  if fields.any (·.1 == key) then fields.map fun f => if f.1 == key then (key, value) else f
  else fields ++ [(key, value)]

def loadOrder (dir : String) : IO (List String) := do
  pure ((((← readText s!"{dir}/order").splitOn "\n").map fun l => l.trimAscii.toString).filter (· != ""))

def saveOrder (dir : String) (names : List String) : IO Unit := do
  if names.any fun n => n == "" || n.contains '\n' || n.contains '\r' then Disk.fail "invalid credential name in order"
  if names.eraseDups.length != names.length then Disk.fail "duplicate credential name in order"
  writeText s!"{dir}/order" ("\n".intercalate names ++ "\n")

def holdKind : String → HoldKind
  | "disabled" => .disabled
  | "reset" => .reset
  | _ => .cool

def holdWord : HoldKind → String
  | .disabled => "disabled"
  | .reset => "reset"
  | .cool => "cool"

def holdRow (h : Hold) : String := s!"{h.id}\t{h.model}\t{h.ends}\t{holdWord h.kind}\n"

def loadHolds (dir : String) : IO (List Hold) := do
  pure ((rows (← readText s!"{dir}/limits")).filterMap fun
    | [id, model, ends, kind] => ends.toInt?.map fun ends => holdOf id model ends (holdKind kind)
    | _ => none)

def loadNoted (dir : String) : IO String := do
  pure (((rows (← readText s!"{dir}/disabled")).head?.bind (·.head?)).getD "")

def saveHolds (dir : String) (holds : List Hold) : IO Unit :=
  writeText s!"{dir}/limits" (String.join (holds.map holdRow))

def saveNote (dir id by_ : String) (at_ : Int) : IO Unit := do
  let by_ := String.ofList ((by_.toList.filter fun c => c.isAlphanum || "-_. ".contains c).take 47)
  writeText s!"{dir}/disabled" s!"{id}\t{by_}\t{at_}\n"

def loadMissing (dir : String) : IO (List Miss) := do
  pure ((rows (← readText s!"{dir}/unavailable")).filterMap fun
    | [id, model] => some ⟨id, model⟩
    | _ => none)

def saveMissing (dir : String) (missing : List Miss) : IO Unit :=
  writeText s!"{dir}/unavailable" (String.join (missing.map fun m => s!"{m.id}\t{m.model}\n"))

def loadRefused (dir : String) : IO (List (String × String)) := do
  pure ((rows (← readText s!"{dir}/refused")).filterMap fun
    | [id, token] => some (id, token)
    | _ => none)

def saveRefused (dir : String) (refused : List (String × String)) : IO Unit :=
  writeText s!"{dir}/refused" (String.join (refused.map fun (id, token) => s!"{id}\t{token}\n"))

def load (dir : String) : IO Snapshot := do
  pure {
    logins := ← loadLogins dir
    auth := ← loadAuth dir
    order := ← loadOrder dir
    holds := ← loadHolds dir
    missing := ← loadMissing dir
    refused := ← loadRefused dir
    noted := ← loadNoted dir }

def credId (provider name : String) : String := if provider == name then provider else s!"{provider}:{name}"

def providerOf (name : String) (entry : Json) : String :=
  let p := entry.getStr "provider"
  if p == "" then name else p

def intAt (j : Json) (key : String) : Int := ((j.get? key).bind Json.dec?).map (·.floor) |>.getD 0

def acpDir (dir name : String) : IO String := do
  if let some d ← env "AUTH_ROUTER_ACP_DIR" then return s!"{d}/{name}"
  if let some d ← env "XDG_DATA_HOME" then return s!"{d}/omp/antigravity-acp/{name}"
  if let some d ← env "HOME" then return s!"{d}/.local/share/omp/antigravity-acp/{name}"
  return s!"{dir}/antigravity/{name}"

def acpMarker (dir name : String) : IO Json := do
  let some bytes ← Disk.read s!"{← acpDir dir name}/crest-login.json" | return .null
  return (Json.readBytes bytes).getD .null

def acpTokenPath (dir name : String) : IO String := do
  pure s!"{← acpDir dir name}/antigravity-cli/antigravity-oauth-token"

def tokenFile (path : String) : IO TokenFile := do
  try
    let meta_ ← (System.FilePath.mk path).metadata
    return if meta_.type == .file && meta_.byteSize > 0 then .present else .unusable
  catch
    | .noFileOrDirectory .. => return .absent
    | _ => return .unusable

def markerOf : Json → Marker
  | marker@(.obj _) =>
    if marker.getBool "signed" || marker.getStr "email" != "" then .confirmed
    else if (marker.get? "signed").isNone && (marker.get? "email").isNone then .unconfirmed
    else .unreadable
  | _ => .unreadable

def acpSign (dir name : String) : IO SignIn := do
  pure (signOf (markerOf (← acpMarker dir name)) (← tokenFile (← acpTokenPath dir name)))

def acpSigned (dir name : String) : IO Bool := do
  pure ((← acpSign dir name) == .on)

def margin (provider : String) (kind : Kind) : Int :=
  if kind == .login || provider == "stencil" then 300000 else 60000

def staleAt (provider : String) (kind : Kind) (access : String) (expires : Int) : Option Int :=
  if kind == .oauth && access != "" && expires == 0 then none else some (expires - margin provider kind)

def loginCred (l : Login) : Cred :=
  { name := l.name, provider := "anthropic", id := s!"anthropic:{l.name}", kind := .login,
    sign := if l.access != "" then .on else .never, staleAt := staleAt "anthropic" .login l.access l.expires }

def authCred (dir name : String) (entry : Json) : IO (Option Cred) := do
  let provider := providerOf name entry
  let cred : Cred := { name, provider, id := credId provider name, kind := .apiKey }
  match entry.getStr "type" with
  | "api_key" => return some cred
  | "oauth" =>
    let lost := google provider && entry.getStr "access" == "" && entry.getStr "refresh" == ""
    return some { cred with kind := .oauth, sign := if lost then .out else .on, staleAt := staleAt provider .oauth (entry.getStr "access") (intAt entry "expires") }
  | "acp" => return some { cred with kind := .acp, sign := ← acpSign dir name }
  | _ => return none

def pool (dir : String) (s : Snapshot) : IO (List Cred) := do
  let others ← s.auth.filterMapM fun (name, entry) => authCred dir name entry
  return pickOrder s.order (s.logins.map loginCred ++ others)

def refreshToken (s : Snapshot) (c : Cred) : String :=
  match c.kind with
  | .login => ((s.logins.find? (·.name == c.name)).map (·.refresh)).getD ""
  | .oauth => ((s.auth.find? (·.1 == c.name)).map (·.2.getStr "refresh")).getD ""
  | _ => ""

def nameOk (name : String) : Bool :=
  name != "" && !name.toList.any fun c => c == ':' || c.isWhitespace

def putKey (dir provider name key : String) : IO Unit := do
  if !nameOk provider then Disk.fail "invalid provider name"
  if !nameOk name then Disk.fail "invalid credential name"
  let key := key.trimAscii.toString
  if key.isEmpty then Disk.fail "a key is empty"
  locked dir "auth.json.lock" do
    saveAuth dir (put (← loadAuth dir) name
      (.obj [("provider", .str provider), ("type", .str "api_key"), ("key", .str key)]))

def removeStored (dir name : String) : IO String := do
  if (← loadLogins dir).any (·.name == name) then
    locked dir "logins.lock" do saveLogins dir ((← loadLogins dir).filter (·.name != name))
    return s!"anthropic:{name}"
  locked dir "auth.json.lock" do
    let auth ← loadAuth dir
    let some (_, entry) := auth.find? (·.1 == name) | Disk.fail "credential not found"
    saveAuth dir (auth.filter (·.1 != name))
    return credId (providerOf name entry) name

def changeOrder (dir : String) (change : List String → IO (List String)) : IO Unit :=
  locked dir "order.lock" do saveOrder dir (← change (← loadOrder dir))

def known (dir : String) : IO (List Cred) := do pool dir (← load dir)

def setOrder (dir : String) (front : List String) : IO Unit := changeOrder dir fun current => do
  let names := (← known dir).map (·.name)
  if front.isEmpty then Disk.fail "order requires names array"
  if let some n := front.find? (!names.contains ·) then Disk.fail s!"unknown credential name: {n}"
  if front.eraseDups.length != front.length then Disk.fail "duplicate credential name"
  return front ++ current.filter fun n => names.contains n && !front.contains n

def rotateOrder (dir provider : String) : IO Unit := changeOrder dir fun _ => do
  return (rotate provider (← known dir)).map (·.name)

def dropName (dir name : String) : IO Unit := changeOrder dir fun current => do
  return current.filter (· != name)

end Daemon
