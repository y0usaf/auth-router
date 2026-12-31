import Daemon.Serve

namespace Daemon

open AuthRouter Tsp Files

def direct (dir : String) (req : Json) (cached : Fields := []) : IO (List (String × Json)) := do
  try
    let m ← recover dir
    let (m, next) ← handle dir m .full {} req
    match next with
    | .reply fields => pure fields
    | .quota => quotaCollect dir cached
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

def utf8Lenient (b : ByteArray) : String :=
  if let some s := String.fromUTF8? b then s else Id.run do
  let mut out : Array Char := #[]
  let mut i := 0
  for _ in [0:b.size] do
    if i ≥ b.size then break
    let c0 := (b.get! i).toNat
    let mut len : Nat := if 0xc2 ≤ c0 && c0 ≤ 0xdf then 2 else if 0xe0 ≤ c0 && c0 ≤ 0xef then 3
      else if 0xf0 ≤ c0 && c0 ≤ 0xf4 then 4 else 1
    let mut cp : Nat := if len == 2 then c0 % 32 else if len == 3 then c0 % 16 else c0 % 8
    for k in [1:len] do
      let next := if i + k < b.size then (b.get! (i + k)).toNat else 0
      if next / 64 != 2 then
        len := 1
        break
      cp := cp * 64 + next % 64
    if len == 1 then cp := if c0 < 0x80 then c0 else 63
    else if (len == 3 && cp < 0x800) || (len == 4 && (cp < 0x10000 || cp > 0x10ffff)) ||
        (0xd800 ≤ cp && cp < 0xe000) then cp := 63
    out := out.push (Char.ofNat cp)
    i := i + len
  return String.ofList out.toList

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
      match Json.readBytes (utf8Lenient line).toUTF8 with
      | some (.obj fields) => pure (some fields)
      | _ => Disk.fail "invalid daemon JSON response"
    finally Sys.closeFd fd

structure Options where
  socket : String
  dir : String
  direct : Bool

def ask (o : Options) (req : Json) (wait : Nat := answerWait) (cached : Fields := []) :
    IO (List (String × Json)) := do
  if !o.direct then
    if let some reply ← remote o.socket req wait then return reply
  direct o.dir req cached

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

end Daemon
