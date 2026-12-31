import Daemon.Renew

namespace Daemon

open Tsp Files

def complain (what : String) : IO Unit := do
  (← IO.getStderr).putStrLn s!"auth-router: {what}"

def patched (b : ByteArray) (i : Nat) (v : UInt8) : ByteArray :=
  (b.extract 0 i).push v ++ b.extract (i + 1) b.size

structure Reply where
  status : Nat
  body : ByteArray
  retryAfter : String := ""

def httpSeconds (ms : Nat) : String :=
  let thousandths := ms % 1000
  let pad := if thousandths < 10 then "00" else if thousandths < 100 then "0" else ""
  s!"{ms / 1000}.{pad}{thousandths}"

def http (url : String) (headers : List String) (body : Option String := none) (ms : Nat := 120000) :
    IO (Except String Reply) := do
  let set (key value : String) : IO String := do pure s!"{key} = {← quoted value}\n"
  let mut text := "silent\nshow-error\nproto = \"=http,https\"\nnoproxy = \"*\"\nconnect-timeout = 20\nwrite-out = \"\\n%{http_code} %header{retry-after}\"\n"
  text := text ++ s!"max-time = {httpSeconds (max ms 1)}\n" ++ (← set "url" url) ++ (← set "header" "expect:")
  for h in headers do
    text := text ++ (← set "header" h)
  if let some b := body then text := text ++ (← set "data-raw" b)
  if let some ca ← env "AUTH_ROUTER_CA_FILE" then text := text ++ (← set "cacert" ca)
  let running ← spawnCurl text none
  let code ← running.child.wait
  let out ← drained running.out
  let said := (← taken running.err).trimAscii.toString
  let cut := out.size - 1 - (out.toList.reverse.idxOf 10)
  let tail := ((String.fromUTF8? (out.extract (cut + 1) out.size)).getD "").splitOn " "
  let status := (tail.head?.bind (·.toNat?)).getD 0
  if code != 0 || status == 0 then return .error (curlTrouble code said)
  return .ok { status, body := out.extract 0 cut, retryAfter := (" ".intercalate (tail.drop 1)).trimAscii.toString }

def bodyText (r : Reply) : String := (String.fromUTF8? r.body).getD ""

end Daemon
