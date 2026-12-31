import Daemon.Cli

open Daemon Tsp Files

def one (line : String) : IO UInt32 := do
  let fields ← try
    let some req := Json.readBytes line.toUTF8 | Disk.fail "give one JSON request"
    direct (← stateDir) req
  catch e => pure (failure (toString e))
  print fields
  return if okay fields then 0 else 1

def invokedAs : IO String := do
  let some bytes ← Disk.read "/proc/self/cmdline" | return ""
  let first := bytes.extract 0 ((bytes.findIdx? (· == 0)).getD bytes.size)
  return (((String.fromUTF8? first).getD "").splitOn "/").getLast?.getD ""

def main (args : List String) : IO UInt32 := do
  if (← invokedAs) == "atop" then
    try
      atop args { socket := ← defaultSocket, dir := ← stateDir, direct := false } false
    catch e =>
      complain (toString e)
      return 1
  else
    match args with
    | [line] => if line.startsWith "{" then one line else cli args
    | _ => cli args
