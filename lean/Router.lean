import Daemon.Cli

open Daemon Tsp Files

def one (line : String) : IO UInt32 := do
  let fields ← try
    let some req := Json.readBytes line.toUTF8 | Disk.fail "give one JSON request"
    direct (← stateDir) req
  catch e => pure (failure (toString e))
  print fields
  return if okay fields then 0 else 1

def main (args : List String) : IO UInt32 := do
  match args with
  | [line] => if line.startsWith "{" then one line else cli args
  | _ => cli args
