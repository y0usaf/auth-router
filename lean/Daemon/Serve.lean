import Daemon.Quota
import Files.Listen
import Files.Wait

namespace Daemon

open AuthRouter Tsp Files Files.Listen

structure Client where
  serial : Nat
  restricted : Bool
  waiting : Bool := false
  quota : Bool := false
  eof : Bool := false
deriving Inhabited

abbrev Peer := Files.Listen.Conn Client

structure Queued where
  id : String
  gen : Nat
  ahead : Int
  since : Nat

structure Airborne where
  id : String
  gen : Nat
  flight : Flight
  pidfd : UInt32

structure Server where
  dir : String
  mem : Mem
  conns : Array Peer := #[]
  queued : List Queued := []
  airborne : List Airborne := []
  early : List (String × Int) := []
  nextSerial : Nat := 1
  started : Nat
  refreshes : Bool
  collecting : Option (Running × UInt32) := none
  readings : Fields := []

def maxClients : Nat := 64
def maxInput : Nat := 256 * 1024
def maxOutput : Nat := 1024 * 1024
def lockPatienceMs : Nat := 360000
def lockRetryMs : Nat := 20

def queueReply (c : Peer) (fields : List (String × Json)) : Peer :=
  let line := ((Json.obj fields).text true ++ "\n").toUTF8
  if c.outBuf.size + line.size > maxOutput then { c with outBuf := .empty, inBuf := .empty, closing := true }
  else { c with outBuf := c.outBuf ++ line }

def Server.tell (sv : Server) (serial : Nat) (fields : List (String × Json)) (nowMs : Nat) : Server :=
  { sv with conns := sv.conns.map fun c =>
      if c.kept.serial == serial then queueReply { c with lastActive := nowMs, kept := { c.kept with waiting := false } } fields
      else c }

def Server.deliver (sv : Server) (outs : List Output) (trouble : String) : IO Server := do
  let now ← IO.monoMsNow
  let mut sv := sv
  for o in outs do
    match o with
    | .reply tag a =>
      if sv.conns.any (·.kept.serial == tag) then
        let fields ← try answerFields sv.dir sv.mem a catch e => pure (failure (toString e))
        sv := sv.tell tag fields now
    | .renew id gen =>
      let ahead := ((sv.early.find? (·.1 == id)).map (·.2)).getD 0
      sv := { sv with queued := sv.queued ++ [{ id, gen, ahead, since := now }] }
    | .renewFailed tag id => sv := sv.tell tag (failure s!"{id} refresh: {trouble}") now
    | .signInAgain id => complain s!"{id} was refused; sign it in again"
    | .denied => complain "a request was denied"
    | .stillRefused id => complain s!"{id} is still refused"
  return sv

def Server.abandon (sv : Server) (id trouble : String) : IO Server := do
  let now ← IO.monoMsNow
  let waiting := sv.mem.state.pending.filter (·.waits == id)
  let sv := waiting.foldl (fun sv a => sv.tell a.tag (failure s!"{id} refresh: {trouble}") now) sv
  complain s!"{id} refresh: {trouble}"
  return { sv with mem := { sv.mem with state := closed sv.mem.state id }, early := sv.early.filter (·.1 != id) }

def Server.finishRenewal (sv : Server) (id : String) (gen : Nat) (r : Renewed) : IO Server := do
  try
    let (mem, outs) ← conclude sv.dir sv.mem id gen r
    if r.why != "" then complain s!"{id} refresh: {r.why}"
    { sv with mem, early := sv.early.filter (·.1 != id) }.deliver outs r.why
  catch e => sv.abandon id (toString e)

def Server.carryOn (sv : Server) (id : String) (gen : Nat) (lock : UInt32) : Step → IO Server
  | .done r => do
    let sv ← sv.finishRenewal id gen r
    Sys.closeFd lock
    pure sv
  | .flying flight => do
    let pid := flight.running.child.pid
    let pidfd ← Sys.call 434 (USize.ofNat pid.toNat) 0
    if Sys.failed pidfd then
      let step_ ← try pure (Step.done (← settleFlights sv.dir 2 (.flying flight)))
        catch e => pure (.done { result := .failed, why := toString e })
      match step_ with
      | .done r =>
        let sv ← sv.finishRenewal id gen r
        Sys.closeFd lock
        pure sv
      | .flying _ => pure sv
    else
      pure { sv with airborne := { id, gen, flight, pidfd := pidfd.toUInt32 } :: sv.airborne }

def Server.launchOne (sv : Server) (q : Queued) : IO Server := do
  let some (_, t) := lockFor sv.mem q.id q.gen
    | sv.finishRenewal q.id q.gen { result := .failed, why := "the credential is gone" }
  let held ← try pure (Except.ok (← Disk.tryLock s!"{sv.dir}/{lockName t}")) catch e => pure (.error (toString e))
  match held with
  | .error e => sv.abandon q.id e
  | .ok none =>
    if (← IO.monoMsNow) - q.since > lockPatienceMs then
      sv.finishRenewal q.id q.gen { result := .failed, why := "another process has held the lock for too long" }
    else pure { sv with queued := sv.queued ++ [q] }
  | .ok (some lock) =>
    try
      let (mem, step_) ← prepare sv.dir sv.mem q.id t lock q.ahead
      { sv with mem }.carryOn q.id q.gen lock step_
    catch e =>
      let sv ← sv.finishRenewal q.id q.gen { result := .failed, why := toString e }
      Sys.closeFd lock
      pure sv

def Server.launch (sv : Server) : IO Server := do
  let mut sv := sv
  let waiting := sv.queued
  sv := { sv with queued := [] }
  for q in waiting do
    sv ← sv.launchOne q
  return sv

def Server.landed (sv : Server) (a : Airborne) : IO Server := do
  Sys.closeFd a.pidfd
  let sv := { sv with airborne := sv.airborne.filter (·.pidfd != a.pidfd) }
  let step_ ← try arrive sv.dir a.flight catch e => pure (.done { result := .failed, why := toString e })
  sv.carryOn a.id a.gen a.flight.lock step_

def Server.collect (sv : Server) : IO Server := do
  if sv.collecting.isSome then return sv
  let running ← spawnSelf #["--state-dir", sv.dir, "__quota"] ((Json.obj sv.readings).text true).toUTF8
  return { sv with collecting := some running }

def Server.collected (sv : Server) (job : Running × UInt32) : IO Server := do
  let out ← collectOutput job
  let result := (Json.readBytes out).getD .null
  let fields := match result with
    | .obj fields => fields
    | _ => failure "quota worker failed"
  let now ← IO.monoMsNow
  let conns := sv.conns.map fun c =>
    if c.kept.quota then
      queueReply { c with lastActive := now, kept := { c.kept with waiting := false, quota := false } } fields
    else c
  return { sv with conns, collecting := none, readings := absorb sv.readings result }

def Server.serveLine (sv : Server) (idx : Nat) (line : ByteArray) (nowMs : Nat) : IO Server := do
  let c := sv.conns[idx]!
  let answer (sv : Server) (fields : List (String × Json)) : Server :=
    { sv with conns := sv.conns.set! idx (queueReply sv.conns[idx]! fields) }
  let some req@(.obj _) := Json.readBytes line | return answer sv (failure "invalid JSON request")
  let who : Caller := if c.kept.restricted then .restricted else .full
  if let some no := reject who req then return answer sv (failure no)
  try
    let info : Info := { pid := (← Sys.call 39).toNat, uptime := nowMs - sv.started, refreshes := sv.refreshes }
    let (mem, next) ← handle sv.dir sv.mem who info req
    let sv := { sv with mem }
    match next with
    | .reply fields => pure (answer sv fields)
    | .quota =>
      let sv ← sv.collect
      pure { sv with conns := sv.conns.set! idx { c with kept := { c.kept with waiting := true, quota := true } } }
    | .ask ask at_ =>
      let tag := c.kept.serial
      let sv := { sv with conns := sv.conns.set! idx { c with kept := { c.kept with waiting := true } } }
      let (mem, outs) ← event sv.dir sv.mem (.call who (.ask tag ask at_))
      { sv with mem }.deliver outs ""
  catch e => pure (answer sv (failure (toString e)))

def Peer.ready (c : Peer) : Bool := !c.closing && !c.kept.waiting && c.hasLine && c.outBuf.size < maxOutput

def Server.drain (sv : Server) (idx : Nat) (nowMs : Nat) : Nat → IO Server
  | 0 => pure sv
  | fuel + 1 => do
    let c := sv.conns[idx]!
    if !Peer.ready c then return sv
    let some nl := c.inBuf.findIdx? (· == 10) | return sv
    let line := c.inBuf.extract 0 nl
    let sv := { sv with conns := sv.conns.set! idx { c with inBuf := c.inBuf.extract (nl + 1) c.inBuf.size } }
    let sv ← sv.serveLine idx line nowMs
    sv.drain idx nowMs fuel

def Server.wakeEarly (sv : Server) (lead : Int) : IO Server := do
  let mut sv := { sv with mem := ← reload sv.dir sv.mem }
  let now := Int.ofNat (← Files.now)
  for c in sv.mem.state.pool do
    let expires : Int := match c.kind with
      | .login => ((sv.mem.snap.logins.find? (·.name == c.name)).map (·.expires)).getD 0
      | .oauth => ((sv.mem.snap.auth.find? (·.1 == c.name)).map (intAt ·.2 "expires")).getD 0
      | _ => 0
    if refreshToken sv.mem.snap c != "" && expires > 0 && expires - now ≤ lead && !sv.mem.state.renewing.any (·.1 == c.id) then
      sv := { sv with early := (c.id, max 0 (lead - margin c.provider c.kind)) :: sv.early.filter (·.1 != c.id) }
      let (mem, outs) ← event sv.dir sv.mem (.early c.id)
      sv ← { sv with mem }.deliver outs ""
  return sv

def folderMode (mode : Nat) : Nat := if mode &&& 0o077 != 0 then 0o755 else 0o700

def uid : IO Nat := do pure (← Sys.call 102).toNat

def defaultSocket : IO String := do
  if let some s ← env "AUTH_ROUTER_SOCKET" then return s
  if let some d ← env "XDG_RUNTIME_DIR" then return d ++ "/auth-router.sock"
  return s!"/tmp/auth-router-{← uid}/auth-router.sock"

def privateFolder (dir : String) : IO Unit := do
  let seen ← Sys.withPage fun page => do
    Sys.poke page (← Disk.names [dir])
    let mut r ← Sys.call 6 page (page + 4096)
    if Sys.failed r && Sys.errno r == 2 then
      let before ← Sys.call 95 0o077
      let made ← Sys.call 83 page 0o700
      let _ ← Sys.call 95 before
      if Sys.failed made && Sys.errno made != 17 then Disk.fail s!"cannot make {dir}: {Disk.errorName (Sys.errno made)}"
      r ← Sys.call 6 page (page + 4096)
    if Sys.failed r then Disk.fail s!"{dir}: {Disk.errorName (Sys.errno r)}"
    Sys.peek (page + 4096) 144
  let mode := Sys.readLe seen 24 4
  if mode &&& 0o170000 != 0o040000 || Sys.readLe seen 28 4 != (← uid) || mode &&& 0o777 != 0o700 then
    Disk.fail s!"unsafe socket directory: {dir}"

def socketFolder (mode : Nat) (path : String) : IO Unit := do
  if path == s!"/tmp/auth-router-{← uid}/auth-router.sock" then
    privateFolder (Disk.parent path)
  else
    let dir := Disk.parent path
    let mut at_ := ""
    for part in dir.splitOn "/" do
      at_ := at_ ++ part
      if part != "" && part != "." then
        let _ ← Disk.withName at_ fun page => Sys.call 83 page (USize.ofNat (folderMode mode))
      at_ := at_ ++ "/"

structure DaemonConfig where
  dir : String
  socket : String
  restricted : String := ""
  restrictedMode : Nat := 0o600
  refreshes : Bool := true

def envNumber (name : String) (fallback : Nat) : IO Nat := do
  pure (((← env name).bind (·.toNat?)).getD fallback)

def Server.loop (wire : Wire) (sigfd full : UInt32) (restricted : Option UInt32) (checkMs lead idleMs : Nat)
    (start : Server) : IO Unit := do
  let server ← IO.mkRef start
  let listeners := (full, false) :: (restricted.map (·, true)).toList
  let mut lastCheck := start.started
  try
    while true do
      let sv ← server.get
      let now ← IO.monoMsNow
      let mut want : List (UInt32 × Nat) := (sigfd, 1) :: listeners.map (·.1, 1)
      for a in sv.airborne do
        want := (a.pidfd, 1) :: want
      if let some job := sv.collecting then want := (job.2, 1) :: want
      let mut wait : Option Nat := none
      let sooner (a : Option Nat) (b : Nat) : Option Nat := some (min b (a.getD b))
      if !sv.queued.isEmpty then wait := sooner wait lockRetryMs
      if sv.refreshes then wait := sooner wait (lastCheck + checkMs - now)
      for c in sv.conns do
        let reading := !c.closing && !c.kept.eof && c.outBuf.size < maxOutput && !c.hasLine
        let ev := (if reading then 1 else 0) ||| (if !c.outBuf.isEmpty then 4 else 0)
        if ev != 0 then want := (c.fd, ev) :: want
        if Peer.ready c then wait := sooner wait 0
        if idleMs > 0 && !c.kept.waiting then wait := sooner wait (c.lastActive + idleMs + 1 - now)
      let ready ← pollFds wire want.reverse wait
      let now ← IO.monoMsNow
      let readyMap : Std.HashMap UInt32 Nat := ready.foldl (fun m (fd, got) => m.insert fd got) {}
      if readyMap.contains sigfd then break
      for a in (← server.get).airborne do
        if readyMap.contains a.pidfd then server.set (← (← server.get).landed a)
      if let some job := (← server.get).collecting then
        if readyMap.contains job.2 then server.set (← (← server.get).collected job)
      server.set (← (← server.get).launch)
      if (← server.get).refreshes && now ≥ lastCheck + checkMs then
        lastCheck := now
        try server.set (← (← server.get).wakeEarly (Int.ofNat lead))
        catch e => complain (toString e)
      for (listener, limited) in listeners do
        if readyMap.contains listener then
          for _ in [0:maxClients * 2] do
            let fd ← Sys.call 288 listener.toUSize 0 0 0x80800
            if Sys.failed fd then break
            let sv ← server.get
            if sv.conns.size ≥ maxClients then Sys.closeFd fd.toUInt32
            else
              let peer : Peer := { fd := fd.toUInt32, lastActive := now, kept := { serial := sv.nextSerial, restricted := limited } }
              server.set { sv with conns := sv.conns.push peer, nextSerial := sv.nextSerial + 1 }
      let mut i := 0
      while i < (← server.get).conns.size do
        let sv ← server.get
        let c := sv.conns[i]!
        let got := readyMap.getD c.fd 0
        let mut drop := false
        if got &&& 1 != 0 && !c.closing && !c.kept.eof && !c.hasLine then
          match ← nbRead wire c.fd with
          | .data bytes =>
            if c.inBuf.size + bytes.size > maxInput then drop := true
            else server.set { sv with conns := sv.conns.set! i { c with inBuf := c.inBuf ++ bytes, lastActive := now } }
          | .later => pure ()
          | .closed => server.set { sv with conns := sv.conns.set! i { c with kept := { c.kept with eof := true } } }
        else if got &&& 0x38 != 0 && c.outBuf.isEmpty && !c.kept.waiting && !c.hasLine then
          drop := true
        if !drop then
          server.set (← (← server.get).drain i now 64)
          let sv ← server.get
          let c := sv.conns[i]!
          let c : Peer := if c.kept.eof && !c.kept.waiting && !c.hasLine then { c with closing := true } else c
          match ← flushConn wire c with
          | some next =>
            let next : Peer := if next.outBuf.size < c.outBuf.size then { next with lastActive := now } else next
            if idleMs > 0 && !next.kept.waiting && now > next.lastActive + idleMs then drop := true
            else server.set { sv with conns := sv.conns.set! i next }
          | none => drop := true
        if drop then
          let sv ← server.get
          Sys.closeFd sv.conns[i]!.fd
          server.set { sv with conns := sv.conns.eraseIdx! i }
        else
          i := i + 1
      server.set (← (← server.get).launch)
  finally
    let sv ← server.get
    for c in sv.conns do Sys.closeFd c.fd
    for a in sv.airborne do
      Sys.closeFd a.pidfd
      Sys.closeFd a.flight.lock

def daemon (config : DaemonConfig) : IO Unit := do
  makeFolders config.dir
  let some only ← Disk.tryLock s!"{config.dir}/daemon.lock"
    | Disk.fail s!"another daemon already holds {config.dir}/daemon.lock"
  try
    let sigfd ← Wait.signals 0x5003 0x4003 0x80800
    let full ← listenUnix config.socket 0o600 (socketFolder 0o600)
    try
      let restricted ← if config.restricted == "" then pure none
        else some <$> listenUnix config.restricted config.restrictedMode (socketFolder config.restrictedMode)
      try
        let mem ← try recover config.dir catch e => do
          complain (toString e)
          pure {}
        let start : Server := { dir := config.dir, mem, started := ← IO.monoMsNow, refreshes := config.refreshes }
        Server.loop (← Wire.make) sigfd full restricted (← envNumber "AUTH_ROUTER_BG_CHECK_MS" 5000)
          (← envNumber "AUTH_ROUTER_BG_LEAD_MS" 120000) (← envNumber "AUTH_ROUTER_CLIENT_IDLE_MS" 30000) start
      finally
        if let some fd := restricted then
          Sys.closeFd fd
          Disk.remove config.restricted
    finally
      Sys.closeFd full
      Disk.remove config.socket
      Sys.closeFd sigfd
  finally Sys.closeFd only

end Daemon
