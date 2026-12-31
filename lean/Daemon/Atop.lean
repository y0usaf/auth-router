import Daemon.Client
import Files.Wait

namespace Daemon

open AuthRouter Tsp Files

def clipBytes (s : String) (n : Nat) : String :=
  if s.utf8ByteSize ≤ n then s else utf8Lenient (s.toUTF8.extract 0 n)

def cleaned (s : String) (n : Nat) : String :=
  let bytes := s.toUTF8.extract 0 (n - 1)
  utf8Lenient (bytes.toList.foldl (fun out c => out.push (if c < 32 || c == 127 then 63 else c)) ByteArray.empty)

def textAt (j : Json) (key : String) : String := j.getStr key

def arrayAt (j : Json) (key : String) : List Json :=
  match j.get? key with
  | some (.arr items) => items
  | _ => []

def twoWide (n : Int) : String := if n < 10 then s!"0{n}" else s!"{n}"

def formatLeft (ms : Int) : String :=
  if ms ≤ 0 then "now" else
  let m := (ms + 59999) / 60000
  if m < 60 then s!"{m}m" else if m < 1440 then s!"{m / 60}h{twoWide (m % 60)}m" else s!"{m / 1440}d{m % 1440 / 60}h"

def formatAge (ms : Int) : String :=
  let m := ms / 60000
  if m < 60 then s!"{m}m old" else s!"{m / 60}h{twoWide (m % 60)}m old"

def ageOf (a : Json) (now : Int) : String :=
  let fetched := (wholeAt a "fetched_ms").getD 0
  if fetched > 0 && now - fetched ≥ 90000 then formatAge (now - fetched) else ""

structure Held where
  model : String
  left : String
  reason : String

def holdDetail (hold account : Json) (now : Int) : Option Held :=
  let id := textAt hold "id"
  let until_ := (wholeAt hold "until").getD 0
  if id == "" || id != textAt account "id" || (wholeAt hold "until").isNone || until_ ≤ now then none
  else
    let name := textAt hold "model"
    let model := cleaned (if name == "" then "all models" else name) 48
    if until_ == untilEnabled then some { model, left := "", reason := enableNote }
    else some { model, left := formatLeft (until_ - now),
                reason := match textAt hold "reason" with
                  | "stop" => "stopped"
                  | "disabled" => "disabled"
                  | _ => "cooldown" }

def poolKey (w : Json) : Option (Int × Int) := do
  let used ← wholeAt w "used"
  let reset ← wholeAt w "resets_ms"
  if reset > 0 then some (used, reset) else none

def poolSame (a b : Json) : Bool :=
  match poolKey a, poolKey b with
  | some x, some y => x == y
  | _, _ => false

def poolHead (wins : Array Json) (w : Nat) : Bool := !(wins.toList.take w).any fun k => poolSame k (wins.getD w .null)

def poolLabel (wins : Array Json) (head : Nat) : String × Nat := Id.run do
  let first := wins.getD head .null
  let mut rep := head
  let mut members := 0
  for w in [head:wins.size] do
    let item := wins.getD w .null
    if w != head && !poolSame first item then continue
    members := members + 1
    if textAt item "label" == "gemini-4-neon" then rep := w
  let label := cleaned (textAt (wins.getD rep .null) "label") 64
  return (if members > 1 then s!"{clipBytes label 40} +{members - 1}" else label, rep)

def providersOf (accounts : List Json) : List String :=
  (accounts.map (textAt · "provider")).eraseDups

structure Line where
  prov : String := ""
  acct : String := ""
  win : String := ""
  used : String := ""
  resets : String := ""
  note : String := ""
  pct : Option Int := none

def dotted (parts : List String) : String := " · ".intercalate (parts.filter (· != ""))

def accountLines (a : Json) (now : Int) : List Line := Id.run do
  let status := textAt a "status"
  let age := ageOf a now
  let head := dotted [cleaned (textAt a "plan") 48, cleaned (textAt a "note") 128, age]
  if status != "ok" then
    let message := cleaned (textAt a "error") 200
    let note := if age == "" then message else s!"{message} · {age}"
    return [{ win := if status == "unsupported" then "-" else "error", note := clipBytes note 511 }]
  let wins := (arrayAt a "windows").toArray
  let balance := textAt a "balance"
  let total := textAt a "total_used"
  let mut lines : List Line := []
  if balance != "" || total != "" then
    let b := cleaned (if balance == "" then "?" else balance) 64
    let u := cleaned (if total == "" then "?" else total) 64
    let more := if head == "" then "" else s!" · {head}"
    lines := [{ win := "credits", note := clipBytes s!"balance ${b} · used ${u}{more}" 511 }]
  for w in [0:wins.size] do
    if !poolHead wins w then continue
    let item := wins.getD w .null
    let pct := wholeAt item "used"
    let reset := (wholeAt item "resets_ms").getD 0
    lines := lines ++ [{
      win := clipBytes (poolLabel wins w).1 47
      used := match pct with | some u => clipBytes s!"{u}%" 7 | none => "?"
      pct
      resets := if reset > 0 then formatLeft (reset - now) else ""
      note := if lines.isEmpty then clipBytes head 511 else "" }]
  if lines.isEmpty then
    return [{ win := "-", note := if head == "" then "no windows reported" else s!"no windows reported · {head}" }]
  return lines

def buildLines (resp : Json) (now : Int) : List Line :=
  let accounts := arrayAt resp "accounts"
  let holds := arrayAt resp "holds"
  (providersOf accounts).flatMap fun provider =>
    ((accounts.filter (textAt · "provider" == provider)).zipIdx.flatMap fun (a, i) =>
      let stopped := textAt a "stopped"
      let extra : List Line := if stopped == "" then [] else [{ win := "stopped", note := cleaned stopped 128 }]
      let lines := accountLines a now ++ extra ++ holds.filterMap fun h =>
        (holdDetail h a now).map fun d => { win := d.model, resets := d.left, note := d.reason }
      match lines with
      | first :: rest =>
        { first with prov := if i == 0 then cleaned provider 48 else first.prov, acct := cleaned (textAt a "name") 48 } :: rest
      | [] => [])

def padded (s : String) (width : Nat) : String :=
  s ++ String.ofList (List.replicate (width - s.utf8ByteSize) ' ')

def barText (pct : Int) : String :=
  let fill := ((pct * 10 + 50) / 100).toNat
  let fill := min fill 10
  String.ofList (List.replicate fill '#' ++ List.replicate (10 - fill) '-')

def trimmedRight (s : String) : String := (s.dropEndWhile (· == ' ')).toString

def renderTable (resp : Json) (now : Int) : String :=
  let lines := buildLines resp now
  let widest (title : String) (field : Line → String) : Nat :=
    lines.foldl (fun n l => max n (field l).utf8ByteSize) title.utf8ByteSize
  let wp := widest "PROVIDER" (·.prov)
  let wa := widest "ACCOUNT" (·.acct)
  let ww := widest "WINDOW" (·.win)
  let wr := widest "RESETS" (·.resets)
  let header := padded "PROVIDER" (wp + 2) ++ padded "ACCOUNT" (wa + 2) ++ padded "WINDOW" (ww + 2) ++ " USED  " ++
    padded "" 12 ++ padded "RESETS" (wr + 2) ++ "NOTE\n"
  header ++ String.join (lines.zipIdx.map fun (l, i) =>
    let gap := if i > 0 && l.prov != "" then "\n" else ""
    let used := String.ofList (List.replicate (5 - l.used.utf8ByteSize) ' ') ++ l.used
    let bar := match l.pct with | some p => barText p | none => padded "" 10
    let row := padded l.prov (wp + 2) ++ padded l.acct (wa + 2) ++ padded l.win (ww + 2) ++ used ++ "  " ++ bar ++
      "  " ++ padded l.resets (wr + 2) ++ l.note
    gap ++ trimmedRight row ++ "\n")

structure Series where
  id : String
  label : String
  last : Int
  values : Array Int := #[]
deriving Inhabited

def historyPath : IO (Option String) := do
  if let some x ← IO.getEnv "XDG_STATE_HOME" then
    if x.startsWith "/" then return some s!"{x}/atop/history"
  if let some h ← IO.getEnv "HOME" then
    if h.startsWith "/" then return some s!"{h}/.local/state/atop/history"
  return none

def capped (values : Array Int) (v : Int) : Array Int :=
  let values := if values.size ≥ 240 then values.extract 1 values.size else values
  values.push v

def parseHistory (data : String) (now : Int) : Array Series := Id.run do
  let lines := (data.splitOn "\n").filter (· != "")
  if lines.head? != some "atop-history 1" then return #[]
  let mut out : Array Series := #[]
  for line in lines.drop 1 do
    if out.size ≥ 160 then break
    let id :: label :: last :: first :: more := line.splitOn "\t" | continue
    if id == "" || id.utf8ByteSize ≥ 96 || label.utf8ByteSize ≥ 64 then continue
    let some last := integer? last | continue
    if last ≤ 0 || now - last > 2592000000 then continue
    if out.any fun s => s.id == id && s.label == label then continue
    let mut values : Array Int := #[]
    for v in ("\t".intercalate (first :: more)).splitOn "," do
      let some x := integer? v | continue
      if x < 0 || x > 2000000000 then continue
      values := capped values x
    out := out.push { id, label, last, values }
  return out

def loadHistory (path : String) (now : Int) : IO (Array Series) := do
  try
    let some bytes ← Disk.read path | return #[]
    return parseHistory (utf8Lenient bytes) now
  catch _ => return #[]

def seriesAt (history : Array Series) (id label : String) : Option Nat :=
  history.findIdx? fun s => s.id == id && s.label == label

def pushSample (history : Array Series) (id label : String) (at_ value : Int) : Array Series × Bool :=
  if at_ ≤ 0 || value < 0 || value > 2000000000 then (history, false) else
  match seriesAt history id label with
  | some i =>
    let s := history[i]!
    if at_ ≤ s.last then (history, false)
    else (history.set! i { s with last := at_, values := capped s.values value }, true)
  | none =>
    let history := if history.size ≥ 160 then
        let old := (history.toList.zipIdx.foldl (fun (best : Int × Nat) (s, i) =>
          if s.last < best.1 then (s.last, i) else best) ((history[0]!).last, 0)).2
        (history.set! old history.back!).pop
      else history
    (history.push { id, label, last := at_, values := #[value] }, true)

def micro? (s : String) : Option Nat := do
  let d ← decimal? (.str s)
  if d.mant < 0 || !under d 1000000000000 then none
  some (rounded ⟨d.mant * 1000000, d.scale⟩).toNat

structure Money where
  cur : String
  unit : String
  used : Nat
  limit : Nat

def numberPrefix (s : List Char) : String × List Char :=
  let run := s.takeWhile fun c => c.isDigit || c == '.'
  (String.ofList run, s.drop run.length)

def moneyNote (note : String) : Option Money := do
  let chars := note.toList
  let cur := (chars.takeWhile fun c => 'A' ≤ c && c ≤ 'Z').take 4
  let rest := chars.drop cur.length
  let rest ← if cur.isEmpty then some rest
    else if cur.length < 2 then none else match rest with | ' ' :: r => some r | _ => none
  let (u, rest) := numberPrefix rest
  let rest ← match rest with | '/' :: r => some r | _ => none
  let (l, rest) := numberPrefix rest
  let (unit, rest) ← match rest with
    | ' ' :: r =>
      let unit := (r.takeWhile fun c => 'a' ≤ c && c ≤ 'z').take 15
      if unit.isEmpty then none else some (unit, r.drop unit.length)
    | r => some ([], r)
  if !rest.isEmpty then none
  let used ← micro? u
  let limit ← micro? l
  if limit == 0 then none
  some { cur := String.ofList cur, unit := String.ofList unit, used, limit }

def recordHistory (resp : Json) (now : Int) : IO (Array Series) := do
  let some path ← historyPath | return #[]
  let folder := Disk.parent path
  let lock ← try
      makeFolders folder
      Disk.tryLock (path ++ ".lock")
    catch _ => pure none
  try
    let mut history ← loadHistory path now
    let mut changed := false
    for a in arrayAt resp "accounts" do
      if textAt a "status" != "ok" then continue
      let some at_ := wholeAt a "fetched_ms" | continue
      let id := cleaned (textAt a "id") 96
      if id == "" then continue
      let mut samples : List (String × Int) := []
      for w in arrayAt a "windows" do
        let label := cleaned (textAt w "label") 64
        if label != "" then
          if let some used := wholeAt w "used" then samples := samples ++ [(label, used)]
      if let some bal := micro? (textAt a "balance") then
        samples := samples ++ [("$balance", Int.ofNat ((bal * 100 + 500000) / 1000000))]
      if let some m := moneyNote (textAt a "note") then
        samples := samples ++ [("$left", Int.ofNat (((m.limit - m.used) * 100 + 500000) / 1000000))]
      for (label, value) in samples do
        let (next, pushed) := pushSample history id label at_ value
        history := next
        changed := changed || pushed
    if changed && lock.isSome then
      let text := "atop-history 1\n" ++ String.join (history.toList.map fun s =>
        s!"{s.id}\t{s.label}\t{s.last}\t{",".intercalate (s.values.toList.map toString)}\n")
      writeText path text
    return history
  finally if let some fd := lock then Sys.closeFd fd

def amount (v : Nat) (cur unit : String) : String :=
  let number :=
    if v ≥ 999950000000 then fixedPoint ⟨Int.ofNat v, 12⟩ 1 ++ "M"
    else if v ≥ 9999500000 then fixedPoint ⟨Int.ofNat v, 9⟩ 1 ++ "k"
    else if v ≥ 1000000000 then
      let whole := (v + 500000) / 1000000
      let rest := toString (whole % 1000)
      s!"{whole / 1000},{String.ofList (List.replicate (3 - rest.length) '0')}{rest}"
    else fixedPoint ⟨Int.ofNat v, 6⟩ (if unit == "" then 2 else 0)
  let chars := number.toList.reverse
  let number := match chars with
    | suffix :: '0' :: '.' :: front =>
      if suffix == 'k' || suffix == 'M' then String.ofList (front.reverse ++ [suffix]) else number
    | _ => number
  let u := if unit == "credits" then "cr" else unit
  let tail := if u == "" then "" else " " ++ u
  if cur == "" || cur == "USD" then (if cur != "" || unit == "" then "$" else "") ++ number ++ tail
  else s!"{cur} {number}{tail}"

inductive RowKind | win | bal | text
  deriving BEq, Inhabited

structure Row where
  kind : RowKind := .text
  label : String := ""
  sub : String := ""
  value : String := ""
  right : String := ""
  note : String := ""
  text : String := ""
  num : Nat := 0
  den : Nat := 1
  pct : Option Int := none
  err : Bool := false
  series : Option Nat := none
deriving Inhabited

structure Box where
  title : String := ""
  info : String := ""
  panel : Nat := 0
  hue : Nat := 0
  err : Bool := false
  collapsible : Bool := false
  r0 : Nat := 0
  rn : Nat := 0
  vis : Int := 0
  x : Int := 0
  y : Int := 0
  w : Int := 0
  h : Int := 0
  col : Nat := 0
  shown : Bool := false
  joinedTop : Bool := false
  joinedBottom : Bool := false
deriving Inhabited

structure Model where
  rows : Array Row := #[]
  boxes : Array Box := #[]
  panels : List String := []

def joinInfo (out : String) (limit : Nat) (a : String) : String :=
  if a == "" then out else clipBytes (if out == "" then a else s!"{out} · {a}") limit

def addRow (m : Model) (r : Row) : Model := if m.rows.size ≥ 512 then m else { m with rows := m.rows.push r }

def windowRow (history : Array Series) (id : String) (wins : Array Json) (w : Nat) (pooled : Bool) (now : Int) : Row :=
  let item := wins.getD w .null
  let (label, key) :=
    if pooled then
      let (label, rep) := poolLabel wins w
      (clipBytes label 63, cleaned (textAt (wins.getD rep .null) "label") 64)
    else
      let label := cleaned (textAt item "label") 64
      (label, label)
  let pct := wholeAt item "used"
  let reset := (wholeAt item "resets_ms").getD 0
  { kind := .win, label, pct,
    num := match pct with | some u => min u.toNat 100 | none => 0
    den := 100
    value := match pct with | some u => clipBytes s!"{u}%" 23 | none => "?"
    right := if reset > 0 then formatLeft (reset - now) else ""
    series := seriesAt history id key }

def accountRows (history : Array Series) (m : Model) (b : Box) (a : Json) (now : Int) (expanded grouped : Bool) :
    Model × Box × String := Id.run do
  let id := cleaned (textAt a "id") 96
  let status := textAt a "status"
  let age := ageOf a now
  let mut m := m
  let mut b := b
  let mut info := ""
  if status != "ok" then
    let err := status == "error"
    let message := cleaned (textAt a "error") 200
    let text := clipBytes (if message != "" then message else if err then "quota request failed" else "quota not reported") 199
    m := addRow m { kind := .text, text := if grouped then joinInfo text 199 age else text, err }
    if !grouped then b := { b with err }
    if err then info := joinInfo info 111 "error"
    return (m, b, joinInfo info 111 age)
  let r0 := m.rows.size
  let note := cleaned (textAt a "note") 128
  let money := moneyNote note
  info := joinInfo info 111 (cleaned (textAt a "plan") 200)
  if money.isNone then info := joinInfo info 111 note
  info := joinInfo info 111 age
  let wins := (arrayAt a "windows").toArray
  for w in [0:wins.size] do
    if !poolHead wins w then
      b := { b with collapsible := true }
      if !expanded then continue
    if m.rows.size ≥ 512 then break
    m := addRow m (windowRow history id wins w (!expanded) now)
  let bal := micro? (textAt a "balance")
  let total := micro? (textAt a "total_used")
  if bal.isSome || total.isSome then
    let (num, den) := match bal, total with
      | some v, some t => if v + t > 0 then (v, v + t) else (1, 1)
      | some _, none => (1, 1)
      | none, _ => (0, 1)
    let value := (bal.map fun v => clipBytes (amount v "" "") 23).getD "?"
    let right := (total.map fun t => clipBytes (amount t "" "" ++ " used") 39).getD ""
    m := addRow m { kind := .bal, label := "balance", value, right, num, den, series := seriesAt history id "$balance" }
  if let some found := money then
    let remaining := found.limit - found.used
    let shown := clipBytes (amount remaining found.cur found.unit) 23
    let ofTotal := clipBytes ("of " ++ amount found.limit found.cur found.unit) 39
    let index := seriesAt history id "$left"
    m := addRow m
      { kind := .bal, label := "left", value := shown, right := ofTotal, num := remaining, den := found.limit, series := index }
  if m.rows.size == r0 then m := addRow m { kind := .text, text := "no windows reported" }
  return (m, b, info)

def collapseSubs (m : Model) (b : Box) : Model × Box := Id.run do
  let mut common : Option String := none
  for k in [b.r0:m.rows.size] do
    let r := m.rows[k]!
    if r.kind == .text then continue
    match common with
    | none => common := some r.sub
    | some c => if c != r.sub then return (m, b)
  let some shared := common | return (m, b)
  let mut rows := m.rows
  for k in [b.r0:m.rows.size] do
    rows := rows.set! k { rows[k]! with sub := "" }
  return ({ m with rows }, { b with info := clipBytes shared 111 })

def fnv (s : String) : Nat :=
  (s.toUTF8.toList.foldl (fun (h : Nat) c => ((h ^^^ c.toNat) * 16777619) % 4294967296) 2166136261)

def hues : List Nat := [0x6f8fbf, 0x78a074, 0xa784a0, 0x5fa39b, 0xa8925f, 0x8a8fb8]

def fg (rgb : Nat) : Nat := rgb + 0x1000000
def dimmed : Nat := 0x2000000
def faint : Nat := fg 0x808080 + dimmed
def hotColor : Nat := fg 0x5f9fc8
def errColor : Nat := fg 0xc76060

def buildModel (history : Array Series) (resp : Json) (now : Int) (expanded : Bool) : Model := Id.run do
  let accounts := arrayAt resp "accounts"
  let holds := arrayAt resp "holds"
  let mut m : Model := {}
  for provider in providersOf accounts do
    if m.boxes.size ≥ 64 then break
    let group := accounts.filter (textAt · "provider" == provider)
    let grouped := group.length > 1
    let head := group.head?.getD .null
    let prov := cleaned provider 48
    let name := cleaned (textAt head "name") 48
    let title := if grouped then prov
      else if name == "" || prov == name then (if prov != "" then prov else name)
      else s!"{prov} · {name}"
    let panel := match m.panels.idxOf? prov with
      | some i => i
      | none => min m.panels.length 3
    if !m.panels.contains prov && m.panels.length < 4 then m := { m with panels := m.panels ++ [prov] }
    let mut b : Box := { title := clipBytes title 111, panel, hue := fg (hues.getD (fnv prov % 6) 0), r0 := m.rows.size }
    for a in group do
      let r0 := m.rows.size
      if textAt a "stopped" != "" then
        m := addRow m { kind := .text, text := cleaned (textAt a "stopped") 200, err := true }
      let (next, box, info) := accountRows history m b a now expanded grouped
      m := next
      b := box
      for h in holds do
        if let some d := holdDetail h a now then
          m := addRow m { kind := .text, text := clipBytes s!"{d.model} · {d.reason} {d.left}" 199 }
      if !grouped then
        b := { b with info := info }
        continue
      let account := cleaned (textAt a "name") 64
      let mut rows := m.rows
      for k in [r0:rows.size] do
        let r := rows[k]!
        rows := rows.set! k { r with sub := if r.kind != .text then r.label else r.sub,
                                     label := if k == r0 then account else "" }
      if rows.size > r0 then rows := rows.set! r0 { rows[r0]! with note := info }
      m := { m with rows }
    if grouped then
      let (next, box) := collapseSubs m b
      m := next
      b := box
    m := { m with boxes := m.boxes.push { b with rn := m.rows.size - b.r0 } }
  return m

structure Cell where
  cp : Nat := 32
  fg : Nat := 0
  bold : Bool := false
deriving BEq, Inhabited

structure Grid where
  w : Int
  h : Int
  cells : Array Cell
  color : Bool

abbrev Draw := StateM Grid

def putCp (x y : Int) (cp color : Nat) (bold : Bool := false) : Draw Unit := modify fun g =>
  if x < 0 || y < 0 || x ≥ g.w || y ≥ g.h then g
  else { g with cells := g.cells.set! (y * g.w + x).toNat { cp, fg := color, bold } }

def narrowCp (cp : Nat) : Nat :=
  let ok : List (Nat × Nat) := [(0x20, 0x7e), (0xa0, 0xac), (0xae, 0x2ff), (0x370, 0x482), (0x48a, 0x52f),
    (0x2010, 0x2027), (0x2030, 0x205e), (0x2070, 0x209c), (0x20a0, 0x20c0), (0x2190, 0x21ff), (0x2500, 0x25fc),
    (0x2800, 0x28ff)]
  if ok.any fun (a, b) => a ≤ cp && cp ≤ b then cp else 63

def ulen (s : String) : Int := Int.ofNat s.length

def putStr (x y : Int) (s : String) (maxw : Int) (color : Nat) (bold : Bool := false) : Draw Int := do
  if maxw ≤ 0 then return 0
  let len := ulen s
  let lim := if len > maxw then maxw - 1 else len
  let mut i : Int := 0
  for c in s.toList.take lim.toNat do
    putCp (x + i) y (narrowCp c.toNat) color bold
    i := i + 1
  if len > maxw then
    putCp (x + i) y 0x2026 color bold
    i := i + 1
  return i

def text_ (x y : Int) (s : String) (maxw : Int) (color : Nat) (bold : Bool := false) : Draw Unit := do
  let _ ← putStr x y s maxw color bold

def putRight (x y : Int) (s : String) (w : Int) (color : Nat) (bold : Bool := false) : Draw Unit :=
  text_ (x + w - min (ulen s) w) y s w color bold

def hline (x y n : Int) (cp color : Nat) : Draw Unit := do
  for i in [0:n.toNat] do putCp (x + Int.ofNat i) y cp color

def levelOf (v top_ : Int) (top : Int) : Int :=
  if top_ ≤ 0 then 1 else 1 + (min v top_ * (top - 1) + top_ / 2) / top_

def clampInt (v lo hi : Int) : Int := if v < lo then lo else if v > hi then hi else v

def mix (a b : Nat) (num den : Nat) : Nat :=
  [16, 8, 0].foldl (init := 0) fun out shift =>
    let ca := Int.ofNat ((a >>> shift) % 256)
    let cb := Int.ofNat ((b >>> shift) % 256)
    let v := (2 * ca * Int.ofNat den + 2 * (cb - ca) * Int.ofNat num + Int.ofNat den) / (2 * Int.ofNat den)
    out + (v.toNat <<< shift)

def gradient (num den : Nat) : Nat :=
  let num := min num den
  if 5 * num < 3 * den then fg (mix 0x5f9f62 0xb59a3c (5 * num) (3 * den))
  else fg (mix 0xb59a3c 0xc76060 (5 * num - 3 * den) (2 * den))

def spark (x y w g : Int) (s : Series) (pct : Bool) (hue : Nat) : Draw Unit := do
  if w ≤ 0 || g ≤ 0 then return
  let left : List Nat := [0, 0x40, 0x44, 0x46, 0x47]
  let right : List Nat := [0, 0x80, 0xa0, 0xb0, 0xb8]
  let n := Int.ofNat s.values.size
  let at_ (i : Int) : Int := s.values.getD i.toNat 0
  let slots := w * 2
  let most : Int := if pct then 100 else
    (s.values.toList.drop (n - slots).toNat).foldl max 0
  let top := 4 * g
  for c in [0:w.toNat] do
    let c := Int.ofNat c
    let ia := n - slots + c * 2
    let ib := ia + 1
    let la := if ia ≥ 0 then levelOf (at_ ia) most top else 0
    let lb := if ib ≥ 0 then levelOf (at_ ib) most top else 0
    if la == 0 && lb == 0 then continue
    let high := if ib ≥ 0 then at_ ib else 0
    let high := if ia ≥ 0 && at_ ia > high then at_ ia else high
    for r in [0:g.toNat] do
      let r := Int.ofNat r
      let low := 4 * (g - 1 - r)
      let da := clampInt (la - low) 0 4
      let db := clampInt (lb - low) 0 4
      if da == 0 && db == 0 then continue
      let color := if !pct then hue else if g == 1 then gradient high.toNat 100
        else gradient (2 * (g - r) - 1).toNat (2 * g).toNat
      putCp (x + c) (y + r) (0x2800 + left.getD da.toNat 0 + right.getD db.toNat 0) color

def meter (x y w : Int) (num den : Nat) (pct : Bool) (hue : Nat) : Draw Unit := do
  let fill := Int.ofNat ((2 * num * w.toNat + den) / (2 * den))
  let fill := if num > 0 && fill == 0 then 1 else fill
  let color := (← get).color
  for i in [0:w.toNat] do
    if Int.ofNat i < fill then putCp (x + Int.ofNat i) y 0x25a0 (if pct then gradient (2 * i + 1) (2 * w.toNat) else hue)
    else putCp (x + Int.ofNat i) y (if color then 0x25a0 else 0xb7) faint

def frame (x y w h : Int) (color : Nat) (jtop jbot : Bool) : Draw Unit := do
  putCp x y (if jtop then 0x251c else 0x256d) color
  hline (x + 1) y (w - 2) 0x2500 color
  putCp (x + w - 1) y (if jtop then 0x2524 else 0x256e) color
  let inner := if jbot then h else h - 1
  for r in [1:inner.toNat] do
    let r := Int.ofNat r
    putCp x (y + r) 0x2502 color
    putCp (x + w - 1) (y + r) 0x2502 color
    hline (x + 1) (y + r) (w - 2) 32 0
  if !jbot then
    putCp x (y + h - 1) 0x2570 color
    hline (x + 1) (y + h - 1) (w - 2) 0x2500 color
    putCp (x + w - 1) (y + h - 1) 0x256f color

def tag (x y maxw : Int) (hot label : String) (color textColor : Nat) : Draw Unit := do
  if 2 + ulen hot + ulen label > maxw then return
  putCp x y 0x2510 color
  let k := 1 + (← putStr (x + 1) y hot maxw hotColor true)
  let k := k + (← putStr (x + k) y label (maxw - k - 1) textColor (textColor == 0))
  putCp (x + k) y 0x250c color

def rowLines (r : Row) (g : Int) : Int := if r.kind == .text then 1 else g

def boxRows (m : Model) (b : Box) : List Row := (m.rows.extract b.r0 (b.r0 + b.rn)).toList

def boxLines (m : Model) (b : Box) (g : Int) : Int := (boxRows m b).foldl (fun n r => n + rowLines r g) 0

structure Widths where
  lw : Int := 0
  uw : Int := 0
  vw : Int := 4
  rw : Int := 0

def scanWidths (m : Model) (b : Box) (w : Widths) : Widths :=
  (boxRows m b).foldl (init := w) fun w r =>
    let w := { w with lw := max w.lw (ulen r.label) }
    if r.kind == .text then w
    else { w with uw := max w.uw (ulen r.sub), vw := max w.vw (ulen r.value), rw := max w.rw (ulen r.right) }

structure Metrics where
  lw : Int
  uw : Int
  vw : Int
  rw : Int
  mw : Int
  sw : Int

def metrics (w g : Int) (need : Widths) : Metrics := Id.run do
  let iw := w - 4
  let mut lw := need.lw
  let mut uw := need.uw
  let mut vw := max need.vw 4
  let mut rw := need.rw
  if vw > iw / 4 && vw > 4 then vw := if iw / 4 > 4 then iw / 4 else 4
  if rw > iw / 3 then rw := iw / 3
  if g > 1 then rw := 0
  let mut lcap := if iw / 3 > 6 then iw / 3 else 6
  if lcap > 28 then lcap := 28
  if lw > lcap then lw := lcap
  if uw > lcap / 2 + 6 then uw := lcap / 2 + 6
  let mut rest := iw - lw - 1 - (if uw != 0 then uw + 1 else 0) - vw - (if rw != 0 then rw + 1 else 0) - 1
  if rest < 6 && rw != 0 then
    rest := rest + (rw + 1)
    rw := 0
  if rest < 6 && uw > 3 then
    let cut := clampInt (6 - rest) 0 (uw - 3)
    uw := uw - cut
    rest := rest + cut
  if rest < 6 then
    let was := lw
    lw := lw - (6 - rest)
    if lw < 3 then lw := 3
    rest := rest + (was - lw)
  if rest < 1 then rest := 1
  let mut sw : Int := 0
  let mut mw := rest
  if rest ≥ 12 then
    sw := clampInt (rest * 2 / 5) 4 120
    mw := rest - sw - 1
    if mw > 52 then
      let mut add := mw - 52
      if sw + add > 120 then add := 120 - sw
      sw := sw + add
      mw := rest - sw - 1
  return { lw, uw, vw, rw, mw, sw }

def superscripts : List String := ["¹", "²", "³", "⁴"]

def drawBox (history : Array Series) (m : Model) (b : Box) (expanded : Bool) (g : Int) (shared : Option Metrics) :
    Draw Unit := do
  let x0 := b.x
  let y0 := b.y
  let w := b.w
  let h := b.h
  frame x0 y0 w h b.hue b.joinedTop b.joinedBottom
  let sup := superscripts.getD b.panel ""
  let suplen := ulen sup
  let room := w - 4
  let tl := ulen b.title
  let il := if b.info != "" then ulen b.info + 2 else 0
  let il := if il != 0 && 2 + suplen + tl + 1 + il > room then 0 else il
  let elabel := if expanded then " collapse" else " expand"
  let el := if b.collapsible && b.joinedBottom then 3 + ulen elabel else 0
  let el := if el != 0 && 2 + suplen + tl + 1 + il + (if il != 0 then 1 else 0) + el > room then 0 else el
  let rused := il + (if il != 0 && el != 0 then 1 else 0) + el
  let maxt := (if rused != 0 then room - rused - 1 else room) - 2 - suplen
  if maxt ≥ 3 then
    putCp (x0 + 2) y0 0x2510 b.hue
    let k := 1 + (← putStr (x0 + 3) y0 sup 4 hotColor true)
    let k := k + (← putStr (x0 + 2 + k) y0 b.title maxt 0 true)
    putCp (x0 + 2 + k) y0 0x250c b.hue
  if il != 0 then tag (x0 + w - 2 - il) y0 il "" b.info b.hue (if b.err then errColor else dimmed)
  if el != 0 then tag (x0 + w - 2 - rused) y0 el "e" elabel b.hue dimmed
  let iw := w - 4
  let ix := x0 + 2
  let mt := shared.getD (metrics w g (scanWidths m b {}))
  let { lw, uw, vw, rw, mw, sw } := mt
  let tall := g > 1
  let inner := h - (if b.joinedBottom then 1 else 2)
  let bottom := y0 + 1 + inner
  let cut := !tall && inner < Int.ofNat b.rn
  let shown := if cut then inner - 1 else Int.ofNat b.rn
  let mut y := y0 + 1
  for r in (boxRows m b).take shown.toNat do
    let rl := rowLines r g
    if y + rl > bottom then break
    if r.kind == .text then
      let tx := if r.label != "" then lw + 1 else 0
      if tx != 0 then text_ ix y r.label lw 0
      text_ (ix + tx) y r.text (iw - tx) (if r.err then errColor else dimmed)
      y := y + 1
      continue
    let pct := r.kind != .bal
    text_ ix y r.label lw 0
    if tall && r.note != "" then text_ ix (y + 1) r.note lw dimmed
    let mut x := ix + lw + 1
    if uw != 0 then
      text_ x y r.sub uw 0
      x := x + uw + 1
    meter x y mw r.num r.den pct b.hue
    let vfg := if pct && r.pct.isSome then gradient r.num r.den else if pct then dimmed else 0
    putRight (x + mw + 1) y r.value vw vfg (r.pct.any (· ≥ 90))
    if sw != 0 then
      if let some i := r.series then
        if let some s := history[i]? then spark (x + mw + 1 + vw + 1) y sw rl s pct b.hue
    if tall && r.right != "" then
      let t := clipBytes ((if r.kind == .win then "resets in " else "") ++ r.right) 63
      text_ x (y + 1) t (mw + 1 + vw) dimmed
    if rw != 0 then putRight (ix + iw - rw) y r.right rw dimmed
    y := y + rl
  if cut && inner ≥ 1 then text_ ix (bottom - 1) s!"+{Int.ofNat b.rn - shown} more" iw dimmed
  if b.collapsible && !b.joinedBottom then tag (x0 + 2) (y0 + h - 1) (w - 4) "e" elabel b.hue dimmed

def partitionColumns (hs : Array Int) (k : Nat) : Int × Array Nat := Id.run do
  let n := hs.size
  let pre := hs.foldl (fun (p : Array Int) v => p.push (p.back! + v)) #[0]
  let mut best : Array (Array Int) := #[pre]
  let mut from_ : Array (Array Nat) := #[Array.replicate (n + 1) 0]
  for _ in [1:k] do
    let prev := best.back!
    let mut row := prev
    let mut back := (List.range (n + 1)).toArray
    for i in [0:n + 1] do
      for p in [0:i] do
        let c := max (prev[p]!) (pre[i]! - pre[p]!)
        if c < row[i]! then
          row := row.set! i c
          back := back.set! i p
    best := best.push row
    from_ := from_.push back
  let mut cut := Array.replicate (k + 1) 0
  cut := cut.set! k n
  let mut i := n
  for s in [0:k] do
    let j := k - s
    let p := if j == 1 then 0 else (from_[j - 1]!)[i]!
    cut := cut.set! (j - 1) p
    i := p
  return ((best[k - 1]!)[n]!, cut)

structure Placed where
  model : Model
  scroll : Int
  g : Int := 1
  k : Nat := 1
  dropped : Nat := 0

def hiddenPanel (hidden panel : Nat) : Bool := (hidden >>> panel) % 2 == 1

def layout (m : Model) (width height : Int) (hidden : Nat) (cols : Bool) (scroll : Int) : Placed := Id.run do
  let mut boxes := m.boxes.map fun b =>
    { b with shown := false, joinedTop := false, joinedBottom := false, col := 0, vis := Int.ofNat b.rn }
  let idx : Array Nat := ((List.range boxes.size).filter fun i => !hiddenPanel hidden (boxes[i]!).panel).toArray
  let n := idx.size
  if n == 0 then return { model := { m with boxes }, scroll := 0 }
  let mut hs : Array Int := idx.map fun i => Int.ofNat (boxes[i]!).rn + 2
  let ah := height - 1
  let mut k : Nat := 1
  if cols then
    let many := Int.ofNat n
    let maxk := (clampInt (width / 34) 1 many).toNat
    let wantk := max ((width + 109) / 110) 2
    k := (clampInt wantk 1 (Int.ofNat maxk)).toNat
    for _ in [0:n] do
      if (partitionColumns hs k).1 > ah && k < maxk then k := k + 1 else break
    let tightk := (clampInt (width / 28) 1 many).toNat
    for _ in [0:n] do
      if (partitionColumns hs k).1 > ah && k < tightk then k := k + 1 else break
  let mut g : Int := 1
  for t in [4, 3, 2] do
    let ht := idx.map fun i => boxLines m (boxes[i]!) t + 2
    if (partitionColumns ht k).1 ≤ ah then
      g := t
      hs := ht
      break
  let cut := (partitionColumns hs k).2
  let mut scroll := if k > 1 then 0 else scroll
  let mut off : Int := 0
  for c in [0:k] do
    let cw := width / Int.ofNat k + (if Int.ofNat c < width % Int.ofNat k then 1 else 0)
    let a := cut[c]!
    let bend := cut[c + 1]!
    if bend ≤ a then
      off := off + cw
      continue
    let cn := bend - a
    let mut total : Int := (List.range cn).foldl (fun s j => s + hs[a + j]!) 0
    let compact := g == 1 && cn > 1 && total > ah
    if compact then
      total := 1
      for j in [a:bend] do
        hs := hs.set! j ((boxes[idx[j]!]!).vis + 1)
        total := total + hs[j]!
      hs := hs.set! (bend - 1) (hs[bend - 1]! + 1)
    for _ in [0:600] do
      if !(g == 1 && total > ah) then break
      let mut big : Option Nat := none
      for j in [a:bend] do
        let vis := (boxes[idx[j]!]!).vis
        if vis > 2 && big.all (fun i => vis > (boxes[idx[i]!]!).vis) then big := some j
      let some tallest := big | break
      let b := boxes[idx[tallest]!]!
      boxes := boxes.set! (idx[tallest]!) { b with vis := b.vis - 1 }
      hs := hs.set! tallest (hs[tallest]! - 1)
      total := total - 1
    let mut start := a
    if k == 1 then
      if total ≤ ah then scroll := 0
      else
        let mut maxsc : Int := 0
        let mut tail : Int := 0
        for s in [0:cn] do
          let j := bend - 1 - s
          let need := if compact then (boxes[idx[j]!]!).vis + (if j == bend - 1 then 2 else 1) else hs[j]!
          if tail + need > ah then
            maxsc := Int.ofNat (j + 1 - a)
            break
          tail := tail + need
        if maxsc > Int.ofNat cn - 1 then maxsc := Int.ofNat cn - 1
        scroll := clampInt scroll 0 maxsc
        start := a + scroll.toNat
    let mut y : Int := 1
    let mut first : Option Nat := none
    let mut last : Nat := 0
    for j in [start:bend] do
      let b := boxes[idx[j]!]!
      let bh := if compact then b.vis + 1 else hs[j]!
      let needEnd := if compact then bh + 1 else bh
      if y + needEnd > height then break
      boxes := boxes.set! (idx[j]!) { b with x := off, w := cw, y, h := bh, col := c, shown := true }
      if first.isNone then first := some j
      last := j
      y := y + bh
    if compact then
      if let some top := first then
        for j in [top:last + 1] do
          let b := boxes[idx[j]!]!
          boxes := boxes.set! (idx[j]!) { b with joinedTop := j > top, joinedBottom := j < last }
        let b := boxes[idx[last]!]!
        boxes := boxes.set! (idx[last]!) { b with h := b.h + 1 }
    off := off + cw
  let dropped := (idx.filter fun i => !(boxes[i]!).shown).size
  return { model := { m with boxes }, scroll, g, k, dropped }

def refreshSteps : List Nat := [10, 15, 30, 60, 120, 300, 600]

structure Ui where
  resp : Option Json := none
  err : String := ""
  child : Option (Running × UInt32) := none
  nextFetch : Nat := 0
  lastDone : Nat := 0
  step : Nat := 3
  hidden : Nat := 0
  expanded : Bool := false
  cols : Bool := false
  scroll : Int := 0
  help : Bool := false
  cache : Fields := []
  history : Array Series := #[]

def drawCenter (y : Int) (s : String) (color : Nat) : Draw Unit := do
  let w := (← get).w
  let l := ulen s
  text_ (if l < w then (w - l) / 2 else 0) y s w color

def hotWord (x y : Int) (hot rest : String) : Draw Int := do
  let k ← putStr x y hot 8 hotColor true
  return k + (← putStr (x + k) y rest 40 dimmed)

def drawHeader (u : Ui) (panels : Nat) (dropped : Nat) (colsActive : Bool) (clock : String) : Draw Unit := do
  let width := (← get).w
  let cl := ulen clock
  let cx := (width - cl) / 2
  let secs := refreshSteps.getD u.step 60
  let iv := if secs < 120 then s!" {secs}s " else s!" {secs / 60}m "
  let rw := 1 + ulen iv + 1 + 2 + 7 + 2 + 4 + 1
  let vw := rw + 6
  let rroom := width - (cx + cl) - 2
  if rroom ≥ rw then
    let mut x := width - 1
    if rroom ≥ vw then
      x := x - (vw - 1)
      x := x + (← hotWord x 0 "v" "iew")
      x := x + 2
    else x := x - (rw - 1)
    x := x + (← hotWord x 0 "r" "efresh")
    x := x + 2
    x := x + (← putStr x 0 "-" 1 hotColor true)
    x := x + (← putStr x 0 iv 8 0)
    x := x + (← putStr x 0 "+" 1 hotColor true)
    x := x + 2
    let _ ← hotWord x 0 "h" "elp"
  else if rroom ≥ 6 then
    let _ ← hotWord (width - 5) 0 "h" "elp"
  text_ cx 0 clock cl 0 true
  let lx := 1 + (← putStr 1 0 "atop" 4 0 true) + 2
  let mut lx := lx
  let mut lroom := cx - lx - 1
  let (st, sfg) := if u.err != "" then (u.err, errColor)
    else if u.child.isSome then ("fetching…", dimmed) else ("", dimmed)
  if colsActive && lroom ≥ 6 then
    let k ← putStr lx 0 "cols" lroom dimmed
    lx := lx + k + 2
    lroom := lroom - (k + 2)
  let hid := String.join ((List.range panels).filterMap fun p =>
    if hiddenPanel u.hidden p then some (superscripts.getD p "") else none)
  if hid != "" && lroom > 10 then
    let k ← putStr lx 0 "hidden " lroom dimmed
    let k := k + (← putStr (lx + k) 0 hid (lroom - k) hotColor true)
    lx := lx + k + 2
    lroom := lroom - (k + 2)
  if dropped > 0 && lroom > 12 then
    let k ← putStr lx 0 s!"+{dropped} off-screen" lroom dimmed
    lx := lx + k + 2
    lroom := lroom - (k + 2)
  if st != "" && lroom > 3 then text_ lx 0 st lroom sfg

def helpKeys : List (String × String) :=
  [("q", "quit"), ("r", "refresh now (daemon still rate-limits)"), ("v", "toggle vertical / columns layout"),
   ("1-4", "show or hide a panel"), ("e", "expand or collapse shared quota pools"), ("+ -", "refresh interval"),
   ("j k", "scroll when boxes overflow"), ("h", "close help")]

def drawHelp : Draw Unit := do
  let width := (← get).w
  let height := (← get).h
  let n := Int.ofNat helpKeys.length
  let w := if 50 < width - 2 then 50 else width - 2
  let h := if n + 4 > height - 1 then height - 1 else n + 4
  let x := (width - w) / 2
  let y := 1 + (height - 1 - h) / 2
  frame x y w h hotColor false false
  tag (x + 2) y (w - 4) "" "help" hotColor 0
  for ((key, what), i) in helpKeys.zipIdx do
    let i := Int.ofNat i
    if 2 + i < h - 1 then
      text_ (x + 3) (y + 2 + i) key 5 hotColor true
      text_ (x + 9) (y + 2 + i) what (w - 11) 0

def drawScreen (u : Ui) (now : Int) (clock : String) : Draw Int := do
  let width := (← get).w
  let height := (← get).h
  modify fun g => { g with cells := Array.replicate g.cells.size {} }
  if width < 30 || height < 8 then
    drawCenter (height / 2) s!"terminal {width}x{height} too small" errColor
    if height / 2 + 1 < height then drawCenter (height / 2 + 1) "need 30x8" dimmed
    return u.scroll
  let mut scroll := u.scroll
  let mut dropped := 0
  let mut k := 1
  let mut panels := 0
  match u.resp with
  | some resp =>
    let built := buildModel u.history resp now u.expanded
    panels := built.panels.length
    let placed := layout built width height u.hidden u.cols u.scroll
    scroll := placed.scroll
    dropped := placed.dropped
    k := placed.k
    let m := placed.model
    let shared : List (Option Metrics) := (List.range k).map fun c =>
      let mine := m.boxes.toList.filter fun b =>
        if k == 1 then !hiddenPanel u.hidden b.panel else b.shown && b.col == c
      let cw := if mine.isEmpty then 0 else if k == 1 then width else (mine.getLast?.map (·.w)).getD 0
      let need := mine.foldl (fun w b => scanWidths m b w) {}
      if cw ≥ 64 then some (metrics cw placed.g need) else none
    for b in m.boxes do
      if b.shown then drawBox u.history m b u.expanded placed.g (shared.getD b.col none)
    if m.boxes.isEmpty then drawCenter (height / 2) "no accounts" dimmed
    else if u.hidden != 0 && dropped == 0 && !m.boxes.any (·.shown) then
      drawCenter (height / 2) "all panels hidden" dimmed
  | none =>
    drawCenter (height / 2) (if u.err != "" then u.err else "fetching quota…") (if u.err != "" then errColor else dimmed)
  drawHeader u panels dropped (k > 1) clock
  if u.help then drawHelp
  return scroll

def to256 (rgb : Nat) : Nat :=
  let r := rgb / 65536 % 256
  let g := rgb / 256 % 256
  let b := rgb % 256
  if max r (max g b) - min r (min g b) < 12 then
    let gray := (r + g + b) / 3
    if gray < 8 then 16 else if gray > 238 then 231 else 232 + (gray - 8) / 10
  else
    let level (v : Nat) : Nat := if v < 48 then 0 else if v < 115 then 1 else (v - 35) / 40
    16 + 36 * level r + 6 * level g + level b

def sgr (color truecolor : Bool) (value : Nat) (bold : Bool) : String :=
  let rgb := value % 16777216
  let coloured := value / 16777216 % 2 == 1
  let dim := value / 33554432 % 2 == 1
  let dim := dim || (!color && coloured && !bold &&
    ((rgb / 65536 % 256) * 3 + (rgb / 256 % 256) * 6 + rgb % 256) / 10 < 170)
  let paint := if color && coloured then
      if truecolor then s!";38;2;{rgb / 65536 % 256};{rgb / 256 % 256};{rgb % 256}" else s!";38;5;{to256 rgb}"
    else ""
  "\x1b[0" ++ (if bold then ";1" else "") ++ (if dim then ";2" else "") ++ paint ++ "m"

def changes (color truecolor full : Bool) (w : Nat) (back front : Array Cell) : ByteArray := Id.run do
  let mut out : ByteArray := if full then "\x1b[0m\x1b[H\x1b[2J".toUTF8 else .empty
  let mut at_ : Option Nat := none
  let mut style : Option (Nat × Bool) := none
  for i in [0:back.size] do
    let cell := back[i]!
    if !full && front[i]? == some cell then continue
    if full && cell == {} then continue
    if at_ != some i || i % w == 0 then out := out ++ s!"\x1b[{i / w + 1};{i % w + 1}H".toUTF8
    if style != some (cell.fg, cell.bold) then
      out := out ++ (sgr color truecolor cell.fg cell.bold).toUTF8
      style := some (cell.fg, cell.bold)
    out := out ++ (Char.ofNat cell.cp).toString.toUTF8
    at_ := some (i + 1)
  if style.isSome then out := out ++ "\x1b[0m".toUTF8
  return out

def zoneShift : IO (Int → Int) := do
  let tz ← IO.getEnv "TZ"
  let zone := match tz with
    | none => "/etc/localtime"
    | some s => if s.startsWith ":" then (s.drop 1).toString else s
  let folder := (← IO.getEnv "TZDIR").getD "/usr/share/zoneinfo"
  let path := if zone.startsWith "/" then zone else s!"{folder}/{zone}"
  let file ← if zone.isEmpty then pure ByteArray.empty else try IO.FS.readBinFile path catch _ => pure ByteArray.empty
  return (Files.Zone.shiftIn file).getD fun t => (Files.Zone.shiftBy zone.toList t).getD 0

def clockText (shift : Int → Int) (ms : Int) : String :=
  let t := ms / 1000
  let second := (t + shift t) % 86400
  s!"{twoWide (second / 3600)}:{twoWide (second % 3600 / 60)}:{twoWide (second % 60)}"

def terminalSize : IO (Int × Int) := Sys.withPage fun page => do
  if Sys.failed (← Sys.call 16 1 0x5413 page) then return (80, 24)
  let got ← Sys.peek page 8
  let rows := Sys.readLe got 0 2
  let cols := Sys.readLe got 2 2
  if rows == 0 || cols == 0 then return (80, 24)
  return (Int.ofNat (min cols 4096), Int.ofNat (min rows 2048))

def quietInput : IO (Option ByteArray) := Sys.withPage fun page => do
  if Sys.failed (← Sys.call 16 0 0x5401 page) then return none
  let saved ← Sys.peek page 36
  let raw := patched saved 12 (UInt8.ofNat ((saved.get! 12).toNat &&& 0xF5))
  let raw := patched (patched raw 22 0) 23 0
  Sys.setTermios 0 raw
  return some saved

def screenOn : String := "\x1b[?1049h\x1b[?25l\x1b[?7l"
def screenOff : String := "\x1b[0m\x1b[?7h\x1b[?25h\x1b[?1049l"

def emit (s : String) : IO Unit := do
  let _ ← Sys.writeAll 1 s.toUTF8

def failedReply (why : String) : Json := .obj [("ok", enc false), ("error", .str why)]

def marked (credentials : List Json) (account : Json) : Json :=
  match credentials.find? fun c => textAt c "stopped" != "" && textAt c "id" == textAt account "id", account with
  | some c, .obj fields => .obj (put fields "stopped" (enc (textAt c "stopped")))
  | _, _ => account

def merged (resp status : Json) : Json :=
  match resp with
  | .obj fields =>
    let fields := match status.get? "holds" with
      | some (.arr holds) => put fields "holds" (.arr holds)
      | _ => fields
    let accounts := (arrayAt resp "accounts").map (marked (arrayAt status "credentials"))
    .obj (put fields "accounts" (.arr accounts))
  | _ => resp

def fetchQuota (o : Options) (cached : Fields) : IO Json := do
  try
    let resp := Json.obj (← ask o (wire "quota" []) 45000 cached)
    if !resp.getBool "ok" then return resp
    let status ← try (some <$> ask o (wire "status" []) 1000) catch _ => pure none
    return merged resp (Json.obj (status.getD []))
  catch e => return failedReply (toString e)

def fetchWorker (o : Options) : IO Unit := do
  let cached := fieldsOf (Json.readBytes (← Disk.readAll 0 .empty))
  echo (← fetchQuota o cached)

def atopOnce (o : Options) (json : Bool) (now : Int) : IO UInt32 := do
  let resp ← fetchQuota o []
  let good := resp.getBool "ok"
  if json then echo resp
  else if good then emit (renderTable resp now)
  else complainAtop (if resp.getStr "error" == "" then "quota request failed" else resp.getStr "error")
  return if good then 0 else 1
where
  complainAtop (why : String) : IO Unit := do (← IO.getStderr).putStrLn s!"atop: {why}"

def startFetch (o : Options) (u : Ui) : IO Ui := do
  try
    let flags := if o.direct then ["--direct"] else []
    let args := (["--socket", o.socket, "--state-dir", o.dir] ++ flags ++ ["__fetch"]).toArray
    let child ← spawnSelf args ((Json.obj u.cache).text true).toUTF8
    return { u with child := some child }
  catch e =>
    return { u with err := clipBytes (toString e) 255, nextFetch := (← IO.monoMsNow) + 5000 }

def finishFetch (u : Ui) (child : Running × UInt32) (now : Int) : IO Ui := do
  let out ← collectOutput child
  let resp := Json.readBytes (utf8Lenient out).toUTF8
  let done ← IO.monoMsNow
  let u := { u with child := none, lastDone := done, nextFetch := done + refreshSteps.getD u.step 60 * 1000 }
  match resp with
  | none => return { u with err := "quota response unreadable" }
  | some r =>
    if r.getBool "ok" then
      let history ← recordHistory r now
      return { u with resp := some r, err := "", cache := absorb u.cache r, history }
    else
      let why := r.getStr "error"
      return { u with err := cleaned (if why == "" then "quota request failed" else why) 256 }

def escapePending (b : ByteArray) : Bool :=
  let bytes := b.toList.reverse
  match bytes.findIdx? (· == 27) with
  | none => false
  | some 0 => true
  | some k =>
    let after := (bytes.take k).reverse
    match after with
    | intro :: rest => (intro == 91 || intro == 79) && !rest.any fun c => 0x40 ≤ c && c ≤ 0x7e
    | [] => true

def pressed (u : Ui) (c : UInt8) : Ui :=
  let key := Char.ofNat c.toNat
  if key == 'r' || key == 'R' then (if u.child.isNone then { u with nextFetch := 0 } else u)
  else if key == 'v' || key == 'V' then { u with cols := !u.cols, scroll := 0 }
  else if key == 'j' || key == 'J' then { u with scroll := u.scroll + 1 }
  else if key == 'k' || key == 'K' then (if u.scroll > 0 then { u with scroll := u.scroll - 1 } else u)
  else if '1' ≤ key && key ≤ '4' then { u with hidden := u.hidden ^^^ (1 <<< (key.toNat - 49)) }
  else if key == 'h' || key == 'H' || key == '?' then { u with help := !u.help }
  else if key == 'e' || key == 'E' then { u with expanded := !u.expanded }
  else if key == '+' || key == '=' || key == '-' || key == '_' then
    let up := key == '+' || key == '='
    let step := if up then min (u.step + 1) (refreshSteps.length - 1) else u.step - 1
    let next := if u.child.isNone && u.lastDone != 0 then u.lastDone + refreshSteps.getD step 60 * 1000 else u.nextFetch
    { u with step, nextFetch := next }
  else u

partial def handleKeys (u : Ui) : List UInt8 → Ui × Bool
  | [] => (u, false)
  | 27 :: rest =>
    match rest with
    | intro :: more =>
      if intro == 91 || intro == 79 then
        let parameters := more.takeWhile fun c => !(0x40 ≤ c && c ≤ 0x7e)
        match more.drop parameters.length with
        | final :: after =>
          let u := if !parameters.isEmpty then u
            else if final == 66 then { u with scroll := u.scroll + 1 }
            else if final == 65 && u.scroll > 0 then { u with scroll := u.scroll - 1 }
            else u
          handleKeys u after
        | [] => (u, false)
      else handleKeys { u with help := false } rest
    | [] => ({ u with help := false }, false)
  | c :: rest =>
    if c == 113 || c == 81 || c == 4 then (u, true)
    else handleKeys (pressed u c) rest

partial def typedMore (held : ByteArray) : IO ByteArray := do
  if held.size ≥ 64 || !escapePending held then return held
  if (← Sys.poll [0] (some 50)).isEmpty then return held
  match ← Sys.readSome 0 with
  | .data bytes => typedMore (held ++ bytes)
  | _ => return held

def signalBit (n : Nat) : Nat := 1 <<< (n - 1)

def watched : Nat := [1, 2, 3, 15, 18, 20, 28].foldl (fun m n => m ||| signalBit n) 0

def raise (signal : Nat) : IO Unit := do
  let self := (← Sys.call 39).toNat
  let _ ← Sys.call 62 (USize.ofNat self) (USize.ofNat signal)

def unblock (mask : Nat) : IO Unit := Sys.withPage fun page => do
  Sys.poke page (Sys.le 8 mask)
  let _ ← Sys.call 14 1 page 0 8

def arrived (fd : UInt32) : IO (List Nat) := do
  let mut out : List Nat := []
  for _ in [0:16] do
    match ← Sys.readSome fd with
    | .data bytes => out := out ++ (List.range (bytes.size / 128)).map fun i => Sys.readLe bytes (128 * i) 4
    | _ => break
  return out

def stopFetch (u : Ui) : IO Unit := do
  if let some (running, pidfd) := u.child then
    let _ ← Sys.call 62 (USize.ofNat running.child.pid.toNat) 9
    let _ ← collectOutput (running, pidfd)

structure Screen where
  front : Array Cell := #[]
  grid : Grid
  full : Bool := true
  input : Bool

partial def atopLoop (o : Options) (fixed : Int) (truecolor : Bool) (shift : Int → Int) (sigfd : UInt32)
    (saved : Option ByteArray) (u : Ui) (s : Screen) (resized : Bool) : IO (Ui × Option Nat) := do
  let mut u := u
  let mut s := s
  if resized then
    let (w, h) ← terminalSize
    if w != s.grid.w || h != s.grid.h then
      s := { s with grid := { s.grid with w, h, cells := Array.replicate (w * h).toNat {} } }
    s := { s with full := true }
  if u.child.isNone && (← IO.monoMsNow) ≥ u.nextFetch then u ← startFetch o u
  let now ← if fixed > 0 then pure fixed else nowMs
  let (scroll, grid) := (drawScreen u now (clockText shift now)).run s.grid
  u := { u with scroll }
  let out := changes grid.color truecolor s.full grid.w.toNat grid.cells s.front
  if !out.isEmpty then
    let _ ← Sys.writeAll 1 out
  s := { s with grid, front := grid.cells, full := false }
  let t ← IO.monoMsNow
  let mut timeout : Nat := if fixed > 0 then 1000 else 1000 - (now % 1000).toNat
  if u.child.isNone && u.nextFetch - t < timeout then timeout := u.nextFetch - t
  let fds := [sigfd] ++ (if s.input then [0] else []) ++ (u.child.map (·.2)).toList
  let ready ← Sys.poll fds (some timeout)
  let mut resized := false
  if ready.any (·.fd == sigfd) then
    for signal in ← arrived sigfd do
      if signal == 28 then resized := true
      else if signal == 18 then s := { s with full := true }
      else if signal == 20 then
        if let some mode := saved then Sys.setTermios 0 mode
        emit screenOff
        raise 19
        let _ ← quietInput
        emit screenOn
        s := { s with full := true }
        resized := true
      else return (u, some signal)
  if s.input then
    if let some r := ready.find? (·.fd == 0) then
      if r.readable then
        match ← Sys.readSome 0 with
        | .data bytes =>
          let bytes ← typedMore bytes
          let (next, quit) := handleKeys u bytes.toList
          u := next
          if quit then return (u, none)
        | .later => pure ()
        | .closed => s := { s with input := false }
      else s := { s with input := false }
  if let some child := u.child then
    if ready.any (·.fd == child.2) then
      u ← finishFetch u child (← if fixed > 0 then pure fixed else nowMs)
  atopLoop o fixed truecolor shift sigfd saved u s resized

def atopScreen (o : Options) (fixed : Int) : IO UInt32 := do
  let noColor := ((← IO.getEnv "NO_COLOR").getD "") != "" || (← IO.getEnv "TERM") == some "dumb"
  let terminal := (← IO.getEnv "COLORTERM").getD ""
  let truecolor := (terminal.splitOn "truecolor").length > 1 || (terminal.splitOn "24bit").length > 1
  let shift ← zoneShift
  let sigfd ← Wait.signals (watched ||| signalBit 13) watched 0x80800
  let saved ← quietInput
  let restore : IO Unit := do
    if let some mode := saved then Sys.setTermios 0 mode
    emit screenOff
  emit screenOn
  let (w, h) ← terminalSize
  let history ← match ← historyPath with
    | some path => loadHistory path (← if fixed > 0 then pure fixed else nowMs)
    | none => pure #[]
  let s : Screen :=
    { grid := { w, h, cells := Array.replicate (w * h).toNat {}, color := !noColor }, input := ← Sys.isTty 0 }
  let (u, signal) ← try atopLoop o fixed truecolor shift sigfd saved { history } s false
    catch e =>
      restore
      throw e
  restore
  stopFetch u
  if let some signal := signal then
    unblock (signalBit signal)
    raise signal
    return UInt32.ofNat (128 + signal)
  return 0

def atopUsage : String :=
  "usage: atop [--json] [--once] [--socket PATH] [--direct] [--now-ms MS]\n       auth-router quota [--json]"

structure AtopFlags where
  json : Bool := false
  once : Bool := false
  fixed : Int := 0

def atopArgs : List String → Options → AtopFlags → Except String (Options × AtopFlags)
  | [], o, f => .ok (o, f)
  | "--json" :: rest, o, f => atopArgs rest o { f with json := true }
  | "--once" :: rest, o, f => atopArgs rest o { f with once := true }
  | "--direct" :: rest, o, f => atopArgs rest { o with direct := true } f
  | "--socket" :: v :: rest, o, f => atopArgs rest { o with socket := v } f
  | "--now-ms" :: v :: rest, o, f =>
    match (integer? v).filter (· > 0) with
    | some n => atopArgs rest o { f with fixed := n }
    | none => .error s!"atop: bad --now-ms {v}"
  | arg :: _, _, _ =>
    if arg == "-h" || arg == "--help" then .error ""
    else .error s!"atop: unknown argument {arg}\n{atopUsage}"

def atop (args : List String) (o : Options) (oneShot : Bool) : IO UInt32 := do
  match atopArgs args o { once := oneShot } with
  | .error why =>
    if why == "" then
      IO.println atopUsage
      return 0
    (← IO.getStderr).putStrLn why
    return 2
  | .ok (o, f) =>
    if f.json || f.once || !(← Sys.isTty 1) then
      atopOnce o f.json (← if f.fixed > 0 then pure f.fixed else nowMs)
    else atopScreen o f.fixed

end Daemon
