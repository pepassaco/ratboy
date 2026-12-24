/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Core
import RatboyModel.Cpu.Table
import RatboyCheck.Json
/-! Runs SingleStepTests sm83 cases against `Ratboy.Cpu`. The conventions are those of
`tools/cpucheck`: registers, flags, IME, EI, final RAM and every M-cycle's address, data and
direction; STOP is given a pending interrupt (its 1-byte case, which the traces record). -/

namespace RatboyCheck

open Ratboy.Cpu

/-- One trace cycle: address, data, kind (0 read, 1 write, 2 internal). -/
structure Cycle where
  addr : UInt16
  data : UInt8
  kind : Nat

structure Regs where
  pc : UInt16
  sp : UInt16
  a : UInt8
  b : UInt8
  c : UInt8
  d : UInt8
  e : UInt8
  f : UInt8
  h : UInt8
  l : UInt8
  ime : Bool
  ei : Bool

structure Case where
  opcode : Nat
  name : String
  initial : Regs
  final : Regs
  init_ram : List (UInt16 × UInt8)
  final_ram : List (UInt16 × UInt8)
  cycles : List Cycle

/-- Sparse memory: the newest write first; everything else reads 0. -/
abbrev Mem := List (UInt16 × UInt8)

def Mem.get (m : Mem) (a : UInt16) : UInt8 := (List.lookup a m).getD 0

def start (s : Regs) : Ratboy.Cpu.Cpu :=
  jump_to { a := s.a, b := s.b, c := s.c, d := s.d, e := s.e, f := s.f, h := s.h, l := s.l,
            sp := s.sp, ime := s.ime, ime_scheduled := s.ei } s.pc

/-- The bus byte if the CPU's access is the wanted one, with the memory after it. -/
def access (p : Access) (want : Cycle) (m : Mem) : Option (UInt8 × Mem) :=
  match p with
  | .read a => if want.kind == 0 && a == want.addr then some (m.get a, m) else none
  | .write a d =>
    if want.kind == 1 && a == want.addr && d == want.data then some (d, (a, d) :: m) else none
  | .idle => if want.kind == 2 then some (0, m) else none

def runCycles (opcode : Nat) : List Cycle → Nat → Ratboy.Cpu.Cpu → Mem →
    Except String (Ratboy.Cpu.Cpu × Mem)
  | [], _, cpu, m => .ok (cpu, m)
  | want :: rest, idx, cpu, m =>
    if idx > 0 && at_fetch cpu then .error s!"instruction ended early, before cycle {idx}"
    else
      match access (pins cpu) want m with
      | none => .error
          s!"cycle {idx} got {repr (pins cpu)} want addr={want.addr} data={want.data} kind={want.kind}"
      | some (bus, m) =>
        let irq : Irq := ⟨if opcode == 0x10 && idx > 0 then 1 else 0⟩
        runCycles opcode rest (idx + 1) (ack (clock cpu bus irq)).2 m

def checkRegs (cpu : Ratboy.Cpu.Cpu) (w : Regs) : Except String Unit := do
  let got := [cpu.a, cpu.b, cpu.c, cpu.d, cpu.e, cpu.f, cpu.h, cpu.l]
  let want := [w.a, w.b, w.c, w.d, w.e, w.f, w.h, w.l]
  if got != want then throw s!"abcdefhl got={got} want={want}"
  if cpu.pc != w.pc then throw s!"pc got={cpu.pc} want={w.pc}"
  if cpu.sp != w.sp then throw s!"sp got={cpu.sp} want={w.sp}"
  if cpu.ime != w.ime then throw s!"ime got={cpu.ime} want={w.ime}"
  if w.ei && !cpu.ime && !cpu.ime_scheduled then throw "EI was not scheduled"

def checkPhase (opcode : Nat) (cpu : Ratboy.Cpu.Cpu) : Except String Unit :=
  let want : Phase := if opcode == 0x76 then .halted else if opcode == 0x10 then .stopped else .fetch
  if cpu.phase == want then .ok () else .error "instruction did not end where the trace does"

/-- The case against `Table.lean`, whose cycle counts `Timing.lean` proves of the model. -/
def checkTable (t : Case) : Except String Unit := do
  let cb := (Mem.get t.init_ram (t.initial.pc + 1)).toNat
  let taken := condition (start t.initial) (UInt8.ofNat t.opcode >>> 3)
  -- The traces of STOP and HALT go on for one cycle of the stopped or halted CPU.
  let n := mcycles t.opcode cb taken + if t.opcode == 0x10 || t.opcode == 0x76 then 1 else 0
  if t.cycles.length != n then throw s!"the table says {n} cycles, the trace has {t.cycles.length}"
  -- STOP's traces are its one-byte case.
  let len := if t.opcode == 0x10 then 1 else lengthTable.getD t.opcode 0
  if !isJump t.opcode && t.opcode != 0xCB && t.final.pc != t.initial.pc + len.toUInt16 then
    throw s!"the table says {len} bytes"
  if t.opcode == 0xCB && t.final.pc != t.initial.pc + 2 then throw "CB is not 2 bytes"

def checkCase (t : Case) : Except String Unit := do
  checkTable t
  let (cpu, m) ← runCycles t.opcode t.cycles 0 (start t.initial) t.init_ram
  checkPhase t.opcode cpu
  checkRegs cpu t.final
  for (a, v) in t.final_ram do
    if m.get a != v then throw s!"ram[{a}] got={m.get a} want={v}"

/-! ## Reading the JSON -/

def field (j : Json) (k : String) : Except String Json :=
  match j.get? k with
  | some v => .ok v
  | none => .error s!"missing field {k}"

def regsOf (j : Json) : Except String Regs := do
  let w (k : String) := do return (← field j k).nat.toUInt16
  let b (k : String) := do return (← field j k).nat.toUInt8
  let opt (k : String) := (j.get? k).elim false (·.nat != 0)
  return { pc := ← w "pc", sp := ← w "sp", a := ← b "a", b := ← b "b", c := ← b "c",
           d := ← b "d", e := ← b "e", f := ← b "f", h := ← b "h", l := ← b "l",
           ime := opt "ime", ei := opt "ei" }

def ramOf (j : Json) : Except String (List (UInt16 × UInt8)) := do
  let cells := (← field j "ram").items
  return cells.toList.map fun c =>
    (c.items[0]!.nat.toUInt16, c.items[1]!.nat.toUInt8)

def cycleOf (j : Json) : Except String Cycle := do
  let p := j.items
  if p.size != 3 then throw "cycle is not a triple"
  let kind ← match p[2]! with
    | .str "r-m" => pure 0
    | .str "-wm" => pure 1
    | .str s => if s.endsWith "-" then pure 2 else throw s!"unknown pins {s}"
    | _ => throw "cycle pins are not a string"
  return { addr := p[0]!.nat.toUInt16, data := p[1]!.nat.toUInt8, kind }

def caseOf (opcode : Nat) (j : Json) : Except String Case := do
  let ini ← field j "initial"
  let fin ← field j "final"
  let name := match j.get? "name" with | some (.str s) => s | _ => "?"
  return { opcode, name, initial := ← regsOf ini, final := ← regsOf fin,
           init_ram := ← ramOf ini, final_ram := ← ramOf fin,
           cycles := (← (← field j "cycles").items.mapM cycleOf).toList }

/-! ## Command line -/

def illegal : List Nat := [0xD3, 0xDB, 0xDD, 0xE3, 0xE4, 0xEB, 0xEC, 0xED, 0xF4, 0xFC, 0xFD]

def hex2 (n : Nat) : String :=
  String.mk [Nat.digitChar (n / 16), Nat.digitChar (n % 16)]

/-- The 500 files and the opcode each one tests. -/
def files : List (Nat × String) :=
  ((List.range 256).filter (fun op => op != 0xCB && !illegal.contains op)).map
    (fun op => (op, hex2 op ++ ".json"))
  ++ (List.range 256).map (fun op => (0xCB, "cb " ++ hex2 op ++ ".json"))

/-- Runs one file; returns (cases run, failure messages). -/
def runFile (dir : System.FilePath) (opcode : Nat) (name : String) (limit : Nat) :
    IO (Nat × List String) := do
  let bytes ← IO.FS.readBinFile (dir / name)
  let parsed : Except String (Array Case) := do
    let (j, _) ← parseValue bytes 0
    let items := j.items
    (items.extract 0 (min limit items.size)).mapM (caseOf opcode)
  match parsed with
  | .error e => throw <| IO.userError s!"{name}: {e}"
  | .ok cases =>
    let fails := cases.toList.filterMap fun t =>
      match checkCase t with
      | .ok () => none
      | .error e => some s!"FAIL {name} case \"{t.name}\": {e}"
    return (cases.size, fails)

def usage : String := "usage: ratboy-cpu-check DIR [CASES_PER_FILE]   (DIR = sm83/v1)"

def runCli (args : List String) : IO UInt32 := do
  let (dir, limit) ← match args with
    | [d] => pure (d, 1000000)
    | [d, n] => match n.toNat? with
      | some n => pure (d, n)
      | none => IO.eprintln usage; return 2
    | _ => IO.eprintln usage; return 2
  let tasks := files.map fun (op, name) => (name, IO.asTask (runFile dir op name limit))
  let mut total := 0
  let mut failed := 0
  let mut shown := 0
  -- A few files at a time: each parsed file is large.
  let mut rest := tasks
  while !rest.isEmpty do
    let batch ← (rest.take 8).mapM (·.2)
    rest := rest.drop 8
    for t in batch do
      match t.get with
      | .error e => IO.eprintln s!"{e}"; return 2
      | .ok (n, fails) =>
        total := total + n
        failed := failed + fails.length
        for f in fails.take (20 - shown) do
          IO.println f
          shown := shown + 1
  IO.println s!"ratboy-cpu-check: passed {total - failed}/{total} cases ({failed} failed), {files.length} files"
  return if failed == 0 && total > 0 then 0 else 1

end RatboyCheck
