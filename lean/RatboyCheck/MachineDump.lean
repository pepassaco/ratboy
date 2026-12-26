/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine
import RatboyModel.Machine.Init
/-! The whole-machine runner of the Lean executable `ratboy-machine`: `ratboy run --dump`
(`src/main.rt` `run`, `src/dump.rt`) over `Machine.cycle`, for any PPU and APU. It writes the
oracle dump format (docs/interfaces.md, "Oracle dump format") line for line, so the file can be
compared byte for byte with the Rattle emulator's (`tests/test_lean_machine.py`).

Like `ratboy run --reference`: one `Machine.cycle` per loop turn, the movie's events applied at
instruction boundaries (or while the power is off), samples taken at instruction boundaries. -/

namespace Ratboy.Machine.Dump

open Ratboy.Gb Ratboy.Machine

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-! ## Text -/

def fnv (b : ByteArray) : UInt64 := Id.run do
  let mut h : UInt64 := 0xcbf29ce484222325
  for x in b do
    h := (h ^^^ x.toUInt64) * 0x100000001b3
  return h

def hexDigit (n : Nat) : Char := "0123456789abcdef".toList[n % 16]!

/-- `n` in `w` lowercase hex digits. -/
def hex (w : Nat) (n : Nat) : String :=
  String.mk ((List.range w).reverse.map fun i => hexDigit (n / 16 ^ i))

/-! ## `dump.rt` -/

/-- `boundary`. -/
def boundary (gb : Gb P A) : Bool :=
  if !gb.powered then false
  else if gb.hdma.copying then gb.hdma.resume
  else at_boundary gb

/-- `dispatch_due`. -/
def dispatch_due (gb : Gb P A) : Bool :=
  let at_ := (Cpu.at_fetch gb.cpu || gb.hdma.resume) && gb.stall == 0
  let irq := gb.cpu.ime && gb.ie &&& gb.iflag &&& 0x1F != 0
  let dma := Cpu.at_fetch gb.cpu && !gb.hdma.copying && gb.hdma.request != .None
  at_ && (irq || dma)

/-- `dma::oam_at_boundary`. -/
def oam_at_boundary (gb : Gb P A) : ByteArray :=
  let oam := PpuPort.oam gb.ppu
  if !gb.dma.running || gb.dma.halted_before then oam
  else
    let pos := gb.dma.pos + 1
    let pos := if pos == gb.dma.start_pos then 0 else pos
    if pos < 160 then oam.set! pos.toNat (Dma.source_byte gb pos) else oam

def frame_bytes (f : Array UInt16) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity (2 * f.size)
  for v in f do
    out := out.push (v &&& 0xFF).toUInt8 |>.push (v >>> 8).toUInt8
  return out

/-- `regions`: wram, hram, vram, oam, io, sram, pal, frame (`frame`: the run loop's copy of the
last completed frame). -/
def regions (gb : Gb P A) (frame : Array UInt16) : Array ByteArray :=
  let io := (List.range 0x80).foldl (fun b i => b.push (peek_plain gb (0xFF00 + i.toUInt16)))
    (ByteArray.emptyWithCapacity 129)
  let io := io.push gb.ie
  let pal := if gb.config.is_cgb then MachinePpu.bg_pal gb.ppu ++ MachinePpu.obj_pal gb.ppu
             else ByteArray.empty
  #[gb.wram, gb.hram, PpuPort.vram gb.ppu, oam_at_boundary gb, io, gb.cart.ram, pal,
    frame_bytes frame]

def NAMES : Array String := #["wram", "hram", "vram", "oam", "io", "sram", "pal", "frame"]

/-- `regs`: after an HDMA/GDMA service the opcode is already fetched (PC one past it). -/
def regs (gb : Gb P A) : String :=
  let c := gb.cpu
  let pc := if gb.hdma.resume && !c.halt_bug then c.pc + 1 else c.pc
  let r2 (x y : UInt8) := hex 2 x.toNat ++ hex 2 y.toNat
  s!"pc {hex 4 pc.toNat} sp {hex 4 c.sp.toNat} af {r2 c.a c.f} bc {r2 c.b c.c} de {r2 c.d c.e} hl {r2 c.h c.l}"

structure Dumper where
  headless : Bool
  /-- Sample indices that also get the full region files (`--dump-at`), inclusive ranges. -/
  at_ : List (Nat × Nat) := []
  dir : String := "."
  files : Array (String × ByteArray) := #[]
  every : UInt64
  next_sample : UInt64
  index : Nat := 0
  lines : Array String := #[]

/-- `Dumper::sample`: every sample now due. -/
def Dumper.sample (d : Dumper) (gb : Gb P A) (frame : Array UInt16) : Dumper := Id.run do
  let mut d := d
  while gb.counters.ticks ≥ d.next_sample do
    d := { d with index := d.index + 1 }
    let r := regions gb frame
    let ime := if gb.cpu.ime || gb.cpu.ime_scheduled then 1 else 0
    let mut line := s!"f {d.index} t {gb.counters.ticks} {regs gb} ime {ime}"
    for i in [0:8] do
      if i == 7 && d.headless then line := line ++ " frame -"
      else line := line ++ s!" {NAMES[i]!} {hex 16 (fnv r[i]!).toNat}"
    if d.at_.any (fun (a, b) => a ≤ d.index && d.index ≤ b) then
      for i in [0:8] do
        d := { d with files := d.files.push (s!"{d.dir}/f{d.index}.{NAMES[i]!}.bin", r[i]!) }
    d := { d with lines := d.lines.push line, next_sample := d.next_sample + d.every }
  return d

/-- `Dumper::skip_to`. -/
def Dumper.skip_to (d : Dumper) (ticks : UInt64) : Dumper := Id.run do
  let mut d := d
  while d.next_sample < ticks do
    d := { d with next_sample := d.next_sample + d.every, index := d.index + 1 }
  return d

/-- `Dumper::end`. -/
def Dumper.finish (d : Dumper) (gb : Gb P A) (frame : Array UInt16) : Dumper :=
  let r := regions gb frame
  let frame := if d.headless then "-" else hex 16 (fnv r[7]!).toNat
  let line := s!"end t {gb.counters.ticks} {regs gb} sram {hex 16 (fnv r[5]!).toNat} frame {frame}"
  { d with lines := d.lines.push line }

/-! ## Movies (`crates/movie` `.rbm`, docs/movie-format.md) -/

inductive Event where
  | buttons (tick : UInt64) (b : UInt8)
  | power (tick : UInt64) (on : Bool)

def Event.tick : Event → UInt64
  | .buttons t _ => t
  | .power t _ => t

def parseHex (s : String) : Option Nat :=
  s.foldl (fun acc ch => acc.bind fun a =>
    let d := if ch.isDigit then some (ch.toNat - '0'.toNat)
      else if 'a' ≤ ch && ch ≤ 'f' then some (ch.toNat - 'a'.toNat + 10)
      else if 'A' ≤ ch && ch ≤ 'F' then some (ch.toNat - 'A'.toNat + 10) else none
    d.map (a * 16 + ·)) (some 0)

/-- The events and the length of a movie (a lenient reader: the Rattle parser validates). -/
def parseMovie (text : String) : Option (Array Event × UInt64) := Id.run do
  let mut evs : Array Event := #[]
  let mut len : Option UInt64 := none
  for line in text.splitOn "\n" do
    match line.splitOn " " with
    | ["length", n] => len := n.toNat?.map (·.toUInt64)
    | ["i", t, b] =>
      match t.toNat?, parseHex b with
      | some t, some b => evs := evs.push (.buttons t.toUInt64 b.toUInt8)
      | _, _ => return none
    | ["p", t, v] =>
      match t.toNat? with
      | some t => evs := evs.push (.power t.toUInt64 (v == "1"))
      | none => return none
    | _ => pure ()
  return len.map (evs, ·)

/-! ## The run loop (`main.rt` `run`, `apply_events`, `should_stop`) -/

structure Run where
  input : Input := {}
  next_event : Nat := 0

/-- `apply_events`. -/
def apply_events (evs : Array Event) (gb : Gb P A) (st : Run) : Gb P A × Run := Id.run do
  let mut gb := gb
  let mut st := st
  while h : st.next_event < evs.size do
    let ev := evs[st.next_event]
    if ev.tick > gb.counters.ticks then break
    match ev with
    | .buttons _ b => st := { st with input := { st.input with buttons := b } }
    | .power _ p =>
      if !p && gb.powered then
        let n := st.next_event + 1
        let instant : Bool := match evs[n]? with
          | some (.power t true) => decide (t ≤ gb.counters.ticks)
          | _ => false
        if instant then
          gb := Machine.hard_reset gb
          st := { st with next_event := n, input := { st.input with power := true } }
        else st := { st with input := { st.input with power := false } }
      else st := { st with input := { st.input with power := p } }
    st := { st with next_event := st.next_event + 1 }
  return (gb, st)

structure Limits where
  cycles : Option UInt64 := none
  frames : Option UInt64 := none
  ticks : Option UInt64 := none

/-- `should_stop` (the limits; the dump is always on here). -/
def should_stop (l : Limits) (gb : Gb P A) (at_b : Bool) : Bool :=
  (match l.cycles with | some n => gb.counters.cycles ≥ n | none => false) ||
  (match l.frames with | some n => gb.counters.frames ≥ n | none => false) ||
  (match l.ticks with
   | some n => gb.counters.ticks ≥ n && ((at_b && !dispatch_due gb) || !gb.powered)
   | none => false)

/-- The run: `fuel` bounds the M-cycles (the Rattle loop has no bound). -/
def run (evs : Array Event) (l : Limits) (fuel : Nat) (gb : Gb P A) (d : Dumper) :
    Gb P A × Dumper × List UInt8 := Id.run do
  let mut gb := gb
  let mut d := d
  let mut st : Run := {}
  let mut serial : Array UInt8 := #[]
  -- `main.rt` `run`: the copy of the frame buffer taken when the frame counter moves
  let mut last_frame : Array UInt16 := Array.replicate (160 * 144) 0
  let mut frames := gb.counters.frames
  for _ in [0:fuel] do
    let at_b := boundary gb
    if !gb.powered then d := d.skip_to gb.counters.ticks
    else if at_b && !dispatch_due gb then d := d.sample gb last_frame
    let resets := gb.counters.resets
    if at_b || !gb.powered then
      let (g, s) := apply_events evs gb st
      gb := g
      st := s
    -- `main.rt` `forget_picture`: after a power cycle the last completed frame is all 0 and the
    -- frame buffer (carried over the cut by `PpuPort.carry_output`) holds the blank colour
    if gb.counters.resets != resets || !gb.powered then
      last_frame := Array.replicate (160 * 144) 0
      gb := { gb with ppu := DmaPpu.paint gb.ppu (if gb.config.is_cgb then 0x7FFF else 0) }
    if should_stop l gb at_b then break
    let (g, o) := Machine.cycle gb st.input
    gb := g
    serial := serial ++ o.serial.toArray
    if gb.counters.frames != frames then
      frames := gb.counters.frames
      if !d.headless && gb.powered then last_frame := MachinePpu.frame gb.ppu
  return (gb, d.finish gb last_frame, serial.toList)

/-! ## Command line -/

structure Options where
  rom : String := ""
  boot : String := ""
  model : String := ""
  poweron : String := ""
  movie : String := ""
  dump : String := ""
  every : UInt64 := 140448
  dump_at : String := ""
  dump_dir : String := "."
  headless : Bool := false
  limits : Limits := {}
  fuel : Nat := 1000000000

def parseArgs : List String → Options → Except String Options
  | [], o => .ok o
  | "--headless" :: r, o => parseArgs r { o with headless := true }
  | "--reference" :: r, o => parseArgs r o
  | f :: v :: r, o =>
    let num := v.toNat?.map (·.toUInt64)
    match f, num with
    | "--boot", _ => parseArgs r { o with boot := v }
    | "--model", _ => parseArgs r { o with model := v }
    | "--poweron", _ => parseArgs r { o with poweron := v }
    | "--movie", _ => parseArgs r { o with movie := v }
    | "--dump", _ => parseArgs r { o with dump := v }
    | "--dump-at", _ => parseArgs r { o with dump_at := v }
    | "--dump-dir", _ => parseArgs r { o with dump_dir := v }
    | "--dump-every", some n => parseArgs r { o with every := n }
    | "--ticks", some n => parseArgs r { o with limits := { o.limits with ticks := some n } }
    | "--frames", some n => parseArgs r { o with limits := { o.limits with frames := some n } }
    | "--cycles", some n => parseArgs r { o with limits := { o.limits with cycles := some n } }
    | "--fuel", some n => parseArgs r { o with fuel := n.toNat }
    | _, _ =>
      if o.rom == "" && !f.startsWith "--" then parseArgs (v :: r) { o with rom := f }
      else .error s!"bad option {f}"
  | [f], o => if o.rom == "" && !f.startsWith "--" then .ok { o with rom := f } else .error s!"bad option {f}"

/-- `dump.rt` `parse_list`: `1,5,100-110`. -/
def parseList (text : String) : Option (List (Nat × Nat)) :=
  (text.splitOn ",").foldr (fun part acc => acc.bind fun l =>
    if part == "" then some l
    else match part.splitOn "-" with
      | [a] => a.toNat?.map fun n => (n, n) :: l
      | [a, b] => match a.toNat?, b.toNat? with
        | some x, some y => some ((x, y) :: l)
        | _, _ => none
      | _ => none) (some [])

def readOpt (path : String) : IO ByteArray :=
  if path == "" then pure ByteArray.empty else IO.FS.readBinFile path

/-- `ratboy run ROM … --dump FILE`, on the machine `Gb P A`. Exit code as `ratboy run`'s for a
completed run (0), 2 for a bad invocation. -/
def main (args : List String) : IO UInt32 := do
  let .ok o := parseArgs args {} | do IO.eprintln "ratboy-machine: bad options"; return 2
  if o.rom == "" || o.dump == "" then
    IO.eprintln "usage: ratboy-machine ROM [--boot F] [--model dmg|cgb|agb] [--poweron F] [--movie F] [--ticks N|--frames N|--cycles N] [--dump-every T] [--headless] --dump FILE"
    return 2
  let rom ← IO.FS.readBinFile o.rom
  let cgbFlag : UInt8 := if rom.size > 0x143 then rom.get! 0x143 else 0
  let some model := (match o.model with
      | "dmg" => some Model.Dmg
      | "cgb" | "agb" => some Model.Cgb
      | "" => some (if cgbFlag &&& 0x80 != 0 then Model.Cgb else Model.Dmg)
      | _ => none) | do IO.eprintln "ratboy-machine: --model must be dmg, cgb or agb"; return 2
  let .ok cart := Cart.Cart.new rom | do IO.eprintln "ratboy-machine: bad ROM"; return 2
  let boot ← readOpt o.boot
  let initFile ← readOpt o.poweron
  let some init := (if o.poweron == "" then some (InitData.builtin model) else InitData.parse initFile)
    | do IO.eprintln "ratboy-machine: bad power-on file"; return 2
  let movieText ← if o.movie == "" then pure "" else IO.FS.readFile o.movie
  let some (evs, len) := (if o.movie == "" then some (#[], none)
      else (parseMovie movieText).map fun (e, n) => (e, some n))
    | do IO.eprintln "ratboy-machine: bad movie"; return 2
  let l := if o.limits.ticks.isNone then { o.limits with ticks := len } else o.limits
  let l := if l.cycles.isNone && l.frames.isNone && l.ticks.isNone then { l with frames := some 600 } else l
  let gb : Gb P A := Machine.power_on cart boot init { model := model, agb := o.model == "agb" }
  let some at_ := parseList o.dump_at | do IO.eprintln "ratboy-machine: bad --dump-at list"; return 2
  let d : Dumper := { headless := o.headless, every := o.every, next_sample := o.every, at_ := at_,
                      dir := o.dump_dir }
  let (_, d, _) := run evs l o.fuel gb d
  for (path, bytes) in d.files do
    IO.FS.writeBinFile path bytes
  IO.FS.writeFile o.dump (String.join (d.lines.toList.map (· ++ "\n")))
  return 0

end Ratboy.Machine.Dump
