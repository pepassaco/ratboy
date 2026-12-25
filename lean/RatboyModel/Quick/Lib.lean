/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.Clock
import RatboyModel.Quick.Behind
/-! # crates/quick/src/lib.rt: the loop's decisions

The parts of `lib.rt` that decide what one step of `quick::run` is (`Stop`, `should_stop`,
`plain_pc`, `plain`, `runnable`, `leave_halt`, `hdma_on`, `cycles_to`, `skip_halt`,
`skip_stall`, `halted_cycle`), one Lean function per Rust function, as of the speed round of
2026-12-25 (docs/quick.md "Structure changes"). The catch-up (`behind.rt`) is lean-quick's
`Behind.lean`; the composition is `Equiv.lean`.

`Quick::stats` is left out: it is host-facing and never read by the machine. -/

namespace Ratboy.Quick.Lib

open Ratboy.Gb

/-- The PPU fields `lib.rt` reads directly, beyond what `behind.rt` reads (lean-quick's
`Behind.QuickPpu`: `lcdc`, `ds`, `irq`, `off_cycles`, `ev`, `ev_ly`, `skip`). -/
class LibPpu (P : Type) extends Behind.QuickPpu P where
  /-- `Ppu::render`, `ly`, `ly_time`, `hdma_request`, `cpu_halted`. -/
  render : P → Bool
  ly : P → UInt8
  ly_time : P → UInt64
  hdma_request : P → Bool
  halted : P → Bool
  /-- `lcd::ly_value(p, cc)`. -/
  ly_value : P → UInt64 → UInt8
  /-- `lcd::vram_index(p, a)`. -/
  vram_index : P → UInt16 → Nat
  /-- When the renderer next wakes (`specs.lib.wake`): 0 when it has budget left. -/
  wake : P → UInt64

/-- Where a run stops (lib.rt `Stop`). -/
structure Stop where
  ticks : UInt64
  cycles : UInt64
  on_frame : Bool
  on_serial : Bool
  pc : UInt32
  opcode : UInt32
deriving Repr, DecidableEq, Inhabited

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- `plain_pc`: PC in memory whose peek reads nothing left behind. -/
def plain_pc (pc : UInt16) : Bool := decide (pc < 0x8000) || (decide (pc ≥ 0xC000) && decide (pc < 0xFE00)) ||
  decide (pc ≥ 0xFF80)

/-- `at_stop_pc`. -/
def at_stop_pc (gb : Gb P A) (stop : Stop) : Bool :=
  if !(gb.powered && Cpu.at_fetch gb.cpu && gb.stall == 0 && !gb.hdma.copying) then false
  else
    let pc := gb.cpu.pc
    pc.toUInt32 == stop.pc || (decide (stop.opcode ≤ 0xFF) && (peek_plain gb pc).toUInt32 == stop.opcode)

/-- `should_stop`. -/
def should_stop (gb : Gb P A) (out : Output) (stop : Stop) (frame0 : UInt64) (serial0 : Nat) : Bool :=
  if decide (gb.counters.ticks ≥ stop.ticks) || decide (gb.counters.cycles ≥ stop.cycles) then true
  else if stop.on_frame && gb.counters.frames != frame0 then true
  else if stop.on_serial && out.serial.length != serial0 then true
  else if decide (stop.pc ≤ 0xFFFF) || decide (stop.opcode ≤ 0xFF) then at_stop_pc gb stop
  else false

/-- `plain_but_dma`. -/
def plain_but_dma [LibPpu P] (gb : Gb P A) (input : Input) : Bool :=
  if gb.hdma.copying || gb.hdma.request != .None || LibPpu.hdma_request gb.ppu then false
  else if gb.hdma.prefetched || gb.hdma.short || gb.hdma.no_irq then false
  else if DmaPpu.hdma_enabled gb.ppu || gb.stop_mode || gb.switch_pause != 0 then false
  else if gb.ppu_irq_hold != 0 then false
  else if gb.joypad.buttons != input.buttons then false
  else
    let lines := gb.joypad.lines_now
    lines == gb.joypad.lines && gb.cpu.joypad_held == (lines != 0x0F)

/-- `plain`. -/
def plain [LibPpu P] (gb : Gb P A) (input : Input) : Bool := !gb.dma.running && plain_but_dma gb input

/-- The CPU is running: fetching, executing, or in an interrupt dispatch before its
acknowledgement. -/
def running (gb : Gb P A) : Bool :=
  let p := gb.cpu.phase
  p == .fetch || p == .exec || (p == .interrupt && decide (gb.cpu.step < 4))

/-- `runnable`. -/
def runnable (gb : Gb P A) : Bool :=
  running gb && gb.halt_cycles == 0 && !gb.hdma.was_halted && !gb.dma.halted_before

/-- `leave_halt`: `none` when it does not apply (Rust: false, nothing changed). -/
def leave_halt (gb : Gb P A) : Option (Gb P A) :=
  if !running gb || held gb then none
  else if gb.hdma.was_halted && (gb.hdma.halt_state == 2 || DmaPpu.hdma_enabled gb.ppu) then none
  else
    let gb := if gb.hdma.was_halted then
      { gb with hdma := { gb.hdma with halt_state := 0, was_halted := false } } else gb
    some { gb with halt_cycles := 0, dma := { gb.dma with halted_before := false } }

/-- `hdma_on`. -/
def hdma_on [LibPpu P] (gb : Gb P A) : Bool :=
  DmaPpu.hdma_enabled gb.ppu || LibPpu.hdma_request gb.ppu || gb.hdma.copying ||
    gb.hdma.request != .None

/-- `m_ticks`. -/
def m_ticks (gb : Gb P A) : UInt64 := if gb.double_speed then 4 else 8

/-- `cycles_to`: M-cycles from now «until» the first that starts at or after `until` (or the stop). -/
def cycles_to (gb : Gb P A) («until» : UInt64) (stop : Stop) : Nat :=
  let target := if stop.ticks < «until» then stop.ticks else «until»
  let now := gb.counters.ticks
  if target ≤ now then 0
  else
    let shift : UInt64 := if gb.double_speed then 2 else 3
    let d := target - now
    let n := ((d >>> shift) + (if d &&& ((1 <<< shift) - 1) != 0 then 1 else 0)).toNat
    if stop.cycles > gb.counters.cycles && (stop.cycles - gb.counters.cycles).toNat < n then
      (stop.cycles - gb.counters.cycles).toNat
    else n

/-- `u32::saturating_add`. -/
def sat_add (a b : UInt32) : UInt32 := if a.toNat + b.toNat > 0xFFFFFFFF then 0xFFFFFFFF else a + b

/-- `skip_halt`. -/
def skip_halt (gb : Gb P A) («until» : UInt64) (stop : Stop) : Option (Gb P A) :=
  if !gb.hdma.was_halted || !gb.dma.halted_before || gb.ie &&& gb.iflag &&& 0x1F != 0 then none
  else
    let n := cycles_to gb «until» stop
    if n = 0 then none
    else
      let add : UInt32 := if n > 0xFFFFFFFF then 0xFFFFFFFF else n.toUInt32
      some { gb with
        counters := { gb.counters with cycles := gb.counters.cycles + n.toUInt64,
                                       ticks := gb.counters.ticks + n.toUInt64 * m_ticks gb }
        halt_cycles := sat_add gb.halt_cycles add }

/-- `skip_stall`. -/
def skip_stall (gb : Gb P A) («until» : UInt64) (stop : Stop) : Option (Gb P A) :=
  if gb.cpu.phase == .halted || gb.hdma.was_halted || gb.dma.halted_before then none
  else
    let n0 := cycles_to gb «until» stop
    let n := if n0 > gb.stall.toNat then gb.stall.toNat else n0
    if n = 0 then none
    else
      some { gb with
        stall := gb.stall - n.toUInt32
        counters := { gb.counters with cycles := gb.counters.cycles + n.toUInt64,
                                       ticks := gb.counters.ticks + n.toUInt64 * m_ticks gb } }

/-- `complete` (lib.rt): the CPU's completion of a quick M-cycle, as clock.rt `complete_cpu`
does it with HDMA off, no held PPU request and no acknowledgement: HALT's check notes HBlank DMA
(`hdma::halt_check`), the CPU clocks with `IE & IF`, and a HALT entered with a request waiting
keeps the byte it read. -/
def complete (gb : Gb P A) (data : UInt8) : Gb P A :=
  let check := gb.cpu.phase == .exec && gb.cpu.opcode == 0x76 && gb.cpu.step == 1
  let gb := if check then Hdma.halt_check gb else gb
  let pending := gb.ie &&& gb.iflag &&& 0x1F
  let gb := { gb with cpu := Cpu.clock gb.cpu data { pending := pending } }
  if check && gb.cpu.phase == .halted && gb.hdma.halt_snapshot == 2 then
    { gb with cpu := { gb.cpu with halt_bug := true }, hdma := { gb.hdma with halt_opcode := data } }
  else gb

theorem complete_nocheck (gb : Gb P A) (data : UInt8)
    (h : (gb.cpu.phase == .exec && gb.cpu.opcode == 0x76 && gb.cpu.step == 1) = false) :
    complete gb data = { gb with cpu := Cpu.clock gb.cpu data { pending := gb.ie &&& gb.iflag &&& 0x1F } } := by
  unfold complete
  simp only [h, Bool.false_eq_true, if_false, Bool.false_and]

/-- `halted_cycle`: one halted M-cycle with its T-cycles left behind. -/
def halted_cycle (gb : Gb P A) : Option (Gb P A) :=
  let pending := gb.ie &&& gb.iflag &&& 0x1F
  if gb.hdma.no_irq || (!gb.config.is_cgb && pending != 0) || gb.cpu.next != .idle then none
  else
    let gb := { gb with counters := { gb.counters with cycles := gb.counters.cycles + 1 } }
    let gb := if !gb.hdma.was_halted then
      { gb with hdma := { gb.hdma with halt_state := gb.hdma.halt_snapshot } } else gb
    let gb := { gb with hdma := { gb.hdma with was_halted := true },
                        halt_cycles := sat_add gb.halt_cycles 1,
                        dma := { gb.dma with halted_before := true } }
    let gb := complete gb 0xFF
    let gb := { gb with ppu := DmaPpu.set_halted gb.ppu (held gb) }
    some { gb with counters := { gb.counters with ticks := gb.counters.ticks + m_ticks gb } }

end Ratboy.Quick.Lib
