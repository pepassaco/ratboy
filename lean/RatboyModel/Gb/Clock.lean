/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.Speed
/-! The order of events inside one CPU M-cycle (`crates/gb/src/clock.rt`), one function per Rust
function (the T-cycles are in `ClockTick`). `Gb::cycle` is `Joypad` input, `power::settle` and
`m_cycle`. -/

namespace Ratboy.Gb.Clock

open Ratboy.Gb Ratboy.Timer

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- The serial part of `ack_irq`: a transfer ending within a few T-cycles ends now. -/
def ack_serial (gb : Gb P A) (cgb : UInt32) : Gb P A :=
  if gb.serial.active && gb.serial.left ≤ 3 + cgb then
    let (s, done) := ({ gb.serial with left := 1 }).tick
    { gb with serial := s, iflag := if done then gb.iflag ||| 0x08 else gb.iflag }
  else gb

/-- The timer part of `ack_irq`. -/
def ack_timer (gb : Gb P A) (cgb : UInt32) : Gb P A :=
  let t := gb.timer
  if t.reload == .Overflowed && !t.irq_sent && t.reload_t.toUInt32 ≤ 3 + cgb then
    { gb with timer := { t with irq_sent := true }, iflag := gb.iflag ||| 0x04 }
  else gb

/-- `ack_irq`: requests due within the next few T-cycles are latched, then the bit clears. -/
def ack_irq (gb : Gb P A) (mask : UInt8) : Gb P A :=
  let cgb : UInt32 := if gb.config.is_cgb then 1 else 0
  let gb := ack_timer (ack_serial gb cgb) cgb
  let gb := take_ppu_irqs { gb with ppu := PpuPort.sync_ahead gb.ppu 2 }
  let gb :=
    if gb.ppu_irq_hold != 0 then { gb with iflag := gb.iflag ||| gb.ppu_irq_hold, ppu_irq_hold := 0 }
    else gb
  { gb with iflag := gb.iflag &&& ~~~mask }

/-- HALT's second cycle (its check). -/
def halt_checking (c : Cpu.Cpu) : Bool := c.phase == .exec && c.opcode == 0x76 && c.step == 1

/-- The `IE & IF` the CPU is shown. -/
def cpu_irq (gb : Gb P A) : Gb P A × Cpu.Irq :=
  let lines := if gb.hdma.no_irq then 0 else gb.iflag
  let gb := { gb with hdma := { gb.hdma with no_irq := false } }
  if halt_checking gb.cpu then
    let gb := Hdma.halt_check gb
    (gb, { pending := gb.ie &&& (lines ||| gb.ppu_irq_hold) &&& 0x1F })
  else (gb, { pending := gb.ie &&& lines &&& 0x1F })

/-- HALT entered with a request waiting keeps the byte it read as prefetched. -/
def halt_prefetched (gb : Gb P A) (check : Bool) (data : UInt8) : Gb P A :=
  if check && gb.cpu.phase == .halted && gb.hdma.halt_snapshot == 2 then
    { gb with cpu := { gb.cpu with halt_bug := true }, hdma := { gb.hdma with halt_opcode := data } }
  else gb

/-- The CPU's `ack`, and the console's. -/
def acknowledge (gb : Gb P A) : Gb P A :=
  let (mask, cpu) := Cpu.ack gb.cpu
  let gb := { gb with cpu := cpu }
  match mask with
  | some m => ack_irq gb m
  | none => gb

/-- The CPU's `clock` with the lines it is shown. -/
def clock_cpu (gb : Gb P A) (data : UInt8) : Gb P A :=
  let check := halt_checking gb.cpu
  let (gb, irq) := cpu_irq gb
  let gb := { gb with cpu := Cpu.clock gb.cpu data irq }
  halt_prefetched gb check data

/-- `complete_cpu`. -/
def complete_cpu (gb : Gb P A) (data : UInt8) : Gb P A :=
  Speed.after_clock (acknowledge (clock_cpu gb data))

/-- The DMG OAM corruption bug's inputs. -/
def oam_bug_access (gb : Gb P A) (access : Cpu.Access) : Gb P A :=
  let inside (a : UInt16) : Bool := decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)
  let gb := match access with
    | .read a => if inside a then { gb with ppu := DmaPpu.oam_bug gb.ppu a 0 } else gb
    | .write a _ => if inside a then { gb with ppu := DmaPpu.oam_bug gb.ppu a 1 } else gb
    | .idle => gb
  match gb.cpu.idu_addr with
  | some a => if inside a then { gb with ppu := DmaPpu.oam_bug gb.ppu a 2 } else gb
  | none => gb

def oam_bug (gb : Gb P A) (access : Cpu.Access) : Gb P A :=
  if gb.dma.busy then gb else oam_bug_access gb access

/-- The CPU's bus access of an M-cycle; `prefetched`: the opcode was read before. -/
def access (gb : Gb P A) (acc : Cpu.Access) (prefetched : Bool) (out : Output) :
    Gb P A × UInt8 × Output :=
  match acc with
  | .read a =>
    if prefetched then (gb, gb.hdma.halt_opcode, out)
    else
      let (gb, v) := cpu_read Hdma.hooks gb a
      (gb, v, out)
  | .write a v =>
    let (gb, out) := cpu_write Hdma.hooks gb a v out
    (gb, 0xFF, out)
  | .idle => (gb, 0xFF, out)

def count_fetch (gb : Gb P A) : Gb P A :=
  if Cpu.at_fetch gb.cpu then
    { gb with counters := { gb.counters with instructions := gb.counters.instructions + 1 } }
  else gb

def take_prefetch (gb : Gb P A) : Gb P A :=
  { gb with hdma := { gb.hdma with prefetched := false } }

/-- `cpu_access`: OAM DMA step, the access, the CPU completes. -/
def cpu_access (gb : Gb P A) (out : Output) : Gb P A × Output :=
  let acc := Cpu.pins gb.cpu
  let gb := Dma.begin (count_fetch gb)
  let prefetched := gb.hdma.prefetched && Cpu.at_fetch gb.cpu
  let gb := if prefetched then take_prefetch gb else gb
  let (gb, data, out) := access gb acc prefetched out
  let gb := if gb.config.model == .Dmg then oam_bug gb acc else gb
  (complete_cpu gb data, out)

/-- `dmg_early_wake`. -/
def dmg_early_wake (gb : Gb P A) : Gb P A :=
  if !(gb.cpu.phase == .halted) then { gb with halt_cycles := 0 }
  else
    let gb := { gb with halt_cycles := if gb.halt_cycles == 0xFFFFFFFF then gb.halt_cycles
                                       else gb.halt_cycles + 1 }
    let pending := gb.ie &&& gb.iflag &&& 0x1F
    let age := DmaPpu.cc gb.ppu - gb.irq_time
    if gb.config.is_cgb || gb.halt_cycles < 2 || pending == 0 then gb
    else if decide (age ≥ 2) && decide (age < 4) then
      { gb with cpu := Cpu.clock gb.cpu 0xFF { pending := pending } }
    else gb

/-- HALT's second cycle when it will not halt: an instruction boundary. -/
def halt_prefetch (gb : Gb P A) : Bool :=
  halt_checking gb.cpu && gb.ie &&& (gb.iflag ||| gb.ppu_irq_hold) &&& 0x1F != 0

/-- An HDMA request is served in this M-cycle. -/
def serves (gb : Gb P A) : Bool :=
  gb.hdma.request != .None &&
    (Cpu.at_fetch gb.cpu || halt_prefetch gb ||
      (gb.cpu.phase == .stopped && decide (gb.switch_pause > 0)))

/-- The head of `m_cycle_body`: counters, joypad, STOP wake, HBlank-DMA/HALT bookkeeping. -/
def prologue (gb : Gb P A) : Gb P A :=
  let gb := { gb with counters := { gb.counters with cycles := gb.counters.cycles + 1 } }
  Hdma.track_halt (Speed.stop_wake (joypad_update gb))

/-- `m_cycle_body`: false when the M-cycle belongs to an HDMA/GDMA service. -/
def m_cycle_body (gb : Gb P A) (out : Output) : Gb P A × Output × Bool :=
  let gb := prologue gb
  if gb.hdma.copying then (gb, out, false)
  else if gb.stall > 0 then
    let gb := Dma.begin gb
    ({ gb with stall := gb.stall - 1 }, out, true)
  else
    let gb := dmg_early_wake gb
    if serves gb then (gb, out, false)
    else
      let (gb, out) := cpu_access gb out
      (gb, out, true)

/-- A transfer inside a speed switch's pause counts toward the pause. -/
def shorten_pause (gb : Gb P A) : Gb P A :=
  if gb.cpu.phase == .stopped && decide (gb.switch_pause > 17) then
    { gb with switch_pause := gb.switch_pause - 17 }
  else gb

/-- `bytes_done`: the last byte window is over. -/
def bytes_done (gb : Gb P A) : Gb P A :=
  let gb := shorten_pause gb
  if gb.hdma.short then
    let gb := Hdma.finish gb
    { gb with hdma := { gb.hdma with copying := true, resume := true, no_irq := true } }
  else { gb with hdma := { gb.hdma with tail := true } }

/-- A byte window, and `bytes_done` after the last. -/
def window (gb : Gb P A) : Gb P A :=
  let (gb, done) := Hdma.copy_cycle gb
  if done then bytes_done gb else gb

/-- `hdma_cycle`, the zero-length step at which the CPU completes the interrupted fetch. -/
def resume_cycle (gb : Gb P A) : Gb P A :=
  let gb := { gb with hdma := { gb.hdma with resume := false, copying := false } }
  let gb := if !gb.hdma.no_irq then Dma.begin gb else gb
  if gb.cpu.phase == .stopped then gb
  else run_t M_T (complete_cpu gb gb.hdma.fetched)

/-- `hdma_cycle`. -/
def hdma_cycle (gb : Gb P A) : Gb P A :=
  if gb.hdma.resume then resume_cycle gb
  else if gb.hdma.tail then
    let gb := Hdma.finish (run_t M_T gb)
    { gb with hdma := { gb.hdma with copying := true, resume := true } }
  else window gb

/-- The opcode byte of the fetch that starts a service. -/
def service_fetch (gb : Gb P A) : Gb P A × UInt8 :=
  if gb.hdma.short || (gb.hdma.prefetched && Cpu.at_fetch gb.cpu) then
    (take_prefetch gb, gb.hdma.halt_opcode)
  else match Cpu.pins gb.cpu with
    | .read a => cpu_read Hdma.hooks gb a
    | _ => (gb, 0xFF)

/-- `m_cycle_hdma`. -/
def m_cycle_hdma (gb : Gb P A) : Gb P A :=
  if gb.hdma.copying then hdma_cycle gb
  else
    let gb := Dma.begin (count_fetch gb)
    let (gb, data) := service_fetch gb
    window (Hdma.start gb data)

/-- `m_cycle_tail`: the PPU learns whether the CPU is halted. -/
def m_cycle_tail (gb : Gb P A) : Gb P A := { gb with ppu := DmaPpu.set_halted gb.ppu (held gb) }

/-- One CPU M-cycle with the power on. -/
def m_cycle (gb : Gb P A) (out : Output) : Gb P A × Output :=
  let (gb, out, ran) := m_cycle_body gb out
  let gb := if ran then run_t M_T gb else m_cycle_hdma gb
  (m_cycle_tail gb, out)

end Ratboy.Gb.Clock
