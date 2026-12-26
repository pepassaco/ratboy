/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Timer
import RatboyModel.Cpu.Core
/-! IE/IF and the interface between the console and the CPU (`crates/gb`: `lib.rt`, the $FF0F /
$FFFF cases of `bus.rt`, `complete_cpu`, `ack_irq`, `apply_edges` of `clock.rt`).

Only the parts that are stable are here. The serial and PPU latches of `ack_irq`, the PPU's
held requests and the HDMA cases are not modelled.

`Mini` is a console cut down to CPU, timer, IE/IF, HRAM and ROM: the order of one M-cycle
(access, `IE & IF` sample and CPU clock, acknowledge, four timer T-cycles) is that of
`clock.rt`. It exists to compare that order with the real console on programs that touch nothing
else (`tools/timercheck`, mode 1). -/

namespace Ratboy.Gb

open Ratboy.Timer

structure Irqs where
  ie : UInt8 := 0
  /-- IF, low five bits. -/
  iflag : UInt8 := 0
  timer : Timer.Timer := {}
deriving Repr, DecidableEq, Inhabited

/-- A read of $FF0F. -/
def Irqs.read_if (s : Irqs) : UInt8 := 0xE0 ||| s.iflag
/-- A write of $FF0F (`bus.rt` `write_if`, timer part): a timer request due within the next 2
(3 at double speed) T-cycles is counted as sent, then the write stores over IF. -/
def Irqs.write_if (s : Irqs) (v : UInt8) (double_speed : Bool := false) : Irqs :=
  let ahead : Nat := if double_speed then 2 else 1
  let t := s.timer
  let t :=
    if t.reload == .Overflowed && !t.irq_sent && t.reload_t.toNat ≤ ahead + 1 then
      { t with irq_sent := true }
    else t
  { s with timer := t, iflag := v &&& 0x1F }
/-- A write of $FFFF. -/
def Irqs.write_ie (s : Irqs) (v : UInt8) : Irqs := { s with ie := v }

def Irqs.request (s : Irqs) (irq : Bool) (bit : UInt8) : Irqs :=
  if irq then { s with iflag := s.iflag ||| bit } else s

/-- `apply_edges`: the timer's request is IF bit 2. -/
def Irqs.apply_edges (s : Irqs) (edges : Edges) : Irqs := s.request edges.irq 0x04

/-- What the CPU is shown (`complete_cpu`, with no PPU request held). -/
def Irqs.pending (s : Irqs) : UInt8 := s.ie &&& s.iflag &&& 0x1F

/-- The timer and IF parts of `ack_irq`: a timer request due within 3 (DMG) or 4 (CGB)
T-cycles is latched first, then the acknowledged bit clears. -/
def Irqs.ack_irq (s : Irqs) (cgb : Bool) (mask : UInt8) : Irqs :=
  let lim : Nat := if cgb then 4 else 3
  let s :=
    if s.timer.reload == .Overflowed && !s.timer.irq_sent && s.timer.reload_t.toNat ≤ lim then
      { s with timer := { s.timer with irq_sent := true }, iflag := s.iflag ||| 0x04 }
    else s
  { s with iflag := s.iflag &&& ~~~mask }

/-- One T-cycle of the timer as `clock.rt` `t_cycle` runs it (normal speed masks only). -/
def Irqs.t_cycle (s : Irqs) : Irqs :=
  let (t, e) := s.timer.tick (apu_bit false) 0
  ({ s with timer := t }).apply_edges e

/-- A CPU write to the timer and interrupt registers ($FF04-$FF07, $FF0F, $FFFF); `agb`: the Game
Boy Advance family's TAC write. -/
def Irqs.write (s : Irqs) (addr : UInt16) (v : UInt8) (agb : Bool := false) : Irqs :=
  if addr == 0xFF04 then
    let (t, e) := s.timer.write_div (apu_bit false) 0
    ({ s with timer := t }).request e.irq 0x04
  else if addr == 0xFF05 then { s with timer := s.timer.write_tima v }
  else if addr == 0xFF06 then { s with timer := s.timer.write_tma v }
  else if addr == 0xFF07 then
    let (t, irq) := s.timer.write_tac v agb
    ({ s with timer := t }).request irq 0x04
  else if addr == 0xFF0F then s.write_if v
  else if addr == 0xFFFF then s.write_ie v
  else s

def Irqs.read (s : Irqs) (addr : UInt16) : Option UInt8 :=
  if addr == 0xFF04 then some s.timer.div
  else if addr == 0xFF05 then some s.timer.tima
  else if addr == 0xFF06 then some s.timer.tma
  else if addr == 0xFF07 then some s.timer.read_tac
  else if addr == 0xFF0F then some s.read_if
  else if addr == 0xFFFF then some s.ie
  else none

structure Mini where
  cpu : Cpu.Cpu
  irqs : Irqs
  /-- $FF80-$FFFE. -/
  hram : ByteArray
  rom : ByteArray
  cgb : Bool

def Mini.read (m : Mini) (a : UInt16) : UInt8 :=
  if a < 0x8000 then m.rom.get! a.toNat
  else if 0xFF80 ≤ a && a < 0xFFFF then m.hram.get! (a.toNat - 0xFF80)
  else (m.irqs.read a).getD 0xFF

def Mini.write (m : Mini) (a : UInt16) (v : UInt8) : Mini :=
  if 0xFF80 ≤ a && a < 0xFFFF then { m with hram := m.hram.set! (a.toNat - 0xFF80) v }
  else { m with irqs := m.irqs.write a v }

/-- The access of one M-cycle and the byte the CPU receives. -/
def Mini.access (m : Mini) : Mini × UInt8 :=
  match Cpu.pins m.cpu with
  | .read a => (m, m.read a)
  | .write a v => (m.write a v, 0xFF)
  | .idle => (m, 0xFF)

/-- One M-cycle, in the order of `clock.rt`. -/
def Mini.m_cycle (m : Mini) : Mini :=
  let (m, data) := m.access
  let cpu := Cpu.clock m.cpu data { pending := m.irqs.pending }
  let (mask, cpu) := Cpu.ack cpu
  let irqs := match mask with
    | some k => m.irqs.ack_irq m.cgb k
    | none => m.irqs
  { m with cpu := cpu, irqs := irqs.t_cycle.t_cycle.t_cycle.t_cycle }

end Ratboy.Gb
