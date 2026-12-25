/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.Dma
/-! The T-cycles of an M-cycle (`crates/gb/src/clock.rt`: `run_t`, `t_cycle`, `tick`, `dot`,
`take_ppu_irqs`, `apply_edges`, `blit`). `blit` is that of `want_video = true` (`Output` has no
video: the frame buffer is the PPU's, painted through `DmaPpu.paint`). Not modelled: `set_render`,
which only turns the pixel output off. -/

namespace Ratboy.Gb.Clock

open Ratboy.Gb Ratboy.Timer

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- T-cycles per M-cycle. -/
def M_T : Nat := 4

def ticks_per_t (gb : Gb P A) : Nat := if gb.double_speed then 1 else 2

/-- `take_ppu_irqs`: the PPU's interrupt requests, held until their time. -/
def take_ppu_irqs (gb : Gb P A) : Gb P A :=
  let due := DmaPpu.irq_cc gb.ppu
  let (p, lines) := DmaPpu.irq_lines gb.ppu
  let gb := { gb with ppu := p }
  let bits := lines &&& 0x03
  let gb :=
    if bits != 0 then
      let now := DmaPpu.cc gb.ppu
      if due != 0 && due != 0xFFFFFFFFFFFFFFFF && decide (due > now) then
        { gb with ppu_irq_hold := gb.ppu_irq_hold ||| bits, ppu_irq_due := due }
      else
        { gb with iflag := gb.iflag ||| bits,
                  irq_time := if due != 0 && due != 0xFFFFFFFFFFFFFFFF then due else now }
    else gb
  if gb.ppu_irq_hold != 0 && decide (DmaPpu.cc gb.ppu ≥ gb.ppu_irq_due) then
    { gb with iflag := gb.iflag ||| gb.ppu_irq_hold, ppu_irq_hold := 0, irq_time := gb.ppu_irq_due }
  else gb

def apply_edges (gb : Gb P A) (edges : Edges) : Gb P A :=
  if edges.irq then { gb with iflag := gb.iflag ||| 0x04 } else gb

/-- The frame of a boundary at which the PPU drew nothing: black while the CPU is held by the
reset stall or a speed switch's pause, white when the LCD was off at the last boundary too. -/
def paint_blank (gb : Gb P A) : Gb P A :=
  let held := gb.stall > 0 || (gb.cpu.phase == .stopped && decide (gb.switch_pause > 0))
  if held || gb.blank_lcd then
    let colour : UInt16 :=
      if held then (if gb.config.is_cgb then 0x0000 else 3)
      else if gb.config.is_cgb then 0x7FFF else 0
    { gb with ppu := DmaPpu.paint gb.ppu colour }
  else gb

/-- `blit`: what the picture shows at a frame boundary, and `blank_lcd`. -/
def blit (gb : Gb P A) : Gb P A :=
  let lcden := DmaPpu.lcd_on gb.ppu
  let gb := if lcden || gb.blank_lcd then paint_blank gb else gb
  { gb with blank_lcd := !lcden }

/-- The frame counters at the start of VBlank. -/
def count_frame (gb : Gb P A) : Gb P A :=
  let gb := blit gb
  let gb := { gb with counters := { gb.counters with frames := gb.counters.frames + 1 } }
  if DmaPpu.lcd_on gb.ppu then
    { gb with counters := { gb.counters with vblanks := gb.counters.vblanks + 1 } }
  else gb

def dot (gb : Gb P A) : Gb P A :=
  let gb := take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu }
  let gb := if DmaPpu.vblank_started gb.ppu then count_frame gb else gb
  -- the sound unit stands still in STOP mode
  if gb.stop_mode then gb else { gb with apu := ClockApu.tick gb.apu }

/-- One tick: a PPU dot on every second one, the cartridge crystal on every 256th. -/
def tick (gb : Gb P A) : Gb P A :=
  let gb := { gb with tick_phase := gb.tick_phase + 1,
                      counters := { gb.counters with ticks := gb.counters.ticks + 1 } }
  let gb := if gb.tick_phase &&& 1 == 0 then dot gb else gb
  if gb.tick_phase == 0 then { gb with cart := gb.cart.tick } else gb

/-- The system counter and the serial clock, unless STOP mode stands them still. -/
def counter_t (gb : Gb P A) : Gb P A :=
  if gb.stop_mode then gb
  else
    let (t, edges) := gb.timer.tick (apu_bit gb.double_speed) 0
    let gb := apply_edges { gb with timer := t } edges
    let (s, done) := gb.serial.tick
    let gb := { gb with serial := s }
    if done then { gb with iflag := gb.iflag ||| 0x08 } else gb

def ticks_n : Nat → Gb P A → Gb P A
  | 0, gb => gb
  | n + 1, gb => ticks_n n (tick gb)

def t_cycle (gb : Gb P A) : Gb P A :=
  let gb := counter_t gb
  ticks_n (ticks_per_t gb) gb

def run_t : Nat → Gb P A → Gb P A
  | 0, gb => gb
  | n + 1, gb => run_t n (t_cycle gb)

end Ratboy.Gb.Clock
