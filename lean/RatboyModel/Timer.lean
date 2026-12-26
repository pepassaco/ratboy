/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/tima.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
/-! The 16-bit system counter and the timer (`crates/gb/src/timer.rt`), one Lean function per
Rattle function, same names. A step returns the new timer and what it produced. Sources for the
behaviour are cited in `timer.rt`; this file is a transliteration of it. -/

namespace Ratboy.Timer

inductive Reload where
  | Idle
  | Overflowed
  | Reloaded
deriving Repr, DecidableEq, Inhabited

structure Edges where
  irq : Bool := false
  apu_fall : Bool := false
  apu_rise : Bool := false
  serial_fall : Bool := false
deriving Repr, DecidableEq, Inhabited

structure Timer where
  counter : UInt16 := 0
  tima : UInt8 := 0
  tma : UInt8 := 0
  tac : UInt8 := 0
  reload : Reload := .Idle
  reload_t : UInt8 := 0
  irq_sent : Bool := false
deriving Repr, DecidableEq, Inhabited

def RELOAD_T : UInt8 := 4

def tac_bit (tac : UInt8) : UInt16 :=
  match (tac &&& 3).toNat with
  | 0 => 512
  | 1 => 8
  | 2 => 32
  | _ => 128

def apu_bit (double_speed : Bool) : UInt16 := if double_speed then 8192 else 4096

def serial_bit (fast : Bool) : UInt16 := if fast then 8 else 256

def Timer.power_on (counter : UInt16) : Timer := { counter := counter }

def Timer.div (t : Timer) : UInt8 := (t.counter >>> 8).toUInt8

/-- The input of the timer's falling-edge detector. -/
def signal (counter : UInt16) (tac : UInt8) : Bool :=
  (tac &&& 4 != 0) && (counter &&& tac_bit tac != 0)

def Timer.increment (t : Timer) : Timer :=
  if t.tima == 0xFF then
    { t with tima := 0, reload := .Overflowed, reload_t := RELOAD_T, irq_sent := false }
  else { t with tima := t.tima + 1 }

/-- The overflow sequence's part of one T-cycle: the new timer and whether IF is requested. -/
def Timer.step_reload (t : Timer) : Timer × Bool :=
  match t.reload with
  | .Overflowed =>
    let t := { t with reload_t := t.reload_t - 1 }
    if t.reload_t == 0 then
      ({ t with tima := t.tma, reload := .Reloaded, reload_t := RELOAD_T }, !t.irq_sent)
    else (t, false)
  | .Reloaded =>
    let t := { t with reload_t := t.reload_t - 1 }
    if t.reload_t == 0 then ({ t with reload := .Idle }, false) else (t, false)
  | .Idle => (t, false)

/-- The counter's part of one T-cycle: it advances and TIMA follows the falling edge. -/
def Timer.step_count (t : Timer) : Timer :=
  let old := t.counter
  let t' := { t with counter := old + 1 }
  if signal old t.tac && !signal (old + 1) t.tac then t'.increment else t'

/-- One CPU T-cycle. -/
def Timer.tick (t : Timer) (apu_mask serial_mask : UInt16) : Timer × Edges :=
  let old := t.counter
  let new := old + 1
  let (t1, irq) := t.step_reload
  (t1.step_count,
    { irq := irq
      apu_fall := old &&& ~~~new &&& apu_mask != 0
      apu_rise := new &&& ~~~old &&& apu_mask != 0
      serial_fall := old &&& ~~~new &&& serial_mask != 0 })

/-- An increment caused by a register write; returns whether the interrupt was requested. -/
def Timer.glitch_increment (t : Timer) : Timer × Bool :=
  if t.tima == 0xFF then ({ t with tima := t.tma, reload := .Idle }, true)
  else ({ t with tima := t.tima + 1 }, false)

/-- A write to DIV ($FF04). -/
def Timer.write_div (t : Timer) (apu_mask serial_mask : UInt16) : Timer × Edges :=
  let old := t.counter
  let (t1, irq) : Timer × Bool :=
    if t.tac &&& 4 != 0 then
      let (t0, irq0) : Timer × Bool :=
        if t.reload == .Overflowed && !t.irq_sent then ({ t with irq_sent := true }, true)
        else (t, false)
      if old &&& tac_bit t0.tac != 0 then
        let (t', g) := t0.glitch_increment
        (t', irq0 || g)
      else (t0, irq0)
    else (t, false)
  ({ t1 with counter := 0 },
    { irq := irq, apu_fall := old &&& apu_mask != 0, serial_fall := old &&& serial_mask != 0 })

/-- The speed switch's DIV reset. -/
def Timer.speed_switch_reset (t : Timer) (apu_mask serial_mask : UInt16) : Timer × Edges :=
  let extra : Bool :=
    if 5 ≤ (t.tac &&& 7) then
      let bit := tac_bit t.tac
      let period := bit <<< 1
      t.counter &&& (period - 1) == bit - 4
    else false
  let (t1, irq) : Timer × Bool := if extra then t.glitch_increment else (t, false)
  let (t2, e) := t1.write_div apu_mask serial_mask
  (t2, { irq := irq || e.irq, apu_fall := e.apu_fall, serial_fall := e.serial_fall })

def Timer.reset_counter (t : Timer) (apu_mask serial_mask : UInt16) : Timer × Edges :=
  t.write_div apu_mask serial_mask

/-- `timer.rt` `agb_tac_tick`: the Game Boy Advance family's extra tick on a TAC write that
enables the timer. -/
def agb_tac_tick (old new : UInt8) (c : UInt16) : Bool :=
  let o : Bool := c &&& tac_bit old != 0
  let n : Bool := c &&& tac_bit new != 0
  let one_two : Bool := (old &&& 3 == 1) && (new &&& 3 == 2)
  let c9 : Bool := c &&& 0x200 != 0
  if old &&& 4 == 0 then o && (!n || (one_two && !c9)) else o && one_two && n && !c9

/-- TAC ($FF07); returns whether the timer interrupt was requested. -/
def Timer.write_tac (t : Timer) (v : UInt8) (agb : Bool) : Timer × Bool :=
  let new_tac := v &&& 7
  if new_tac != t.tac then
    let c := t.counter
    let old_bit : Bool := c &&& tac_bit t.tac != 0
    let new_bit : Bool := c &&& tac_bit new_tac != 0
    let (t1, irq) : Timer × Bool :=
      if t.tac &&& 4 != 0 then
        let irq0 : Bool := t.reload == .Overflowed && !t.irq_sent
        let t0 := { t with reload := .Idle }
        let new_signal : Bool := (new_tac &&& 4 != 0) && new_bit
        if old_bit && !new_signal then
          let (t', g) := t0.glitch_increment
          (t', irq0 || g)
        else (t0, irq0)
      else (t, false)
    let t2 :=
      if (new_tac &&& 4 != 0) && agb && agb_tac_tick t.tac new_tac c then t1.increment
      else t1
    ({ t2 with tac := new_tac }, irq)
  else ({ t with tac := new_tac }, false)

/-- TIMA ($FF05). -/
def Timer.write_tima (t : Timer) (v : UInt8) : Timer :=
  match t.reload with
  | .Overflowed => { t with tima := v, reload := .Idle }
  | .Reloaded => t
  | .Idle => { t with tima := v }

/-- TMA ($FF06). -/
def Timer.write_tma (t : Timer) (v : UInt8) : Timer :=
  let t := { t with tma := v }
  if t.reload == .Reloaded then { t with tima := v } else t

def Timer.read_tac (t : Timer) : UInt8 := 0xF8 ||| t.tac

end Ratboy.Timer
