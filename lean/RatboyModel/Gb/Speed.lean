/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.Hdma
/-! STOP, STOP mode and the CGB speed switch (`crates/gb/src/speed.rt`). `read_key1` is in
`Gb/Bus.lean`. -/

namespace Ratboy.Gb.Speed

open Ratboy.Gb Ratboy.Timer

variable {P A : Type} [DmaPpu P] [ClockApu A]

def SWITCH_PAUSE_M : UInt32 := 0x20000 / 4
def RESET_AFTER_WAKE_M : UInt32 := 2

/-- `reset_counter`: the STOP or speed-switch reset of the system counter. -/
def reset_counter (gb : Gb P A) (switching : Bool) : Gb P A :=
  let r := if switching then gb.timer.speed_switch_reset (apu_bit gb.double_speed) 0
           else gb.timer.reset_counter (apu_bit gb.double_speed) 0
  let gb := { gb with timer := r.1 }
  let gb := if r.2.irq then { gb with iflag := gb.iflag ||| 0x04 } else gb
  { gb with apu := ApuPort.div_reset gb.apu, serial := gb.serial.div_reset }

/-- With an interrupt already pending, the counter reset waits until after the wake-up. -/
def switch_counter (gb : Gb P A) : Gb P A :=
  if gb.ie &&& gb.iflag &&& 0x1F != 0 then { gb with counter_reset_due := true }
  else reset_counter gb true

/-- `switch_speed`: KEY1 armed. -/
def switch_speed (gb : Gb P A) : Gb P A :=
  let gb := Hdma.speed_switch (switch_counter gb)
  let gb := { gb with speed_armed := false, double_speed := !gb.double_speed }
  let gb := { gb with apu := ClockApu.set_double_speed gb.apu gb.double_speed }
  { gb with ppu := DmaPpu.set_double_speed gb.ppu gb.double_speed, switch_pause := SWITCH_PAUSE_M }

/-- `after_clock` when the CPU is not stopped. -/
def after_running (gb : Gb P A) : Gb P A :=
  if gb.switch_pause > 0 && gb.counter_reset_due then
    let gb := { gb with switch_pause := gb.switch_pause - 1 }
    if gb.switch_pause == 0 then reset_counter { gb with counter_reset_due := false } true else gb
  else { gb with switch_pause := 0 }

/-- `after_clock` in a pause M-cycle. -/
def after_paused (gb : Gb P A) : Gb P A :=
  let pending := gb.ie &&& gb.iflag &&& 0x1F
  let first := gb.switch_pause == SWITCH_PAUSE_M
  let gb := { gb with switch_pause := gb.switch_pause - 1 }
  if (pending != 0 && !first) || gb.switch_pause == 0 then
    { gb with switch_pause := if gb.counter_reset_due then RESET_AFTER_WAKE_M else 0,
              cpu := Cpu.leave_stop gb.cpu }
  else gb

/-- STOP mode. -/
def enter_stop_mode (gb : Gb P A) : Gb P A :=
  let gb := reset_counter gb false
  { gb with stop_mode := true, ppu := DmaPpu.set_stopped gb.ppu true }

/-- `after_clock`. -/
def after_clock (gb : Gb P A) : Gb P A :=
  if !(gb.cpu.phase == .stopped) then after_running gb
  else if gb.switch_pause > 0 then after_paused gb
  else if gb.stop_mode then gb
  else if gb.cgb_mode && gb.speed_armed then switch_speed gb
  else enter_stop_mode gb

/-- `stop_wake`: a selected line low ends STOP mode. -/
def stop_wake (gb : Gb P A) : Gb P A :=
  if gb.stop_mode && gb.joypad.lines != 0x0F then
    { gb with stop_mode := false, ppu := DmaPpu.set_stopped gb.ppu false,
              cpu := Cpu.leave_stop gb.cpu }
  else gb

end Ratboy.Gb.Speed
