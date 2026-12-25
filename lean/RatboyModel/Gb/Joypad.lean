/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.Console
/-! JOYP and the joypad interrupt (`crates/gb/src/joypad.rt`). -/

namespace Ratboy.Gb

def Joypad.power_on : Joypad := {}

/-- P10-P13 now (1 = high). -/
def Joypad.lines_now (j : Joypad) : UInt8 :=
  let low : UInt8 := 0x0F
  let low := if j.select &&& 0x10 == 0 then low &&& ~~~(j.buttons >>> 4) else low
  let low := if j.select &&& 0x20 == 0 then low &&& ~~~(j.buttons &&& 0x0F) else low
  low &&& 0x0F

def Joypad.read (j : Joypad) : UInt8 := 0xC0 ||| (j.select &&& 0x30) ||| j.lines_now

variable {P A : Type}

/-- `joypad::update`. -/
def joypad_update (gb : Gb P A) : Gb P A :=
  let now := gb.joypad.lines_now
  { gb with
    iflag := if gb.joypad.lines == 0x0F && now != 0x0F then gb.iflag ||| 0x10 else gb.iflag
    joypad := { gb.joypad with lines := now }
    cpu := { gb.cpu with joypad_held := now != 0x0F } }

/-- `joypad::write`. -/
def joypad_write (gb : Gb P A) (v : UInt8) : Gb P A :=
  joypad_update { gb with joypad := { gb.joypad with select := v &&& 0x30 } }

end Ratboy.Gb
