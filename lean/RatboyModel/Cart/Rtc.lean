/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- `Rtc.set_counted` is derived from Gambatte-Speedrun r717 libgambatte/src/mem/rtc.cpp
-- (GPL-2.0-only), Copyright (C) 2007 sinamas and contributors.
/-! The MBC3 real-time clock (`crates/cart/src/rtc.rt`, and `seconds_counted` / `set_counted`
of `rtc_r717.rt`, which the save files use). Only the hardware behaviour: the Rattle `r717`
flag is always false (`lib.rt` `build`), so the fields it alone uses are not here. -/

namespace Ratboy.Cart

def TICKS_PER_SECOND : UInt32 := 32768

/-- The five latched registers (`latched[0..5]`). -/
structure Latched where
  seconds : UInt8 := 0
  minutes : UInt8 := 0
  hours : UInt8 := 0
  days_low : UInt8 := 0
  days_high : UInt8 := 0
deriving Repr, DecidableEq, Inhabited

structure Rtc where
  seconds : UInt8 := 0
  minutes : UInt8 := 0
  hours : UInt8 := 0
  days_low : UInt8 := 0
  days_high : UInt8 := 0
  sub : UInt32 := 0
  latched : Latched := {}
  /-- Whether the last write to $6000-$7FFF was $00. -/
  armed : Bool := false
deriving Repr, DecidableEq, Inhabited

def Rtc.halted (r : Rtc) : Bool := r.days_high &&& 0x40 != 0

/-- The nine-bit day count. -/
def Rtc.days (r : Rtc) : Nat := (r.days_high &&& 0x01).toNat * 256 + r.days_low.toNat

def Rtc.add_days (r : Rtc) (n : Nat) : Rtc :=
  let total := r.days + n
  let high := if 512 ≤ total then r.days_high ||| 0x80 else r.days_high
  { r with
    days_low := UInt8.ofNat (total % 256)
    days_high := (high &&& 0xC0) ||| UInt8.ofNat (total / 256 % 2) }

def Rtc.second (r : Rtc) : Rtc :=
  let s := (r.seconds + 1) &&& 0x3F
  if s != 60 then { r with seconds := s } else
  let m := (r.minutes + 1) &&& 0x3F
  if m != 60 then { r with seconds := 0, minutes := m } else
  let h := (r.hours + 1) &&& 0x1F
  if h != 24 then { r with seconds := 0, minutes := 0, hours := h } else
  Rtc.add_days { r with seconds := 0, minutes := 0, hours := 0 } 1

def Rtc.tick (r : Rtc) : Rtc :=
  if r.halted then r
  else
    let sub := r.sub + 1
    if TICKS_PER_SECOND ≤ sub then Rtc.second { r with sub := 0 } else { r with sub := sub }

def Rtc.out_of_range (r : Rtc) : Bool := 60 ≤ r.seconds || 60 ≤ r.minutes || 24 ≤ r.hours

/-- The closed form for `left` seconds, from in-range registers. -/
def Rtc.add_seconds_in_range (r : Rtc) (left : Nat) : Rtc :=
  let total := r.seconds.toNat + 60 * r.minutes.toNat + 3600 * r.hours.toNat + left % 86400
  Rtc.add_days
    { r with
      seconds := UInt8.ofNat (total % 60)
      minutes := UInt8.ofNat (total / 60 % 60)
      hours := UInt8.ofNat (total / 3600 % 24) }
    (left / 86400 + total / 86400)

/-- `n` seconds at once: one by one while a register is out of range, then in closed form. -/
def Rtc.advance_seconds (r : Rtc) : Nat → Rtc
  | 0 => r.add_seconds_in_range 0
  | left + 1 =>
    if r.out_of_range then Rtc.advance_seconds r.second left
    else r.add_seconds_in_range (left + 1)

def Rtc.advance (r : Rtc) (ticks : Nat) : Rtc :=
  if r.halted then r
  else
    let total := r.sub.toNat + ticks % 32768
    Rtc.advance_seconds { r with sub := UInt32.ofNat (total % 32768) } (ticks / 32768 + total / 32768)

def Rtc.latch (r : Rtc) : Rtc :=
  { r with latched := ⟨r.seconds, r.minutes, r.hours, r.days_low, r.days_high⟩ }

def Rtc.read (r : Rtc) (reg : UInt8) : UInt8 :=
  match reg.toNat with
  | 0 => r.latched.seconds &&& 0x3F
  | 1 => r.latched.minutes &&& 0x3F
  | 2 => r.latched.hours &&& 0x1F
  | 3 => r.latched.days_low
  | _ => r.latched.days_high &&& 0xC1

def Rtc.write (r : Rtc) (reg v : UInt8) : Rtc :=
  match reg.toNat with
  | 0 => { r with seconds := v &&& 0x3F, sub := 0 }
  | 1 => { r with minutes := v &&& 0x3F }
  | 2 => { r with hours := v &&& 0x1F }
  | 3 => { r with days_low := v }
  | _ => { r with days_high := v &&& 0xC1 }

def Rtc.seconds_counted (r : Rtc) : Nat :=
  r.days * 86400 + r.hours.toNat * 3600 + r.minutes.toNat * 60 + r.seconds.toNat

def Rtc.set_counted (r : Rtc) (secs : Nat) (sub : UInt32) : Rtc :=
  let r := { r with seconds := 0, minutes := 0, hours := 0, days_low := 0,
                    days_high := r.days_high &&& 0x40 }
  { r.advance_seconds secs with sub := sub }

end Ratboy.Cart
