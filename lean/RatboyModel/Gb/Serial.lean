/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Gb.Console
/-! The serial port (`crates/gb/src/serial.rt`), one function per Rust function. The Rust
`tick` subtracts 1 from `left` and aborts at 0; `active` implies `left > 0`, and the model
wraps there. -/

namespace Ratboy.Gb

def Serial.idle : Serial := {}

def Serial.period (s : Serial) : UInt32 := if s.fast then 16 else 512

/-- Bits that should remain with `left` T-cycles to go. -/
def Serial.cnt_for (s : Serial) (left : UInt32) : UInt8 :=
  ((left + s.period - 1) / s.period).toUInt8

/-- The `while cnt > target` loop of `tick`. -/
def Serial.shift_to (target : UInt8) : Nat → Serial → Serial
  | 0, s => s
  | fuel + 1, s =>
    if s.cnt > target then
      Serial.shift_to target fuel { s with sb := (s.sb <<< 1) ||| 1, cnt := s.cnt - 1 }
    else s

/-- One CPU T-cycle. True when the transfer just ended. -/
def Serial.tick (s : Serial) : Serial × Bool :=
  if !s.active then (s, false)
  else
    let s := { s with left := s.left - 1 }
    let s := Serial.shift_to (s.cnt_for s.left) 256 s
    if s.left == 0 then ({ s with active := false, sc := s.sc &&& 0x7F }, true)
    else (s, false)

def Serial.read_sc (s : Serial) (cgb : Bool) : UInt8 :=
  if cgb then s.sc ||| 0x7C else s.sc ||| 0x7E

/-- A write to SC; the byte sent when an internal-clock transfer starts. -/
def Serial.write_sc (s : Serial) (v : UInt8) (cgb : Bool) (counter : UInt16) :
    Serial × Option UInt8 :=
  let s := { s with sc := v &&& (if cgb then 0x83 else 0x81), cnt := 8 }
  if v &&& 0x81 != 0x81 then ({ s with active := false }, none)
  else
    let s := { s with fast := cgb && v &&& 0x02 != 0 }
    let align : UInt32 := if s.fast then 8 else 0x100
    let since := counter.toUInt32 % align
    ({ s with left := 8 * s.period - since, active := true }, some s.sb)

/-- The system counter was cleared by a DIV write. -/
def Serial.div_reset (s : Serial) : Serial :=
  if !s.active || s.left == 0 then s
  else
    let align : UInt32 := if s.fast then 8 else 0x100
    let half := align / 2
    let m := (align - s.left % align) % align
    let n : Int :=
      if m < half then (s.left + m).toNat else (s.left.toNat : Int) + m.toNat - align.toNat
    let left : UInt32 := if n < 0 then 0 else UInt32.ofNat n.toNat
    { s with left := if left == 0 then 1 else left }

end Ratboy.Gb
