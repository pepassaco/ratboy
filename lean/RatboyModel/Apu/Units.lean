/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/sound/envelope_unit.cpp, length_counter.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
/-! The envelope and length units (`crates/apu/src/gsr/units.rt`), one Lean function per Rattle
function, same names. `u8`/`u16`/`i32` are `UInt8`/`UInt16`/`Int32`, which wrap. A `&mut` method
returns the new value, paired with the Rattle result when there is one. -/

namespace Ratboy.Apu

/-- No event pending. -/
def OFF : Int32 := 0x7FFFFFFF

/-- `x as i32` of a `u8` or `u16`. -/
def i32u8 (x : UInt8) : Int32 := Int32.ofNat x.toNat
def i32u16 (x : UInt16) : Int32 := Int32.ofNat x.toNat

/-- Counts a pending event one step down; true when it is due. -/
def due (cd : Int32) : Int32 × Bool :=
  if cd == OFF then (cd, false) else (cd - 1, decide (cd - 1 ≤ 0))

structure Envelope where
  cd : Int32
  nr2 : UInt8
  volume : UInt8
deriving Repr, DecidableEq, Inhabited

def Envelope.power_on : Envelope := { cd := OFF, nr2 := 0, volume := 0 }

def Envelope.dac_on (e : Envelope) : Bool := e.nr2 &&& 0xF8 != 0

/-- r717 `EnvelopeUnit::event`. -/
def Envelope.step (e : Envelope) : Envelope :=
  let (cd, d) := due e.cd
  let e := { e with cd := cd }
  if !d then e else
  let period : Int32 := i32u8 (e.nr2 &&& 7)
  if period == 0 then { e with cd := e.cd + ((8 : Int32) <<< 15) }
  else
    let next := if e.nr2 &&& 8 != 0 then e.volume + 1 else e.volume - 1
    if next < 0x10 then { e with volume := next, cd := e.cd + (period <<< 15) }
    else { e with cd := OFF }

/-- NRx2 write ("zombie mode"). The flag says whether the DAC is now off. -/
def Envelope.write_nr2 (e : Envelope) (value : UInt8) : Envelope × Bool :=
  let v :=
    if (e.nr2 &&& 7 == 0) && (e.cd != OFF) then e.volume + 1
    else if e.nr2 &&& 8 == 0 then e.volume + 2
    else e.volume
  let v := if (e.nr2 ^^^ value) &&& 8 != 0 then 0x10 - v else v
  let e' := { e with volume := v &&& 0x0F, nr2 := value }
  (e', !e'.dac_on)

/-- Trigger at time `cc`. The flag says whether the DAC is off. -/
def Envelope.trigger (e : Envelope) (cc : UInt16) : Envelope × Bool :=
  let period : Int32 := i32u8 (e.nr2 &&& 7)
  let period := if period == 0 then 8 else period
  let period := if (cc + 2) &&& 0x7000 == 0 then period + 1 else period
  let phase : Int32 := i32u16 ((cc - 0x1000) &&& 0x7FFF)
  -- Every field written out: with `{ e with … }` the kernel recurses without end on an opaque `e`.
  let e' : Envelope := { cd := period * 0x8000 - phase, nr2 := e.nr2, volume := e.nr2 >>> 4 }
  (e', !e'.dac_on)

structure Length where
  /-- Distance to expiry, `OFF` while the counter is not enabled. -/
  cd : Int32
  /-- The counter's value while not enabled. -/
  count : UInt16
deriving Repr, DecidableEq, Inhabited

def Length.power_on (count : UInt16) : Length := { cd := OFF, count := count }

/-- `Length::until`: time until a counter holding `count` expires. -/
def Length.until_ (count cc : UInt16) : Int32 := (i32u16 count <<< 13) - i32u16 (cc &&& 0x1FFF)

/-- The flag is true when the counter expires on this step. -/
def Length.step (l : Length) : Length × Bool :=
  let (cd, d) := due l.cd
  if !d then ({ l with cd := cd }, false) else ({ l with cd := OFF, count := 0 }, true)

/-- The counter's value at time `cc`, whether or not it is running. -/
def Length.remaining (l : Length) (cc : UInt16) : UInt16 :=
  if l.cd != OFF then ((l.cd + i32u16 (cc &&& 0x1FFF)) >>> 13).toInt16.toUInt16 else l.count

/-- NRx1 write; `mask` is $3F, or $FF for the wave channel. -/
def Length.write_nr1 (_l : Length) (value : UInt8) (mask : UInt16) (nr4 : UInt8) (cc : UInt16) : Length :=
  let count := (~~~(value.toUInt16) &&& mask) + 1
  { count := count, cd := if nr4 &&& 0x40 != 0 then Length.until_ count cc else OFF }

/-- NRx4 write. The flag says whether the extra length clock turns the channel off. -/
def Length.write_nr4 (l : Length) (old new : UInt8) (mask cc : UInt16) : Length × Bool :=
  let count :=
    if l.cd != OFF then ((l.cd + i32u16 (cc &&& 0x1FFF)) >>> 13).toInt16.toUInt16 else l.count
  let dec : UInt16 := if new &&& 0x40 != 0 then (~~~cc >>> 12) &&& 1 else 0
  let first := (new &&& 0x40 != 0) && (old &&& 0x40 == 0) && (count != 0)
  let count := if first then count - dec else count
  let expired := first && (count == 0)
  let count := if (new &&& 0x80 != 0) && (count == 0) then mask + 1 - dec else count
  let cd := if (new &&& 0x40 != 0) && (count != 0) then Length.until_ count cc else OFF
  ({ cd := cd, count := count }, expired)

end Ratboy.Apu
