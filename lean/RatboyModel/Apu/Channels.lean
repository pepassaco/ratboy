/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/sound/duty_unit.cpp, channel1.cpp, channel2.cpp, channel3.cpp, channel4.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Apu.Units
/-! The four channels' own state and functions (`gsr/square.rt`, `sweep.rt`, `wave.rt`,
`noise.rt`, the parts that do not need the whole unit). -/

namespace Ratboy.Apu

/-- The four duty waveforms, one byte each, bit n = position n. -/
def DUTIES : UInt32 := 0x7EE18180

/-- For each duty, the position at which the output goes from low to high. -/
def RISE (duty : UInt8) : UInt8 :=
  match (duty &&& 3).toNat with
  | 0 => 7
  | 1 => 7
  | 2 => 5
  | _ => 1

structure Square where
  cd : Int32
  period : UInt16
  pos : UInt8
  duty : UInt8
  high : Bool
  env : Envelope
  length : Length
  nr4 : UInt8
  master : Bool
  reloaded : Bool
deriving Repr, DecidableEq, Inhabited

def Square.power_on : Square :=
  { cd := OFF, period := 4096, pos := 0, duty := 0, high := false, env := Envelope.power_on,
    length := Length.power_on 0, nr4 := 0, master := false, reloaded := false }

/-- At APU power-on. -/
def Square.reset (s : Square) : Square :=
  { s with pos := 0, high := false, cd := OFF, env := { s.env with cd := OFF }, reloaded := false }

def Square.freq (s : Square) : UInt16 := (2048 : UInt16) - (s.period >>> 1)

/-- Takes effect at the next duty position. -/
def Square.set_freq (s : Square) (freq : UInt16) : Square :=
  { s with period := (2048 - freq) * 2, reloaded := false }

/-- The duty counter reloaded less than `steps` APU steps ago. -/
def Square.fresh (s : Square) (steps : Int32) : Bool :=
  s.reloaded && decide (s.cd > i32u16 s.period - steps)

def Square.write_freq (s : Square) (freq : UInt16) : Square :=
  if !s.fresh 3 then s.set_freq freq
  else
    let age := i32u16 s.period - s.cd
    let s' := s.set_freq freq
    { s' with cd := i32u16 s'.period - age, reloaded := true }

def Square.output (s : Square) : UInt8 := if s.master && s.high then s.env.volume else 0

/-- What PCM12 shows on CGB-C: 0 for two steps after the output rises. -/
def Square.pcm (s : Square) : UInt8 :=
  if s.fresh 2 && (s.pos == RISE s.duty) then 0 else s.output

/-- The next duty position. -/
def Square.advance (s : Square) : Square :=
  let pos := (s.pos + 1) &&& 7
  { s with pos := pos,
           high := (DUTIES >>> ((s.duty &&& 3).toUInt32 * 8 + pos.toUInt32)) &&& 1 != 0 }

def Square.step_duty (s : Square) : Square :=
  let (cd, d) := due s.cd
  if !d then { s with cd := cd }
  else ({ s with cd := cd + i32u16 s.period, reloaded := true }).advance

def Square.step_envelope_and_length (s : Square) : Square :=
  let env := s.env.step
  let (len, expired) := s.length.step
  { s with env := env, length := len, master := if expired then false else s.master }

def Square.write_nr1 (s : Square) (value : UInt8) (cc : UInt16) : Square :=
  { s with length := s.length.write_nr1 value 0x3F s.nr4 cc, duty := value >>> 6 }

def Square.write_nr2 (s : Square) (value : UInt8) : Square :=
  let (env, off) := s.env.write_nr2 value
  { s with env := env, master := if off then false else s.master }

def Square.write_nr3 (s : Square) (value : UInt8) : Square :=
  s.write_freq ((s.freq &&& 0x700) ||| value.toUInt16)

/-- The duty unit's part of an NRx4 write. -/
def Square.write_duty_nr4 (s : Square) (value : UInt8) (cc odd : UInt16) (on : Bool) : Square :=
  let s := s.write_freq (((value &&& 7).toUInt16 <<< 8) ||| (s.freq &&& 0xFF))
  if value &&& 0x80 != 0 then
    let early : Int32 := if on then 2 else 0
    { s with cd := i32u16 s.period + 4 - early - i32u16 ((cc ^^^ odd) &&& 1), reloaded := false }
  else s

def Square.write_length_nr4 (s : Square) (value : UInt8) (cc : UInt16) : Square :=
  let (len, expired) := s.length.write_nr4 s.nr4 value 0x3F cc
  { s with length := len, master := if expired then false else s.master }

structure Sweep where
  cd : Int32
  shadow : UInt16
  nr0 : UInt8
  /-- A subtraction was computed since the last trigger. -/
  neg : Bool
deriving Repr, DecidableEq, Inhabited

def Sweep.power_on : Sweep := { cd := OFF, shadow := 0, nr0 := 0, neg := false }

structure Wave where
  dac : Bool
  nr3 : UInt8
  nr4 : UInt8
  length : Length
  cd : Int32
  just_read : Bool
  pos : UInt8
  shift : UInt8
  buf : UInt8
  master : Bool
deriving Repr, DecidableEq, Inhabited

def Wave.power_on : Wave :=
  { dac := false, nr3 := 0, nr4 := 0, length := Length.power_on 0x100, cd := OFF,
    just_read := false, pos := 0, shift := 4, buf := 0, master := false }

def Wave.period (w : Wave) : Int32 := (0x800 : Int32) - ((i32u8 (w.nr4 &&& 7) <<< 8) ||| i32u8 w.nr3)

def Wave.stop (w : Wave) : Wave := { w with master := false, cd := OFF }

def Wave.output (w : Wave) : UInt8 :=
  if !w.master then 0
  else
    let nibble := if w.pos &&& 1 != 0 then w.buf &&& 0x0F else w.buf >>> 4
    nibble >>> (w.shift &&& 7)

structure Noise where
  env : Envelope
  length : Length
  nr3 : UInt8
  /-- The ripple counter, 14 bits. -/
  counter : UInt16
  /-- 15 bits; the output is high while bit 0 is clear. -/
  reg : UInt16
  cd : Int32
  live : Bool
  nr4 : UInt8
  master : Bool
deriving Repr, DecidableEq, Inhabited

/-- APU steps between two steps of the noise counter (`noise.rt` `prescale`). -/
def prescale (nr3 : UInt8) : Int32 :=
  let ratio := nr3 &&& 7
  if ratio == 0 then 2 else i32u8 ratio * 4

/-- The counter bit NR43 selects to clock the register; none for shifts 14 and 15. -/
def tap (counter : UInt16) (nr3 : UInt8) : Bool :=
  let shift := nr3 >>> 4
  decide (shift < 14) && ((counter >>> (shift &&& 15).toUInt16) &&& 1 != 0)

def Noise.power_on : Noise :=
  { env := Envelope.power_on, length := Length.power_on 0, nr3 := 0, counter := 0, reg := 0xFF, cd := 4,
    live := true, nr4 := 0, master := false }

/-- r717 `Lfsr::disableMaster`, with the channel flag. -/
def Noise.stop (n : Noise) : Noise := { n with master := false, live := false, reg := 0x7FFF }

/-- At APU power-on. -/
def Noise.reset (n : Noise) : Noise :=
  let n := ({ n with nr3 := 0, counter := 0 }).stop
  { n with cd := 4, env := { n.env with cd := OFF } }

def Noise.shift (n : Noise) : Noise :=
  if n.nr3 ≥ 0xE0 then n
  else
    let shifted := n.reg >>> 1
    let feedback := (n.reg ^^^ shifted) &&& 1
    let reg := shifted ||| (feedback <<< 14)
    let reg := if n.nr3 &&& 8 != 0 then (reg &&& ~~~(0x40 : UInt16)) ||| (feedback <<< 6) else reg
    { n with reg := reg }

def Noise.output (n : Noise) : UInt8 := if n.reg &&& 1 == 0 then n.env.volume else 0

def Noise.quieten (n : Noise) : Noise := if !n.master then { n with live := false } else n

end Ratboy.Apu
