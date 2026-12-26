/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/sound.cpp, sound.h, sound/channel1.cpp, channel3.cpp, channel4.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Apu.Channels
/-! The sound unit (`crates/apu/src/gsr.rt`) and the `Gsr` methods of `square.rt`, `sweep.rt`,
`wave.rt` and `noise.rt`. -/

namespace Ratboy.Apu

/-- Index of NR50 and NR51 in `Gsr.regs`; a register's index is `addr - $FF10`. -/
def NR50 : Nat := 0x14
def NR51 : Nat := 0x15
/-- Index of wave RAM ($FF30). -/
def WAVE_RAM : Nat := 0x20

/-- What leaves the APU (`lib.rt`). -/
structure Levels where
  ch : Vector UInt8 4
  nr50 : UInt8
  nr51 : UInt8
  dacs : UInt8
deriving Repr, DecidableEq, Inhabited

structure Gsr where
  cgb : Bool
  /-- The CGB core of the Game Boy Advance family (`ApuModel::Agb`). -/
  agb : Bool
  double_speed : Bool
  lu_odd : Bool
  dot_phase : Bool
  skip : UInt8
  cc : UInt16
  enabled : Bool
  regs : Vector UInt8 0x30
  ch1 : Square
  ch2 : Square
  sweep : Sweep
  ch3 : Wave
  ch4 : Noise
deriving DecidableEq

def Gsr.power_on (cgb agb : Bool) (wave_ram : Vector UInt8 16) : Gsr :=
  -- 32 registers, then wave RAM.
  let regs : Vector UInt8 0x30 := Vector.replicate 32 (0 : UInt8) ++ wave_ram
  { cgb := cgb, agb := agb, double_speed := false, lu_odd := true, dot_phase := false, skip := 0, cc := 4,
    enabled := false, regs := regs, ch1 := Square.power_on, ch2 := Square.power_on,
    sweep := Sweep.power_on, ch3 := Wave.power_on, ch4 := Noise.power_on }

/-- r717's power-on wave RAM. -/
def Gsr.default_wave_ram (cgb : Bool) : Vector UInt8 16 :=
  if cgb then
    #v[0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF,
       0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF, 0x00, 0xFF]
  else
    #v[0x71, 0x72, 0xD5, 0x91, 0x58, 0xBB, 0x2A, 0xFA,
       0xCF, 0x3C, 0x54, 0x75, 0x48, 0xCF, 0x8F, 0xD9]

/-! ## `sweep.rt` -/

/-- The next frequency; an overflow (bit 11) turns the channel off. -/
def Gsr.sweep_frequency (g : Gsr) : Gsr × UInt16 :=
  let shadow := g.sweep.shadow
  let delta := shadow >>> (g.sweep.nr0 &&& 7).toUInt16
  let sub := g.sweep.nr0 &&& 8 != 0
  let g := if sub then { g with sweep := { g.sweep with neg := true } } else g
  let freq := if sub then shadow - delta else shadow + delta
  let g := if freq &&& 2048 != 0 then { g with ch1 := { g.ch1 with master := false } } else g
  (g, freq)

def Gsr.step_sweep (g : Gsr) : Gsr :=
  let (cd, d) := due g.sweep.cd
  let g := { g with sweep := { g.sweep with cd := cd } }
  if !d then g else
  let period : Int32 := i32u8 ((g.sweep.nr0 >>> (4 : UInt8)) &&& (7 : UInt8))
  if period == 0 then { g with sweep := { g.sweep with cd := g.sweep.cd + ((8 : Int32) <<< 14) } }
  else
    let (g, freq) := g.sweep_frequency
    let g :=
      if (freq &&& 2048 == 0) && (g.sweep.nr0 &&& 7 != 0) then
        let g := { g with sweep := { g.sweep with shadow := freq }, ch1 := g.ch1.set_freq freq }
        g.sweep_frequency.1
      else g
    { g with sweep := { g.sweep with cd := g.sweep.cd + (period <<< 14) } }

def Gsr.write_nr10 (g : Gsr) (value : UInt8) : Gsr :=
  let g := if g.sweep.neg && (value &&& 8 == 0) then { g with ch1 := { g.ch1 with master := false } } else g
  { g with sweep := { g.sweep with nr0 := value } }

/-- The sweep part of a channel 1 trigger. -/
def Gsr.trigger_sweep (g : Gsr) : Gsr :=
  let g := { g with sweep := { g.sweep with neg := false, shadow := g.ch1.freq } }
  let period : Int32 := i32u8 ((g.sweep.nr0 >>> (4 : UInt8)) &&& (7 : UInt8))
  let shift : UInt8 := g.sweep.nr0 &&& 7
  let g :=
    if (period != 0) || (shift != 0) then
      let period := if period == 0 then 8 else period
      let cc : Int32 := i32u16 g.cc
      let late : Int32 := if g.cgb then 2 else 0
      let at_ := ((((cc + 2 + late) >>> 14) + period) <<< 14) + 2
      { g with sweep := { g.sweep with cd := at_ - cc } }
    else { g with sweep := { g.sweep with cd := OFF } }
  if shift != 0 then g.sweep_frequency.1 else g

/-! ## `square.rt` -/

def Gsr.step_square1 (g : Gsr) : Gsr :=
  let g := { g with ch1 := g.ch1.step_duty }
  let g := g.step_sweep
  { g with ch1 := g.ch1.step_envelope_and_length }

def Gsr.step_square2 (g : Gsr) : Gsr :=
  let g := { g with ch2 := g.ch2.step_duty }
  { g with ch2 := g.ch2.step_envelope_and_length }

/-- r717's `ref` argument, `!(lastUpdate_ & ds)`. -/
def Gsr.trigger_phase (g : Gsr) : UInt16 := if g.double_speed && g.lu_odd then 0 else 1

def Gsr.write_nr14 (g : Gsr) (value : UInt8) : Gsr :=
  let cc := g.cc
  let odd := g.trigger_phase
  let g := { g with ch1 := g.ch1.write_length_nr4 value cc }
  let on := g.ch1.master
  let g := { g with ch1 := g.ch1.write_duty_nr4 value cc odd on }
  let g := { g with ch1 := { g.ch1 with nr4 := value &&& 0x7F } }
  if value &&& 0x80 != 0 then
    let (env, off) := g.ch1.env.trigger cc
    ({ g with ch1 := { g.ch1 with env := env, master := !off } }).trigger_sweep
  else g

def Gsr.write_nr24 (g : Gsr) (value : UInt8) : Gsr :=
  let cc := g.cc
  let odd := g.trigger_phase
  let g := { g with ch2 := g.ch2.write_length_nr4 value cc }
  let g := { g with ch2 := { g.ch2 with nr4 := value &&& 0x7F } }
  let g :=
    if value &&& 0x80 != 0 then
      let (env, off) := g.ch2.env.trigger cc
      { g with ch2 := { g.ch2 with env := env, master := !off } }
    else g
  let on := g.ch2.master
  { g with ch2 := g.ch2.write_duty_nr4 value cc odd on }

/-- NR10-NR24, by register index. -/
def Gsr.write_square (g : Gsr) (reg : Nat) (value : UInt8) : Gsr :=
  let cc := g.cc
  match reg with
  | 0x00 => g.write_nr10 value
  | 0x01 => { g with ch1 := g.ch1.write_nr1 value cc }
  | 0x02 => { g with ch1 := g.ch1.write_nr2 value }
  | 0x03 => { g with ch1 := g.ch1.write_nr3 value }
  | 0x04 => g.write_nr14 value
  | 0x06 => { g with ch2 := g.ch2.write_nr1 value cc }
  | 0x07 => { g with ch2 := g.ch2.write_nr2 value }
  | 0x08 => { g with ch2 := g.ch2.write_nr3 value }
  | 0x09 => g.write_nr24 value
  | _ => g

/-! ## `wave.rt` -/

def Gsr.step_wave (g : Gsr) : Gsr :=
  let w := { g.ch3 with just_read := false }
  let (cd, d) := due w.cd
  let w := { w with cd := cd }
  let w :=
    if d then
      let pos := (w.pos + 1) &&& (0x1F : UInt8)
      { w with cd := w.cd + w.period, pos := pos,
               buf := g.regs[WAVE_RAM + (pos >>> 1).toNat]!, just_read := true }
    else w
  let (len, expired) := w.length.step
  let w := { w with length := len }
  { g with ch3 := if expired then w.stop else w }

/-- Where an access to $FF30+`offset` lands in `regs`; `none` when the DMG's channel is on and not
reading at that moment, and on the Game Boy Advance family whenever the channel is on (Pan Docs
"Audio Registers": reads $FF, writes ignored). -/
def Gsr.wave_ram_index (g : Gsr) (offset : Nat) : Option Nat :=
  if !g.ch3.master then some (WAVE_RAM + (offset &&& 0x0F))
  else if g.agb || (!g.cgb && !g.ch3.just_read) then none
  else some (WAVE_RAM + ((g.ch3.pos >>> 1) &&& (0x0F : UInt8)).toNat)

/-- DMG: retriggering one step before a read overwrites the start of wave RAM. -/
def Gsr.corrupt_wave_ram (g : Gsr) : Gsr :=
  let at_ := (((g.ch3.pos + 1) >>> 1) &&& (0x0F : UInt8)).toNat
  if at_ < 4 then { g with regs := g.regs.set! WAVE_RAM g.regs[WAVE_RAM + at_]! }
  else
    let block := at_ &&& 12
    Id.run do
      let mut g := g
      for k in [0, 1, 2, 3] do
        g := { g with regs := g.regs.set! (WAVE_RAM + k) g.regs[WAVE_RAM + block + k]! }
      return g

def Gsr.write_nr34 (g : Gsr) (value : UInt8) : Gsr :=
  let (len, expired) := g.ch3.length.write_nr4 g.ch3.nr4 value 0xFF g.cc
  let w := { g.ch3 with length := len }
  let w := if expired then w.stop else w
  let g := { g with ch3 := { w with nr4 := value &&& 0x7F } }
  if (value &&& 0x80 == 0) || !g.ch3.dac then g
  else
    let g := if !g.cgb && (g.ch3.cd == 1) then g.corrupt_wave_ram else g
    { g with ch3 := { g.ch3 with master := true, pos := 0, cd := g.ch3.period + 3 } }

/-- NR30-NR34, by register index. -/
def Gsr.write_wave (g : Gsr) (reg : Nat) (value : UInt8) : Gsr :=
  match reg with
  | 0x0A =>
    let w := { g.ch3 with dac := value &&& 0x80 != 0 }
    { g with ch3 := if !w.dac then w.stop else w }
  | 0x0B => { g with ch3 := { g.ch3 with length := g.ch3.length.write_nr1 value 0xFF g.ch3.nr4 g.cc } }
  | 0x0C =>
    let code := (value >>> 5) &&& (3 : UInt8)
    { g with ch3 := { g.ch3 with shift := if code == 0 then 4 else code - 1 } }
  | 0x0D => { g with ch3 := { g.ch3 with nr3 := value } }
  | 0x0E => g.write_nr34 value
  | _ => g

/-! ## `noise.rt` -/

def Gsr.step_noise (g : Gsr) : Gsr :=
  let n := { g.ch4 with cd := g.ch4.cd - 1 }
  let n :=
    if n.cd ≤ 0 then
      let n := { n with cd := n.cd + prescale n.nr3 }
      let before := tap n.counter n.nr3
      let n := { n with counter := (n.counter + 1) &&& 0x3FFF }
      if !before && tap n.counter n.nr3 && (n.master || n.live) then n.shift else n
    else n
  let n := { n with env := n.env.step }
  let (len, expired) := n.length.step
  let n := { n with length := len }
  { g with ch4 := if expired then n.stop else n }

def Gsr.write_nr44 (g : Gsr) (value : UInt8) : Gsr :=
  let (len, expired) := g.ch4.length.write_nr4 g.ch4.nr4 value 0x3F g.cc
  let n := { g.ch4 with length := len }
  let n := if expired then n.stop else n
  let n := { n with nr4 := value &&& 0x7F }
  if value &&& 0x80 == 0 then { g with ch4 := n }
  else
    let (env, off) := n.env.trigger g.cc
    let n := { n with env := env, master := !off }
    let n := if n.master then { n with reg := 0x7FFF, cd := prescale n.nr3 + 4 } else n
    { g with ch4 := n.quieten }

/-- NR41-NR44, by register index. -/
def Gsr.write_noise (g : Gsr) (reg : Nat) (value : UInt8) : Gsr :=
  match reg with
  | 0x10 => { g with ch4 := { g.ch4 with length := g.ch4.length.write_nr1 value 0x3F g.ch4.nr4 g.cc } }
  | 0x11 =>
    let (env, off) := g.ch4.env.write_nr2 value
    let n := { g.ch4 with env := env }
    { g with ch4 := if off then n.stop else n.quieten }
  | 0x12 =>
    let before := tap g.ch4.counter g.ch4.nr3
    let n := { g.ch4 with nr3 := value }
    { g with ch4 := if !before && tap n.counter value && (n.master || n.live) then n.shift else n }
  | 0x13 => g.write_nr44 value
  | _ => g

/-! ## `gsr.rt` -/

/-- One APU step: `cc` advances and everything due there happens. -/
def Gsr.step (g : Gsr) : Gsr :=
  let g := { g with cc := (g.cc + 1) &&& 0x7FFF }
  g.step_square1.step_square2.step_wave.step_noise

/-- Advances by one dot; the APU steps every second one. -/
def Gsr.tick (g : Gsr) : Gsr :=
  let g := { g with dot_phase := !g.dot_phase }
  if !g.dot_phase then
    if g.skip != 0 then { g with skip := g.skip - 1 } else g.step
  else g

def shifted (cd delta : Int32) : Int32 := if cd == OFF then OFF else cd - delta

/-- Lengths, envelopes and the sweep are times on `cc`: moving `cc` by `delta` changes their
distance. -/
def Gsr.move_clock (g : Gsr) (delta : Int32) : Gsr :=
  { g with
    cc := (g.cc + delta.toInt16.toUInt16) &&& 0x7FFF
    ch1 := { g.ch1 with length := { g.ch1.length with cd := shifted g.ch1.length.cd delta },
                        env := { g.ch1.env with cd := shifted g.ch1.env.cd delta } }
    ch2 := { g.ch2 with length := { g.ch2.length with cd := shifted g.ch2.length.cd delta },
                        env := { g.ch2.env with cd := shifted g.ch2.env.cd delta } }
    ch3 := { g.ch3 with length := { g.ch3.length with cd := shifted g.ch3.length.cd delta } }
    ch4 := { g.ch4 with length := { g.ch4.length with cd := shifted g.ch4.length.cd delta },
                        env := { g.ch4.env with cd := shifted g.ch4.env.cd delta } }
    sweep := { g.sweep with cd := shifted g.sweep.cd delta } }

/-- r717 `PSG::divReset`. -/
def Gsr.div_reset (g : Gsr) : Gsr :=
  let off : UInt32 := if g.double_speed && g.lu_odd then 1 else 0
  let at_ := g.cc.toUInt32 + off
  let new := ((at_ &&& 0xFFFFF000) + 2 * (at_ &&& 0x800)).toInt32 - off.toInt32
  g.move_clock (new - i32u16 g.cc)

/-- r717 `PSG::speedChange`. -/
def Gsr.set_double_speed (g : Gsr) (double_speed : Bool) : Gsr :=
  if double_speed == g.double_speed then g
  else
    let g :=
      if double_speed then
        let g := g.step.step.step.step
        let g := { g with skip := 2 }
        let since : Int32 := i32u16 (g.cc &&& 0xFFF)
        let odd : Int32 := if g.lu_odd then 1 else 0
        g.move_clock (-(since / 2) - odd)
      else
        let g := if g.lu_odd then g.step else g
        { g with lu_odd := !g.lu_odd }
    { g with double_speed := double_speed }

/-- r717 `PSG::reset`, at NR52 power-on. -/
def Gsr.reset (g : Gsr) : Gsr :=
  let off : UInt16 := if g.double_speed && g.lu_odd then 1 else 0
  let at_ := g.cc + off
  let slow : UInt16 := if g.double_speed then 0 else 1
  { g with
    cc := (at_ &&& 0xFFF) + 2 * (~~~(at_ + (1 + slow)) &&& 0x800)
    lu_odd := !g.double_speed
    ch1 := g.ch1.reset
    ch2 := g.ch2.reset
    sweep := { g.sweep with cd := OFF }
    ch3 := { g.ch3 with buf := 0 }
    ch4 := g.ch4.reset }

def Gsr.channel_on (g : Gsr) (i : Nat) : Bool :=
  match i with
  | 0 => g.ch1.master
  | 1 => g.ch2.master
  | 2 => g.ch3.master
  | _ => g.ch4.master

def Gsr.levels (g : Gsr) : Levels :=
  let d1 := g.ch1.env.dac_on
  let d2 := g.ch2.env.dac_on
  let d3 := g.ch3.dac
  let d4 := g.ch4.env.dac_on
  let v1 := if d1 then g.ch1.output else 0
  let v2 := if d2 then g.ch2.output else 0
  let v3 := if d3 then g.ch3.output else 0
  let v4 := if d4 then g.ch4.output else 0
  let dacs : UInt8 := (if d1 then 1 else 0) ||| (if d2 then 2 else 0) ||| (if d3 then 4 else 0)
    ||| (if d4 then 8 else 0)
  { ch := #v[v1, v2, v3, v4], nr50 := g.regs[NR50]!, nr51 := g.regs[NR51]!, dacs := dacs }

/-- Channel 1 in the low nibble, channel 2 in the high one. -/
def Gsr.pcm12 (g : Gsr) : UInt8 := (g.ch2.pcm <<< 4) ||| g.ch1.pcm

def Gsr.pcm34 (g : Gsr) : UInt8 := (g.ch4.output <<< 4) ||| g.ch3.output

end Ratboy.Apu
