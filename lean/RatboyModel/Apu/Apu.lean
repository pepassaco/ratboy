/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/memory.cpp (nontrivial_ff_read, nontrivial_ff_write), sound.cpp, initstate.cpp, sound/duty_unit.cpp, channel3.cpp, channel4.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Apu.Gsr
/-! The CPU's view (`gsr/regs.rt`), the bulk path (`gsr/run.rt`), the post-boot state
(`gsr/boot.rt`) and the `Apu` of `lib.rt`. `u64` dot and step counts are `Nat`: none of the
Rattle arithmetic on them can overflow. -/

namespace Ratboy.Apu

/-! ## `regs.rt` -/

/-- Bits that read as 1, $FF10-$FF2F. -/
def READ_MASK : Vector UInt8 32 :=
  #v[0x80, 0x3F, 0x00, 0xFF, 0xBF,
     0xFF, 0x3F, 0x00, 0xFF, 0xBF,
     0x7F, 0xFF, 0x9F, 0xFF, 0xBF,
     0xFF, 0xFF, 0x00, 0x00, 0xBF,
     0x00, 0x00, 0x70, 0xFF, 0xFF,
     0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF, 0xFF]

/-- NR52's index. -/
def NR52 : Nat := 0x16

def Gsr.read_nr52 (g : Gsr) : UInt8 :=
  if !g.enabled then 0x70
  else
    let v : UInt8 := 0xF0
    let v := if g.channel_on 0 then v ||| 1 else v
    let v := if g.channel_on 1 then v ||| 2 else v
    let v := if g.channel_on 2 then v ||| 4 else v
    if g.channel_on 3 then v ||| 8 else v

/-- Reads $FF10-$FF3F; other addresses read $FF. -/
def Gsr.read (g : Gsr) (addr : UInt16) : UInt8 :=
  if addr < 0xFF10 || addr > 0xFF3F then 0xFF
  else
    let reg := (addr - 0xFF10).toNat
    if reg ≥ WAVE_RAM then
      match g.wave_ram_index (reg - WAVE_RAM) with
      | some at_ => g.regs[at_]!
      | none => 0xFF
    else if reg == NR52 then g.read_nr52
    else g.regs[reg]! ||| READ_MASK[reg]!

def Gsr.write_on (g : Gsr) (reg : Nat) (value : UInt8) : Gsr :=
  let g :=
    if reg < 0x0A then g.write_square reg value
    else if reg < 0x0F then g.write_wave reg value
    else g.write_noise reg value
  { g with regs := g.regs.set! reg value }

/-- Powered off, the DMG still takes the length registers. -/
def Gsr.write_off (g : Gsr) (reg : Nat) (value : UInt8) : Gsr :=
  if g.cgb then g
  else
    match reg with
    | 0x01 | 0x06 =>
      let g := g.write_square reg (value &&& 0x3F)
      { g with regs := g.regs.set! reg (value &&& 0x3F) }
    | 0x0B => g.write_wave reg value
    | 0x10 => g.write_noise reg value
    | _ => g

/-- The loop of `write_power`: registers `reg`, …, `reg + n - 1` are written with 0. -/
def Gsr.write_zeros (g : Gsr) (reg : Nat) : Nat → Gsr
  | 0 => g
  | n + 1 => (g.write_on reg 0).write_zeros (reg + 1) n

/-- The registers go to 0; the four length counters keep their values on a DMG and are 0 on a CGB
(gbdev wiki, "Gameboy sound hardware", "Differences"). -/
def Gsr.power_off (g : Gsr) : Gsr :=
  let len1 := g.ch1.length.remaining g.cc
  let len2 := g.ch2.length.remaining g.cc
  let len3 := g.ch3.length.remaining g.cc
  let len4 := g.ch4.length.remaining g.cc
  let g := g.write_zeros 0 NR52
  if g.cgb then
    { g with ch1 := { g.ch1 with length := { g.ch1.length with count := 0 } },
             ch2 := { g.ch2 with length := { g.ch2.length with count := 0 } },
             ch3 := { g.ch3 with length := { g.ch3.length with count := 0 } },
             ch4 := { g.ch4 with length := { g.ch4.length with count := 0 } } }
  else
    { g with ch1 := { g.ch1 with length := { g.ch1.length with count := len1 } },
             ch2 := { g.ch2 with length := { g.ch2.length with count := len2 } },
             ch3 := { g.ch3 with length := { g.ch3.length with count := len3 } },
             ch4 := { g.ch4 with length := { g.ch4.length with count := len4 } } }

/-- NR52 bit 7 changed. -/
def Gsr.write_power (g : Gsr) (on : Bool) : Gsr :=
  if on == g.enabled then g
  else
    let g := if on then g.reset else g.power_off
    { g with enabled := on }

/-- Writes $FF10-$FF3F; other addresses are ignored. -/
def Gsr.write (g : Gsr) (addr : UInt16) (value : UInt8) : Gsr :=
  if addr < 0xFF10 || addr > 0xFF3F then g
  else
    let reg := (addr - 0xFF10).toNat
    if reg ≥ WAVE_RAM then
      match g.wave_ram_index (reg - WAVE_RAM) with
      | some at_ => { g with regs := g.regs.set! at_ value }
      | none => g
    else if reg == NR52 then g.write_power (value &&& 0x80 != 0)
    else if g.enabled then g.write_on reg value
    else g.write_off reg value

/-! ## `run.rt` -/

/-- `run.rt` `until`: steps until a countdown's event. -/
def until_ (cd : Int32) : Nat :=
  if cd == OFF then 0xFFFFFFFF else if cd < 1 then 1 else cd.toInt.toNat

def down (cd k : Int32) : Int32 := if cd != OFF then cd - k else cd

/-- A generator counting down from `cd` and reloading `period`, over `k` steps: the number of
events, the new countdown, and whether the last step had one. -/
def events (cd period : Int32) (k : Nat) : Nat × Int32 × Bool :=
  let c := cd.toInt.toNat
  if k < c then (0, Int32.ofNat (c - k), false)
  else
    -- A period is never 0 (a forged state could say so).
    let p := if period == 0 then 1 else period.toInt.toNat
    let count := 1 + (k - c) / p
    let rest := c + count * p - k
    (count, Int32.ofNat rest, (k - c) % p == 0)

def skip_duty (s : Square) (k : Nat) : Square :=
  if s.cd == OFF then s
  else
    let (count, cd, _) := events s.cd (i32u16 s.period) k
    let s := { s with cd := cd }
    if count > 0 then
      let s := { s with pos := UInt8.ofNat ((s.pos.toNat + count - 1) % 8) }
      { s.advance with reloaded := true }
    else s

/-- The `while` loop of `skip_noise`. -/
def shift_times (n : Noise) : Nat → Noise
  | 0 => n
  | k + 1 => shift_times n.shift k

def Gsr.skip_wave (g : Gsr) (k : Nat) : Gsr :=
  if g.ch3.cd == OFF then { g with ch3 := { g.ch3 with just_read := false } }
  else
    let (count, cd, last) := events g.ch3.cd g.ch3.period k
    let w := { g.ch3 with cd := cd }
    let w :=
      if count > 0 then
        let pos := UInt8.ofNat ((w.pos.toNat + count) % 32)
        { w with pos := pos, buf := g.regs[WAVE_RAM + (pos >>> 1).toNat]! }
      else w
    { g with ch3 := { w with just_read := last } }

def Gsr.skip_noise (g : Gsr) (k : Nat) : Gsr :=
  let (count, cd, _) := events g.ch4.cd (prescale g.ch4.nr3) k
  let n := { g.ch4 with cd := cd }
  if count = 0 then { g with ch4 := n } else
  let old := (n.counter &&& 0x3FFF).toNat
  let n := { n with counter := UInt16.ofNat ((old + count) % 0x4000) }
  let shift : UInt8 := n.nr3 >>> (4 : UInt8)
  if decide (shift < (14 : UInt8)) && (n.master || n.live) then
    -- Bit `shift` rises each time the counter passes 2^shift modulo 2^(shift + 1).
    let half : Nat := 2 ^ (shift &&& (15 : UInt8)).toNat
    let at_ := old + half
    { g with ch4 := shift_times n ((at_ + count) / (2 * half) - at_ / (2 * half)) }
  else { g with ch4 := n }

/-- The units whose events `quiet_steps` waits for. -/
def Gsr.rare (g : Gsr) : List Int32 :=
  [g.ch1.env.cd, g.ch1.length.cd, g.sweep.cd, g.ch2.env.cd, g.ch2.length.cd, g.ch3.length.cd,
   g.ch4.env.cd, g.ch4.length.cd]

/-- How many steps (at most `most`) can go by before a rare event; 0 if a generator is in a state
the closed form does not cover. -/
def Gsr.quiet_steps (g : Gsr) (most : Nat) : Nat :=
  if (g.ch1.cd != OFF && decide (g.ch1.cd < 1)) || (g.ch2.cd != OFF && decide (g.ch2.cd < 1)) then 0
  else if (g.ch3.cd != OFF && decide (g.ch3.cd < 1)) || decide (g.ch4.cd < 1) then 0
  else
    let first := g.rare.foldl (fun first cd => if until_ cd < first then until_ cd else first)
      (until_ g.ch1.env.cd)
    let quiet := first - 1
    if quiet < most then quiet else most

/-- `k` steps without a rare event. -/
def Gsr.skip_quiet (g : Gsr) (k : Nat) : Gsr :=
  let by_ : Int32 := Int32.ofNat (k % 0x80000000)
  let g := { g with
    cc := UInt16.ofNat ((g.cc.toNat + k) % 0x8000)
    ch1 := skip_duty g.ch1 k
    ch2 := skip_duty g.ch2 k }
  let g := { g with
    ch1 := { g.ch1 with env := { g.ch1.env with cd := down g.ch1.env.cd by_ },
                        length := { g.ch1.length with cd := down g.ch1.length.cd by_ } }
    sweep := { g.sweep with cd := down g.sweep.cd by_ }
    ch2 := { g.ch2 with env := { g.ch2.env with cd := down g.ch2.env.cd by_ },
                        length := { g.ch2.length with cd := down g.ch2.length.cd by_ } }
    ch3 := { g.ch3 with length := { g.ch3.length with cd := down g.ch3.length.cd by_ } }
    ch4 := { g.ch4 with env := { g.ch4.env with cd := down g.ch4.env.cd by_ },
                        length := { g.ch4.length with cd := down g.ch4.length.cd by_ } } }
  (g.skip_wave k).skip_noise k

/-- The same as `left` calls of `tick` (`RunTheorems.lean`). -/
def Gsr.run (g : Gsr) (left : Nat) : Gsr :=
  if h : left > 0 then
    if (decide (left ≥ 4) && g.dot_phase && g.skip == 0) = true then
      let k := g.quiet_steps (left / 2)
      if hk : k > 0 then (g.skip_quiet k).run (left - 2 * k)
      else g.tick.run (left - 1)
    else g.tick.run (left - 1)
  else g
termination_by left

/-! ## `boot.rt` -/

/-- The CGB boot ROM's wave RAM: $00 $FF. -/
def Gsr.boot_wave (g : Gsr) : Gsr :=
  { g with regs :=
      ((((((((((((((((g.regs.set! 32 0x00).set! 33 0xFF).set! 34 0x00).set! 35 0xFF).set! 36 0x00
      ).set! 37 0xFF).set! 38 0x00).set! 39 0xFF).set! 40 0x00).set! 41 0xFF).set! 42 0x00
      ).set! 43 0xFF).set! 44 0x00).set! 45 0xFF).set! 46 0x00).set! 47 0xFF) }

/-- From power-on to the state the boot ROM hands over. -/
def Gsr.boot_handover (g : Gsr) : Gsr :=
  let g := g.write 0xFF26 0x80
  let g := g.write 0xFF11 0x80
  let g := g.write 0xFF12 0xF3
  let g := g.write 0xFF25 0xF3
  let g := g.write 0xFF24 0x77
  let g := g.write 0xFF13 0xC1
  let g := g.write 0xFF14 0x87
  let g := { g with ch1 := { g.ch1 with env := { g.ch1.env with cd := OFF, volume := 0 },
                                         reloaded := true },
                    ch4 := { g.ch4 with cd := 2 } }
  let g := { g with ch4 := { g.ch4 with counter := if g.cgb then 1930 else 2786 } }
  if g.cgb then
    ({ g with cc := 8016, ch1 := { g.ch1 with cd := 73, pos := 6, high := true } } : Gsr).boot_wave
  else
    { g with cc := 9702, ch1 := { g.ch1 with cd := 11, pos := 2, high := false } }

/-- `n` calls of `tick` (`boot.rt` `ticks`). -/
def Gsr.ticks : Nat → Gsr → Gsr
  | 0, g => g
  | n + 1, g => Gsr.ticks n g.tick

/-- `boot_handover`, then `extra` T-cycles, channel 1 as `chime` of them leave it. -/
def Gsr.boot_handover_after (g : Gsr) (extra chime : UInt32) : Gsr :=
  let g := g.boot_handover
  let early := Gsr.ticks chime.toNat g
  { Gsr.ticks extra.toNat g with ch1 := early.ch1 }

def Gsr.post_boot (cgb : Bool) : Gsr :=
  (Gsr.power_on cgb false (Gsr.default_wave_ram cgb)).boot_handover

/-! ## `lib.rt` -/

inductive ApuModel where
  | Dmg
  | CgbB
  | CgbC
  | CgbD
  | CgbE
  /-- The CGB core of the Game Boy Advance family. -/
  | Agb
deriving Repr, DecidableEq, Inhabited

def ApuModel.is_cgb : ApuModel → Bool
  | .Dmg => false
  | _ => true

def ApuModel.is_agb : ApuModel → Bool
  | .Agb => true
  | _ => false

/-- The mix of one output as r717 sums it. -/
def Levels.mix (l : Levels) (left : Bool) : Int := Id.run do
  let shift : UInt8 := if left then 4 else 0
  let volume : Int := ((l.nr50 >>> shift) &&& 7).toNat + 1
  let route := l.nr51 >>> shift
  let mut sum : Int := 0
  for i in [0:4] do
    if (l.dacs >>> i.toUInt8) &&& (route >>> i.toUInt8) &&& 1 != 0 then
      sum := sum + (2 * (l.ch[i]!.toNat : Int) - 15) * volume
  return sum

inductive Apu where
  | Gambatte (g : Gsr)
deriving DecidableEq

def Apu.power_on (cgb : Bool) : Apu := .Gambatte (Gsr.power_on cgb false (Gsr.default_wave_ram cgb))
def Apu.with_model (model : ApuModel) (wave_ram : Vector UInt8 16) : Apu :=
  .Gambatte (Gsr.power_on model.is_cgb model.is_agb wave_ram)
def Apu.post_boot (cgb : Bool) : Apu := .Gambatte (Gsr.post_boot cgb)
def Apu.boot_handover : Apu → Apu
  | .Gambatte a => .Gambatte a.boot_handover
def Apu.boot_handover_after : Apu → UInt32 → UInt32 → Apu
  | .Gambatte a, e, c => .Gambatte (a.boot_handover_after e c)
def Apu.tick : Apu → Apu
  | .Gambatte a => .Gambatte a.tick
def Apu.run : Apu → Nat → Apu
  | .Gambatte a, dots => .Gambatte (a.run dots)
def Apu.div_reset : Apu → Apu
  | .Gambatte a => .Gambatte a.div_reset
def Apu.set_double_speed : Apu → Bool → Apu
  | .Gambatte a, ds => .Gambatte (a.set_double_speed ds)
def Apu.read : Apu → UInt16 → UInt8
  | .Gambatte a, addr => a.read addr
def Apu.write : Apu → UInt16 → UInt8 → Apu
  | .Gambatte a, addr, v => .Gambatte (a.write addr v)
def Apu.pcm12 : Apu → UInt8
  | .Gambatte a => a.pcm12
def Apu.pcm34 : Apu → UInt8
  | .Gambatte a => a.pcm34
def Apu.levels : Apu → Levels
  | .Gambatte a => a.levels

end Ratboy.Apu
