/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Apu.Apu
/-! The flat state encoding of the sound unit (`crates/apu/src/state.rt`). The reader `R` holds the
bytes not yet read; `load_state` turns that back into the offset. -/

namespace Ratboy.Apu

def u16_ (out : List UInt8) (v : UInt16) : List UInt8 := out ++ [v.toUInt8, (v >>> 8).toUInt8]

def i32_ (out : List UInt8) (v : Int32) : List UInt8 :=
  let u := v.toUInt32
  u16_ (u16_ out u.toUInt16) (u >>> 16).toUInt16

def b_ (out : List UInt8) (v : Bool) : List UInt8 := out ++ [if v then 1 else 0]

/-- A reader: what `R`'s methods return, with the remaining bytes. -/
abbrev R (α : Type) := List UInt8 → Option (α × List UInt8)

def R.pure (a : α) : R α := fun b => some (a, b)
def R.bind (x : R α) (f : α → R β) : R β := fun b =>
  match x b with
  | none => none
  | some (a, b) => f a b

instance : Monad R where
  pure := R.pure
  bind := R.bind

def R.u8 : R UInt8 := fun b =>
  match b with
  | [] => none
  | v :: rest => some (v, rest)

def R.u16 : R UInt16 := do
  let lo ← R.u8
  let hi ← R.u8
  pure (lo.toUInt16 ||| (hi.toUInt16 <<< 8))

def R.i32 : R Int32 := do
  let lo ← R.u16
  let hi ← R.u16
  pure (lo.toUInt32 ||| (hi.toUInt32 <<< 16)).toInt32

def R.b : R Bool := fun b =>
  match b with
  | [] => none
  | v :: rest =>
    if v == 0 then some (false, rest) else if v == 1 then some (true, rest) else none

/-- The `for` loop over `regs` in `get_gsr`. -/
def R.bytes (n : Nat) : R (Vector UInt8 n) := fun b =>
  if h : (b.take n).toArray.size = n then some (⟨(b.take n).toArray, h⟩, b.drop n) else none

def put_env (out : List UInt8) (e : Envelope) : List UInt8 := i32_ out e.cd ++ [e.nr2] ++ [e.volume]

def get_env : R Envelope := do
  let cd ← R.i32
  let nr2 ← R.u8
  let volume ← R.u8
  pure { cd, nr2, volume }

def put_len (out : List UInt8) (l : Length) : List UInt8 := u16_ (i32_ out l.cd) l.count

def get_len : R Length := do
  let cd ← R.i32
  let count ← R.u16
  pure { cd, count }

def put_square (out : List UInt8) (s : Square) : List UInt8 :=
  let out := i32_ out s.cd
  let out := u16_ out s.period
  let out := out ++ [s.pos] ++ [s.duty]
  let out := b_ out s.high
  let out := put_env out s.env
  let out := put_len out s.length
  let out := out ++ [s.nr4]
  b_ (b_ out s.master) s.reloaded

def get_square : R Square := do
  let cd ← R.i32
  let period ← R.u16
  let pos ← R.u8
  let duty ← R.u8
  let high ← R.b
  let env ← get_env
  let length ← get_len
  let nr4 ← R.u8
  let master ← R.b
  let reloaded ← R.b
  pure { cd, period, pos, duty, high, env, length, nr4, master, reloaded }

def put_sweep (out : List UInt8) (s : Sweep) : List UInt8 :=
  b_ (u16_ (i32_ out s.cd) s.shadow ++ [s.nr0]) s.neg

def get_sweep : R Sweep := do
  let cd ← R.i32
  let shadow ← R.u16
  let nr0 ← R.u8
  let neg ← R.b
  pure { cd, shadow, nr0, neg }

def put_wave (out : List UInt8) (w : Wave) : List UInt8 :=
  let out := b_ out w.dac ++ [w.nr3] ++ [w.nr4]
  let out := put_len out w.length
  let out := i32_ out w.cd
  let out := b_ out w.just_read
  let out := out ++ [w.pos] ++ [w.shift] ++ [w.buf]
  b_ out w.master

def get_wave : R Wave := do
  let dac ← R.b
  let nr3 ← R.u8
  let nr4 ← R.u8
  let length ← get_len
  let cd ← R.i32
  let just_read ← R.b
  let pos ← R.u8
  let shift ← R.u8
  let buf ← R.u8
  let master ← R.b
  pure { dac, nr3, nr4, length, cd, just_read, pos, shift, buf, master }

def put_noise (out : List UInt8) (n : Noise) : List UInt8 :=
  let out := put_env out n.env
  let out := put_len out n.length
  let out := out ++ [n.nr3]
  let out := u16_ out n.counter
  let out := u16_ out n.reg
  let out := i32_ out n.cd
  let out := b_ out n.live
  b_ (out ++ [n.nr4]) n.master

def get_noise : R Noise := do
  let env ← get_env
  let length ← get_len
  let nr3 ← R.u8
  let counter ← R.u16
  let reg ← R.u16
  let cd ← R.i32
  let live ← R.b
  let nr4 ← R.u8
  let master ← R.b
  pure { env, length, nr3, counter, reg, cd, live, nr4, master }

def put_gsr (out : List UInt8) (g : Gsr) : List UInt8 :=
  let out := b_ (b_ (b_ (b_ (b_ out g.cgb) g.agb) g.double_speed) g.lu_odd) g.dot_phase
  let out := out ++ [g.skip]
  let out := u16_ out g.cc
  let out := b_ out g.enabled
  let out := out ++ g.regs.toList
  let out := put_square out g.ch1
  let out := put_square out g.ch2
  let out := put_sweep out g.sweep
  let out := put_wave out g.ch3
  put_noise out g.ch4

/-- `get_gsr` overwrites every field, so the old value is not an argument. -/
def get_gsr : R Gsr := do
  let cgb ← R.b
  let agb ← R.b
  let double_speed ← R.b
  let lu_odd ← R.b
  let dot_phase ← R.b
  let skip ← R.u8
  let cc ← R.u16
  let enabled ← R.b
  let regs ← R.bytes 0x30
  let ch1 ← get_square
  let ch2 ← get_square
  let sweep ← get_sweep
  let ch3 ← get_wave
  let ch4 ← get_noise
  pure { cgb, agb, double_speed, lu_odd, dot_phase, skip, cc, enabled, regs, ch1, ch2, sweep, ch3, ch4 }

/-- Every field, flat, appended to `out`. -/
def Apu.save_state : Apu → List UInt8 → List UInt8
  | .Gambatte g, out => put_gsr (out ++ [1]) g

/-- Reads what `save_state` wrote at `bytes[at_]`: the unit, the new offset, and false (with the
unit and offset unchanged) on malformed input. -/
def Apu.load_state (a : Apu) (bytes : List UInt8) (at_ : Nat) : Apu × Nat × Bool :=
  let r := bytes.drop at_
  match R.u8 r with
  | none => (a, at_, false)
  | some (tag, rest) =>
    if tag == 1 then
      match get_gsr rest with
      | some (g, rest) => (.Gambatte g, bytes.length - rest.length, true)
      | none => (a, at_, false)
    else (a, at_, false)

/-- The bytes that decide future behaviour. -/
def Apu.key (a : Apu) (out : List UInt8) : List UInt8 := a.save_state out

end Ratboy.Apu
