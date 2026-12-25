/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/cpu.cpp (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Cpu.Core
/-! The block executor (`crates/quick/src/block.rt`), transliterated: one whole instruction over
plain memory. One Lean function per Rattle function, same names. A handler returns the CPU and the
plan as it leaves them and whether the instruction is plain, so that what a rejected instruction
leaves behind is part of the model. The memory is its read function (`mrd`). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

def FZ : UInt8 := 0x80
def FN : UInt8 := 0x40
def FH : UInt8 := 0x20
def FC : UInt8 := 0x10

/-- What `mrd` reads: a plain byte, or nothing. -/
structure Mem where
  rd : UInt16 → Option UInt8

/-- `Plan`: M-cycles, the writes in order, and whether VRAM may be written. -/
structure Plan where
  n : Nat := 0
  writes : List (UInt16 × UInt8) := []
  vram : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- The CPU, the plan, and whether the instruction is plain. -/
abbrev R := Cpu × Plan × Bool

def add_write (p : Plan) (a : UInt16) (v : UInt8) : Plan := { p with writes := p.writes ++ [(a, v)] }

def writable (p : Plan) (a : UInt16) : Bool :=
  (decide (a ≥ 0xC000) && decide (a < 0xFE00)) || (decide (a ≥ 0xFF80) && decide (a < 0xFFFF)) ||
  (p.vram && decide (a ≥ 0x8000) && decide (a < 0xA000))

def pair (hi lo : UInt8) : UInt16 := (hi.toUInt16 <<< 8) ||| lo.toUInt16

def get_rr (c : Cpu) (n : UInt8) : UInt16 :=
  match (n &&& 3).toNat with
  | 0 => pair c.b c.c
  | 1 => pair c.d c.e
  | 2 => pair c.h c.l
  | _ => c.sp

def set_rr (c : Cpu) (n : UInt8) (v : UInt16) : Cpu :=
  let hi := (v >>> 8).toUInt8
  let lo := v.toUInt8
  match (n &&& 3).toNat with
  | 0 => { c with b := hi, c := lo }
  | 1 => { c with d := hi, e := lo }
  | 2 => { c with h := hi, l := lo }
  | _ => { c with sp := v }

def get_r (c : Cpu) (n : UInt8) : UInt8 :=
  match (n &&& 7).toNat with
  | 0 => c.b
  | 1 => c.c
  | 2 => c.d
  | 3 => c.e
  | 4 => c.h
  | 5 => c.l
  | _ => c.a

def set_r (c : Cpu) (n v : UInt8) : Cpu :=
  match (n &&& 7).toNat with
  | 0 => { c with b := v }
  | 1 => { c with c := v }
  | 2 => { c with d := v }
  | 3 => { c with e := v }
  | 4 => { c with h := v }
  | 5 => { c with l := v }
  | _ => { c with a := v }

def cond (c : Cpu) (n : UInt8) : Bool :=
  match (n &&& 3).toNat with
  | 0 => (c.f &&& FZ) == 0
  | 1 => (c.f &&& FZ) != 0
  | 2 => (c.f &&& FC) == 0
  | _ => (c.f &&& FC) != 0

def flags (z n h cy : Bool) : UInt8 :=
  (if z then FZ else 0) ||| (if n then FN else 0) ||| (if h then FH else 0) ||| (if cy then FC else 0)

def signed (e : UInt8) : UInt16 := if e < 0x80 then e.toUInt16 else 0xFF00 ||| e.toUInt16

def arith (c : Cpu) (op v : UInt8) : Cpu :=
  let with_carry := (op &&& 7) == 1 || (op &&& 7) == 3
  let carry : UInt8 := if (c.f &&& FC) != 0 && with_carry then 1 else 0
  match (op &&& 7).toNat with
  | 0 | 1 =>
    let sum := c.a.toUInt16 + v.toUInt16 + carry.toUInt16
    let half := (c.a &&& 0x0F) + (v &&& 0x0F) + carry
    let res := sum.toUInt8
    { c with f := flags (res == 0) false (decide (half > 0x0F)) (decide (sum > 0xFF)), a := res }
  | 2 | 3 | 7 =>
    let res := c.a - v - carry
    let half := decide ((c.a &&& 0x0F).toUInt16 < (v &&& 0x0F).toUInt16 + carry.toUInt16)
    let full := decide (c.a.toUInt16 < v.toUInt16 + carry.toUInt16)
    let c := { c with f := flags (res == 0) true half full }
    if (op &&& 7) != 7 then { c with a := res } else c
  | 4 => let a := c.a &&& v
         { c with a := a, f := flags (a == 0) false true false }
  | 5 => let a := c.a ^^^ v
         { c with a := a, f := flags (a == 0) false false false }
  | _ => let a := c.a ||| v
         { c with a := a, f := flags (a == 0) false false false }

def inc_dec (c : Cpu) (v : UInt8) (down : Bool) : Cpu × UInt8 :=
  let cy := (c.f &&& FC) != 0
  if down then
    let res := v - 1
    ({ c with f := flags (res == 0) true ((v &&& 0x0F) == 0) cy }, res)
  else
    let res := v + 1
    ({ c with f := flags (res == 0) false ((v &&& 0x0F) == 0x0F) cy }, res)

def shift (c : Cpu) (op v : UInt8) : Cpu × UInt8 :=
  let cin : UInt8 := if (c.f &&& FC) != 0 then 1 else 0
  let top := (v &&& 0x80) != 0
  let bottom := (v &&& 0x01) != 0
  let r : UInt8 × Bool :=
    match (op &&& 7).toNat with
    | 0 => ((v <<< 1) ||| (v >>> 7), top)
    | 1 => ((v >>> 1) ||| (v <<< 7), bottom)
    | 2 => ((v <<< 1) ||| cin, top)
    | 3 => ((v >>> 1) ||| (cin <<< 7), bottom)
    | 4 => (v <<< 1, top)
    | 5 => ((v >>> 1) ||| (v &&& 0x80), bottom)
    | 6 => ((v <<< 4) ||| (v >>> 4), false)
    | _ => (v >>> 1, bottom)
  ({ c with f := flags (r.1 == 0) false false r.2 }, r.1)

def daa (c : Cpu) : Cpu :=
  let n := (c.f &&& FN) != 0
  let h := (c.f &&& FH) != 0
  let cy := (c.f &&& FC) != 0
  if n then
    let a := if cy then c.a - 0x60 else c.a
    let a := if h then a - 0x06 else a
    { c with a := a, f := flags (a == 0) n false cy }
  else
    let hi := cy || decide (c.a > 0x99)
    let a := if hi then c.a + 0x60 else c.a
    let a := if h || decide ((c.a &&& 0x0F) > 0x09) then a + 0x06 else a
    { c with a := a, f := flags (a == 0) n false hi }

def sp_offset (c : Cpu) (e : UInt8) : Cpu × UInt16 :=
  let lo := c.sp.toUInt8
  let half := decide ((lo &&& 0x0F) + (e &&& 0x0F) > 0x0F)
  let full := decide (lo.toUInt16 + e.toUInt16 > 0xFF)
  ({ c with f := flags false false half full }, c.sp + signed e)

/-! `block.rt` returns `false` from the middle of a handler; here the rest of the handler is the
continuation `k` of the read or check, and `(c, p, false)` is what was there when it failed. -/

/-- A byte that must be plain. -/
def with_rd (m : Mem) (a : UInt16) (fail : R) (k : UInt8 → R) : R :=
  match m.rd a with
  | none => fail
  | some v => k v

/-- `imm`: reads the immediate byte at PC and advances PC (also when it is not plain). -/
def imm (m : Mem) (c : Cpu) (p : Plan) (k : Cpu → UInt8 → R) : R :=
  let c' := { c with pc := c.pc + 1 }
  with_rd m c.pc (c', p, false) (k c')

/-- Two immediate bytes, low first. -/
def imm2 (m : Mem) (c : Cpu) (p : Plan) (k : Cpu → UInt8 → UInt8 → R) : R :=
  imm m c p fun c lo => imm m c p fun c hi => k c lo hi

def add_hl (c : Cpu) (v : UInt16) : Cpu :=
  let hl := pair c.h c.l
  let z := (c.f &&& FZ) != 0
  let half := decide ((hl &&& 0x0FFF) + (v &&& 0x0FFF) > 0x0FFF)
  let full := decide (hl.toUInt32 + v.toUInt32 > 0xFFFF)
  let res := hl + v
  { c with f := flags z false half full, h := (res >>> 8).toUInt8, l := res.toUInt8 }

def row0 (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  match op.toNat with
  | 0x00 => (c, { p with n := 1 }, true)
  | 0x10 => (c, p, false)
  | 0x08 =>
    imm2 m c p fun c lo hi =>
      let c := { c with z := lo, w := hi }
      let a := pair hi lo
      let a1 := a + 1
      if !writable p a || !writable p a1 then (c, p, false)
      else
        let p := add_write p a c.sp.toUInt8
        let p := add_write p a1 (c.sp >>> 8).toUInt8
        (c, { p with n := 5 }, true)
  | _ =>
    imm m c p fun c e =>
      if op == 0x18 || cond c (op >>> 3) then ({ c with pc := c.pc + signed e }, { p with n := 3 }, true)
      else (c, { p with n := 2 }, true)

def indirect (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  let n := (op >>> 4) &&& 3
  let addr := if n < 2 then get_rr c n else pair c.h c.l
  let bump (c : Cpu) : Cpu :=
    let c := if n == 2 then set_rr c 2 (addr + 1) else c
    if n == 3 then set_rr c 2 (addr - 1) else c
  if op &&& 0x08 != 0 then
    with_rd m addr (c, p, false) fun v => (bump { c with a := v }, { p with n := 2 }, true)
  else if !writable p addr then (c, p, false)
  else (bump c, { add_write p addr c.a with n := 2 }, true)

def inc_dec_op (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  let n := (op >>> 3) &&& 7
  let down := op &&& 7 == 5
  if n != 6 then
    let r := inc_dec c (get_r c n) down
    (set_r r.1 n r.2, { p with n := 1 }, true)
  else
    let hl := pair c.h c.l
    if !writable p hl then (c, p, false)
    else with_rd m hl (c, p, false) fun v =>
      let r := inc_dec c v down
      (r.1, { add_write p hl r.2 with n := 3 }, true)

def accumulator (c : Cpu) (op : UInt8) : Cpu :=
  let n := (op >>> 3) &&& 7
  match n.toNat with
  | 4 => daa c
  | 5 => { c with a := ~~~c.a, f := c.f ||| FN ||| FH }
  | 6 => { c with f := (c.f &&& FZ) ||| FC }
  | 7 => { c with f := (c.f &&& (FZ ||| FC)) ^^^ FC }
  | _ =>
    let r := shift c n c.a
    { r.1 with a := r.2, f := r.1.f &&& ~~~FZ }

/-- $00-$3F. -/
def low (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  match (op &&& 7).toNat with
  | 0 => row0 m c p op
  | 1 =>
    if op &&& 0x08 == 0 then
      imm2 m c p fun c lo hi =>
        let c := { c with z := lo, w := hi }
        (set_rr c (op >>> 4) (pair hi lo), { p with n := 3 }, true)
    else (add_hl c (get_rr c (op >>> 4)), { p with n := 2 }, true)
  | 2 => indirect m c p op
  | 3 =>
    let n := (op >>> 4) &&& 3
    let v := get_rr c n
    (set_rr c n (if op &&& 0x08 == 0 then v + 1 else v - 1), { p with n := 2 }, true)
  | 4 => inc_dec_op m c p op
  | 5 => inc_dec_op m c p op
  | 6 =>
    imm m c p fun c v =>
      let n := (op >>> 3) &&& 7
      if n == 6 then
        let hl := pair c.h c.l
        if !writable p hl then (c, p, false)
        else (c, { add_write p hl v with n := 3 }, true)
      else (set_r c n v, { p with n := 2 }, true)
  | _ => (accumulator c op, { p with n := 1 }, true)

/-- $40-$7F. -/
def load (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  if op == 0x76 then (c, p, false)
  else
    let dst := (op >>> 3) &&& 7
    let src := op &&& 7
    if src == 6 then
      with_rd m (pair c.h c.l) (c, p, false) fun v => (set_r c dst v, { p with n := 2 }, true)
    else if dst == 6 then
      let hl := pair c.h c.l
      if !writable p hl then (c, p, false)
      else (c, { add_write p hl (get_r c src) with n := 2 }, true)
    else (set_r c dst (get_r c src), { p with n := 1 }, true)

/-- $80-$BF. -/
def alu_r (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  let src := op &&& 7
  if src == 6 then
    with_rd m (pair c.h c.l) (c, p, false) fun v => (arith c (op >>> 3) v, { p with n := 2 }, true)
  else (arith c (op >>> 3) (get_r c src), { p with n := 1 }, true)

/-- Pushes `v`, high byte first; `n` M-cycles in all. -/
def push2 (c : Cpu) (p : Plan) (v : UInt16) (n : Nat) (k : Cpu → Plan → R) : R :=
  let a1 := c.sp - 1
  let a2 := c.sp - 2
  if !writable p a1 || !writable p a2 then (c, p, false)
  else
    let p := add_write p a1 (v >>> 8).toUInt8
    let p := add_write p a2 v.toUInt8
    k { c with sp := a2 } { p with n := n }

/-- Pops a word into `z` (low) and `w` (high). -/
def pop2 (m : Mem) (c : Cpu) (p : Plan) (k : Cpu → R) : R :=
  with_rd m c.sp (c, p, false) fun lo =>
    with_rd m (c.sp + 1) (c, p, false) fun hi =>
      k { c with z := lo, w := hi, sp := c.sp + 2 }

def call (m : Mem) (c : Cpu) (p : Plan) (taken : Bool) : R :=
  imm2 m c p fun c lo hi =>
    let c := { c with z := lo, w := hi }
    if !taken then (c, { p with n := 3 }, true)
    else push2 c p c.pc 6 fun c p => ({ c with pc := pair hi lo }, p, true)

def high0 (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  match op.toNat with
  | 0xE0 | 0xF0 =>
    imm m c p fun c n =>
      let a := 0xFF00 ||| n.toUInt16
      if op == 0xF0 then
        with_rd m a (c, p, false) fun v => ({ c with a := v }, { p with n := 3 }, true)
      else if !writable p a then (c, p, false)
      else (c, { add_write p a c.a with n := 3 }, true)
  | 0xE8 =>
    imm m c p fun c e =>
      let c := { c with z := e }
      let r := sp_offset c e
      ({ r.1 with sp := r.2 }, { p with n := 4 }, true)
  | 0xF8 =>
    imm m c p fun c e =>
      let r := sp_offset c e
      (set_rr r.1 2 r.2, { p with n := 3 }, true)
  | _ =>
    if !cond c (op >>> 3) then (c, { p with n := 2 }, true)
    else
      pop2 m c p fun c => ({ c with pc := pair c.w c.z }, { p with n := 5 }, true)

def high1 (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  match op.toNat with
  | 0xC9 | 0xD9 =>
    pop2 m c p fun c =>
      let c := { c with pc := pair c.w c.z }
      let c := if op == 0xD9 then { c with ime := true, ime_scheduled := false } else c
      (c, { p with n := 4 }, true)
  | 0xE9 => ({ c with pc := pair c.h c.l }, { p with n := 1 }, true)
  | 0xF9 => ({ c with sp := pair c.h c.l }, { p with n := 2 }, true)
  | _ =>
    pop2 m c p fun c =>
      let n := (op >>> 4) &&& 3
      let c := if n == 3 then { c with a := c.w, f := c.z &&& 0xF0 }
               else set_rr c n (pair c.w c.z)
      (c, { p with n := 3 }, true)

def jump (m : Mem) (c : Cpu) (p : Plan) (taken : Bool) : R :=
  imm2 m c p fun c lo hi =>
    let c := { c with z := lo, w := hi }
    if taken then ({ c with pc := pair hi lo }, { p with n := 4 }, true)
    else (c, { p with n := 3 }, true)

def high2 (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  match op.toNat with
  | 0xE2 | 0xF2 =>
    let a := 0xFF00 ||| c.c.toUInt16
    if op == 0xF2 then
      with_rd m a (c, p, false) fun v => ({ c with a := v }, { p with n := 2 }, true)
    else if !writable p a then (c, p, false)
    else (c, { add_write p a c.a with n := 2 }, true)
  | 0xEA | 0xFA =>
    imm2 m c p fun c lo hi =>
      let c := { c with z := lo, w := hi }
      let a := pair hi lo
      if op == 0xFA then
        with_rd m a (c, p, false) fun v => ({ c with a := v }, { p with n := 4 }, true)
      else if !writable p a then (c, p, false)
      else (c, { add_write p a c.a with n := 4 }, true)
  | _ => jump m c p (cond c (op >>> 3))

def apply (c : Cpu) (cb v : UInt8) : Cpu × UInt8 :=
  let n := (cb >>> 3) &&& 7
  match (cb >>> 6).toNat with
  | 0 => shift c n v
  | 1 =>
    let cy := (c.f &&& FC) != 0
    ({ c with f := flags ((v &&& ((1 : UInt8) <<< n)) == 0) false true cy }, v)
  | 2 => (c, v &&& ~~~((1 : UInt8) <<< n))
  | _ => (c, v ||| ((1 : UInt8) <<< n))

def prefixed (m : Mem) (c : Cpu) (p : Plan) : R :=
  imm m c p fun c cb =>
    let c := { c with cb_opcode := cb }
    let n := cb &&& 7
    if n != 6 then
      let r := apply c cb (get_r c n)
      (set_r r.1 n r.2, { p with n := 2 }, true)
    else
      let hl := pair c.h c.l
      with_rd m hl (c, p, false) fun v =>
        if (cb >>> 6) != 1 && !writable p hl then (c, p, false)
        else
          let r := apply c cb v
          if (cb >>> 6) == 1 then (r.1, { p with n := 3 }, true)
          else (r.1, { add_write p hl r.2 with n := 4 }, true)

def high3 (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  match op.toNat with
  | 0xC3 => jump m c p true
  | 0xCB => prefixed m c p
  | 0xF3 => ({ c with ime := false, ime_scheduled := false }, { p with n := 1 }, true)
  | 0xFB => (if !c.ime then { c with ime_scheduled := true } else c, { p with n := 1 }, true)
  | _ => (c, p, false)

/-- $C0-$FF. -/
def high (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  match (op &&& 7).toNat with
  | 0 => high0 m c p op
  | 1 => high1 m c p op
  | 2 => high2 m c p op
  | 3 => high3 m c p op
  | 4 => if op ≥ 0xE0 then (c, p, false) else call m c p (cond c (op >>> 3))
  | 5 =>
    if op &&& 0x08 == 0 then
      let n := (op >>> 4) &&& 3
      let v := if n == 3 then pair c.a c.f else get_rr c n
      push2 c p v 4 fun c p => (c, p, true)
    else if op == 0xCD then call m c p true
    else (c, p, false)
  | 6 =>
    imm m c p fun c v => (arith c (op >>> 3) v, { p with n := 2 }, true)
  | _ =>
    push2 c p c.pc 4 fun c p => ({ c with pc := (op &&& 0x38).toUInt16 }, p, true)

/-- IME's delay and PC past the opcode. -/
def fetched (c : Cpu) (op : UInt8) : Cpu :=
  let c := if c.ime_scheduled then { c with ime := true, ime_scheduled := false } else c
  { c with pc := c.pc + 1, opcode := op }

/-- `exec`: one instruction from its opcode (`p` starts with `n = 0`, no writes). -/
def exec (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) : R :=
  let c := fetched c op
  let r :=
    match (op >>> 6).toNat with
    | 0 => low m c p op
    | 1 => load m c p op
    | 2 => alu_r m c p op
    | _ => high m c p op
  (r.1, r.2.1, r.2.2 && decide (r.2.1.n > 0))

/-- What `run` puts back after a rejected instruction. -/
def restore (before after : Cpu) : Cpu :=
  { after with pc := before.pc, opcode := before.opcode, z := before.z, w := before.w,
               cb_opcode := before.cb_opcode, ime := before.ime,
               ime_scheduled := before.ime_scheduled }

/-- The end of `run`: `regs::finish`. -/
def finalize (c : Cpu) : Cpu :=
  { c with next := .read c.pc, idu_addr := some c.pc, phase := .fetch, step := 0 }

/-- `crate::near_oam`. -/
def near_oam (v : UInt16) : Bool := decide (v - 0xFDFD < 0x105)

def may_hit_oam (c : Cpu) : Bool :=
  near_oam c.pc || near_oam c.sp || near_oam (pair c.b c.c) || near_oam (pair c.d c.e) ||
    near_oam (pair c.h c.l)

end Ratboy.Quick.Block
