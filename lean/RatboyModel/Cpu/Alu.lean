/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Regs
/-! Arithmetic, logic, shifts and their flags (`crates/cpu/src/alu.rt`). -/

namespace Ratboy.Cpu

def FLAG_Z : UInt8 := 0x80
def FLAG_N : UInt8 := 0x40
def FLAG_H : UInt8 := 0x20
def FLAG_C : UInt8 := 0x10

def flags (z n h c : Bool) : UInt8 :=
  (if z then FLAG_Z else 0) ||| (if n then FLAG_N else 0) |||
  (if h then FLAG_H else 0) ||| (if c then FLAG_C else 0)

def carry_in (cpu : Cpu) : UInt8 := if cpu.f &&& FLAG_C != 0 then 1 else 0

def add (cpu : Cpu) (v carry : UInt8) : Cpu :=
  let sum := cpu.a.toUInt16 + v.toUInt16 + carry.toUInt16
  let half := (cpu.a &&& 0x0F) + (v &&& 0x0F) + carry
  let res := sum.toUInt8
  { cpu with f := flags (res == 0) false (half > 0x0F) (sum > 0xFF), a := res }

/-- `A - v - carry`: the state with flags set, and the result. -/
def sub (cpu : Cpu) (v carry : UInt8) : Cpu × UInt8 :=
  let res := cpu.a - v - carry
  let half := (cpu.a &&& 0x0F).toUInt16 < (v &&& 0x0F).toUInt16 + carry.toUInt16
  let full := cpu.a.toUInt16 < v.toUInt16 + carry.toUInt16
  ({ cpu with f := flags (res == 0) true half full }, res)

def set_a (r : Cpu × UInt8) : Cpu := { r.1 with a := r.2 }

def logic (cpu : Cpu) (res : UInt8) (h : Bool) : Cpu :=
  { cpu with a := res, f := flags (res == 0) false h false }

/-- The 3-bit ALU field: ADD, ADC, SUB, SBC, AND, XOR, OR, CP. -/
def arith (cpu : Cpu) (op v : UInt8) : Cpu :=
  match (op &&& 7).toNat with
  | 0 => add cpu v 0
  | 1 => add cpu v (carry_in cpu)
  | 2 => set_a (sub cpu v 0)
  | 3 => set_a (sub cpu v (carry_in cpu))
  | 4 => logic cpu (cpu.a &&& v) true
  | 5 => logic cpu (cpu.a ^^^ v) false
  | 6 => logic cpu (cpu.a ||| v) false
  | _ => (sub cpu v 0).1

/-- INC r: C is kept. -/
def inc (cpu : Cpu) (v : UInt8) : Cpu × UInt8 :=
  let res := v + 1
  let c := cpu.f &&& FLAG_C != 0
  ({ cpu with f := flags (res == 0) false (v &&& 0x0F == 0x0F) c }, res)

/-- DEC r: C is kept. -/
def dec (cpu : Cpu) (v : UInt8) : Cpu × UInt8 :=
  let res := v - 1
  let c := cpu.f &&& FLAG_C != 0
  ({ cpu with f := flags (res == 0) true (v &&& 0x0F == 0) c }, res)

/-- ADD HL,rr: Z is kept. -/
def add_hl_alu (cpu : Cpu) (v : UInt16) : Cpu :=
  let x := hl cpu
  let z := cpu.f &&& FLAG_Z != 0
  let half := (x &&& 0x0FFF) + (v &&& 0x0FFF) > 0x0FFF
  let full := x.toUInt32 + v.toUInt32 > 0xFFFF
  let res := x + v
  { cpu with f := flags z false half full, h := hi8 res, l := lo8 res }

/-- The byte sign-extended to 16 bits. -/
def signed (e : UInt8) : UInt16 :=
  if e < 0x80 then e.toUInt16 else 0xFF00 ||| e.toUInt16

/-- SP plus a signed byte (ADD SP,e and LD HL,SP+e): the state with flags set, and the sum. -/
def sp_offset (cpu : Cpu) (e : UInt8) : Cpu × UInt16 :=
  let lo := lo8 cpu.sp
  let half := (lo &&& 0x0F) + (e &&& 0x0F) > 0x0F
  let full := lo.toUInt16 + e.toUInt16 > 0xFF
  ({ cpu with f := flags false false half full }, cpu.sp + signed e)

/-- DAA's C: kept after a subtraction; after an addition also set when A > $99. -/
def daa_c (cpu : Cpu) : Bool :=
  if cpu.f &&& FLAG_N != 0 then cpu.f &&& FLAG_C != 0
  else cpu.f &&& FLAG_C != 0 || cpu.a > 0x99

/-- DAA's A: the decimal correction of each digit. -/
def daa_a (cpu : Cpu) : UInt8 :=
  let h := cpu.f &&& FLAG_H != 0
  if cpu.f &&& FLAG_N != 0 then
    let a := if cpu.f &&& FLAG_C != 0 then cpu.a - 0x60 else cpu.a
    if h then a - 0x06 else a
  else
    let a := if cpu.f &&& FLAG_C != 0 || cpu.a > 0x99 then cpu.a + 0x60 else cpu.a
    if h || cpu.a &&& 0x0F > 0x09 then a + 0x06 else a

def daa (cpu : Cpu) : Cpu :=
  { cpu with a := daa_a cpu, f := flags (daa_a cpu == 0) (cpu.f &&& FLAG_N != 0) false (daa_c cpu) }

/-- The CB shift field: RLC, RRC, RL, RR, SLA, SRA, SWAP, SRL. -/
def shift (cpu : Cpu) (op v : UInt8) : Cpu × UInt8 :=
  let c := carry_in cpu
  let top := v &&& 0x80 != 0
  let bottom := v &&& 0x01 != 0
  let (res, out) :=
    match (op &&& 7).toNat with
    | 0 => ((v <<< 1) ||| (v >>> 7), top)
    | 1 => ((v >>> 1) ||| (v <<< 7), bottom)
    | 2 => ((v <<< 1) ||| c, top)
    | 3 => ((v >>> 1) ||| (c <<< 7), bottom)
    | 4 => (v <<< 1, top)
    | 5 => ((v >>> 1) ||| (v &&& 0x80), bottom)
    | 6 => ((v <<< 4) ||| (v >>> 4), false)
    | _ => (v >>> 1, bottom)
  ({ cpu with f := flags (res == 0) false false out }, res)

/-- BIT n: C is kept. -/
def bit (cpu : Cpu) (n v : UInt8) : Cpu :=
  let c := cpu.f &&& FLAG_C != 0
  { cpu with f := flags (v &&& (1 <<< (n &&& 7)) == 0) false true c }

end Ratboy.Cpu
