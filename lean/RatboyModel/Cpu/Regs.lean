/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Types
/-! Register access and the scheduling of the next M-cycle (`crates/cpu/src/regs.rt`). -/

namespace Ratboy.Cpu

def read (cpu : Cpu) (addr : UInt16) : Cpu :=
  { cpu with next := .read addr, idu_addr := none, step := cpu.step + 1 }

def write (cpu : Cpu) (addr : UInt16) (data : UInt8) : Cpu :=
  { cpu with next := .write addr data, idu_addr := none, step := cpu.step + 1 }

def idle (cpu : Cpu) : Cpu :=
  { cpu with next := .idle, idu_addr := none, step := cpu.step + 1 }

/-- The next cycle fetches the opcode at PC. -/
def finish (cpu : Cpu) : Cpu :=
  { cpu with next := .read cpu.pc, idu_addr := some cpu.pc, phase := .fetch, step := 0 }

/-- Reads the byte at PC and advances PC. -/
def read_imm (cpu : Cpu) : Cpu :=
  let addr := cpu.pc
  { read { cpu with pc := cpu.pc + 1 } addr with idu_addr := some addr }

/-- Reads the byte at SP and advances SP. -/
def pop (cpu : Cpu) : Cpu :=
  let addr := cpu.sp
  { read { cpu with sp := cpu.sp + 1 } addr with idu_addr := some addr }

/-- Decrements SP and writes there. -/
def push (cpu : Cpu) (data : UInt8) : Cpu :=
  let old := cpu.sp
  let cpu := { cpu with sp := old - 1 }
  { write cpu cpu.sp data with idu_addr := some old }

def pair (hi lo : UInt8) : UInt16 := (hi.toUInt16 <<< 8) ||| lo.toUInt16
def hi8 (v : UInt16) : UInt8 := (v >>> 8).toUInt8
def lo8 (v : UInt16) : UInt8 := v.toUInt8

def wz (cpu : Cpu) : UInt16 := pair cpu.w cpu.z
def hl (cpu : Cpu) : UInt16 := pair cpu.h cpu.l

/-- Register pair `n`: BC, DE, HL, SP. -/
def get_rr (cpu : Cpu) (n : UInt8) : UInt16 :=
  match (n &&& 3).toNat with
  | 0 => pair cpu.b cpu.c
  | 1 => pair cpu.d cpu.e
  | 2 => pair cpu.h cpu.l
  | _ => cpu.sp

def set_rr (cpu : Cpu) (n : UInt8) (v : UInt16) : Cpu :=
  match (n &&& 3).toNat with
  | 0 => { cpu with b := hi8 v, c := lo8 v }
  | 1 => { cpu with d := hi8 v, e := lo8 v }
  | 2 => { cpu with h := hi8 v, l := lo8 v }
  | _ => { cpu with sp := v }

/-- The 3-bit register field: B, C, D, E, H, L, (HL), A. 6 never reaches here. -/
def get_r (cpu : Cpu) (n : UInt8) : UInt8 :=
  match (n &&& 7).toNat with
  | 0 => cpu.b
  | 1 => cpu.c
  | 2 => cpu.d
  | 3 => cpu.e
  | 4 => cpu.h
  | 5 => cpu.l
  | _ => cpu.a

def set_r (cpu : Cpu) (n v : UInt8) : Cpu :=
  match (n &&& 7).toNat with
  | 0 => { cpu with b := v }
  | 1 => { cpu with c := v }
  | 2 => { cpu with d := v }
  | 3 => { cpu with e := v }
  | 4 => { cpu with h := v }
  | 5 => { cpu with l := v }
  | _ => { cpu with a := v }

/-- The 2-bit condition field: NZ, Z, NC, C. -/
def condition (cpu : Cpu) (n : UInt8) : Bool :=
  match (n &&& 3).toNat with
  | 0 => cpu.f &&& 0x80 == 0
  | 1 => cpu.f &&& 0x80 != 0
  | 2 => cpu.f &&& 0x10 == 0
  | _ => cpu.f &&& 0x10 != 0

end Ratboy.Cpu
