/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.ExecCb
/-! Opcodes $C0-$FF: returns, jumps, calls, the stack, high-page loads (`exec_ctl.rt`). -/

namespace Ratboy.Cpu

/-- RET cc: the condition takes a cycle of its own. -/
def ret_cond (cpu : Cpu) (data : UInt8) : Cpu :=
  match cpu.step.toNat with
  | 0 => idle cpu
  | 1 => if condition cpu (cpu.opcode >>> 3) then pop cpu else finish cpu
  | 2 => pop { cpu with z := data }
  | 3 =>
    let cpu := { cpu with w := data }
    idle { cpu with pc := wz cpu }
  | _ => finish cpu

/-- LDH (n),A and LDH A,(n). -/
def high_imm (cpu : Cpu) (data : UInt8) (load : Bool) : Cpu :=
  match cpu.step.toNat with
  | 0 => read_imm cpu
  | 1 =>
    let addr := 0xFF00 ||| data.toUInt16
    if load then read cpu addr else write cpu addr cpu.a
  | _ => finish (if load then { cpu with a := data } else cpu)

/-- ADD SP,e. -/
def add_sp (cpu : Cpu) (data : UInt8) : Cpu :=
  match cpu.step.toNat with
  | 0 => read_imm cpu
  | 1 => idle { cpu with z := data }
  | 2 =>
    let r := sp_offset cpu cpu.z
    idle { r.1 with sp := r.2 }
  | _ => finish cpu

/-- LD HL,SP+e. -/
def load_hl_sp (cpu : Cpu) (data : UInt8) : Cpu :=
  match cpu.step.toNat with
  | 0 => read_imm cpu
  | 1 =>
    let r := sp_offset cpu data
    idle (set_rr r.1 2 r.2)
  | _ => finish cpu

def row0 (cpu : Cpu) (data : UInt8) : Cpu :=
  match cpu.opcode.toNat with
  | 0xE0 => high_imm cpu data false
  | 0xF0 => high_imm cpu data true
  | 0xE8 => add_sp cpu data
  | 0xF8 => load_hl_sp cpu data
  | _ => ret_cond cpu data

/-- RET and RETI. RETI raises IME with no delay. -/
def ret (cpu : Cpu) (data : UInt8) (enable : Bool) : Cpu :=
  match cpu.step.toNat with
  | 0 => pop cpu
  | 1 => pop { cpu with z := data }
  | 2 =>
    let cpu := { cpu with w := data }
    idle { cpu with pc := wz cpu }
  | _ => finish (if enable then { cpu with ime := true, ime_scheduled := false } else cpu)

/-- POP rr. Pair 3 is AF; F's low nibble stays zero. -/
def pop_rr (cpu : Cpu) (data : UInt8) : Cpu :=
  match cpu.step.toNat with
  | 0 => pop cpu
  | 1 => pop { cpu with z := data }
  | _ =>
    let cpu := { cpu with w := data }
    let n : UInt8 := UInt8.land (UInt8.shiftRight cpu.opcode 4) 3
    if n == 3 then finish { cpu with a := cpu.w, f := cpu.z &&& 0xF0 }
    else finish (set_rr cpu n (wz cpu))

def row1 (cpu : Cpu) (data : UInt8) : Cpu :=
  match cpu.opcode.toNat with
  | 0xC9 => ret cpu data false
  | 0xD9 => ret cpu data true
  | 0xE9 => finish { cpu with pc := hl cpu }
  | 0xF9 =>
    if cpu.step == 0 then
      let cpu := idle { cpu with sp := hl cpu }
      { cpu with idu_addr := some cpu.sp }
    else finish cpu
  | _ => pop_rr cpu data

/-- LD (C),A and LD A,(C). -/
def high_c (cpu : Cpu) (data : UInt8) (load : Bool) : Cpu :=
  if cpu.step == 0 then
    let addr := 0xFF00 ||| cpu.c.toUInt16
    if load then read cpu addr else write cpu addr cpu.a
  else finish (if load then { cpu with a := data } else cpu)

/-- LD (nn),A and LD A,(nn). -/
def absolute (cpu : Cpu) (data : UInt8) (load : Bool) : Cpu :=
  match cpu.step.toNat with
  | 0 => read_imm cpu
  | 1 => read_imm { cpu with z := data }
  | 2 =>
    let cpu := { cpu with w := data }
    let addr := wz cpu
    if load then read cpu addr else write cpu addr cpu.a
  | _ => finish (if load then { cpu with a := data } else cpu)

/-- JP nn and JP cc,nn: a taken jump has one internal cycle. -/
def jump (cpu : Cpu) (data : UInt8) (taken : Bool) : Cpu :=
  match cpu.step.toNat with
  | 0 => read_imm cpu
  | 1 => read_imm { cpu with z := data }
  | 2 =>
    let cpu := { cpu with w := data }
    if taken then idle { cpu with pc := wz cpu } else finish cpu
  | _ => finish cpu

def row2 (cpu : Cpu) (data : UInt8) : Cpu :=
  match cpu.opcode.toNat with
  | 0xE2 => high_c cpu data false
  | 0xF2 => high_c cpu data true
  | 0xEA => absolute cpu data false
  | 0xFA => absolute cpu data true
  | _ => jump cpu data (condition cpu (cpu.opcode >>> 3))

/-- The illegal opcodes hang the CPU. -/
def lock (cpu : Cpu) : Cpu := { idle cpu with phase := .locked }

/-- JP nn, the CB prefix, DI, EI and four illegal opcodes. -/
def row3 (cpu : Cpu) (data : UInt8) : Cpu :=
  match cpu.opcode.toNat with
  | 0xC3 => jump cpu data true
  | 0xCB => exec_cb cpu data
  | 0xF3 => finish { cpu with ime := false, ime_scheduled := false }
  | 0xFB => finish (if !cpu.ime then { cpu with ime_scheduled := true } else cpu)
  | _ => lock cpu

/-- CALL: operand, one internal cycle, then PC high and PC low pushed. -/
def call (cpu : Cpu) (data : UInt8) (taken : Bool) : Cpu :=
  match cpu.step.toNat with
  | 0 => read_imm cpu
  | 1 => read_imm { cpu with z := data }
  | 2 =>
    let cpu := { cpu with w := data }
    if taken then
      let cpu := idle cpu
      { cpu with idu_addr := some cpu.sp }
    else finish cpu
  | 3 => push cpu (hi8 cpu.pc)
  | 4 =>
    let cpu := push cpu (lo8 cpu.pc)
    { cpu with pc := wz cpu }
  | _ => finish cpu

/-- CALL cc,nn. $E4 $EC $F4 $FC are illegal. -/
def call_cond (cpu : Cpu) (data : UInt8) : Cpu :=
  if cpu.opcode >= 0xE0 then lock cpu
  else call cpu data (condition cpu (cpu.opcode >>> 3))

def push_rr (cpu : Cpu) : Cpu :=
  let n := (cpu.opcode >>> 4) &&& 3
  let v := if n == 3 then pair cpu.a cpu.f else get_rr cpu n
  match cpu.step.toNat with
  | 0 =>
    let cpu := idle cpu
    { cpu with idu_addr := some cpu.sp }
  | 1 => push cpu (hi8 v)
  | 2 => push cpu (lo8 v)
  | _ => finish cpu

/-- PUSH rr and CALL nn. $DD $ED $FD are illegal. -/
def row5 (cpu : Cpu) (data : UInt8) : Cpu :=
  if cpu.opcode &&& 0x08 == 0 then push_rr cpu
  else if cpu.opcode == 0xCD then call cpu data true
  else lock cpu

/-- ALU A,n. -/
def alu_imm (cpu : Cpu) (data : UInt8) : Cpu :=
  if cpu.step == 0 then read_imm cpu
  else finish (arith cpu (cpu.opcode >>> 3) data)

def rst (cpu : Cpu) : Cpu :=
  match cpu.step.toNat with
  | 0 =>
    let cpu := idle cpu
    { cpu with idu_addr := some cpu.sp }
  | 1 => push cpu (hi8 cpu.pc)
  | 2 =>
    let cpu := push cpu (lo8 cpu.pc)
    { cpu with pc := (cpu.opcode &&& 0x38).toUInt16 }
  | _ => finish cpu

def exec_ctl (cpu : Cpu) (data : UInt8) : Cpu :=
  match (cpu.opcode &&& 7).toNat with
  | 0 => row0 cpu data
  | 1 => row1 cpu data
  | 2 => row2 cpu data
  | 3 => row3 cpu data
  | 4 => call_cond cpu data
  | 5 => row5 cpu data
  | 6 => alu_imm cpu data
  | _ => rst cpu

end Ratboy.Cpu
