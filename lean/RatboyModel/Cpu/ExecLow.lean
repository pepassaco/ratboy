/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Alu
/-! Opcodes $00-$3F (`exec_low.rt`, and row 0 of `exec_jump.rt`). -/

namespace Ratboy.Cpu

/-- LD (nn),SP: low byte first. -/
def store_sp (cpu : Cpu) (data : UInt8) : Cpu :=
  match cpu.step.toNat with
  | 0 => read_imm cpu
  | 1 => read_imm { cpu with z := data }
  | 2 =>
    let cpu := { cpu with w := data }
    write cpu (wz cpu) (lo8 cpu.sp)
  | 3 => write cpu (wz cpu + 1) (hi8 cpu.sp)
  | _ => finish cpu

/-- JR e and JR cc,e. -/
def jr (cpu : Cpu) (data : UInt8) : Cpu :=
  match cpu.step.toNat with
  | 0 => read_imm cpu
  | 1 =>
    if cpu.opcode == 0x18 || condition cpu (cpu.opcode >>> 3) then
      idle { cpu with pc := cpu.pc + signed data }
    else finish cpu
  | _ => finish cpu

def wait (cpu : Cpu) (phase : Phase) : Cpu := { idle cpu with phase := phase }

/-- STOP. Pan Docs, "Using the STOP Instruction". -/
def stop (cpu : Cpu) (irq : Irq) : Cpu :=
  if cpu.step == 0 then idle cpu
  else
    let pending := irq.pending &&& 0x1F != 0
    let cpu := if pending then cpu else { cpu with pc := cpu.pc + 1 }
    if !cpu.joypad_held then wait cpu .stopped
    else if !pending then wait cpu .halted
    else finish cpu

def row0_low (cpu : Cpu) (data : UInt8) (irq : Irq) : Cpu :=
  match cpu.opcode.toNat with
  | 0x00 => finish cpu
  | 0x08 => store_sp cpu data
  | 0x10 => stop cpu irq
  | _ => jr cpu data

/-- LD rr,nn. -/
def load_rr (cpu : Cpu) (data : UInt8) : Cpu :=
  match cpu.step.toNat with
  | 0 => read_imm cpu
  | 1 => read_imm { cpu with z := data }
  | _ =>
    let cpu := { cpu with w := data }
    finish (set_rr cpu (cpu.opcode >>> 4) (wz cpu))

def add_hl (cpu : Cpu) : Cpu :=
  if cpu.step == 0 then idle (add_hl_alu cpu (get_rr cpu (cpu.opcode >>> 4)))
  else finish cpu

/-- LD (rr),A and LD A,(rr) for BC, DE, HL+ and HL-. -/
def load_indirect (cpu : Cpu) (data : UInt8) : Cpu :=
  let load := cpu.opcode &&& 0x08 != 0
  if cpu.step == 0 then
    let n := (cpu.opcode >>> 4) &&& 3
    let addr := if n < 2 then get_rr cpu n else hl cpu
    let cpu := if n == 2 then set_rr cpu 2 (addr + 1) else cpu
    let cpu := if n == 3 then set_rr cpu 2 (addr - 1) else cpu
    let cpu := if load then read cpu addr else write cpu addr cpu.a
    if n >= 2 then { cpu with idu_addr := some addr } else cpu
  else
    finish (if load then { cpu with a := data } else cpu)

/-- INC rr and DEC rr. No flags. -/
def inc_rr (cpu : Cpu) : Cpu :=
  if cpu.step == 0 then
    let n := (cpu.opcode >>> 4) &&& 3
    let v := get_rr cpu n
    let cpu := set_rr cpu n (if cpu.opcode &&& 0x08 == 0 then v + 1 else v - 1)
    { idle cpu with idu_addr := some v }
  else finish cpu

def step_value (cpu : Cpu) (v : UInt8) (down : Bool) : Cpu × UInt8 :=
  if down then dec cpu v else inc cpu v

/-- INC r, DEC r and their (HL) forms. -/
def inc_dec (cpu : Cpu) (data : UInt8) (down : Bool) : Cpu :=
  let n := (cpu.opcode >>> 3) &&& 7
  if n != 6 then
    let r := step_value cpu (get_r cpu n) down
    finish (set_r r.1 n r.2)
  else
    let x := hl cpu
    match cpu.step.toNat with
    | 0 => read cpu x
    | 1 =>
      let r := step_value cpu data down
      write r.1 x r.2
    | _ => finish cpu

/-- LD r,n and LD (HL),n. -/
def load_imm (cpu : Cpu) (data : UInt8) : Cpu :=
  let n := (cpu.opcode >>> 3) &&& 7
  match cpu.step.toNat with
  | 0 => read_imm cpu
  | 1 => if n == 6 then write cpu (hl cpu) data else finish (set_r cpu n data)
  | _ => finish cpu

/-- RLCA, RRCA, RLA, RRA, DAA, CPL, SCF, CCF. -/
def accumulator (cpu : Cpu) : Cpu :=
  let n := (cpu.opcode >>> 3) &&& 7
  finish <|
    match n.toNat with
    | 4 => daa cpu
    | 5 => { cpu with a := ~~~cpu.a, f := cpu.f ||| (FLAG_N ||| FLAG_H) }
    | 6 => { cpu with f := (cpu.f &&& FLAG_Z) ||| FLAG_C }
    | 7 => { cpu with f := (cpu.f &&& (FLAG_Z ||| FLAG_C)) ^^^ FLAG_C }
    | _ =>
      let r := shift cpu n cpu.a
      { r.1 with a := r.2, f := r.1.f &&& ~~~FLAG_Z }

def exec_low (cpu : Cpu) (data : UInt8) (irq : Irq) : Cpu :=
  let op := cpu.opcode
  match (op &&& 7).toNat with
  | 0 => row0_low cpu data irq
  | 1 => if op &&& 0x08 == 0 then load_rr cpu data else add_hl cpu
  | 2 => load_indirect cpu data
  | 3 => inc_rr cpu
  | 4 => inc_dec cpu data false
  | 5 => inc_dec cpu data true
  | 6 => load_imm cpu data
  | _ => accumulator cpu

end Ratboy.Cpu
