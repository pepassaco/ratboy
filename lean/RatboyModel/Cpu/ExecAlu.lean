/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Alu
/-! Opcodes $40-$BF: register loads, HALT, accumulator operations (`exec_alu.rt`). -/

namespace Ratboy.Cpu

/-- HALT: one internal cycle, then it looks at the pending interrupts. -/
def halt (cpu : Cpu) (irq : Irq) : Cpu :=
  if cpu.step == 0 then idle cpu
  else if irq.pending &&& 0x1F == 0 then { idle cpu with phase := .halted }
  else if cpu.ime then finish { cpu with pc := cpu.pc - 1 }
  else finish { cpu with halt_bug := true }

/-- $40-$7F: LD r,r', LD r,(HL), LD (HL),r and HALT. -/
def exec_load (cpu : Cpu) (data : UInt8) (irq : Irq) : Cpu :=
  let dst := (cpu.opcode >>> 3) &&& 7
  let src := cpu.opcode &&& 7
  if cpu.opcode == 0x76 then halt cpu irq
  else if src == 6 then
    if cpu.step == 0 then read cpu (hl cpu) else finish (set_r cpu dst data)
  else if dst == 6 then
    if cpu.step == 0 then write cpu (hl cpu) (get_r cpu src) else finish cpu
  else finish (set_r cpu dst (get_r cpu src))

/-- $80-$BF: ALU A,r and ALU A,(HL). -/
def exec_arith (cpu : Cpu) (data : UInt8) : Cpu :=
  let op := (cpu.opcode >>> 3) &&& 7
  let src := cpu.opcode &&& 7
  if src != 6 then finish (arith cpu op (get_r cpu src))
  else if cpu.step == 0 then read cpu (hl cpu)
  else finish (arith cpu op data)

end Ratboy.Cpu
