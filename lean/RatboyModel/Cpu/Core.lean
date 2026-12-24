/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.ExecLow
import RatboyModel.Cpu.ExecAlu
import RatboyModel.Cpu.ExecCtl
import RatboyModel.Cpu.Interrupt
/-! The step function of the SM83 (`crates/cpu/src/lib.rt`): one `clock` is one M-cycle. -/

namespace Ratboy.Cpu

/-- One step of the current instruction. -/
def exec (cpu : Cpu) (data : UInt8) (irq : Irq) : Cpu :=
  match (cpu.opcode >>> 6).toNat with
  | 0 => exec_low cpu data irq
  | 1 => exec_load cpu data irq
  | 2 => exec_arith cpu data
  | _ => exec_ctl cpu data

/-- Ends an opcode fetch: takes an interrupt instead of the byte, or starts the instruction. -/
def fetch_done (cpu : Cpu) (data : UInt8) (irq : Irq) : Cpu :=
  if cpu.ime && irq.pending &&& 0x1F != 0 then int_begin cpu
  else
    let cpu := if cpu.ime_scheduled then { cpu with ime := true, ime_scheduled := false } else cpu
    let cpu := if cpu.halt_bug then { cpu with halt_bug := false } else { cpu with pc := cpu.pc + 1 }
    exec { cpu with opcode := data, step := 0, phase := .exec } data irq

def halted_done (cpu : Cpu) (irq : Irq) : Cpu :=
  if irq.pending &&& 0x1F != 0 then finish cpu else cpu

/-- Finishes the current M-cycle. `data` is the byte read. -/
def clock (cpu : Cpu) (data : UInt8) (irq : Irq) : Cpu :=
  match cpu.phase with
  | .fetch => fetch_done cpu data irq
  | .exec => exec cpu data irq
  | .interrupt => int_step cpu irq
  | .halted => halted_done cpu irq
  | .stopped => cpu
  | .locked => cpu

/-- The access of the current M-cycle. -/
def pins (cpu : Cpu) : Access := cpu.next

/-- The IF bit just acknowledged, once. -/
def ack (cpu : Cpu) : Option UInt8 × Cpu := (cpu.irq_ack, { cpu with irq_ack := none })

def jump_to (cpu : Cpu) (pc : UInt16) : Cpu := finish { cpu with pc := pc }

/-- All registers zero, about to fetch from $0000. -/
def power_on : Cpu := {}

def at_fetch (cpu : Cpu) : Bool := cpu.phase == .fetch

/-- Ends STOP mode, or a speed switch's pause. -/
def leave_stop (cpu : Cpu) : Cpu := if cpu.phase == .stopped then finish cpu else cpu

end Ratboy.Cpu
