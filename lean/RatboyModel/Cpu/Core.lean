/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.ExecLow
import RatboyModel.Cpu.ExecAlu
import RatboyModel.Cpu.ExecCtl
import RatboyModel.Cpu.Interrupt
/-! The step function of the SM83 (`crates/cpu/src/lib.rt`): one `clock` is one M-cycle. -/

namespace Ratboy.Cpu

/-- One step of the current instruction; `again` is used by HALT only. -/
def exec_with (again : Cpu → Cpu) (cpu : Cpu) (data : UInt8) (irq : Irq) : Cpu :=
  match (cpu.opcode >>> 6).toNat with
  | 0 => exec_low cpu data irq
  | 1 => exec_load again cpu data irq
  | 2 => exec_arith cpu data
  | _ => exec_ctl cpu data

/-- What an opcode fetch does before executing: the delayed EI, PC, the latches. -/
def start_instr (cpu : Cpu) (data : UInt8) : Cpu :=
  let cpu := if cpu.ime_scheduled then { cpu with ime := true, ime_scheduled := false } else cpu
  let cpu := if cpu.halt_bug then { cpu with halt_bug := false } else { cpu with pc := cpu.pc + 1 }
  { cpu with opcode := data, step := 0, phase := .exec }

/-- Ends an opcode fetch: takes an interrupt instead of the byte, or starts the instruction. -/
def fetch_with (again : Cpu → Cpu) (cpu : Cpu) (data : UInt8) (irq : Irq) : Cpu :=
  if cpu.ime && irq.pending &&& 0x1F != 0 then int_begin cpu
  else exec_with again (start_instr cpu data) data irq

/-- A fetch inside HALT's second cycle: the instruction it starts is at step 0, so it does not
reach `again`. -/
def fetch_inner (cpu : Cpu) (data : UInt8) (irq : Irq) : Cpu := fetch_with (fun c => c) cpu data irq

def exec (cpu : Cpu) (data : UInt8) (irq : Irq) : Cpu :=
  exec_with (fun c => fetch_inner c data irq) cpu data irq

def fetch_done (cpu : Cpu) (data : UInt8) (irq : Irq) : Cpu :=
  fetch_with (fun c => fetch_inner c data irq) cpu data irq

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
