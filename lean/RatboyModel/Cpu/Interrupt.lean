/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Alu
/-! Interrupt dispatch, five M-cycles (`interrupt.rt`). -/

namespace Ratboy.Cpu

/-- Called at the end of the discarded fetch. -/
def int_begin (cpu : Cpu) : Cpu :=
  -- A fetch that was due not to advance PC (the HALT bug) returns to the HALT.
  let cpu := if cpu.halt_bug then { cpu with halt_bug := false, pc := cpu.pc - 1 } else cpu
  let cpu := idle { cpu with ime := false, ime_scheduled := false, phase := .interrupt, step := 0 }
  { cpu with idu_addr := some cpu.sp }

/-- The first set bit of `lines` from bit `i` up, below bit 5. -/
def first_line (lines : UInt8) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, i =>
    if lines &&& ((1 : UInt8) <<< i.toUInt8) != 0 then some i else first_line lines fuel (i + 1)

/-- Picks the vector at the end of the low-byte push. -/
def acknowledge (cpu : Cpu) (irq : Irq) : Cpu :=
  let lines := if cpu.sp == 0xFFFF || cpu.sp == 0xFF0F then cpu.irq_latch else irq.pending &&& 0x1F
  match first_line lines 5 0 with
  | none => { cpu with pc := 0 }
  | some i =>
    { cpu with irq_ack := some ((1 : UInt8) <<< i.toUInt8), pc := 0x0040 + 8 * i.toUInt16 }

def int_step (cpu : Cpu) (irq : Irq) : Cpu :=
  match cpu.step.toNat with
  | 1 => idle cpu
  | 2 => push cpu (hi8 cpu.pc)
  | 3 => push { cpu with irq_latch := irq.pending &&& 0x1F } (lo8 cpu.pc)
  | _ => finish (acknowledge cpu irq)

end Ratboy.Cpu
