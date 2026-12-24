/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Timing
import RatboyModel.Cpu.Control
import RatboyModel.Cpu.SpecEq
import RatboyModel.Cpu.Daa
import RatboyModel.Cpu.Link
/-! Axiom audit of the CPU theorems, printed by `lake build`. No `sorryAx` may appear. -/

#print axioms Ratboy.Cpu.run_congr
#print axioms Ratboy.Cpu.plain_timing
#print axioms Ratboy.Cpu.conditional_timing
#print axioms Ratboy.Cpu.cb_timing
#print axioms Ratboy.Cpu.dispatch_five_cycles
#print axioms Ratboy.Cpu.ei_schedules
#print axioms Ratboy.Cpu.ei_delays_one_instruction
#print axioms Ratboy.Cpu.halted_stays
#print axioms Ratboy.Cpu.halted_wakes
#print axioms Ratboy.Cpu.halt_bug_keeps_pc
#print axioms Ratboy.Cpu.add_eq
#print axioms Ratboy.Cpu.sub_eq
#print axioms Ratboy.Cpu.inc_eq
#print axioms Ratboy.Cpu.dec_eq
#print axioms Ratboy.Cpu.signed_eq
#print axioms Ratboy.Cpu.carry_in_eq
#print axioms Ratboy.Cpu.daa_add
#print axioms Ratboy.Cpu.daa_sub
#print axioms Ratboy.Cpu.add_hl_eq
#print axioms Ratboy.Cpu.sp_offset_eq
#print axioms Ratboy.Cpu.daa_eq
#print axioms Ratboy.Cpu.bit_eq
#print axioms Ratboy.Cpu.shift_eq
#print axioms Ratboy.Cpu.clock_eq
