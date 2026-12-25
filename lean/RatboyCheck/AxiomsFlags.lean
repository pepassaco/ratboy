/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.FlagsLink
/-! Axiom audit of the IF, T-cycle and register-decode link theorems. No `sorryAx` may appear. -/

#print axioms Ratboy.Gb.serial_ok_idle
#print axioms Ratboy.Gb.serial_ok_one
#print axioms Ratboy.Gb.serial_ok_of_bound
#print axioms Ratboy.Gb.serial_bound_idle
#print axioms Ratboy.Gb.serial_bound_one
#print axioms Ratboy.Gb.serial_bound_tick
#print axioms Ratboy.Gb.serial_bound_write_sc
#print axioms Ratboy.Gb.serial_bound_div_reset
#print axioms Ratboy.Gb.ack_serial_abs
#print axioms Ratboy.Gb.write_if_serial_abs
#print axioms Ratboy.Gb.take_ppu_irqs_abs
#print axioms Ratboy.Gb.ack_irq_full_abs
#print axioms Ratboy.Gb.counter_t_abs
#print axioms Ratboy.Gb.t_cycle_counter
#print axioms Ratboy.Gb.serial_bound_counter_t
#print axioms Ratboy.Gb.write_timer_regs_abs
#print axioms Ratboy.Gb.write_if_full_abs
#print axioms Ratboy.Gb.read_high_abs
#print axioms Ratboy.Gb.irqs_write_abs
#print axioms Ratboy.Gb.irqs_read_abs
#print axioms Ratboy.Gb.irqs_t_cycle_abs
