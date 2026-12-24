/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel
/-! Axiom audit, printed by `lake build`. No `sorryAx` may appear. -/

#print axioms Ratboy.Cpu.clock
#print axioms Ratboy.Cpu.clock_locked
#print axioms Ratboy.Cpu.clock_halted_idle
#print axioms Ratboy.Cpu.fetch_interrupt_ignores_data
#print axioms Ratboy.Cart.Cart.write
#print axioms Ratboy.Cart.Cart.power_cycle_keeps_battery_ram
#print axioms Ratboy.Cart.Cart.power_cycle_idem
#print axioms Ratboy.Cart.Cart.write_after_power_cycle_keeps_ram
#print axioms Ratboy.Cart.Cart.write_ram_size
