/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel
/-! Axiom audit of the timer, interrupt and cartridge theorems, printed by `lake build`. Only
`propext` and `Quot.sound` may appear. -/

#print axioms Ratboy.Cart.Cart.write
#print axioms Ratboy.Cart.Cart.write_rom
#print axioms Ratboy.Cart.Cart.tick_rom
#print axioms Ratboy.Cart.Cart.advance_rom
#print axioms Ratboy.Cart.Cart.power_cycle_rom
#print axioms Ratboy.Cart.Cart.load_sram_rom
#print axioms Ratboy.Cart.Cart.load_rtc_rom
#print axioms Ratboy.Cart.Cart.register_write_keeps_ram
#print axioms Ratboy.Cart.Cart.write_ram_size
#print axioms Ratboy.Cart.Cart.power_cycle_keeps_battery_ram
#print axioms Ratboy.Cart.Cart.power_cycle_keeps_mbc3_clock
#print axioms Ratboy.Cart.Cart.power_cycle_keeps_huc3_clock
#print axioms Ratboy.Cart.Cart.power_cycle_idem
#print axioms Ratboy.Cart.Cart.write_disabled_keeps_ram
#print axioms Ratboy.Cart.Cart.write_after_power_cycle_keeps_ram
#print axioms Ratboy.Cart.cut_ignores_later
#print axioms Ratboy.Cart.cut_ram
#print axioms Ratboy.Cart.write_survives_iff
#print axioms Ratboy.Cart.Rtc.tick_halted
#print axioms Ratboy.Cart.Rtc.tick_time
#print axioms Ratboy.Cart.Rtc.ticks_time
#print axioms Ratboy.Cart.Huc3.tick_time
#print axioms Ratboy.Timer.tick_irq_from_overflow
#print axioms Ratboy.Timer.falling_edge_low
#print axioms Ratboy.Timer.tick_overflow
#print axioms Ratboy.Timer.overflow_irq_timing
#print axioms Ratboy.Timer.write_div_in_cycle_a
#print axioms Ratboy.Timer.write_tima_in_cycle_a_cancels
#print axioms Ratboy.Gb.t_cycle_sets_if
