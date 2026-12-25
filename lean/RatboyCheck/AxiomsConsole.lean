/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.ConsoleTheorems
import RatboyModel.Gb.SerialTheorems
/-! Axiom audit of the console theorems: `propext` and `Quot.sound` only. -/

#print axioms Ratboy.Gb.hard_reset_eq
#print axioms Ratboy.Gb.hard_reset_cart
#print axioms Ratboy.Gb.hard_reset_forgets
#print axioms Ratboy.Gb.hard_reset_keeps_battery_ram
#print axioms Ratboy.Gb.off_and_on_cart
#print axioms Ratboy.Gb.off_and_on_ram
#print axioms Ratboy.Gb.save_survives_iff
#print axioms Ratboy.Gb.bus_cycle_cartSteps
#print axioms Ratboy.Gb.cpu_write_wrote
#print axioms Ratboy.Gb.traffic_keeps
#print axioms Ratboy.Gb.traffic_rom
#print axioms Ratboy.Gb.ff50_unmaps
#print axioms Ratboy.Gb.boot_stays_unmapped
#print axioms Ratboy.Gb.serial_transfer
