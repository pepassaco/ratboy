/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.ConsoleTheorems
import RatboyModel.Gb.SerialTheorems
import RatboyModel.Gb.ConsoleLink
import RatboyModel.Gb.ConsolePpuLink
import RatboyModel.Gb.ConsoleCycle
import RatboyModel.Machine.LinkBoot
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
#print axioms Ratboy.Gb.period_eq
#print axioms Ratboy.Gb.cnt_for_eq
#print axioms Ratboy.Gb.read_sc_eq
#print axioms Ratboy.Gb.write_sc_eq
#print axioms Ratboy.Gb.div_reset_eq
#print axioms Ratboy.Gb.lines_now_eq
#print axioms Ratboy.Gb.joypad_read_eq
#print axioms Ratboy.Gb.is_ppu_register_eq
#print axioms Ratboy.Gb.ppu_owned_eq
#print axioms Ratboy.Gb.unusable_index_eq
#print axioms Ratboy.Gb.hooks_frame
#print axioms Ratboy.Gb.m_cycle_cart
#print axioms Ratboy.Gb.m_cycle_cartSteps
#print axioms Ratboy.Gb.machine_save_survives_iff
#print axioms Ratboy.Gb.serial_tick_eq
#print axioms Ratboy.Gb.joypad_update_eq
#print axioms Ratboy.Gb.joypad_write_eq
#print axioms Ratboy.Gb.wram_index_eq
#print axioms Ratboy.Gb.compat_hidden_eq
#print axioms Ratboy.Gb.write_ff50_eq
#print axioms Ratboy.Gb.post_boot_regs_eq
#print axioms Ratboy.Gb.inc_flags_all
#print axioms Ratboy.Gb.agb_inc_link
#print axioms Ratboy.Gb.m_cycle_ticks
#print axioms Ratboy.Gb.read_io_eq
#print axioms Ratboy.Gb.write_latch_eq
#print axioms Ratboy.Gb.at_boundary_eq
#print axioms Ratboy.Gb.off_ticks_eight
#print axioms Ratboy.Gb.off_cycle_eq
#print axioms Ratboy.Gb.write_plain_wram_eq
#print axioms Ratboy.Gb.write_plain_hram_eq
#print axioms Ratboy.Gb.read_other_wram_eq
#print axioms Ratboy.Gb.write_ff50_idle
#print axioms Ratboy.Gb.write_ff50_picture
#print axioms Ratboy.Machine.Link.header_byte_link
#print axioms Ratboy.Machine.Link.with_regs_link
#print axioms Ratboy.Machine.Link.licensee_link
#print axioms Ratboy.Machine.Link.title_row_link
#print axioms Ratboy.Machine.Link.palette_link
#print axioms Ratboy.Machine.Link.boot_choice_link
#print axioms Ratboy.Machine.Link.title_sum_link
#print axioms Ratboy.Machine.Link.post_boot_link
#print axioms Ratboy.Machine.Link.io_hram_link
#print axioms Ratboy.Machine.Link.apply_io_link
