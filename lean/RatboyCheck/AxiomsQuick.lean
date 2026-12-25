/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Sim
import RatboyModel.Quick.PlainBus
import RatboyModel.Quick.Steps
import RatboyModel.Quick.Equiv
import RatboyModel.Quick.Final
import RatboyModel.Quick.Whole
import RatboyModel.Quick.CompleteEq
import RatboyModel.Quick.Stop
import RatboyModel.Quick.CaseCart
import RatboyModel.Quick.CaseIo
import RatboyModel.Quick.LeaveHalt
import RatboyModel.Quick.CaseBlock
import RatboyModel.Quick.Sound
import RatboyModel.Quick.AssemblyW
import RatboyModel.Quick.CaseIoW
import RatboyModel.Quick.CaseBlockW
/-! Axiom audit of the quick = cycle theorems (lean-qproof). No `sorryAx` may appear. -/

#print axioms Ratboy.Quick.Sim.reaches_unique
#print axioms Ratboy.Quick.Sim.loop_sound
#print axioms Ratboy.Quick.Sim.loop_complete
#print axioms Ratboy.Quick.Sim.loop_eq_refLoop
#print axioms Ratboy.Quick.Sim.refLoop_of_loop
#print axioms Ratboy.Quick.PlainBus.cpu_read_plain
#print axioms Ratboy.Quick.PlainBus.cpu_write_wram
#print axioms Ratboy.Quick.PlainBus.cpu_write_hram
#print axioms Ratboy.Quick.PlainBus.cpu_write_cart
#print axioms Ratboy.Quick.PlainBus.cpu_write_vram
#print axioms Ratboy.Quick.PlainBus.wram_index_split
#print axioms Ratboy.Quick.Steps.body_halted
#print axioms Ratboy.Quick.Steps.body_stall
#print axioms Ratboy.Quick.Steps.body_running
#print axioms Ratboy.Quick.Steps.body_halted_any
#print axioms Ratboy.Quick.Steps.complete_plain
#print axioms Ratboy.Quick.Steps.oam_bug_plain
#print axioms Ratboy.Quick.Steps.cpu_access_read
#print axioms Ratboy.Quick.Steps.cpu_access_write
#print axioms Ratboy.Quick.Steps.cpu_access_idle
#print axioms Ratboy.Quick.Equiv.run_t_add
#print axioms Ratboy.Quick.Equiv.lag_mcycle
#print axioms Ratboy.Quick.Equiv.plain_cycle_lag
#print axioms Ratboy.Quick.Equiv.behind_cycle_lag
#print axioms Ratboy.Quick.Equiv.plain_read_body
#print axioms Ratboy.Quick.Equiv.plain_wram_body
#print axioms Ratboy.Quick.Equiv.plain_hram_body
#print axioms Ratboy.Quick.Equiv.plain_idle_body
#print axioms Ratboy.Quick.Frame.run_t_rest
#print axioms Ratboy.Quick.Assembly.lagok_adv
#print axioms Ratboy.Quick.Assembly.cpu_part_step
#print axioms Ratboy.Quick.Assembly.rest_real
#print axioms Ratboy.Quick.Assembly.read_other_rest
#print axioms Ratboy.Quick.Assembly.plain_core
#print axioms Ratboy.Quick.Assembly.plain_read_step
#print axioms Ratboy.Quick.Assembly.plain_wram_step
#print axioms Ratboy.Quick.Assembly.plain_hram_step
#print axioms Ratboy.Quick.Assembly.plain_idle_step
#print axioms Ratboy.Quick.Final.sync_sync
#print axioms Ratboy.Quick.Final.flushed_sync
#print axioms Ratboy.Quick.Final.catch_up_real
#print axioms Ratboy.Quick.Final.settle_real
#print axioms Ratboy.Quick.Final.obs_real
#print axioms Ratboy.Quick.Final.real_resynced
#print axioms Ratboy.Quick.Final.quick_run_eq_slow_run
#print axioms Ratboy.Quick.Final.slow_run_of_quick_run
#print axioms Ratboy.Quick.Whole.flagged_whole
#print axioms Ratboy.Quick.Whole.whole_step
#print axioms Ratboy.Quick.Final.flushed_apu
#print axioms Ratboy.Quick.Final.sync_cart
#print axioms Ratboy.Quick.CompleteEq.complete_eq
#print axioms Ratboy.Quick.CartRom.run_t_rom
#print axioms Ratboy.Quick.Commute.run_t_Hc
#print axioms Ratboy.Quick.Assembly.plain_rom_step
#print axioms Ratboy.Quick.Assembly.halted_step
#print axioms Ratboy.Quick.Assembly.halted_plain_step
#print axioms Ratboy.Quick.Assembly.halted_iter
#print axioms Ratboy.Quick.Assembly.whole_m_cycle
#print axioms Ratboy.Quick.Commute.run_t_Wr
#print axioms Ratboy.Quick.Assembly.step_generic
#print axioms Ratboy.Quick.Assembly.real_set_halted
#print axioms Ratboy.Quick.Stop.real_ticks
#print axioms Ratboy.Quick.Stop.real_frames
#print axioms Ratboy.Quick.Stop.peek_plain_rest
#print axioms Ratboy.Quick.Stop.at_stop_pc_agree
#print axioms Ratboy.Quick.Stop.stop_agree
#print axioms Ratboy.Quick.Assembly.halted_cycle_step
#print axioms Ratboy.Quick.Assembly.halted_cycle_some
#print axioms Ratboy.Quick.CaseCart.flushed_lagW
#print axioms Ratboy.Quick.CaseCart.plain_cartram_read_step
#print axioms Ratboy.Quick.CaseCart.plain_cart_write_step
#print axioms Ratboy.Quick.CaseCart.cart_core
#print axioms Ratboy.Quick.CaseCart.remap_map
#print axioms Ratboy.Quick.CaseIo.if_read_step
#print axioms Ratboy.Quick.CaseIo.ly_read_step
#print axioms Ratboy.Quick.CaseIo.vram_write_step
#print axioms Ratboy.Quick.LeaveHalt.body_leave
#print axioms Ratboy.Quick.LeaveHalt.m_cycle_leave
#print axioms Ratboy.Quick.LeaveHalt.cleared_wr
#print axioms Ratboy.Quick.CaseBlock.blk_cycles
#print axioms Ratboy.Quick.CaseBlock.blk_msteps
#print axioms Ratboy.Quick.CaseBlock.msteps_real
#print axioms Ratboy.Quick.Sound.obs_keeps_real
#print axioms Ratboy.Quick.AssemblyW.step_generic_w
#print axioms Ratboy.Quick.AssemblyW.plain_read_step_w
#print axioms Ratboy.Quick.AssemblyW.plain_rom_step_w
#print axioms Ratboy.Quick.AssemblyW.plain_wram_step_w
#print axioms Ratboy.Quick.AssemblyW.plain_hram_step_w
#print axioms Ratboy.Quick.AssemblyW.plain_idle_step_w
#print axioms Ratboy.Quick.AssemblyW.halted_iter_w
#print axioms Ratboy.Quick.AssemblyW.halted_cycle_step_w
#print axioms Ratboy.Quick.AssemblyW.real_set_halted_w
#print axioms Ratboy.Quick.Sound.stop_agrees
#print axioms Ratboy.Quick.Sound.step_kind
#print axioms Ratboy.Quick.Sound.sound_of_cases
#print axioms Ratboy.Quick.Sound.quick_eq_cycle_of_cases
#print axioms Ratboy.Quick.CaseIoW.if_read_step_w
#print axioms Ratboy.Quick.CaseIoW.ly_read_step_w
#print axioms Ratboy.Quick.CaseIoW.vram_write_step_w
#print axioms Ratboy.Quick.CaseBlockW.blk_cycles_w'
#print axioms Ratboy.Quick.CaseBlockW.blk_vram
