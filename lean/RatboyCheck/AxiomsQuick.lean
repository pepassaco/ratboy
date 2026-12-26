/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BodyLaws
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
import RatboyModel.Quick.CaseHalt
import RatboyModel.Quick.CaseObs
import RatboyModel.Quick.CaseDmaStall
import RatboyModel.Quick.CaseRun
import RatboyModel.Quick.Laws
import RatboyModel.Quick.CaseRunBlk
import RatboyModel.Quick.BlockCpu
import RatboyModel.Quick.Cases
import RatboyModel.Quick.CaseQCycle
import RatboyModel.Quick.BehindStep
import RatboyModel.Quick.BodyTicks
import RatboyModel.Quick.Assemble
import RatboyModel.Quick.AssembleStall
import RatboyModel.Quick.AssembleDma
import RatboyModel.Quick.RunSide
import RatboyModel.Quick.AssembleRun
import RatboyModel.Quick.QuickPre
import RatboyModel.Quick.QuickStart
import RatboyModel.Quick.QuickUnit
import RatboyModel.Quick.LinkSentAny
import RatboyModel.Quick.LinkRunUnit
import RatboyModel.Quick.LinkRunRaw
import RatboyModel.Quick.LinkRunUnitPicture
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
#print axioms Ratboy.Quick.Sound.stop_eq_obs
#print axioms Ratboy.Quick.Sound.stop_caught
#print axioms Ratboy.Quick.Sound.real_caught
#print axioms Ratboy.Quick.CaseHalt.case_skip
#print axioms Ratboy.Quick.CaseHalt.case_halted
#print axioms Ratboy.Quick.CaseStallDma.skip_stall_step
#print axioms Ratboy.Quick.CaseStallDma.dma_cycle_step
#print axioms Ratboy.Quick.CaseObs.quiet_fresh
#print axioms Ratboy.Quick.CaseObs.obs_inv
#print axioms Ratboy.Quick.CaseObs.obs_lt
#print axioms Ratboy.Quick.CaseObs.whole_inv
#print axioms Ratboy.Quick.CaseDmaStall.case_stall
#print axioms Ratboy.Quick.CaseDmaStall.case_dma
#print axioms Ratboy.Quick.CaseDmaStall.noFrame_of_quiet
#print axioms Ratboy.Quick.CaseRun.loop_sim
#print axioms Ratboy.Quick.CaseRunBlk.blk_ticks
#print axioms Ratboy.Quick.CaseRunBlk.blk_cycles_nat
#print axioms Ratboy.Quick.CaseRunBlk.blk_single_exec
#print axioms Ratboy.Quick.CaseRunBlk.blk_mid_real
#print axioms Ratboy.Quick.CaseRunBlk.blk_keeps
#print axioms Ratboy.Quick.BlockCpu.blk_inner
#print axioms Ratboy.Quick.Block.goal_in
#print axioms Ratboy.Quick.Cases.caseOk_x
#print axioms Ratboy.Quick.Cases.step_skip
#print axioms Ratboy.Quick.CaseQCycle.cpu_ok
#print axioms Ratboy.Quick.CaseQCycle.quick_cycle_eq
#print axioms Ratboy.Quick.CaseQCycle.qcycle_m
#print axioms Ratboy.Quick.CaseQCycle.qcycle_step
#print axioms Ratboy.Quick.CaseQCycle.qcycle_shape
#print axioms Ratboy.Quick.CaseBehind.body_Sa
#print axioms Ratboy.Quick.CaseBehind.real_pre
#print axioms Ratboy.Quick.CaseBehind.real_touch
#print axioms Ratboy.Quick.CaseBehind.body_real_calm
#print axioms Ratboy.Quick.CaseBehind.body_apu
#print axioms Ratboy.Quick.BodyTicks.body_ticks
#print axioms Ratboy.Quick.BehindCase.case_behind
#print axioms Ratboy.Quick.Assemble.obs_inv_x
#print axioms Ratboy.Quick.Assemble.step_halted
#print axioms Ratboy.Quick.Assemble.step_whole
#print axioms Ratboy.Quick.Assemble.step_caseL
#print axioms Ratboy.Quick.Assemble.sound_of_casesL
#print axioms Ratboy.Quick.Assemble.quick_eq_cycle_of_casesL
#print axioms Ratboy.Quick.AssembleStall.lagw_advsN
#print axioms Ratboy.Quick.AssembleStall.step_stall
#print axioms Ratboy.Quick.Behind.next_event_hold
#print axioms Ratboy.Quick.CaseObs.hold_fresh
#print axioms Ratboy.Quick.CaseHalt.run_advhN_hold
#print axioms Ratboy.Quick.CompleteEq.and_or_hold
#print axioms Ratboy.Quick.CompleteEq.complete_eq
#print axioms Ratboy.Quick.AssembleDma.plain_hold
#print axioms Ratboy.Quick.AssembleDma.dma_cycle_runnable
#print axioms Ratboy.Quick.AssembleDma.dma_cycle_op
#print axioms Ratboy.Quick.AssembleDma.step_dma
#print axioms Ratboy.Quick.CaseObs.win_fresh
#print axioms Ratboy.Quick.CaseObs.vq_fresh
#print axioms Ratboy.Quick.CaseHalt.win_advhN
#print axioms Ratboy.Quick.CaseHalt.win_halted
#print axioms Ratboy.Quick.CaseDmaStall.win_advsN
#print axioms Ratboy.Quick.CaseDmaStall.win_dma
#print axioms Ratboy.Quick.RunSide.winv_side
#print axioms Ratboy.Quick.RunSide.quietv_side
#print axioms Ratboy.Quick.AssembleRun.cyc_step
#print axioms Ratboy.Quick.AssembleRun.blk_step
#print axioms Ratboy.Quick.AssembleRun.start_j
#print axioms Ratboy.Quick.AssembleRun.step_run
#print axioms Ratboy.Quick.AssembleRun.casesL
#print axioms Ratboy.Quick.RunSide.acc_side
#print axioms Ratboy.Quick.RunSide.qcycle_side
#print axioms Ratboy.Quick.RunSide.blk_side

#print axioms Ratboy.Quick.BodyLaws.good_body
#print axioms Ratboy.Quick.BodyLaws.keep_flag
#print axioms Ratboy.Quick.BodyLaws.cc_body
#print axioms Ratboy.Quick.BodyLaws.serial_body
#print axioms Ratboy.Quick.BodyLaws.map_body
#print axioms Ratboy.Machine.Reach.fin_cycle_out
#print axioms Ratboy.Machine.Reach.m_cycle_apu
#print axioms Ratboy.Machine.Reach.body_apu
#print axioms Ratboy.Machine.Reach.cycle_apu
#print axioms Ratboy.Machine.Reach.power_on_apu
#print axioms Ratboy.Quick.QuickThm.init_x
#print axioms Ratboy.Quick.QuickThm.quick_eq_cycle_x
#print axioms Ratboy.Quick.QuickThm.slow_of_quick_x
#print axioms Ratboy.Quick.QuickThm.quick_eq_cycle_sane
#print axioms Ratboy.Quick.QuickThm.slow_of_quick_sane
#print axioms Ratboy.Quick.QuickUnit.env
#print axioms Ratboy.Quick.QuickUnit.hyps
#print axioms Ratboy.Quick.QuickUnit.quick_eq_cycle
#print axioms Ratboy.Quick.QuickUnit.cycle_eq_quick
#print axioms Ratboy.Quick.QuickUnit.quick_eq_cycle_sane
#print axioms Ratboy.Quick.QuickUnit.cycle_eq_quick_sane
#print axioms Ratboy.Quick.Loop.quick_cycle_opt_eq
#print axioms Ratboy.Quick.Sound.step_kind
#print axioms Ratboy.Quick.AssembleRun.ref_step
#print axioms Ratboy.Quick.AssembleRun.fall_run
#print axioms Ratboy.Quick.QuickPre.pre_ok
#print axioms Ratboy.Quick.QuickPre.run_cleared
#print axioms Ratboy.Ppu.GoodPpu.ds_power_on
#print axioms Ratboy.Quick.QuickUnit.real_laws
#print axioms Ratboy.Quick.QuickUnit.apu_bulk
#print axioms Ratboy.Quick.QuickUnit.body_laws
#print axioms Ratboy.Quick.QuickUnit.ly_start

-- crates/quick top link (qloop-lean): lib.rt quick_run/step/run/slow_run specs = the loop model
#print axioms Ratboy.Quick.LinkQCycle.quick_cycle_gs
#print axioms Ratboy.Quick.LinkQCycle.dma_cycle_gs
#print axioms Ratboy.Quick.LinkStop.at_stop_pc_gs
#print axioms Ratboy.Quick.LinkStop.should_stop_gs
#print axioms Ratboy.Quick.LinkStop.should_stop_gs_good
#print axioms Ratboy.Quick.LinkSent.behind_sent_link
#print axioms Ratboy.Quick.LinkSent.whole_sent_link
#print axioms Ratboy.Quick.LinkSent.cycle_video_real
#print axioms Ratboy.Quick.LinkFrame.qc_frame
#print axioms Ratboy.Quick.LinkFrame.blk_frame
#print axioms Ratboy.Quick.LinkFrame2.step_k
#print axioms Ratboy.Quick.LinkFrame2.pre_real
#print axioms Ratboy.Quick.LinkRun.qloop_link
#print axioms Ratboy.Quick.LinkRun.quick_run_link
#print axioms Ratboy.Quick.LinkRun.fast_link
#print axioms Ratboy.Quick.LinkRun.slow_link
#print axioms Ratboy.Quick.LinkRun.step_link
#print axioms Ratboy.Quick.LinkRun.rloop_link
#print axioms Ratboy.Quick.LinkRun.quick_whole_link
#print axioms Ratboy.Quick.LinkRun.sloop_link
#print axioms Ratboy.Quick.LinkRun.slow_run_link
#print axioms Ratboy.Quick.LinkRunUnit.pass_links
#print axioms Ratboy.Quick.LinkRunUnit.turn_links
#print axioms Ratboy.Quick.LinkRunUnit.ref_links
#print axioms Ratboy.Quick.LinkRunUnit.slow_run_power_on
#print axioms Ratboy.Quick.LinkRunUnit.quick_whole_power_on
#print axioms Ratboy.Quick.LinkRunUnit.run_eq_slow_run
#print axioms Ratboy.Quick.LinkRunUnit.run_power_on
#print axioms Ratboy.Cart.new_rom_bounds
#print axioms Ratboy.Quick.LinkRun.sloop_audio_link
#print axioms Ratboy.Quick.LinkRun.slow_audio_link
#print axioms Ratboy.Quick.LinkRunUnit.run_power_on_new
#print axioms Ratboy.Quick.LinkRunUnit.run_power_on_raw
#print axioms Ratboy.Quick.LinkRunUnit.slow_audio_power_on
#print axioms Ratboy.Quick.LinkRunRaw.run_want_off
#print axioms Ratboy.Quick.LinkRunRaw.start_true
#print axioms Ratboy.Quick.LinkRunRaw.run_power_on_off
#print axioms Ratboy.Quick.LinkRunRaw.run_power_on_any
#print axioms Ratboy.Quick.Behind.after_dot_pic
#print axioms Ratboy.Quick.Behind.ppu_dots_pic
#print axioms Ratboy.Quick.Behind.sync_pic_of
#print axioms Ratboy.Quick.LinkPicture2.catch_up_pic
#print axioms Ratboy.Quick.LinkPicture2.settle_pic
#print axioms Ratboy.Quick.LinkPicture2.behind_cycle_pic
#print axioms Ratboy.Quick.LinkPicture2.fast_vid
#print axioms Ratboy.Quick.LinkPicture2.whole_pic
#print axioms Ratboy.Quick.LinkPicture2.step_pic
#print axioms Ratboy.Quick.LinkRun.sloop_picture_link
#print axioms Ratboy.Quick.LinkRun.slow_run_picture_link
#print axioms Ratboy.Quick.LinkRun.rloop_picture_link
#print axioms Ratboy.Quick.LinkRun.quick_whole_picture_link
#print axioms Ratboy.Quick.LinkRunUnit.headed_pic
#print axioms Ratboy.Quick.LinkRunUnit.turn_pic
#print axioms Ratboy.Quick.LinkRunUnit.ref_pic
#print axioms Ratboy.Quick.LinkRunUnit.run_picture_power_on
#print axioms Ratboy.Quick.LinkRunUnit.run_picture_power_on_new
