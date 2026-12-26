/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.LinkLib
import RatboyModel.Quick.LinkMachine
import RatboyModel.Quick.LinkStep
import RatboyModel.Quick.LinkGbStep
import RatboyModel.Quick.LinkStepAny
import RatboyModel.Quick.LinkSentAny
/-! Axioms of the quick loop's formal link (only propext and Quot.sound). -/

#print axioms Ratboy.Quick.LinkLib.ble_dec
#print axioms Ratboy.Quick.LinkLib.blt_dec
#print axioms Ratboy.Quick.LinkLib.beq_dec
#print axioms Ratboy.Quick.LinkLib.plain_pc_link
#print axioms Ratboy.Quick.LinkLib.m_ticks_link
#print axioms Ratboy.Quick.LinkLib.running_link
#print axioms Ratboy.Quick.LinkLib.runnable_link
#print axioms Ratboy.Quick.LinkLib.waiting_link
#print axioms Ratboy.Quick.LinkLib.hdma_on_link
#print axioms Ratboy.Quick.LinkLib.cycles_to_link
#print axioms Ratboy.Quick.LinkLib.beq32
#print axioms Ratboy.Quick.LinkLib.held_link
#print axioms Ratboy.Quick.LinkLib.leave_halt_link
#print axioms Ratboy.Quick.LinkLib.leave_halt_frame
#print axioms Ratboy.Quick.LinkLib.m_ticks_mul
#print axioms Ratboy.Quick.LinkLib.cycles_add
#print axioms Ratboy.Quick.LinkLib.sat_add_link
#print axioms Ratboy.Quick.LinkLib.skip_halt_link
#print axioms Ratboy.Quick.LinkLib.skip_stall_link
#print axioms Ratboy.Quick.LinkLib.halt_check_due_link
#print axioms Ratboy.Quick.LinkLib.pending_link
#print axioms Ratboy.Quick.LinkLib.complete_link
#print axioms Ratboy.Quick.LinkLib.refused_link
#print axioms Ratboy.Quick.LinkLib.halted_cycle_refused
#print axioms Ratboy.Quick.LinkLib.halted_cycle_link
#print axioms Ratboy.Quick.LinkLib.wram_at_link
#print axioms Ratboy.Quick.LinkLib.hits_two
#print axioms Ratboy.Quick.LinkLib.ppu_cc_now_link
#print axioms Ratboy.Quick.LinkLib.ly_now_link
#print axioms Ratboy.Quick.LinkLib.vram_until_link
#print axioms Ratboy.Quick.LinkLib.touches_apu_link
#print axioms Ratboy.Quick.LinkLib.plain_link
#print axioms Ratboy.Quick.LinkLib.remap_link
#print axioms Ratboy.Quick.LinkLib.if_exact_link
#print axioms Ratboy.Quick.LinkLib.wake_link
#print axioms Ratboy.Quick.LinkMachine.complete_link
#print axioms Ratboy.Quick.LinkMachine.dma_cycle_link
#print axioms Ratboy.Quick.LinkLib.near_oam_link
#print axioms Ratboy.Quick.LinkLib.resynced_link
#print axioms Ratboy.Quick.LinkMachine.read_link
#print axioms Ratboy.Quick.LinkMachine.write_link
#print axioms Ratboy.Quick.LinkMachine.quick_cycle_link
#print axioms Ratboy.Quick.LinkMachine.quickCycle_loop
#print axioms Ratboy.Machine.Link.Real.laws
#print axioms Ratboy.Quick.LinkStep.sync_link
#print axioms Ratboy.Quick.LinkStep.catch_up_link
#print axioms Ratboy.Quick.LinkStep.settle_link
#print axioms Ratboy.Quick.LinkStep.flush_part_link
#print axioms Ratboy.Quick.LinkStep.behind_split
#print axioms Ratboy.Quick.LinkStep.bodied_link
#print axioms Ratboy.Quick.LinkStep.behind_cycle_link
#print axioms Ratboy.Quick.LinkGbStep.skip_halt_g_link
#print axioms Ratboy.Quick.LinkGbStep.skip_stall_g_link
#print axioms Ratboy.Quick.LinkGbStep.leave_halt_g_link
#print axioms Ratboy.Quick.LinkGbStep.halted_cycle_g_link
#print axioms Ratboy.Quick.LinkGbStep.halted_cycle_g_halted
#print axioms Ratboy.Quick.LinkGbStep.blk_run_g_link
#print axioms Ratboy.Quick.LinkStepAny.behind_cycle_link_any
#print axioms Ratboy.Quick.LinkSentAny.behind_sent_link_any
#print axioms Ratboy.Quick.LinkSentAny.whole_sent_link_any
#print axioms Ratboy.Quick.LinkSentAny.cycle_video_any
