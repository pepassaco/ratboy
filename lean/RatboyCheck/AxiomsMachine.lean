/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachObs
import RatboyModel.Machine.ReachAll
import RatboyModel.Machine.Run
import RatboyModel.Machine.Save
import RatboyModel.Machine.Key
import RatboyModel.Machine.FrameStructure
import RatboyModel.Machine.Apu
import RatboyModel.Machine.Init
import RatboyModel.Machine.Frame
import RatboyModel.Machine.ConsoleFrame
import RatboyModel.Machine.MachineLink
import RatboyModel.Machine.MachineLinkClock
import RatboyModel.Machine.LinkPowerUp
import RatboyModel.Machine.LinkApu
import RatboyModel.Machine.LinkRealApu
import RatboyModel.Machine.LinkPpuReal
import RatboyModel.Machine.ReachFetch
import RatboyModel.Machine.ReachFin
import RatboyModel.Machine.ReachG
import RatboyModel.Machine.ReachLeave
import RatboyModel.Machine.ReachReady
import RatboyModel.Machine.ReachLink
import RatboyModel.Machine.RenderFreeLink
import RatboyModel.Machine.RenderIrr
import RatboyModel.Machine.RenderKeep
import RatboyModel.Machine.LinkPpuAny
import RatboyModel.Machine.HeadlessSpec
import RatboyModel.Machine.ReachKeep
import RatboyModel.Machine.RunVideo
/-! Axiom audit of the whole-machine theorems (`RatboyModel/Machine*.lean`), printed by
`lake build`. Only `propext` and `Quot.sound` may appear. -/

#print axioms Ratboy.Machine.cycle
#print axioms Ratboy.Machine.steps_congr
#print axioms Ratboy.Machine.outputs_congr
#print axioms Ratboy.Machine.steps_add
#print axioms Ratboy.Machine.run_append
#print axioms Ratboy.Machine.run_eq_steps
#print axioms Ratboy.Machine.off_and_on_eq
#print axioms Ratboy.Machine.power_cycle_eq
#print axioms Ratboy.Machine.power_cycle_forgets
#print axioms Ratboy.Machine.power_cycle_keeps_battery_ram
#print axioms Ratboy.Machine.run_powered
#print axioms Ratboy.Machine.cut_keeps_ram
#print axioms Ratboy.Machine.save_survives_iff
#print axioms Ratboy.Machine.key_sound
#print axioms Ratboy.Machine.key_sound_steps
#print axioms Ratboy.Machine.tick_dot
#print axioms Ratboy.Machine.tick_no_dot
#print axioms Ratboy.Machine.dot_frames
#print axioms Ratboy.Machine.vblanks_eq
#print axioms Ratboy.Machine.vblank_once
#print axioms Ratboy.Machine.cycle_ticks
#print axioms Ratboy.Machine.m_cycle_blind
#print axioms Ratboy.Machine.cycle_blind
#print axioms Ratboy.Machine.blind_holds
#print axioms Ratboy.Machine.equal_keys_same_future
#print axioms Ratboy.Machine.m_cycle_powered
#print axioms Ratboy.Machine.m_cycle_fixed
#print axioms Ratboy.Machine.cycle_powered
#print axioms Ratboy.Machine.cycle_files
#print axioms Ratboy.Machine.unit_vblank_once_quiet
#print axioms Ratboy.Machine.unit_vblank_once
#print axioms Ratboy.Machine.Link.take_ppu_irqs_link
#print axioms Ratboy.Machine.Link.counter_t_link
#print axioms Ratboy.Machine.Link.blit_link
#print axioms Ratboy.Machine.Link.count_frame_link
#print axioms Ratboy.Machine.Link.held_link
#print axioms Ratboy.Machine.Link.m_cycle_tail_link
#print axioms Ratboy.Machine.Link.halt_prefetch_link
#print axioms Ratboy.Machine.Link.shorten_pause_link
#print axioms Ratboy.Machine.Link.dmg_early_wake_link
#print axioms Ratboy.Machine.Link.dot_link
#print axioms Ratboy.Machine.Link.tick_link
#print axioms Ratboy.Machine.Link.ticks_n_link
#print axioms Ratboy.Machine.Link.tick_serial
#print axioms Ratboy.Machine.Link.tick_serial_bound
#print axioms Ratboy.Machine.Link.ticks_n_serial
#print axioms Ratboy.Machine.Link.t_cycle_serial_bound
#print axioms Ratboy.Machine.Link.run_t_serial_bound
#print axioms Ratboy.Machine.Link.t_cycle_link
#print axioms Ratboy.Machine.Link.run_t_link
#print axioms Ratboy.Machine.Link.ack_irq_link
#print axioms Ratboy.Machine.Link.cpu_read_link
#print axioms Ratboy.Machine.Link.cpu_write_link
#print axioms Ratboy.Machine.Link.m_cycle_link
#print axioms Ratboy.Machine.Link.m_cycle_sent_link
#print axioms Ratboy.Machine.Link.off_cycle_link
#print axioms Ratboy.Machine.Link.cycle_link
#print axioms Ratboy.Machine.Link.m_cycle_bounded
#print axioms Ratboy.Machine.Link.cycle_bounded
#print axioms Ratboy.Machine.Link.run_link_of
#print axioms Ratboy.Machine.Link.power_up_link_of
#print axioms Ratboy.Machine.Link.cycle_link_power_of
#print axioms Ratboy.Machine.Link.power_up_link
#print axioms Ratboy.Machine.Link.cycle_link_power
#print axioms Ratboy.Machine.Link.run_link
#print axioms Ratboy.Machine.Link.apu_agrees
#print axioms Ratboy.Machine.Link.power_on_bounded
#print axioms Ratboy.Machine.Link.cycle_link_apu
#print axioms Ratboy.Machine.Link.run_link_apu
#print axioms Ratboy.Machine.Link.cycle_link_chips
#print axioms Ratboy.Machine.Link.cycle_video_model
#print axioms Ratboy.Machine.Reach.cycle_inv
#print axioms Ratboy.Machine.Reach.power_on_inv
#print axioms Ratboy.Machine.Reach.step_ticks
#print axioms Ratboy.Machine.Reach.cycle_clock
#print axioms Ratboy.Machine.Reach.power_on_sane
#print axioms Ratboy.Machine.Reach.cycle_sane
#print axioms Ratboy.Machine.Reach.cycle_flag
#print axioms Ratboy.Machine.Reach.power_on_flag
#print axioms Ratboy.Machine.Reach.cycle_obs
#print axioms Ratboy.Machine.Reach.power_on_render
#print axioms Ratboy.Machine.Reach.cycle_render
#print axioms Ratboy.Machine.Reach.power_on_idle
#print axioms Ratboy.Machine.Reach.cycle_idle
#print axioms Ratboy.Ppu.FifoVideo.ppu_dot_fifo
#print axioms Ratboy.Machine.Link.Real.specPort
#print axioms Ratboy.Machine.Link.Real.specCore
#print axioms Ratboy.Machine.Link.Real.cycle_link_real
#print axioms Ratboy.Machine.FlipKeep.accessed_k
#print axioms Ratboy.Machine.Link.Flip.access_calm
#print axioms Ratboy.Machine.Link.Flip.access_noflip
#print axioms Ratboy.Machine.Link.Flip.body_split
#print axioms Ratboy.Cpu.enters_stop
#print axioms Ratboy.Cpu.clock_fok
#print axioms Ratboy.Machine.Reach.fin_cycle
#print axioms Ratboy.Machine.Reach.fin_first
#print axioms Ratboy.Machine.Reach.fin_first_with
#print axioms Ratboy.Machine.ReachG.run_low
#print axioms Ratboy.Machine.Reach.sane_cleared
#print axioms Ratboy.Machine.Reach.finOk_cleared
#print axioms Ratboy.Machine.Link.peek_plain_link

-- the run invariant and `Ready` from it (`ReachRun`, `ReachStp`, `ReachYoung`, `ReachNear`, `ReachReady`)
#print axioms Ratboy.Machine.ReachRun.after_clock_stop
#print axioms Ratboy.Machine.ReachRun.stp_cycle
#print axioms Ratboy.Machine.ReachRun.cpy_cycle
#print axioms Ratboy.Machine.ReachRun.stp_power_on
#print axioms Ratboy.Machine.ReachRun.cpy_power_on
#print axioms Ratboy.Machine.ReachRun.young_calm
#print axioms Ratboy.Machine.ReachRun.young_runs
#print axioms Ratboy.Machine.ReachRun.near_model
#print axioms Ratboy.Machine.ReachRun.body_copying
#print axioms Ratboy.Machine.ReachResume.resume_G4
#print axioms Ratboy.Machine.Link.Real.ready_of
-- the run theorem (`ReachPowerUp`, `ReachCycle`, `ReachLink`)
#print axioms Ratboy.Machine.ReachRun.young_power_up
#print axioms Ratboy.Machine.ReachRun.young_power_on
#print axioms Ratboy.Machine.ReachRun.ds_power_up
#print axioms Ratboy.Machine.ReachRun.m_cycle_run_inv
#print axioms Ratboy.Machine.ReachRun.run_inv_cycle
#print axioms Ratboy.Machine.Link.Real.ready_of'
#print axioms Ratboy.Machine.Link.Real.laws
#print axioms Ratboy.Machine.Link.Real.write_law
#print axioms Ratboy.Machine.Link.Real.run_link_real
#print axioms Ratboy.Machine.Link.Real.run_link_from_power_on
-- render independence (`RenderFree`, `RenderFreeLink`)
#print axioms Ratboy.Machine.RenderFree.cycle_same
#print axioms Ratboy.Machine.RenderFree.run_same
#print axioms Ratboy.Machine.RenderFree.headless_run_same
#print axioms Ratboy.Machine.RenderFree.headless_observe
#print axioms Ratboy.Machine.RenderFree.run_link_headless
-- render-agnostic cycle invariant (`ReachKeep`)
#print axioms Ratboy.Machine.ReachRun.cycle_keeps
#print axioms Ratboy.Machine.ReachRun.m_cycle_keeps
-- either render setting (`RenderIrr`, `RenderKeep`, `LinkPpuAny`, `HeadlessSpec`)
#print axioms Ratboy.Machine.Link.RNat.m_cycle_irr
#print axioms Ratboy.Machine.Link.RNat.cycle_irr
#print axioms Ratboy.Machine.Link.RNat.cycle_sent_irr
#print axioms Ratboy.Machine.Reach.machine_cycle_render
#print axioms Ratboy.Machine.Link.Any.cycle_link_any
#print axioms Ratboy.Machine.HeadlessSpec.cycle_video_same
#print axioms Ratboy.Machine.HeadlessSpec.cycle_video_sent_same
#print axioms Ratboy.Machine.HeadlessSpec.run_link_video
#print axioms Ratboy.Machine.HeadlessSpec.videoRun_sent
-- the picture through the machine link (`VideoNat`, `VideoPair`, `LinkVideo`, `RunVideo`)
#print axioms Ratboy.Machine.Link.Video.pair_cycle_video
#print axioms Ratboy.Machine.Link.Video.cycle_link_video
#print axioms Ratboy.Machine.Link.Video.run_step_video
#print axioms Ratboy.Machine.Link.Video.run_video
#print axioms Ratboy.Machine.Link.Video.run_video_from_power_on
#print axioms Ratboy.Machine.Link.Video.body_picture_eq
#print axioms Ratboy.Machine.Link.Video.m_cycle_picture_eq
#print axioms Ratboy.Machine.Link.Video.m_cycle_hdma_picture_eq
