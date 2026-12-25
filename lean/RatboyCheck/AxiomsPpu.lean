/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.RenderTheorems
import RatboyModel.Ppu.StateTheorems
import RatboyModel.Ppu.Frame
import RatboyModel.Ppu.LinkCore
import RatboyModel.Ppu.LinkPalette
import RatboyModel.Ppu.LcdTheorems
import RatboyModel.Ppu.QuickLaws
import RatboyModel.Ppu.HaltGb
import RatboyModel.Ppu.QuietGb
import RatboyModel.Ppu.FifoSplit
import RatboyModel.Ppu.CatchUp
import RatboyModel.Ppu.FrameLaw
/-! Axiom audit of the display unit's theorems (`RatboyModel/Ppu/`): `lake build` prints the axioms
each depends on; only `propext` and `Quot.sound` are allowed. -/

#print axioms Ratboy.Ppu.exec_core
#print axioms Ratboy.Ppu.run_core
#print axioms Ratboy.Ppu.render_irrelevant
#print axioms Ratboy.Ppu.State.load_save
#print axioms Ratboy.Ppu.State.load_save_independent
#print axioms Ratboy.Ppu.State.wellFormed_power_on
#print axioms Ratboy.Ppu.Render.update_lcdView
#print axioms Ratboy.Ppu.Render.update_kept
#print axioms Ratboy.Ppu.Predict.predicted_next_xpos_time_lcdView
#print axioms Ratboy.Ppu.LinkCore.line_time_link
#print axioms Ratboy.Ppu.LinkCore.line_cycles_link
#print axioms Ratboy.Ppu.LinkCore.frame_cycles_link
#print axioms Ratboy.Ppu.LinkCore.ly_event_link
#print axioms Ratboy.Ppu.LinkCore.next_frame_cycle_link
#print axioms Ratboy.Ppu.LinkCore.lyc_reg_change_link
#print axioms Ratboy.Ppu.LinkCore.lyc_do_event_state_link
#print axioms Ratboy.Ppu.LinkCore.ms_lyc_change_link
#print axioms Ratboy.Ppu.LinkPalette.refresh_palettes_link
#print axioms Ratboy.Ppu.LinkPalette.cgb_color_change_link
#print axioms Ratboy.Ppu.LcdTheorems.get_stat_mode
#print axioms Ratboy.Ppu.LcdTheorems.m1_event
#print axioms Ratboy.Ppu.LcdTheorems.mode1_schedule_spec
#print axioms Ratboy.Ppu.LcdTheorems.vram_readable_blocked
#print axioms Ratboy.Ppu.LcdTheorems.mode3_vram_blocked
#print axioms Ratboy.Ppu.LinkPalette.power_on_palettes_link
#print axioms Ratboy.Ppu.Unit.halt_flag
#print axioms Ratboy.Ppu.quiet_ppu
#print axioms Ratboy.Ppu.FifoSplit.catch_up_pipe_lazy
#print axioms Ratboy.Ppu.CatchUp.catch_up_off
#print axioms Ratboy.Ppu.CatchUp.catch_up_idle
#print axioms Ratboy.Ppu.FrameLaw.frameLawUpTo
#print axioms Ratboy.Ppu.FrameLaw.frameLawUpTo_quiet
#print axioms Ratboy.Ppu.FrameLaw.vblank_once_upTo
#print axioms Ratboy.Ppu.FrameLaw.post_boot_quiet
