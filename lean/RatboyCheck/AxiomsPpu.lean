/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.RenderTheorems
import RatboyModel.Ppu.StateTheorems
import RatboyModel.Ppu.Frame
import RatboyModel.Ppu.LinkCore
import RatboyModel.Ppu.LinkPalette
import RatboyModel.Ppu.LinkSprites
import RatboyModel.Ppu.LinkOamBug
import RatboyModel.Ppu.LinkStateIo
import RatboyModel.Ppu.LinkStateLoad
import RatboyModel.Ppu.LinkPredict
import RatboyModel.Ppu.LinkLcdEvents
import RatboyModel.Ppu.LinkLcdOps
import RatboyModel.Ppu.LinkLcdRegs
import RatboyModel.Ppu.LinkLcdWrite
import RatboyModel.Ppu.LinkPortLcd
import RatboyModel.Ppu.LinkLcdOk
import RatboyModel.Ppu.LcdTheorems
import RatboyModel.Ppu.QuickLaws
import RatboyModel.Ppu.HaltGb
import RatboyModel.Ppu.VblankPut
import RatboyModel.Ppu.QuietGb
import RatboyModel.Ppu.FifoSplit
import RatboyModel.Ppu.CatchUp
import RatboyModel.Ppu.FrameLaw
import RatboyModel.Ppu.QuickAssembly
import RatboyModel.Ppu.CatchUpQ
import RatboyModel.Ppu.FastOk
import RatboyModel.Ppu.LinkRenderTop
import RatboyModel.Ppu.RunBounds
import RatboyModel.Ppu.PeekHalt
import RatboyModel.Ppu.QuickPorts
import RatboyModel.Ppu.QuickDma
import RatboyModel.Ppu.QuickObs
import RatboyModel.Ppu.QuickBulk
import RatboyModel.Ppu.QuickBundle
import RatboyModel.Ppu.BulkKeeps
import RatboyModel.Ppu.QuickInert
import RatboyModel.Ppu.QuickInertOff
import RatboyModel.Ppu.GoodBulk
import RatboyModel.Ppu.GoodLoad
import RatboyModel.Ppu.GoodQuiet
import RatboyModel.Ppu.RunMeasure
import RatboyModel.Ppu.GoodCall
import RatboyModel.Ppu.GoodDot
import RatboyModel.Ppu.GoodKeeps
import RatboyModel.Ppu.GoodPpu
import RatboyModel.Ppu.GoodObs
import RatboyModel.Ppu.GoodLink
import RatboyModel.Ppu.GoodSync
import RatboyModel.Ppu.GoodUpd
import RatboyModel.Ppu.GoodPend
import RatboyModel.Ppu.GoodRead
import RatboyModel.Ppu.GoodPower
import RatboyModel.Ppu.GoodOps
import RatboyModel.Ppu.CallsOk
import RatboyModel.Ppu.PredictPos
import RatboyModel.Ppu.LoopEnds
import RatboyModel.Ppu.CallsSettle
import RatboyModel.Ppu.KeepAll
import RatboyModel.Ppu.GoodSpeed
import RatboyModel.Ppu.GoodPush
import RatboyModel.Ppu.GoodLy
import RatboyModel.Ppu.GoodLyOps
import RatboyModel.Ppu.GoodFields
import RatboyModel.Ppu.GoodLySwitch
import RatboyModel.Ppu.GoodLyWrite
import RatboyModel.Ppu.GoodIrq
import RatboyModel.Ppu.GoodOam
import RatboyModel.Ppu.GoodIrqW
import RatboyModel.Ppu.GoodHdma
import RatboyModel.Ppu.GoodIo
import RatboyModel.Ppu.GoodSched
import RatboyModel.Ppu.GoodFlip
import RatboyModel.Ppu.GoodWSimple
import RatboyModel.Ppu.GoodWr
import RatboyModel.Ppu.GoodWMine
import RatboyModel.Ppu.GoodWLyc
import RatboyModel.Ppu.GoodWLcdc
import RatboyModel.Ppu.GoodWrite
import RatboyModel.Ppu.GoodWriteLaw
import RatboyModel.Ppu.GoodIoLaws
import RatboyModel.Ppu.GoodCaughtOn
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
#print axioms Ratboy.Ppu.laws
#print axioms Ratboy.Ppu.io_laws
#print axioms Ratboy.Gb.Clock.Equivar.t_cycle_comm

-- sprites.rt (LinkSprites.lean)
#print axioms Ratboy.Ppu.LinkSprites.schedule_link
#print axioms Ratboy.Ppu.LinkSprites.to_pos_cycles_link
#print axioms Ratboy.Ppu.LinkSprites.min_u32_link
#print axioms Ratboy.Ppu.LinkSprites.oam_src_link
#print axioms Ratboy.Ppu.LinkSprites.copy_scanned_link
#print axioms Ratboy.Ppu.LinkSprites.reader_update_link
#print axioms Ratboy.Ppu.LinkSprites.change_link
#print axioms Ratboy.Ppu.LinkSprites.oam_change_source_link
#print axioms Ratboy.Ppu.LinkSprites.enable_display_link
#print axioms Ratboy.Ppu.LinkSprites.inactive_after_enable_link
#print axioms Ratboy.Ppu.LinkSprites.map_sprites_link
#print axioms Ratboy.Ppu.LinkSprites.ensure_sorted_link
#print axioms Ratboy.Ppu.LinkSprites.num_sprites_link
#print axioms Ratboy.Ppu.LinkSprites.do_event_link
#print axioms Ratboy.Ppu.LinkSprites.do_event_result_link
#print axioms Ratboy.Ppu.LinkSprites.map_push_step
#print axioms Ratboy.Ppu.LinkSprites.map_entry_step
#print axioms Ratboy.Ppu.LinkSprites.map_lines_link
#print axioms Ratboy.Ppu.LinkSprites.sort_shift_link
#print axioms Ratboy.Ppu.LinkSprites.sort_loop_link
#print axioms Ratboy.Ppu.CatchUp.catch_up_quiet
#print axioms Ratboy.Ppu.CatchUp.update_back
#print axioms Ratboy.Ppu.CatchUp.catch_up_off_quiet
#print axioms Ratboy.Ppu.CatchUp.catch_up_one
#print axioms Ratboy.Ppu.CatchUp.tileInv_dispatch
#print axioms Ratboy.Ppu.CatchUp.fastOk_of_inv
#print axioms Ratboy.Ppu.CatchUp.fastRun_of_inv
#print axioms Ratboy.Ppu.peek_halted
#print axioms Ratboy.Ppu.peek_halted_unit
#print axioms Ratboy.Ppu.put_laws
#print axioms Ratboy.Ppu.stall_laws
-- predict.rt (LinkPredict.lean)
#print axioms Ratboy.Ppu.LinkPredict.from_state_link
#print axioms Ratboy.Ppu.LinkPredict.predicted_next_xpos_time_link
#print axioms Ratboy.Ppu.LinkOamBug.byte_at_link
#print axioms Ratboy.Ppu.LinkOamBug.set_byte_link
#print axioms Ratboy.Ppu.LinkOamBug.word_link
#print axioms Ratboy.Ppu.LinkOamBug.set_word_link
#print axioms Ratboy.Ppu.LinkOamBug.glitch_link
#print axioms Ratboy.Ppu.LinkOamBug.glitch_read_link
#print axioms Ratboy.Ppu.LinkOamBug.glitch_read_secondary_link
#print axioms Ratboy.Ppu.LinkOamBug.glitch_tertiary_link
#print axioms Ratboy.Ppu.LinkOamBug.glitch_quaternary_link
#print axioms Ratboy.Ppu.LinkOamBug.accessed_row_link
#print axioms Ratboy.Ppu.LinkOamBug.scan_row_link
#print axioms Ratboy.Ppu.LinkOamBug.copy_row_link
#print axioms Ratboy.Ppu.LinkOamBug.write_corruption_link
#print axioms Ratboy.Ppu.LinkOamBug.secondary_link
#print axioms Ratboy.Ppu.LinkOamBug.tertiary_link
#print axioms Ratboy.Ppu.LinkOamBug.quaternary_link
#print axioms Ratboy.Ppu.LinkOamBug.read_corruption_link
#print axioms Ratboy.Ppu.LinkOamBug.edge_read_last_link
#print axioms Ratboy.Ppu.LinkOamBug.edge_read_link
#print axioms Ratboy.Ppu.LinkOamBug.dmg_edge_write_link
#print axioms Ratboy.Ppu.Ppu.dot_core_setO
#print axioms Ratboy.Ppu.dma_laws
#print axioms Ratboy.Ppu.back_laws
#print axioms Ratboy.Ppu.en_run_t
#print axioms Ratboy.Ppu.en_halted
#print axioms Ratboy.Ppu.rq_off
#print axioms Ratboy.Ppu.rq_run_t
#print axioms Ratboy.Ppu.rq_halted
#print axioms Ratboy.Ppu.afterDot_m1
#print axioms Ratboy.Ppu.horizon
#print axioms Ratboy.Ppu.obs_laws
#print axioms Ratboy.Ppu.quietGood_of_near
-- lcd.rt memory events (LinkLcdEvents.lean)
#print axioms Ratboy.Ppu.LinkLcdEvents.mem_event_link
#print axioms Ratboy.Ppu.LinkLcdEvents.mode3_cycles_change_link
#print axioms Ratboy.Ppu.LinkLcdEvents.schedule_all_link
#print axioms Ratboy.Ppu.skip_dot_catch_up
#print axioms Ratboy.Ppu.LinkStateIo.ppu_onto_eq
#print axioms Ratboy.Ppu.LinkStateIo.save_state_link
#print axioms Ratboy.Ppu.LinkStateIo.key_link
#print axioms Ratboy.Ppu.LinkStateLoad.load_state_link
#print axioms Ratboy.Ppu.catch_up_dots_on
#print axioms Ratboy.Ppu.catch_up_dots_off
#print axioms Ratboy.Ppu.quiet_of_window
#print axioms Ratboy.Ppu.quick_laws
#print axioms Ratboy.Ppu.inert_on
#print axioms Ratboy.Ppu.window_on
#print axioms Ratboy.Ppu.dot_core_calm
#print axioms Ratboy.Ppu.ppu_dot_calm
#print axioms Ratboy.Ppu.afterDot_ly
#print axioms Ratboy.Ppu.afterDot_pend
#print axioms Ratboy.Ppu.afterDot_r717
#print axioms Ratboy.Ppu.afterDot_irq
#print axioms Ratboy.Ppu.inert_off
#print axioms Ratboy.Ppu.window_off
#print axioms Ratboy.Ppu.dot_core_off_fields
#print axioms Ratboy.Ppu.LinkOamBug.trigger_link
#print axioms Ratboy.Ppu.CatchUp.dstate_dec
#print axioms Ratboy.Ppu.CatchUp.runs_mu
#print axioms Ratboy.Ppu.CatchUp.runs_after_end
#print axioms Ratboy.Ppu.CatchUp.runOk_of
#print axioms Ratboy.Ppu.CatchUp.endOk_of
#print axioms Ratboy.Ppu.CatchUp.nm2_toNat
#print axioms Ratboy.Ppu.LinkRenderStates.tile_inc_link
#print axioms Ratboy.Ppu.LinkRenderStates.load_inc_link
#print axioms Ratboy.Ppu.LinkRenderStates.win_inc_link
#print axioms Ratboy.Ppu.LinkRenderStates.tile_simple_link
#print axioms Ratboy.Ppu.LinkRenderStates.tile_f2_link
#print axioms Ratboy.Ppu.LinkRenderStates.tile_f4_link
#print axioms Ratboy.Ppu.LinkRenderStates.load_f0_link
#print axioms Ratboy.Ppu.LinkRenderStates.load_f1_link
#print axioms Ratboy.Ppu.LinkRenderStates.load_byte_link
#print axioms Ratboy.Ppu.LinkRenderStates.load_f3_link
#print axioms Ratboy.Ppu.LinkRenderStates.load_f5_link
#print axioms Ratboy.Ppu.LinkRenderRun.load_sprite_list_link
#print axioms Ratboy.Ppu.LinkRenderRun.m3_start_f1_link
#print axioms Ratboy.Ppu.LinkRenderRun.whole_tile_link
#print axioms Ratboy.Ppu.LinkRenderRun.tile_f0_link
#print axioms Ratboy.Ppu.LinkRenderRun.tile_f5_link
#print axioms Ratboy.Ppu.LinkRenderRun.win_f0_link
#print axioms Ratboy.Ppu.LinkRenderRun.win_f2_link
#print axioms Ratboy.Ppu.LinkRenderRun.win_f4_link
#print axioms Ratboy.Ppu.LinkRenderRun.dispatch_state_link
#print axioms Ratboy.Ppu.LinkFast.run_length_link
#print axioms Ratboy.Ppu.LinkFast.map_addr_link
#print axioms Ratboy.Ppu.LinkFast.map_attrib_link
#print axioms Ratboy.Ppu.LinkFast.whole_tiles_link
#print axioms Ratboy.Ppu.LinkFast.sprite_load_link
#print axioms Ratboy.Ppu.LinkFast.tile_steps_link
#print axioms Ratboy.Ppu.LinkFast.tile_state_link
#print axioms Ratboy.Ppu.LinkRenderTop.dispatch_link
#print axioms Ratboy.Ppu.LinkRenderTop.run_link
#print axioms Ratboy.Ppu.LinkRenderTop.update_link
#print axioms Ratboy.Ppu.LinkRenderTop.set_lcdc_link
#print axioms Ratboy.Ppu.CatchUp.runOk_timing
#print axioms Ratboy.Ppu.CatchUp.upd_fwd
#print axioms Ratboy.Ppu.CatchUp.timing_BE
#print axioms Ratboy.Ppu.CatchUp.upd_bwd
#print axioms Ratboy.Ppu.GoodDot.loop_inv
#print axioms Ratboy.Ppu.GoodDot.li_final
#print axioms Ratboy.Ppu.GoodDot.dot_tm
#print axioms Ratboy.Ppu.GoodKeeps.dot_core_bnd
#print axioms Ratboy.Ppu.GoodKeeps.mem_event_bnd
#print axioms Ratboy.Ppu.GoodKeeps.mem_event_rend
#print axioms Ratboy.Ppu.GoodKeeps.lcd_update_bnd
#print axioms Ratboy.Ppu.GoodKeeps.update_loop_bnd
#print axioms Ratboy.Ppu.GoodKeeps.ly_event_bnd
#print axioms Ratboy.Ppu.GoodKeeps.map_sprites_num
#print axioms Ratboy.Ppu.GoodPpu.good_afterDot
#print axioms Ratboy.Ppu.GoodPpu.good_set_halted
#print axioms Ratboy.Ppu.GoodPpu.memStep_of
#print axioms Ratboy.Ppu.GoodPpu.pipe_dot
#print axioms Ratboy.Ppu.GoodPpu.good_lcdOk
#print axioms Ratboy.Ppu.GoodDot.tm_sync
#print axioms Ratboy.Ppu.GoodPpu.good_irq_lines
#print axioms Ratboy.Ppu.GoodPpu.good_take_hdma_request
#print axioms Ratboy.Ppu.GoodPpu.good_set_stopped
#print axioms Ratboy.Ppu.GoodPpu.good_set_hdma_in_progress
#print axioms Ratboy.Ppu.GoodPpu.good_dma_write
#print axioms Ratboy.Ppu.GoodPpu.good_vram_dma_write
#print axioms Ratboy.Ppu.GoodPpu.good_put
#print axioms Ratboy.Ppu.GoodPpu.good_set_vram
#print axioms Ratboy.Ppu.GoodPpu.good_set_oam
#print axioms Ratboy.Ppu.GoodPpu.good_load_extra_oam
#print axioms Ratboy.Ppu.GoodPpu.good_load_palettes
#print axioms Ratboy.Ppu.GoodPpu.good_set_compat
#print axioms Ratboy.Ppu.RunBounds.Bnd.ok
#print axioms Ratboy.Ppu.RunBounds.dispatch_state_good
#print axioms Ratboy.Ppu.RunBounds.dispatch_good
#print axioms Ratboy.Ppu.RunBounds.runOk
#print axioms Ratboy.Ppu.RunBounds.run_loop_good
#print axioms Ratboy.Ppu.RunBounds.update_bnd
#print axioms Ratboy.Ppu.RunBounds.set_lcdc_bnd
#print axioms Ratboy.Ppu.RunBounds.change_bnd
#print axioms Ratboy.Ppu.RunBounds.dispatch_link_bnd
#print axioms Ratboy.Ppu.RunBounds.run_link_bnd
#print axioms Ratboy.Ppu.RunBounds.update_link_bnd
#print axioms Ratboy.Ppu.Ppu.set_halted_od
#print axioms Ratboy.Ppu.Ppu.set_double_speed_od
#print axioms Ratboy.Ppu.Ppu.set_compat_od
#print axioms Ratboy.Ppu.Ppu.load_palettes_od
#print axioms Ratboy.Ppu.Ppu.load_extra_oam_od
#print axioms Ratboy.Ppu.Ppu.oam_read_blocked_od
#print axioms Ratboy.Ppu.Ppu.oam_write_blocked_od
#print axioms Ratboy.Ppu.Ppu.sync_ahead_od
#print axioms Ratboy.Ppu.Ppu.hdma_period_od
#print axioms Ratboy.Ppu.Ppu.take_hdma_request_od
#print axioms Ratboy.Ppu.Ppu.irq_lines_od
#print axioms Ratboy.Ppu.Ppu.enable_hdma_od
#print axioms Ratboy.Ppu.Ppu.disable_hdma_od
#print axioms Ratboy.Ppu.Ppu.dma_write_od
#print axioms Ratboy.Ppu.Ppu.set_hdma_in_progress_od
#print axioms Ratboy.Ppu.Ppu.set_stopped_od
#print axioms Ratboy.Ppu.Ppu.stat_mode_od
#print axioms Ratboy.Ppu.Ppu.oam_bug_od
#print axioms Ratboy.Ppu.Ppu.write_od
#print axioms Ratboy.Ppu.Ppu.read_od
#print axioms Ratboy.Ppu.Lcd.write_reg_kh
#print axioms Ratboy.Ppu.Lcd.cpu_write_kh

#print axioms Ratboy.Ppu.LinkLcdOps.catch_up_link
#print axioms Ratboy.Ppu.LinkLcdOps.loop_link
#print axioms Ratboy.Ppu.LinkLcdOps.m0_time_link
#print axioms Ratboy.Ppu.LinkLcdOps.is_hdma_period_link
#print axioms Ratboy.Ppu.LinkLcdOps.enable_hdma_link
#print axioms Ratboy.Ppu.LinkLcdOps.vram_readable_link
#print axioms Ratboy.Ppu.LinkLcdOps.vram_writable_link
#print axioms Ratboy.Ppu.LinkLcdOps.cgbp_accessible_link
#print axioms Ratboy.Ppu.LinkLcdOps.oam_readable_link
#print axioms Ratboy.Ppu.LinkLcdOps.oam_writable_link
#print axioms Ratboy.Ppu.LinkLcdRegs.get_stat_link
#print axioms Ratboy.Ppu.LinkLcdRegs.get_ly_reg_link
#print axioms Ratboy.Ppu.LinkLcdRegs.read_color_link
#print axioms Ratboy.Ppu.LinkLcdRegs.read_reg_link
#print axioms Ratboy.Ppu.LinkLcdRegs.cpu_read_link
#print axioms Ratboy.Ppu.LinkLcdRegs.speed_change_link
#print axioms Ratboy.Ppu.LinkLcdWrite.scx_change_link
#print axioms Ratboy.Ppu.LinkLcdWrite.scy_change_link
#print axioms Ratboy.Ppu.LinkLcdWrite.wx_change_link
#print axioms Ratboy.Ppu.LinkLcdWrite.wy_change_link
#print axioms Ratboy.Ppu.LinkLcdWrite.oam_change_link
#print axioms Ratboy.Ppu.LinkLcdWrite.write_dmg_palette_link
#print axioms Ratboy.Ppu.LinkLcdWrite.write_color_link
#print axioms Ratboy.Ppu.LinkLcdWrite.lcdstat_change_link
#print axioms Ratboy.Ppu.LinkLcdWrite.write_stat_link
#print axioms Ratboy.Ppu.LinkLcdWrite.lyc_change_link
#print axioms Ratboy.Ppu.LinkLcdWrite.lcdc_change_link
#print axioms Ratboy.Ppu.LinkLcdWrite.write_lcdc_link
#print axioms Ratboy.Ppu.LinkLcdWrite.write_reg_link
#print axioms Ratboy.Ppu.LinkLcdWrite.cpu_write_link
#print axioms Ratboy.Ppu.LinkPortLcd.upL_bnd
#print axioms Ratboy.Ppu.LinkPortLcd.read_link
#print axioms Ratboy.Ppu.LinkPortLcd.peek_link
#print axioms Ratboy.Ppu.LinkPortLcd.hdma_period_link
#print axioms Ratboy.Ppu.LinkPortLcd.enable_hdma_link
#print axioms Ratboy.Ppu.LinkPortLcd.oam_read_blocked_link
#print axioms Ratboy.Ppu.LinkPortLcd.oam_write_blocked_link
#print axioms Ratboy.Ppu.LinkPortLcd.sync_ahead_link
#print axioms Ratboy.Ppu.LinkPortLcd.write_link
#print axioms Ratboy.Ppu.LinkPortLcd.trigger_link_lcd
#print axioms Ratboy.Ppu.LinkPortLcd.oam_bug_link
#print axioms Ratboy.Ppu.LinkPortLcd.set_oam_dma_link
#print axioms Ratboy.Ppu.LinkPortLcd.set_double_speed_link
#print axioms Ratboy.Ppu.LinkPortLcd.set_render_link
#print axioms Ratboy.Ppu.LinkPortLcd.dot_core_link
#print axioms Ratboy.Ppu.LinkPortLcd.dot_link
#print axioms Ratboy.Ppu.CatchUp.calls_of
#print axioms Ratboy.Ppu.CatchUp.calls_ly_dot
#print axioms Ratboy.Ppu.CatchUp.lyN_ch
#print axioms Ratboy.Ppu.CatchUp.fastUpd_of
#print axioms Ratboy.Ppu.LinkLcdOk.update_link_gen
#print axioms Ratboy.Ppu.LinkLcdOk.upL_ok
#print axioms Ratboy.Ppu.LinkLcdOk.catchL_of
#print axioms Ratboy.Ppu.LinkLcdOk.ok_update
#print axioms Ratboy.Ppu.LinkLcdOk.keeps
#print axioms Ratboy.Ppu.LinkLcdOk.catch_up_ok
#print axioms Ratboy.Ppu.LinkLcdOk.m0_time_ok
#print axioms Ratboy.Ppu.LinkLcdOk.vram_readable_ok
#print axioms Ratboy.Ppu.LinkLcdOk.vram_writable_ok
#print axioms Ratboy.Ppu.LinkLcdOk.cgbp_accessible_ok
#print axioms Ratboy.Ppu.LinkLcdOk.oam_readable_ok
#print axioms Ratboy.Ppu.LinkLcdOk.oam_writable_ok
#print axioms Ratboy.Ppu.LinkLcdOk.is_hdma_period_ok
#print axioms Ratboy.Ppu.LinkLcdOk.lcd_enable_hdma_ok
#print axioms Ratboy.Ppu.LinkLcdOk.get_stat_ok
#print axioms Ratboy.Ppu.LinkLcdOk.get_ly_reg_ok
#print axioms Ratboy.Ppu.LinkLcdOk.cpu_read_ok
#print axioms Ratboy.Ppu.LinkLcdOk.cpu_write_ok
#print axioms Ratboy.Ppu.LinkLcdOk.speed_change_ok
#print axioms Ratboy.Ppu.LinkLcdOk.trigger_ok
#print axioms Ratboy.Ppu.LinkLcdOk.read_ok
#print axioms Ratboy.Ppu.LinkLcdOk.peek_ok
#print axioms Ratboy.Ppu.LinkLcdOk.hdma_period_ok
#print axioms Ratboy.Ppu.LinkLcdOk.enable_hdma_ok
#print axioms Ratboy.Ppu.LinkLcdOk.oam_read_blocked_ok
#print axioms Ratboy.Ppu.LinkLcdOk.oam_write_blocked_ok
#print axioms Ratboy.Ppu.LinkLcdOk.sync_ahead_ok
#print axioms Ratboy.Ppu.LinkLcdOk.write_ok
#print axioms Ratboy.Ppu.LinkLcdOk.oam_bug_ok
#print axioms Ratboy.Ppu.LinkLcdOk.set_oam_dma_ok
#print axioms Ratboy.Ppu.LinkLcdOk.set_double_speed_ok
#print axioms Ratboy.Ppu.LinkLcdOk.dot_ok
#print axioms Ratboy.Ppu.PredictPos.predict_gt
#print axioms Ratboy.Ppu.LoopEnds.evs_step
#print axioms Ratboy.Ppu.LoopEnds.evs_strong
#print axioms Ratboy.Ppu.LoopEnds.mem57
#print axioms Ratboy.Ppu.LoopEnds.loop_ends
#print axioms Ratboy.Ppu.LoopEnds.good_afterDot'
#print axioms Ratboy.Ppu.LoopEnds.evs_loc
#print axioms Ratboy.Ppu.LoopEnds.loc_slot3
#print axioms Ratboy.Ppu.GoodPpu.tm_set_ev
#print axioms Ratboy.Ppu.GoodDot.tm_out
#print axioms Ratboy.Ppu.GoodDot.li_dotIn
#print axioms Ratboy.Ppu.FrameLaw.mem_event_eff
#print axioms Ratboy.Ppu.CallsSettle.loop_fix
#print axioms Ratboy.Ppu.CallsSettle.settle_of
#print axioms Ratboy.Ppu.CallsSettle.calls_full
#print axioms Ratboy.Ppu.GoodSpeed.loop_soon
#print axioms Ratboy.Ppu.GoodSpeed.li_of_tm
#print axioms Ratboy.Ppu.GoodSpeed.fc_lt
#print axioms Ratboy.Ppu.GoodSpeed.speedAt_toNat
#print axioms Ratboy.Ppu.GoodSpeed.speed_vc_lt
#print axioms Ratboy.Ppu.GoodSpeed.good_speed_vc
#print axioms Ratboy.Ppu.GoodSpeed.set_double_speed_good
#print axioms Ratboy.Ppu.GoodLy.G_dot
#print axioms Ratboy.Ppu.GoodLy.LB.update
#print axioms Ratboy.Ppu.GoodLy.lb_of_G
#print axioms Ratboy.Ppu.GoodLy.G_of_lb
#print axioms Ratboy.Ppu.GoodLy.G_same
#print axioms Ratboy.Ppu.GoodLy.G_set_halted
#print axioms Ratboy.Ppu.GoodLy.G_set_stopped
#print axioms Ratboy.Ppu.GoodLy.G_set_hdma_in_progress
#print axioms Ratboy.Ppu.GoodLy.G_irq_lines
#print axioms Ratboy.Ppu.GoodLy.G_take_hdma_request
#print axioms Ratboy.Ppu.GoodLy.G_dma_write
#print axioms Ratboy.Ppu.GoodLy.G_vram_dma_write
#print axioms Ratboy.Ppu.GoodLy.G_set_vram
#print axioms Ratboy.Ppu.GoodLy.G_set_oam
#print axioms Ratboy.Ppu.GoodLy.G_load_extra_oam
#print axioms Ratboy.Ppu.GoodLy.G_load_palettes
#print axioms Ratboy.Ppu.GoodLy.G_set_compat
#print axioms Ratboy.Ppu.GoodLy.G_paint
#print axioms Ratboy.Ppu.Fifo.Queue.cpu_write_cc
#print axioms Ratboy.Ppu.FifoSplit.pipe_of_cc
#print axioms Ratboy.Ppu.FifoSplit.pipe_write
#print axioms Ratboy.Ppu.GoodDot.li_of_tm
#print axioms Ratboy.Ppu.GoodDot.lcd_update_on
#print axioms Ratboy.Ppu.GoodDot.loop_out
#print axioms Ratboy.Ppu.GoodDot.pre_update
#print axioms Ratboy.Ppu.GoodDot.far_update
#print axioms Ratboy.Ppu.update_m1
#print axioms Ratboy.Ppu.GoodPend.pend_update
#print axioms Ratboy.Ppu.GoodPend.pend_trigger
#print axioms Ratboy.Ppu.GoodPend.pend_cpu_read
#print axioms Ratboy.Ppu.GoodPpu.good_read
#print axioms Ratboy.Ppu.GoodPpu.good_hdma_period
#print axioms Ratboy.Ppu.GoodPpu.good_oam_read_blocked
#print axioms Ratboy.Ppu.GoodPpu.good_oam_write_blocked
#print axioms Ratboy.Ppu.GoodPpu.good_paint
#print axioms Ratboy.Ppu.GoodPpu.good_sync_ahead
#print axioms Ratboy.Ppu.GoodPpu.good_disable_hdma
#print axioms Ratboy.Ppu.GoodPpu.good_oam_bug
#print axioms Ratboy.Ppu.GoodPpu.good_kc
#print axioms Ratboy.Ppu.GoodPpu.good_of_core
#print axioms Ratboy.Ppu.GoodPpu.kc_cpu_read
#print axioms Ratboy.Ppu.Lcd.cpu_write_ds
#print axioms Ratboy.Ppu.Lcd.cpu_write_r717
#print axioms Ratboy.Ppu.Ppu_write_ds
#print axioms Ratboy.Ppu.Ppu_set_oam_dma_ds
#print axioms Ratboy.Ppu.Ppu_enable_hdma_ds
#print axioms Ratboy.Ppu.Predict.predicted_next_xpos_time_ly_time
#print axioms Ratboy.Ppu.Predict.predicted_next_xpos_time_ev_ly
#print axioms Ratboy.Ppu.Lcd.schedule_all_ly_time
#print axioms Ratboy.Ppu.GoodLy.G_read
#print axioms Ratboy.Ppu.GoodLy.G_hdma_period
#print axioms Ratboy.Ppu.GoodLy.G_oam_read_blocked
#print axioms Ratboy.Ppu.GoodLy.G_oam_write_blocked
#print axioms Ratboy.Ppu.GoodLy.G_enable_hdma
#print axioms Ratboy.Ppu.GoodLy.G_set_oam_dma
#print axioms Ratboy.Ppu.GoodLy.G_oam_bug
#print axioms Ratboy.Ppu.GoodLy.lb_cpu_read
#print axioms Ratboy.Ppu.GoodLy.lb_trigger
#print axioms Ratboy.Ppu.GoodLy.reset_ly
#print axioms Ratboy.Ppu.GoodLy.speed_change_into
#print axioms Ratboy.Ppu.GoodLy.speed_change_ds
#print axioms Ratboy.Ppu.GoodLy.speed_change_lcdc
#print axioms Ratboy.Ppu.GoodLy.G_switch
#print axioms Ratboy.Ppu.GoodLy.G_write
#print axioms Ratboy.Ppu.GoodLy.G_sync_ahead
#print axioms Ratboy.Ppu.GoodLy.lb_cpu_write
#print axioms Ratboy.Ppu.GoodBulk.bulk
#print axioms Ratboy.Ppu.GoodBulk.window_good
#print axioms Ratboy.Ppu.GoodBulk.catch_up_one
#print axioms Ratboy.Ppu.CatchUp.update_back'
#print axioms Ratboy.Ppu.CatchUp.upd_bwd
#print axioms Ratboy.Ppu.GoodIrq.IrqOk.keep
#print axioms Ratboy.Ppu.GoodIrq.IrqOk.view
#print axioms Ratboy.Ppu.GoodIrq.irqOk_flag
#print axioms Ratboy.Ppu.GoodIrq.ik_ite
#print axioms Ratboy.Ppu.GoodIrq.ik_pair_ite
#print axioms Ratboy.Ppu.GoodIrq.ik_set_ev
#print axioms Ratboy.Ppu.GoodIrq.ik_next_m0
#print axioms Ratboy.Ppu.GoodIrq.ik_predict
#print axioms Ratboy.Ppu.GoodIrq.ik_render
#print axioms Ratboy.Ppu.GoodIrq.ik_ly_event
#print axioms Ratboy.Ppu.GoodIrq.ik_do_event
#print axioms Ratboy.Ppu.GoodIrq.ik_refresh_ev_next
#print axioms Ratboy.Ppu.GoodIrq.ik_mode3
#print axioms Ratboy.Ppu.GoodIrq.ik_vb
#print axioms Ratboy.Ppu.GoodIrq.ik_wy2
#print axioms Ratboy.Ppu.GoodIrq.ik_mem_event
#print axioms Ratboy.Ppu.GoodIrq.ik_update_loop
#print axioms Ratboy.Ppu.GoodIrq.ik_update
#print axioms Ratboy.Ppu.GoodIrq.ik_m0
#print axioms Ratboy.Ppu.GoodIrq.ik_is_hdma
#print axioms Ratboy.Ppu.GoodIrq.ik_vram_readable
#print axioms Ratboy.Ppu.GoodIrq.ik_vram_writable
#print axioms Ratboy.Ppu.GoodIrq.ik_cgbp_accessible
#print axioms Ratboy.Ppu.GoodIrq.ik_oam_readable
#print axioms Ratboy.Ppu.GoodIrq.ik_oam_writable
#print axioms Ratboy.Ppu.GoodIrq.ik_get_stat
#print axioms Ratboy.Ppu.GoodIrq.ik_get_ly_reg
#print axioms Ratboy.Ppu.GoodIrq.ik_read_color
#print axioms Ratboy.Ppu.GoodIrq.ik_read_reg
#print axioms Ratboy.Ppu.GoodIrq.ik_cpu_read
#print axioms Ratboy.Ppu.GoodIrq.ik_set_byte
#print axioms Ratboy.Ppu.GoodIrq.ik_set_word
#print axioms Ratboy.Ppu.GoodIrq.ik_write_corruption_go
#print axioms Ratboy.Ppu.GoodIrq.ik_copy_row_go
#print axioms Ratboy.Ppu.GoodIrq.ik_copy_row
#print axioms Ratboy.Ppu.GoodIrq.ik_secondary
#print axioms Ratboy.Ppu.GoodIrq.ik_tertiary
#print axioms Ratboy.Ppu.GoodIrq.ik_quaternary
#print axioms Ratboy.Ppu.GoodIrq.ik_write_corruption
#print axioms Ratboy.Ppu.GoodIrq.ik_read_corruption
#print axioms Ratboy.Ppu.GoodIrq.ik_edge_read_go
#print axioms Ratboy.Ppu.GoodIrq.ik_edge_read_last
#print axioms Ratboy.Ppu.GoodIrq.ik_edge_read
#print axioms Ratboy.Ppu.GoodIrq.ik_accessed
#print axioms Ratboy.Ppu.GoodIrq.ik_trigger
#print axioms Ratboy.Ppu.GoodIrq.ik_flush_go
#print axioms Ratboy.Ppu.GoodIrq.ik_flush
#print axioms Ratboy.Ppu.GoodIrq.ik_flag_hdma
#print axioms Ratboy.Ppu.GoodIrq.ik_scy_change
#print axioms Ratboy.Ppu.GoodIrq.ik_scx_change
#print axioms Ratboy.Ppu.GoodIrq.ik_wx_change
#print axioms Ratboy.Ppu.GoodIrq.ik_enable_hdma
#print axioms Ratboy.Ppu.GoodBulk.bulk'
#print axioms Ratboy.Ppu.GoodIrq.ik_dot_core
#print axioms Ratboy.Ppu.GoodPpu.Fal.congr
#print axioms Ratboy.Ppu.GoodPpu.upto_aligned
#print axioms Ratboy.Ppu.GoodPpu.runTo_aligned
#print axioms Ratboy.Ppu.GoodPpu.fal_dot
#print axioms Ratboy.Ppu.GoodPpu.good_of_irq_lines
#print axioms Ratboy.Ppu.GoodPpu.good_dot
#print axioms Ratboy.Ppu.GoodPpu.good_afterDot
#print axioms Ratboy.Ppu.GoodPpu.good_sync_ahead
#print axioms Ratboy.Ppu.GoodPpu.good_read
#print axioms Ratboy.Ppu.GoodPpu.goodR_power_on
#print axioms Ratboy.Ppu.GoodPpu.good_set_render
#print axioms Ratboy.Ppu.GoodPpu.good_dots
#print axioms Ratboy.Ppu.GoodPpu.good_boot_lcd
#print axioms Ratboy.Ppu.GoodPpu.pre1_apply_io
#print axioms Ratboy.Ppu.GoodPpu.good_post_boot
#print axioms Ratboy.Ppu.GoodPpu.good_power_on
#print axioms Ratboy.Ppu.GoodPpu.good_power_up
#print axioms Ratboy.Ppu.GoodPpu.sameUpTo_refresh
#print axioms Ratboy.Ppu.GoodPpu.good_quietGood
#print axioms Ratboy.Ppu.GoodPpu.quiet_ppu_good
#print axioms Ratboy.Ppu.GoodPpu.quiet_hold
#print axioms Ratboy.Ppu.GoodPpu.vram_laws
#print axioms Ratboy.Ppu.GoodPpu.vidle
#print axioms Ratboy.Ppu.GoodPpu.vown
#print axioms Ratboy.Ppu.GoodPpu.vrq
#print axioms Ratboy.Ppu.GoodPpu.vs
#print axioms Ratboy.Ppu.quiets
#print axioms Ratboy.Ppu.Lcd.mem_event_setV
#print axioms Ratboy.Ppu.Predict.predicted_next_xpos_time_setV
#print axioms Ratboy.Ppu.VblankPut.norun
#print axioms Ratboy.Ppu.VblankPut.loop_c
#print axioms Ratboy.Ppu.VblankPut.dot_c
#print axioms Ratboy.Ppu.VblankPut.run_c
#print axioms Ratboy.Ppu.VblankPut.dot_put
#print axioms Ratboy.Ppu.VblankPut.wake_toNat
#print axioms Ratboy.Ppu.VblankPut.run_put_vblank'
#print axioms Ratboy.Ppu.run_put_vblank
#print axioms Ratboy.Ppu.GoodPpu.good_load_save
#print axioms Ratboy.Ppu.GoodPpu.load_good_fields
#print axioms Ratboy.Ppu.GoodPpu.good_set_oam_dma
#print axioms Ratboy.Ppu.GoodPpu.kc_set_ev
#print axioms Ratboy.Ppu.GoodPpu.line_sched
#print axioms Ratboy.Ppu.GoodPpu.good_core_fifo
#print axioms Ratboy.Ppu.GoodIrq.ik_write
#print axioms Ratboy.Ppu.GoodIrq.ik_cpu_write
#print axioms Ratboy.Ppu.GoodIrq.ik_set_oam_dma
#print axioms Ratboy.Ppu.GoodIrq.ik_set_double_speed
#print axioms Ratboy.Ppu.GoodIrq.ik_enable_hdma_ppu
#print axioms Ratboy.Ppu.GoodIrq.ik_power_on
#print axioms Ratboy.Ppu.GoodIrq.ik_ppu_post_boot
#print axioms Ratboy.Ppu.GoodIrq.ik_speed_change
#print axioms Ratboy.Ppu.GoodIrq.ik_schedule_all
#print axioms Ratboy.Ppu.GoodPpu.good_enable_hdma
#print axioms Ratboy.Ppu.GoodPpu.kc_enable_hdma
#print axioms Ratboy.Ppu.GoodPpu.settle_update
#print axioms Ratboy.Ppu.GoodPpu.pred_ge
#print axioms Ratboy.Ppu.GoodPpu.kc_write_reg_simple
#print axioms Ratboy.Ppu.GoodPpu.kc_cpu_write_vram
#print axioms Ratboy.Ppu.GoodPpu.kc_write_color
#print axioms Ratboy.Ppu.GoodPpu.kc_write_dmg_palette
#print axioms Ratboy.Ppu.GoodPpu.kc_mode3
#print axioms Ratboy.Ppu.GoodPpu.lyc_sched_lag
#print axioms Ratboy.Ppu.GoodPpu.kc_pred_slot
#print axioms Ratboy.Ppu.GoodPpu.obs_laws_good
#print axioms Ratboy.Ppu.GoodSched.pre_schedule_all
#print axioms Ratboy.Ppu.GoodPpu.good_set_double_speed
#print axioms Ratboy.Ppu.GoodPpu.kc_wy
#print axioms Ratboy.Ppu.GoodPpu.kc_scx
#print axioms Ratboy.Ppu.GoodPpu.kc_wx
#print axioms Ratboy.Ppu.GoodPpu.kc_cpu_write_oam
#print axioms Ratboy.Ppu.GoodPpu.kw_lyc
#print axioms Ratboy.Ppu.GoodPpu.kw_write_stat
#print axioms Ratboy.Ppu.GoodPpu.kw_write_lcdc
#print axioms Ratboy.Ppu.GoodPpu.good_write
#print axioms Ratboy.Ppu.GoodPpu.good_write_nr
#print axioms Ratboy.Ppu.GoodPpu.dot_fields
#print axioms Ratboy.Ppu.GoodPpu.caught_core
#print axioms Ratboy.Ppu.GoodPpu.caught_ppu
#print axioms Ratboy.Ppu.GoodPpu.caught_of_off
#print axioms Ratboy.Ppu.GoodPpu.caught_afterDot
#print axioms Ratboy.Ppu.GoodPpu.settles_good
#print axioms Ratboy.Ppu.GoodPpu.caught_of_fields
#print axioms Ratboy.Ppu.GoodPpu.caught_set_halted
#print axioms Ratboy.Ppu.GoodPpu.caught_vram_dma_write
#print axioms Ratboy.Ppu.GoodPpu.caught_dma_write
#print axioms Ratboy.Ppu.GoodPpu.caught_take_hdma_request
#print axioms Ratboy.Ppu.GoodPpu.caught_set_hdma_in_progress
#print axioms Ratboy.Ppu.GoodPpu.caught_irq_lines
#print axioms Ratboy.Ppu.GoodPpu.caught_put
#print axioms Ratboy.Ppu.GoodPpu.caught_lt
#print axioms Ratboy.Ppu.GoodPpu.caught_of_refresh
#print axioms Ratboy.Ppu.GoodPpu.caught_disable_hdma
#print axioms Ratboy.Ppu.GoodPpu.same_pred
#print axioms Ratboy.Ppu.GoodPpu.CC.same
#print axioms Ratboy.Ppu.GoodPpu.CC.fix
#print axioms Ratboy.Ppu.GoodPpu.caught_cc
#print axioms Ratboy.Ppu.GoodPpu.caught_of_same
#print axioms Ratboy.Ppu.GoodPpu.same_m0
#print axioms Ratboy.Ppu.GoodPpu.settled_now
#print axioms Ratboy.Ppu.GoodPpu.m0_after
#print axioms Ratboy.Ppu.GoodPpu.caught_set_stopped
#print axioms Ratboy.Ppu.GoodPpu.caught_hdma_period
#print axioms Ratboy.Ppu.GoodPpu.caught_vram_write
#print axioms Ratboy.Ppu.GoodPpu.caught_enable_hdma
#print axioms Ratboy.Ppu.GoodPpu.caught_set_oam_dma
#print axioms Ratboy.Ppu.GoodPpu.run_good
#print axioms Ratboy.Ppu.GoodPpu.caught_run_t4
#print axioms Ratboy.Ppu.GoodPpu.write_law
#print axioms Ratboy.Ppu.GoodPpu.caught_set_render
#print axioms Ratboy.Ppu.GoodPpu.caught_power_on
#print axioms Ratboy.Ppu.GoodPpu.caught_start
#print axioms Ratboy.Ppu.io_laws_of
#print axioms Ratboy.Ppu.GoodPpu.io_laws_good
