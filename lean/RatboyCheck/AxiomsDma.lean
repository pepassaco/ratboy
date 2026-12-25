/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.DmaTheorems
import RatboyModel.Gb.ClockTheorems
import RatboyModel.Gb.DmaLink
import RatboyModel.Gb.SpeedLink
import RatboyModel.Machine.LinkDmaOps
/-! Axiom audit of the DMA, HDMA, HALT and speed-switch theorems: `propext` and `Quot.sound` only. -/

#print axioms Ratboy.Gb.Dma.running_after
#print axioms Ratboy.Gb.Dma.oam_dma_copies
#print axioms Ratboy.Gb.Dma.oam_dma_bytes
#print axioms Ratboy.Gb.Hdma.moved_copy_window
#print axioms Ratboy.Gb.Hdma.gdma_moves
#print axioms Ratboy.Gb.Hdma.hblank_at_most_one_block
#print axioms Ratboy.Gb.Hdma.finish_clears
#print axioms Ratboy.Gb.Clock.no_request_no_service
#print axioms Ratboy.Gb.Speed.switch_speed_sets
#print axioms Ratboy.Gb.Speed.switch_toggles
#print axioms Ratboy.Gb.Speed.key1_bit7
#print axioms Ratboy.Gb.Speed.pause_ends
#print axioms Ratboy.Gb.Clock.halt_exit_iff
#print axioms Ratboy.Gb.Clock.halt_halts
#print axioms Ratboy.Gb.Clock.halt_ime
#print axioms Ratboy.Gb.Clock.halt_bug
#print axioms Ratboy.Gb.Clock.copying_cpu_frozen
#print axioms Ratboy.Gb.Clock.window_bytes
#print axioms Ratboy.Gb.Dma.source_of_eq
#print axioms Ratboy.Gb.Dma.in_conflict_area_eq
#print axioms Ratboy.Gb.Dma.write_eq
#print axioms Ratboy.Gb.Dma.busy_eq
#print axioms Ratboy.Gb.Dma.read_key1_eq
#print axioms Ratboy.Gb.Dma.ticks_per_t_eq
#print axioms Ratboy.Gb.Hdma.address_eq
#print axioms Ratboy.Gb.Hdma.flagged_eq
#print axioms Ratboy.Gb.Hdma.enter_halt_eq
#print axioms Ratboy.Gb.Hdma.leave_halt_eq
#print axioms Ratboy.Gb.Hdma.checked_eq
#print axioms Ratboy.Gb.Hdma.stopped_by_eq
#print axioms Ratboy.Gb.Hdma.begun_eq
#print axioms Ratboy.Gb.Hdma.source_taken_eq
#print axioms Ratboy.Gb.Hdma.dest_eq
#print axioms Ratboy.Gb.Hdma.final_ff55_eq
#print axioms Ratboy.Gb.Hdma.ended_eq
#print axioms Ratboy.Gb.Hdma.advanced_dma_eq
#print axioms Ratboy.Gb.Hdma.ended_dma_eq
#print axioms Ratboy.Gb.Speed.reset_counter_eq
#print axioms Ratboy.Gb.Speed.count_reset_eq
#print axioms Ratboy.Gb.Speed.pause_step_eq
#print axioms Ratboy.Gb.Speed.flip_speed_eq
#print axioms Ratboy.Gb.Clock.shorten_pause_eq
#print axioms Ratboy.Gb.Hdma.open_source_eq
#print axioms Ratboy.Machine.Link.dma_begin_link
#print axioms Ratboy.Machine.Link.step_during_hdma_link
#print axioms Ratboy.Machine.Link.poll_link
#print axioms Ratboy.Machine.Link.track_halt_link
#print axioms Ratboy.Machine.Link.halt_check_link
#print axioms Ratboy.Machine.Link.hdma_start_link
#print axioms Ratboy.Machine.Link.read_source_link
#print axioms Ratboy.Machine.Link.copy_byte_link
#print axioms Ratboy.Machine.Link.copy_cycle_link
#print axioms Ratboy.Machine.Link.hdma_finish_link
#print axioms Ratboy.Machine.Link.stop_wake_link
#print axioms Ratboy.Machine.Link.counter_reset_link
#print axioms Ratboy.Machine.Link.switch_speed_link
#print axioms Ratboy.Machine.Link.after_clock_link
