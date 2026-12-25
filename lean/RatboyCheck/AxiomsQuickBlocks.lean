/- Axioms used by the theorems about quick's building blocks (`lean/RatboyModel/Quick/`):
`propext` and `Quot.sound` only. -/
import RatboyModel.Quick.Timer
import RatboyModel.Quick.TimerLink
import RatboyModel.Quick.BlockThm
import RatboyModel.Quick.BlockReject
import RatboyModel.Quick.BehindNext
import RatboyModel.Quick.BehindLink

#print axioms Ratboy.Quick.Timer.run_eq_ticks
#print axioms Ratboy.Quick.Timer.until_overflow_spec
#print axioms Ratboy.Quick.Block.block_eq
#print axioms Ratboy.Quick.Block.exec_reject
#print axioms Ratboy.Quick.Behind.flushed_eq_run_t
#print axioms Ratboy.Quick.Behind.run_t_eq
#print axioms Ratboy.Quick.Behind.run_t_Gc
#print axioms Ratboy.Quick.Behind.counter_t_eq
#print axioms Ratboy.Quick.Behind.ticks_parts
#print axioms Ratboy.Quick.Behind.ppu_dots_loop_eq
#print axioms Ratboy.Quick.Behind.next_event_sound
#print axioms Ratboy.Quick.Timer.spec_run
#print axioms Ratboy.Quick.Timer.until_overflow_abs
#print axioms Ratboy.Quick.Behind.hits_two
#print axioms Ratboy.Quick.Behind.hits_256
#print axioms Ratboy.Quick.Behind.phase_at_abs
#print axioms Ratboy.Quick.Behind.dot_tick_abs
#print axioms Ratboy.Quick.Behind.serial_abs
#print axioms Ratboy.Quick.Behind.cart_ticks_abs
#print axioms Ratboy.Quick.Behind.cart_sync_abs
#print axioms Ratboy.Quick.Behind.take_ev_abs
#print axioms Ratboy.Quick.Behind.stat_event_abs
#print axioms Ratboy.Quick.Behind.min_upto_abs
#print axioms Ratboy.Quick.Behind.dots_to_event_abs
#print axioms Ratboy.Quick.Behind.ppu_event_abs
#print axioms Ratboy.Quick.Behind.next_ppu_abs
#print axioms Ratboy.Quick.Behind.next_timer_abs
#print axioms Ratboy.Quick.Behind.next_event_for_abs
