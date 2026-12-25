/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BehindSyncLink
/-! Axiom audit of the link theorems of `behind::sync` and `apu_flush`. No `sorryAx` may appear. -/

#print axioms Ratboy.Quick.Behind.take_irqs_absU
#print axioms Ratboy.Quick.Behind.count_frame_absU
#print axioms Ratboy.Quick.Behind.after_dot_absU
#print axioms Ratboy.Quick.Behind.ppu_dots_absU
#print axioms Ratboy.Quick.Behind.counters_sync_absU
#print axioms Ratboy.Quick.Behind.sync_absU
#print axioms Ratboy.Quick.Behind.sync_quick_abs
#print axioms Ratboy.Quick.Behind.apu_flush_abs
#print axioms Ratboy.Quick.Behind.sync_owed_abs
#print axioms Ratboy.Quick.Behind.sync_absU_of
#print axioms Ratboy.Quick.Behind.sync_serial_bound
