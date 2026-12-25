/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.LinkBlockHigh
import RatboyModel.Quick.LinkBlockRun
/-! Axiom audit of the block executor's link theorems. No `sorryAx` may appear. -/

#print axioms Ratboy.Quick.LinkBlock.exec_link
#print axioms Ratboy.Quick.LinkBlock.low_eq
#print axioms Ratboy.Quick.LinkBlock.load_eq
#print axioms Ratboy.Quick.LinkBlock.alu_r_eq
#print axioms Ratboy.Quick.LinkBlock.high_eq
#print axioms Ratboy.Quick.LinkBlock.prefixed_eq
#print axioms Ratboy.Quick.LinkBlock.run_loop_link
#print axioms Ratboy.Quick.LinkBlock.blk_link
