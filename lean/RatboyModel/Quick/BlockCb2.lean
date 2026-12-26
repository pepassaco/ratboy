/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! `block.rt` = M-cycles, CB second bytes $80-$BF. -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

opcode_theorems "cb" 0x80 : GoalCb by cb_op

end Ratboy.Quick.Block
