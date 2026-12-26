/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! `block.rt` = M-cycles, opcodes $80-$BF (one theorem per opcode, one proof). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

opcode_theorems "op" 0x80 : Goal by block_op

end Ratboy.Quick.Block
