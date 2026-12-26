/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! `block.rt` = M-cycles, opcodes $C0-$FF (one theorem per opcode, one proof). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

opcode_theorems "op" 0xC0 : Goal except 0xCB by block_op

end Ratboy.Quick.Block
