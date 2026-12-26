/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockCpuRun
/-! Inside an instruction, opcodes $80-$BF (one theorem each, one proof). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

opcode_theorems "opin" 0x80 : GoalIn by in_op

end Ratboy.Quick.Block
