/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! `block.rt` = M-cycles, opcodes $40-$7F (generated shape: one theorem per opcode, one proof). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "block_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hex
  block_side hex
  all_goals cpu_side))

theorem op40 : Goal 0x40 := by block_op
theorem op41 : Goal 0x41 := by block_op
theorem op42 : Goal 0x42 := by block_op
theorem op43 : Goal 0x43 := by block_op
theorem op44 : Goal 0x44 := by block_op
theorem op45 : Goal 0x45 := by block_op
theorem op46 : Goal 0x46 := by block_op
theorem op47 : Goal 0x47 := by block_op
theorem op48 : Goal 0x48 := by block_op
theorem op49 : Goal 0x49 := by block_op
theorem op4A : Goal 0x4A := by block_op
theorem op4B : Goal 0x4B := by block_op
theorem op4C : Goal 0x4C := by block_op
theorem op4D : Goal 0x4D := by block_op
theorem op4E : Goal 0x4E := by block_op
theorem op4F : Goal 0x4F := by block_op
theorem op50 : Goal 0x50 := by block_op
theorem op51 : Goal 0x51 := by block_op
theorem op52 : Goal 0x52 := by block_op
theorem op53 : Goal 0x53 := by block_op
theorem op54 : Goal 0x54 := by block_op
theorem op55 : Goal 0x55 := by block_op
theorem op56 : Goal 0x56 := by block_op
theorem op57 : Goal 0x57 := by block_op
theorem op58 : Goal 0x58 := by block_op
theorem op59 : Goal 0x59 := by block_op
theorem op5A : Goal 0x5A := by block_op
theorem op5B : Goal 0x5B := by block_op
theorem op5C : Goal 0x5C := by block_op
theorem op5D : Goal 0x5D := by block_op
theorem op5E : Goal 0x5E := by block_op
theorem op5F : Goal 0x5F := by block_op
theorem op60 : Goal 0x60 := by block_op
theorem op61 : Goal 0x61 := by block_op
theorem op62 : Goal 0x62 := by block_op
theorem op63 : Goal 0x63 := by block_op
theorem op64 : Goal 0x64 := by block_op
theorem op65 : Goal 0x65 := by block_op
theorem op66 : Goal 0x66 := by block_op
theorem op67 : Goal 0x67 := by block_op
theorem op68 : Goal 0x68 := by block_op
theorem op69 : Goal 0x69 := by block_op
theorem op6A : Goal 0x6A := by block_op
theorem op6B : Goal 0x6B := by block_op
theorem op6C : Goal 0x6C := by block_op
theorem op6D : Goal 0x6D := by block_op
theorem op6E : Goal 0x6E := by block_op
theorem op6F : Goal 0x6F := by block_op
theorem op70 : Goal 0x70 := by block_op
theorem op71 : Goal 0x71 := by block_op
theorem op72 : Goal 0x72 := by block_op
theorem op73 : Goal 0x73 := by block_op
theorem op74 : Goal 0x74 := by block_op
theorem op75 : Goal 0x75 := by block_op
theorem op76 : Goal 0x76 := by block_op
theorem op77 : Goal 0x77 := by block_op
theorem op78 : Goal 0x78 := by block_op
theorem op79 : Goal 0x79 := by block_op
theorem op7A : Goal 0x7A := by block_op
theorem op7B : Goal 0x7B := by block_op
theorem op7C : Goal 0x7C := by block_op
theorem op7D : Goal 0x7D := by block_op
theorem op7E : Goal 0x7E := by block_op
theorem op7F : Goal 0x7F := by block_op

end Ratboy.Quick.Block
