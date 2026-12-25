/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! `block.rt` = M-cycles, opcodes $00-$3F (generated shape: one theorem per opcode, one proof). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "block_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hex
  block_side hex
  all_goals cpu_side))

theorem op00 : Goal 0x00 := by block_op
theorem op01 : Goal 0x01 := by block_op
theorem op02 : Goal 0x02 := by block_op
theorem op03 : Goal 0x03 := by block_op
theorem op04 : Goal 0x04 := by block_op
theorem op05 : Goal 0x05 := by block_op
theorem op06 : Goal 0x06 := by block_op
theorem op07 : Goal 0x07 := by block_op
theorem op08 : Goal 0x08 := by block_op
theorem op09 : Goal 0x09 := by block_op
theorem op0A : Goal 0x0A := by block_op
theorem op0B : Goal 0x0B := by block_op
theorem op0C : Goal 0x0C := by block_op
theorem op0D : Goal 0x0D := by block_op
theorem op0E : Goal 0x0E := by block_op
theorem op0F : Goal 0x0F := by block_op
theorem op10 : Goal 0x10 := by block_op
theorem op11 : Goal 0x11 := by block_op
theorem op12 : Goal 0x12 := by block_op
theorem op13 : Goal 0x13 := by block_op
theorem op14 : Goal 0x14 := by block_op
theorem op15 : Goal 0x15 := by block_op
theorem op16 : Goal 0x16 := by block_op
theorem op17 : Goal 0x17 := by block_op
theorem op18 : Goal 0x18 := by block_op
theorem op19 : Goal 0x19 := by block_op
theorem op1A : Goal 0x1A := by block_op
theorem op1B : Goal 0x1B := by block_op
theorem op1C : Goal 0x1C := by block_op
theorem op1D : Goal 0x1D := by block_op
theorem op1E : Goal 0x1E := by block_op
theorem op1F : Goal 0x1F := by block_op
theorem op20 : Goal 0x20 := by block_op
theorem op21 : Goal 0x21 := by block_op
theorem op22 : Goal 0x22 := by block_op
theorem op23 : Goal 0x23 := by block_op
theorem op24 : Goal 0x24 := by block_op
theorem op25 : Goal 0x25 := by block_op
theorem op26 : Goal 0x26 := by block_op
theorem op27 : Goal 0x27 := by block_op
theorem op28 : Goal 0x28 := by block_op
theorem op29 : Goal 0x29 := by block_op
theorem op2A : Goal 0x2A := by block_op
theorem op2B : Goal 0x2B := by block_op
theorem op2C : Goal 0x2C := by block_op
theorem op2D : Goal 0x2D := by block_op
theorem op2E : Goal 0x2E := by block_op
theorem op2F : Goal 0x2F := by block_op
theorem op30 : Goal 0x30 := by block_op
theorem op31 : Goal 0x31 := by block_op
theorem op32 : Goal 0x32 := by block_op
theorem op33 : Goal 0x33 := by block_op
theorem op34 : Goal 0x34 := by block_op
theorem op35 : Goal 0x35 := by block_op
theorem op36 : Goal 0x36 := by block_op
theorem op37 : Goal 0x37 := by block_op
theorem op38 : Goal 0x38 := by block_op
theorem op39 : Goal 0x39 := by block_op
theorem op3A : Goal 0x3A := by block_op
theorem op3B : Goal 0x3B := by block_op
theorem op3C : Goal 0x3C := by block_op
theorem op3D : Goal 0x3D := by block_op
theorem op3E : Goal 0x3E := by block_op
theorem op3F : Goal 0x3F := by block_op

end Ratboy.Quick.Block
