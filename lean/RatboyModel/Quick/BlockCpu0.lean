/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockCpuRun
/-! Inside an instruction, opcodes $00-$3F (generated shape: one theorem each, one proof). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "in_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hex
  block_side hex
  all_goals inside_side
  all_goals far_side))

theorem opin00 : GoalIn 0x00 := by in_op
theorem opin01 : GoalIn 0x01 := by in_op
theorem opin02 : GoalIn 0x02 := by in_op
theorem opin03 : GoalIn 0x03 := by in_op
theorem opin04 : GoalIn 0x04 := by in_op
theorem opin05 : GoalIn 0x05 := by in_op
theorem opin06 : GoalIn 0x06 := by in_op
theorem opin07 : GoalIn 0x07 := by in_op
theorem opin08 : GoalIn 0x08 := by in_op
theorem opin09 : GoalIn 0x09 := by in_op
theorem opin0A : GoalIn 0x0A := by in_op
theorem opin0B : GoalIn 0x0B := by in_op
theorem opin0C : GoalIn 0x0C := by in_op
theorem opin0D : GoalIn 0x0D := by in_op
theorem opin0E : GoalIn 0x0E := by in_op
theorem opin0F : GoalIn 0x0F := by in_op
theorem opin10 : GoalIn 0x10 := by in_op
theorem opin11 : GoalIn 0x11 := by in_op
theorem opin12 : GoalIn 0x12 := by in_op
theorem opin13 : GoalIn 0x13 := by in_op
theorem opin14 : GoalIn 0x14 := by in_op
theorem opin15 : GoalIn 0x15 := by in_op
theorem opin16 : GoalIn 0x16 := by in_op
theorem opin17 : GoalIn 0x17 := by in_op
theorem opin18 : GoalIn 0x18 := by in_op
theorem opin19 : GoalIn 0x19 := by in_op
theorem opin1A : GoalIn 0x1A := by in_op
theorem opin1B : GoalIn 0x1B := by in_op
theorem opin1C : GoalIn 0x1C := by in_op
theorem opin1D : GoalIn 0x1D := by in_op
theorem opin1E : GoalIn 0x1E := by in_op
theorem opin1F : GoalIn 0x1F := by in_op
theorem opin20 : GoalIn 0x20 := by in_op
theorem opin21 : GoalIn 0x21 := by in_op
theorem opin22 : GoalIn 0x22 := by in_op
theorem opin23 : GoalIn 0x23 := by in_op
theorem opin24 : GoalIn 0x24 := by in_op
theorem opin25 : GoalIn 0x25 := by in_op
theorem opin26 : GoalIn 0x26 := by in_op
theorem opin27 : GoalIn 0x27 := by in_op
theorem opin28 : GoalIn 0x28 := by in_op
theorem opin29 : GoalIn 0x29 := by in_op
theorem opin2A : GoalIn 0x2A := by in_op
theorem opin2B : GoalIn 0x2B := by in_op
theorem opin2C : GoalIn 0x2C := by in_op
theorem opin2D : GoalIn 0x2D := by in_op
theorem opin2E : GoalIn 0x2E := by in_op
theorem opin2F : GoalIn 0x2F := by in_op
theorem opin30 : GoalIn 0x30 := by in_op
theorem opin31 : GoalIn 0x31 := by in_op
theorem opin32 : GoalIn 0x32 := by in_op
theorem opin33 : GoalIn 0x33 := by in_op
theorem opin34 : GoalIn 0x34 := by in_op
theorem opin35 : GoalIn 0x35 := by in_op
theorem opin36 : GoalIn 0x36 := by in_op
theorem opin37 : GoalIn 0x37 := by in_op
theorem opin38 : GoalIn 0x38 := by in_op
theorem opin39 : GoalIn 0x39 := by in_op
theorem opin3A : GoalIn 0x3A := by in_op
theorem opin3B : GoalIn 0x3B := by in_op
theorem opin3C : GoalIn 0x3C := by in_op
theorem opin3D : GoalIn 0x3D := by in_op
theorem opin3E : GoalIn 0x3E := by in_op
theorem opin3F : GoalIn 0x3F := by in_op

end Ratboy.Quick.Block
