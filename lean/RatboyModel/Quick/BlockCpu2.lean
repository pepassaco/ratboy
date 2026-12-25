/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockCpuRun
/-! Inside an instruction, opcodes $80-$BF (generated shape: one theorem each, one proof). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "in_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hex
  block_side hex
  all_goals inside_side
  all_goals far_side))

theorem opin80 : GoalIn 0x80 := by in_op
theorem opin81 : GoalIn 0x81 := by in_op
theorem opin82 : GoalIn 0x82 := by in_op
theorem opin83 : GoalIn 0x83 := by in_op
theorem opin84 : GoalIn 0x84 := by in_op
theorem opin85 : GoalIn 0x85 := by in_op
theorem opin86 : GoalIn 0x86 := by in_op
theorem opin87 : GoalIn 0x87 := by in_op
theorem opin88 : GoalIn 0x88 := by in_op
theorem opin89 : GoalIn 0x89 := by in_op
theorem opin8A : GoalIn 0x8A := by in_op
theorem opin8B : GoalIn 0x8B := by in_op
theorem opin8C : GoalIn 0x8C := by in_op
theorem opin8D : GoalIn 0x8D := by in_op
theorem opin8E : GoalIn 0x8E := by in_op
theorem opin8F : GoalIn 0x8F := by in_op
theorem opin90 : GoalIn 0x90 := by in_op
theorem opin91 : GoalIn 0x91 := by in_op
theorem opin92 : GoalIn 0x92 := by in_op
theorem opin93 : GoalIn 0x93 := by in_op
theorem opin94 : GoalIn 0x94 := by in_op
theorem opin95 : GoalIn 0x95 := by in_op
theorem opin96 : GoalIn 0x96 := by in_op
theorem opin97 : GoalIn 0x97 := by in_op
theorem opin98 : GoalIn 0x98 := by in_op
theorem opin99 : GoalIn 0x99 := by in_op
theorem opin9A : GoalIn 0x9A := by in_op
theorem opin9B : GoalIn 0x9B := by in_op
theorem opin9C : GoalIn 0x9C := by in_op
theorem opin9D : GoalIn 0x9D := by in_op
theorem opin9E : GoalIn 0x9E := by in_op
theorem opin9F : GoalIn 0x9F := by in_op
theorem opinA0 : GoalIn 0xA0 := by in_op
theorem opinA1 : GoalIn 0xA1 := by in_op
theorem opinA2 : GoalIn 0xA2 := by in_op
theorem opinA3 : GoalIn 0xA3 := by in_op
theorem opinA4 : GoalIn 0xA4 := by in_op
theorem opinA5 : GoalIn 0xA5 := by in_op
theorem opinA6 : GoalIn 0xA6 := by in_op
theorem opinA7 : GoalIn 0xA7 := by in_op
theorem opinA8 : GoalIn 0xA8 := by in_op
theorem opinA9 : GoalIn 0xA9 := by in_op
theorem opinAA : GoalIn 0xAA := by in_op
theorem opinAB : GoalIn 0xAB := by in_op
theorem opinAC : GoalIn 0xAC := by in_op
theorem opinAD : GoalIn 0xAD := by in_op
theorem opinAE : GoalIn 0xAE := by in_op
theorem opinAF : GoalIn 0xAF := by in_op
theorem opinB0 : GoalIn 0xB0 := by in_op
theorem opinB1 : GoalIn 0xB1 := by in_op
theorem opinB2 : GoalIn 0xB2 := by in_op
theorem opinB3 : GoalIn 0xB3 := by in_op
theorem opinB4 : GoalIn 0xB4 := by in_op
theorem opinB5 : GoalIn 0xB5 := by in_op
theorem opinB6 : GoalIn 0xB6 := by in_op
theorem opinB7 : GoalIn 0xB7 := by in_op
theorem opinB8 : GoalIn 0xB8 := by in_op
theorem opinB9 : GoalIn 0xB9 := by in_op
theorem opinBA : GoalIn 0xBA := by in_op
theorem opinBB : GoalIn 0xBB := by in_op
theorem opinBC : GoalIn 0xBC := by in_op
theorem opinBD : GoalIn 0xBD := by in_op
theorem opinBE : GoalIn 0xBE := by in_op
theorem opinBF : GoalIn 0xBF := by in_op

end Ratboy.Quick.Block
