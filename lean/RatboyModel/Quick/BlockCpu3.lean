/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockCpuRun
/-! Inside an instruction, opcodes $C0-$FF (generated shape: one theorem each, one proof). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "in_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hex
  block_side hex
  all_goals inside_side
  all_goals far_side))

theorem opinC0 : GoalIn 0xC0 := by in_op
theorem opinC1 : GoalIn 0xC1 := by in_op
theorem opinC2 : GoalIn 0xC2 := by in_op
theorem opinC3 : GoalIn 0xC3 := by in_op
theorem opinC4 : GoalIn 0xC4 := by in_op
theorem opinC5 : GoalIn 0xC5 := by in_op
theorem opinC6 : GoalIn 0xC6 := by in_op
theorem opinC7 : GoalIn 0xC7 := by in_op
theorem opinC8 : GoalIn 0xC8 := by in_op
theorem opinC9 : GoalIn 0xC9 := by in_op
theorem opinCA : GoalIn 0xCA := by in_op
theorem opinCC : GoalIn 0xCC := by in_op
theorem opinCD : GoalIn 0xCD := by in_op
theorem opinCE : GoalIn 0xCE := by in_op
theorem opinCF : GoalIn 0xCF := by in_op
theorem opinD0 : GoalIn 0xD0 := by in_op
theorem opinD1 : GoalIn 0xD1 := by in_op
theorem opinD2 : GoalIn 0xD2 := by in_op
theorem opinD3 : GoalIn 0xD3 := by in_op
theorem opinD4 : GoalIn 0xD4 := by in_op
theorem opinD5 : GoalIn 0xD5 := by in_op
theorem opinD6 : GoalIn 0xD6 := by in_op
theorem opinD7 : GoalIn 0xD7 := by in_op
theorem opinD8 : GoalIn 0xD8 := by in_op
theorem opinD9 : GoalIn 0xD9 := by in_op
theorem opinDA : GoalIn 0xDA := by in_op
theorem opinDB : GoalIn 0xDB := by in_op
theorem opinDC : GoalIn 0xDC := by in_op
theorem opinDD : GoalIn 0xDD := by in_op
theorem opinDE : GoalIn 0xDE := by in_op
theorem opinDF : GoalIn 0xDF := by in_op
theorem opinE0 : GoalIn 0xE0 := by in_op
theorem opinE1 : GoalIn 0xE1 := by in_op
theorem opinE2 : GoalIn 0xE2 := by in_op
theorem opinE3 : GoalIn 0xE3 := by in_op
theorem opinE4 : GoalIn 0xE4 := by in_op
theorem opinE5 : GoalIn 0xE5 := by in_op
theorem opinE6 : GoalIn 0xE6 := by in_op
theorem opinE7 : GoalIn 0xE7 := by in_op
theorem opinE8 : GoalIn 0xE8 := by in_op
theorem opinE9 : GoalIn 0xE9 := by in_op
theorem opinEA : GoalIn 0xEA := by in_op
theorem opinEB : GoalIn 0xEB := by in_op
theorem opinEC : GoalIn 0xEC := by in_op
theorem opinED : GoalIn 0xED := by in_op
theorem opinEE : GoalIn 0xEE := by in_op
theorem opinEF : GoalIn 0xEF := by in_op
theorem opinF0 : GoalIn 0xF0 := by in_op
theorem opinF1 : GoalIn 0xF1 := by in_op
theorem opinF2 : GoalIn 0xF2 := by in_op
theorem opinF3 : GoalIn 0xF3 := by in_op
theorem opinF4 : GoalIn 0xF4 := by in_op
theorem opinF5 : GoalIn 0xF5 := by in_op
theorem opinF6 : GoalIn 0xF6 := by in_op
theorem opinF7 : GoalIn 0xF7 := by in_op
theorem opinF8 : GoalIn 0xF8 := by in_op
theorem opinF9 : GoalIn 0xF9 := by in_op
theorem opinFA : GoalIn 0xFA := by in_op
theorem opinFB : GoalIn 0xFB := by in_op
theorem opinFC : GoalIn 0xFC := by in_op
theorem opinFD : GoalIn 0xFD := by in_op
theorem opinFE : GoalIn 0xFE := by in_op
theorem opinFF : GoalIn 0xFF := by in_op

end Ratboy.Quick.Block
