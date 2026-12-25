/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! `block.rt` = M-cycles, CB second bytes $C0-$FF. -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "cb_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hr hex
  simp only [dispatch, u8Shr, UInt8.reduceToNat, high, u8And, high3, prefixed, imm, with_rd, hr] at hex
  block_side hex
  all_goals (try (rename_i h; simp [bne] at h))
  all_goals cpu_side))

theorem cbC0 : GoalCb 0xC0 := by cb_op
theorem cbC1 : GoalCb 0xC1 := by cb_op
theorem cbC2 : GoalCb 0xC2 := by cb_op
theorem cbC3 : GoalCb 0xC3 := by cb_op
theorem cbC4 : GoalCb 0xC4 := by cb_op
theorem cbC5 : GoalCb 0xC5 := by cb_op
theorem cbC6 : GoalCb 0xC6 := by cb_op
theorem cbC7 : GoalCb 0xC7 := by cb_op
theorem cbC8 : GoalCb 0xC8 := by cb_op
theorem cbC9 : GoalCb 0xC9 := by cb_op
theorem cbCA : GoalCb 0xCA := by cb_op
theorem cbCB : GoalCb 0xCB := by cb_op
theorem cbCC : GoalCb 0xCC := by cb_op
theorem cbCD : GoalCb 0xCD := by cb_op
theorem cbCE : GoalCb 0xCE := by cb_op
theorem cbCF : GoalCb 0xCF := by cb_op
theorem cbD0 : GoalCb 0xD0 := by cb_op
theorem cbD1 : GoalCb 0xD1 := by cb_op
theorem cbD2 : GoalCb 0xD2 := by cb_op
theorem cbD3 : GoalCb 0xD3 := by cb_op
theorem cbD4 : GoalCb 0xD4 := by cb_op
theorem cbD5 : GoalCb 0xD5 := by cb_op
theorem cbD6 : GoalCb 0xD6 := by cb_op
theorem cbD7 : GoalCb 0xD7 := by cb_op
theorem cbD8 : GoalCb 0xD8 := by cb_op
theorem cbD9 : GoalCb 0xD9 := by cb_op
theorem cbDA : GoalCb 0xDA := by cb_op
theorem cbDB : GoalCb 0xDB := by cb_op
theorem cbDC : GoalCb 0xDC := by cb_op
theorem cbDD : GoalCb 0xDD := by cb_op
theorem cbDE : GoalCb 0xDE := by cb_op
theorem cbDF : GoalCb 0xDF := by cb_op
theorem cbE0 : GoalCb 0xE0 := by cb_op
theorem cbE1 : GoalCb 0xE1 := by cb_op
theorem cbE2 : GoalCb 0xE2 := by cb_op
theorem cbE3 : GoalCb 0xE3 := by cb_op
theorem cbE4 : GoalCb 0xE4 := by cb_op
theorem cbE5 : GoalCb 0xE5 := by cb_op
theorem cbE6 : GoalCb 0xE6 := by cb_op
theorem cbE7 : GoalCb 0xE7 := by cb_op
theorem cbE8 : GoalCb 0xE8 := by cb_op
theorem cbE9 : GoalCb 0xE9 := by cb_op
theorem cbEA : GoalCb 0xEA := by cb_op
theorem cbEB : GoalCb 0xEB := by cb_op
theorem cbEC : GoalCb 0xEC := by cb_op
theorem cbED : GoalCb 0xED := by cb_op
theorem cbEE : GoalCb 0xEE := by cb_op
theorem cbEF : GoalCb 0xEF := by cb_op
theorem cbF0 : GoalCb 0xF0 := by cb_op
theorem cbF1 : GoalCb 0xF1 := by cb_op
theorem cbF2 : GoalCb 0xF2 := by cb_op
theorem cbF3 : GoalCb 0xF3 := by cb_op
theorem cbF4 : GoalCb 0xF4 := by cb_op
theorem cbF5 : GoalCb 0xF5 := by cb_op
theorem cbF6 : GoalCb 0xF6 := by cb_op
theorem cbF7 : GoalCb 0xF7 := by cb_op
theorem cbF8 : GoalCb 0xF8 := by cb_op
theorem cbF9 : GoalCb 0xF9 := by cb_op
theorem cbFA : GoalCb 0xFA := by cb_op
theorem cbFB : GoalCb 0xFB := by cb_op
theorem cbFC : GoalCb 0xFC := by cb_op
theorem cbFD : GoalCb 0xFD := by cb_op
theorem cbFE : GoalCb 0xFE := by cb_op
theorem cbFF : GoalCb 0xFF := by cb_op

end Ratboy.Quick.Block
