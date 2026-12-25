/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockCpuRun
/-! Inside an instruction, CB second bytes $C0-$FF (generated shape: one theorem each, one proof). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "cbin_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hr hex
  simp only [dispatch, u8Shr, UInt8.reduceToNat, high, u8And, high3, prefixed, imm, with_rd, hr] at hex
  block_side hex
  all_goals (try (rename_i h; simp [bne] at h))
  all_goals inside_side
  all_goals far_side))

theorem cbinC0 : GoalInCb 0xC0 := by cbin_op
theorem cbinC1 : GoalInCb 0xC1 := by cbin_op
theorem cbinC2 : GoalInCb 0xC2 := by cbin_op
theorem cbinC3 : GoalInCb 0xC3 := by cbin_op
theorem cbinC4 : GoalInCb 0xC4 := by cbin_op
theorem cbinC5 : GoalInCb 0xC5 := by cbin_op
theorem cbinC6 : GoalInCb 0xC6 := by cbin_op
theorem cbinC7 : GoalInCb 0xC7 := by cbin_op
theorem cbinC8 : GoalInCb 0xC8 := by cbin_op
theorem cbinC9 : GoalInCb 0xC9 := by cbin_op
theorem cbinCA : GoalInCb 0xCA := by cbin_op
theorem cbinCB : GoalInCb 0xCB := by cbin_op
theorem cbinCC : GoalInCb 0xCC := by cbin_op
theorem cbinCD : GoalInCb 0xCD := by cbin_op
theorem cbinCE : GoalInCb 0xCE := by cbin_op
theorem cbinCF : GoalInCb 0xCF := by cbin_op
theorem cbinD0 : GoalInCb 0xD0 := by cbin_op
theorem cbinD1 : GoalInCb 0xD1 := by cbin_op
theorem cbinD2 : GoalInCb 0xD2 := by cbin_op
theorem cbinD3 : GoalInCb 0xD3 := by cbin_op
theorem cbinD4 : GoalInCb 0xD4 := by cbin_op
theorem cbinD5 : GoalInCb 0xD5 := by cbin_op
theorem cbinD6 : GoalInCb 0xD6 := by cbin_op
theorem cbinD7 : GoalInCb 0xD7 := by cbin_op
theorem cbinD8 : GoalInCb 0xD8 := by cbin_op
theorem cbinD9 : GoalInCb 0xD9 := by cbin_op
theorem cbinDA : GoalInCb 0xDA := by cbin_op
theorem cbinDB : GoalInCb 0xDB := by cbin_op
theorem cbinDC : GoalInCb 0xDC := by cbin_op
theorem cbinDD : GoalInCb 0xDD := by cbin_op
theorem cbinDE : GoalInCb 0xDE := by cbin_op
theorem cbinDF : GoalInCb 0xDF := by cbin_op
theorem cbinE0 : GoalInCb 0xE0 := by cbin_op
theorem cbinE1 : GoalInCb 0xE1 := by cbin_op
theorem cbinE2 : GoalInCb 0xE2 := by cbin_op
theorem cbinE3 : GoalInCb 0xE3 := by cbin_op
theorem cbinE4 : GoalInCb 0xE4 := by cbin_op
theorem cbinE5 : GoalInCb 0xE5 := by cbin_op
theorem cbinE6 : GoalInCb 0xE6 := by cbin_op
theorem cbinE7 : GoalInCb 0xE7 := by cbin_op
theorem cbinE8 : GoalInCb 0xE8 := by cbin_op
theorem cbinE9 : GoalInCb 0xE9 := by cbin_op
theorem cbinEA : GoalInCb 0xEA := by cbin_op
theorem cbinEB : GoalInCb 0xEB := by cbin_op
theorem cbinEC : GoalInCb 0xEC := by cbin_op
theorem cbinED : GoalInCb 0xED := by cbin_op
theorem cbinEE : GoalInCb 0xEE := by cbin_op
theorem cbinEF : GoalInCb 0xEF := by cbin_op
theorem cbinF0 : GoalInCb 0xF0 := by cbin_op
theorem cbinF1 : GoalInCb 0xF1 := by cbin_op
theorem cbinF2 : GoalInCb 0xF2 := by cbin_op
theorem cbinF3 : GoalInCb 0xF3 := by cbin_op
theorem cbinF4 : GoalInCb 0xF4 := by cbin_op
theorem cbinF5 : GoalInCb 0xF5 := by cbin_op
theorem cbinF6 : GoalInCb 0xF6 := by cbin_op
theorem cbinF7 : GoalInCb 0xF7 := by cbin_op
theorem cbinF8 : GoalInCb 0xF8 := by cbin_op
theorem cbinF9 : GoalInCb 0xF9 := by cbin_op
theorem cbinFA : GoalInCb 0xFA := by cbin_op
theorem cbinFB : GoalInCb 0xFB := by cbin_op
theorem cbinFC : GoalInCb 0xFC := by cbin_op
theorem cbinFD : GoalInCb 0xFD := by cbin_op
theorem cbinFE : GoalInCb 0xFE := by cbin_op
theorem cbinFF : GoalInCb 0xFF := by cbin_op

end Ratboy.Quick.Block
