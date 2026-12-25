/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockCpuRun
/-! Inside an instruction, CB second bytes $80-$BF (generated shape: one theorem each, one proof). -/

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

theorem cbin80 : GoalInCb 0x80 := by cbin_op
theorem cbin81 : GoalInCb 0x81 := by cbin_op
theorem cbin82 : GoalInCb 0x82 := by cbin_op
theorem cbin83 : GoalInCb 0x83 := by cbin_op
theorem cbin84 : GoalInCb 0x84 := by cbin_op
theorem cbin85 : GoalInCb 0x85 := by cbin_op
theorem cbin86 : GoalInCb 0x86 := by cbin_op
theorem cbin87 : GoalInCb 0x87 := by cbin_op
theorem cbin88 : GoalInCb 0x88 := by cbin_op
theorem cbin89 : GoalInCb 0x89 := by cbin_op
theorem cbin8A : GoalInCb 0x8A := by cbin_op
theorem cbin8B : GoalInCb 0x8B := by cbin_op
theorem cbin8C : GoalInCb 0x8C := by cbin_op
theorem cbin8D : GoalInCb 0x8D := by cbin_op
theorem cbin8E : GoalInCb 0x8E := by cbin_op
theorem cbin8F : GoalInCb 0x8F := by cbin_op
theorem cbin90 : GoalInCb 0x90 := by cbin_op
theorem cbin91 : GoalInCb 0x91 := by cbin_op
theorem cbin92 : GoalInCb 0x92 := by cbin_op
theorem cbin93 : GoalInCb 0x93 := by cbin_op
theorem cbin94 : GoalInCb 0x94 := by cbin_op
theorem cbin95 : GoalInCb 0x95 := by cbin_op
theorem cbin96 : GoalInCb 0x96 := by cbin_op
theorem cbin97 : GoalInCb 0x97 := by cbin_op
theorem cbin98 : GoalInCb 0x98 := by cbin_op
theorem cbin99 : GoalInCb 0x99 := by cbin_op
theorem cbin9A : GoalInCb 0x9A := by cbin_op
theorem cbin9B : GoalInCb 0x9B := by cbin_op
theorem cbin9C : GoalInCb 0x9C := by cbin_op
theorem cbin9D : GoalInCb 0x9D := by cbin_op
theorem cbin9E : GoalInCb 0x9E := by cbin_op
theorem cbin9F : GoalInCb 0x9F := by cbin_op
theorem cbinA0 : GoalInCb 0xA0 := by cbin_op
theorem cbinA1 : GoalInCb 0xA1 := by cbin_op
theorem cbinA2 : GoalInCb 0xA2 := by cbin_op
theorem cbinA3 : GoalInCb 0xA3 := by cbin_op
theorem cbinA4 : GoalInCb 0xA4 := by cbin_op
theorem cbinA5 : GoalInCb 0xA5 := by cbin_op
theorem cbinA6 : GoalInCb 0xA6 := by cbin_op
theorem cbinA7 : GoalInCb 0xA7 := by cbin_op
theorem cbinA8 : GoalInCb 0xA8 := by cbin_op
theorem cbinA9 : GoalInCb 0xA9 := by cbin_op
theorem cbinAA : GoalInCb 0xAA := by cbin_op
theorem cbinAB : GoalInCb 0xAB := by cbin_op
theorem cbinAC : GoalInCb 0xAC := by cbin_op
theorem cbinAD : GoalInCb 0xAD := by cbin_op
theorem cbinAE : GoalInCb 0xAE := by cbin_op
theorem cbinAF : GoalInCb 0xAF := by cbin_op
theorem cbinB0 : GoalInCb 0xB0 := by cbin_op
theorem cbinB1 : GoalInCb 0xB1 := by cbin_op
theorem cbinB2 : GoalInCb 0xB2 := by cbin_op
theorem cbinB3 : GoalInCb 0xB3 := by cbin_op
theorem cbinB4 : GoalInCb 0xB4 := by cbin_op
theorem cbinB5 : GoalInCb 0xB5 := by cbin_op
theorem cbinB6 : GoalInCb 0xB6 := by cbin_op
theorem cbinB7 : GoalInCb 0xB7 := by cbin_op
theorem cbinB8 : GoalInCb 0xB8 := by cbin_op
theorem cbinB9 : GoalInCb 0xB9 := by cbin_op
theorem cbinBA : GoalInCb 0xBA := by cbin_op
theorem cbinBB : GoalInCb 0xBB := by cbin_op
theorem cbinBC : GoalInCb 0xBC := by cbin_op
theorem cbinBD : GoalInCb 0xBD := by cbin_op
theorem cbinBE : GoalInCb 0xBE := by cbin_op
theorem cbinBF : GoalInCb 0xBF := by cbin_op

end Ratboy.Quick.Block
