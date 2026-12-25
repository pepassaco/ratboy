/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! `block.rt` = M-cycles, CB second bytes $80-$BF. -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "cb_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hr hex
  simp only [dispatch, u8Shr, UInt8.reduceToNat, high, u8And, high3, prefixed, imm, with_rd, hr] at hex
  block_side hex
  all_goals (try (rename_i h; simp [bne] at h))
  all_goals cpu_side))

theorem cb80 : GoalCb 0x80 := by cb_op
theorem cb81 : GoalCb 0x81 := by cb_op
theorem cb82 : GoalCb 0x82 := by cb_op
theorem cb83 : GoalCb 0x83 := by cb_op
theorem cb84 : GoalCb 0x84 := by cb_op
theorem cb85 : GoalCb 0x85 := by cb_op
theorem cb86 : GoalCb 0x86 := by cb_op
theorem cb87 : GoalCb 0x87 := by cb_op
theorem cb88 : GoalCb 0x88 := by cb_op
theorem cb89 : GoalCb 0x89 := by cb_op
theorem cb8A : GoalCb 0x8A := by cb_op
theorem cb8B : GoalCb 0x8B := by cb_op
theorem cb8C : GoalCb 0x8C := by cb_op
theorem cb8D : GoalCb 0x8D := by cb_op
theorem cb8E : GoalCb 0x8E := by cb_op
theorem cb8F : GoalCb 0x8F := by cb_op
theorem cb90 : GoalCb 0x90 := by cb_op
theorem cb91 : GoalCb 0x91 := by cb_op
theorem cb92 : GoalCb 0x92 := by cb_op
theorem cb93 : GoalCb 0x93 := by cb_op
theorem cb94 : GoalCb 0x94 := by cb_op
theorem cb95 : GoalCb 0x95 := by cb_op
theorem cb96 : GoalCb 0x96 := by cb_op
theorem cb97 : GoalCb 0x97 := by cb_op
theorem cb98 : GoalCb 0x98 := by cb_op
theorem cb99 : GoalCb 0x99 := by cb_op
theorem cb9A : GoalCb 0x9A := by cb_op
theorem cb9B : GoalCb 0x9B := by cb_op
theorem cb9C : GoalCb 0x9C := by cb_op
theorem cb9D : GoalCb 0x9D := by cb_op
theorem cb9E : GoalCb 0x9E := by cb_op
theorem cb9F : GoalCb 0x9F := by cb_op
theorem cbA0 : GoalCb 0xA0 := by cb_op
theorem cbA1 : GoalCb 0xA1 := by cb_op
theorem cbA2 : GoalCb 0xA2 := by cb_op
theorem cbA3 : GoalCb 0xA3 := by cb_op
theorem cbA4 : GoalCb 0xA4 := by cb_op
theorem cbA5 : GoalCb 0xA5 := by cb_op
theorem cbA6 : GoalCb 0xA6 := by cb_op
theorem cbA7 : GoalCb 0xA7 := by cb_op
theorem cbA8 : GoalCb 0xA8 := by cb_op
theorem cbA9 : GoalCb 0xA9 := by cb_op
theorem cbAA : GoalCb 0xAA := by cb_op
theorem cbAB : GoalCb 0xAB := by cb_op
theorem cbAC : GoalCb 0xAC := by cb_op
theorem cbAD : GoalCb 0xAD := by cb_op
theorem cbAE : GoalCb 0xAE := by cb_op
theorem cbAF : GoalCb 0xAF := by cb_op
theorem cbB0 : GoalCb 0xB0 := by cb_op
theorem cbB1 : GoalCb 0xB1 := by cb_op
theorem cbB2 : GoalCb 0xB2 := by cb_op
theorem cbB3 : GoalCb 0xB3 := by cb_op
theorem cbB4 : GoalCb 0xB4 := by cb_op
theorem cbB5 : GoalCb 0xB5 := by cb_op
theorem cbB6 : GoalCb 0xB6 := by cb_op
theorem cbB7 : GoalCb 0xB7 := by cb_op
theorem cbB8 : GoalCb 0xB8 := by cb_op
theorem cbB9 : GoalCb 0xB9 := by cb_op
theorem cbBA : GoalCb 0xBA := by cb_op
theorem cbBB : GoalCb 0xBB := by cb_op
theorem cbBC : GoalCb 0xBC := by cb_op
theorem cbBD : GoalCb 0xBD := by cb_op
theorem cbBE : GoalCb 0xBE := by cb_op
theorem cbBF : GoalCb 0xBF := by cb_op

end Ratboy.Quick.Block
