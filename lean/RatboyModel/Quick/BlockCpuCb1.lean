/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockCpuRun
/-! Inside an instruction, CB second bytes $40-$7F (generated shape: one theorem each, one proof). -/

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

theorem cbin40 : GoalInCb 0x40 := by cbin_op
theorem cbin41 : GoalInCb 0x41 := by cbin_op
theorem cbin42 : GoalInCb 0x42 := by cbin_op
theorem cbin43 : GoalInCb 0x43 := by cbin_op
theorem cbin44 : GoalInCb 0x44 := by cbin_op
theorem cbin45 : GoalInCb 0x45 := by cbin_op
theorem cbin46 : GoalInCb 0x46 := by cbin_op
theorem cbin47 : GoalInCb 0x47 := by cbin_op
theorem cbin48 : GoalInCb 0x48 := by cbin_op
theorem cbin49 : GoalInCb 0x49 := by cbin_op
theorem cbin4A : GoalInCb 0x4A := by cbin_op
theorem cbin4B : GoalInCb 0x4B := by cbin_op
theorem cbin4C : GoalInCb 0x4C := by cbin_op
theorem cbin4D : GoalInCb 0x4D := by cbin_op
theorem cbin4E : GoalInCb 0x4E := by cbin_op
theorem cbin4F : GoalInCb 0x4F := by cbin_op
theorem cbin50 : GoalInCb 0x50 := by cbin_op
theorem cbin51 : GoalInCb 0x51 := by cbin_op
theorem cbin52 : GoalInCb 0x52 := by cbin_op
theorem cbin53 : GoalInCb 0x53 := by cbin_op
theorem cbin54 : GoalInCb 0x54 := by cbin_op
theorem cbin55 : GoalInCb 0x55 := by cbin_op
theorem cbin56 : GoalInCb 0x56 := by cbin_op
theorem cbin57 : GoalInCb 0x57 := by cbin_op
theorem cbin58 : GoalInCb 0x58 := by cbin_op
theorem cbin59 : GoalInCb 0x59 := by cbin_op
theorem cbin5A : GoalInCb 0x5A := by cbin_op
theorem cbin5B : GoalInCb 0x5B := by cbin_op
theorem cbin5C : GoalInCb 0x5C := by cbin_op
theorem cbin5D : GoalInCb 0x5D := by cbin_op
theorem cbin5E : GoalInCb 0x5E := by cbin_op
theorem cbin5F : GoalInCb 0x5F := by cbin_op
theorem cbin60 : GoalInCb 0x60 := by cbin_op
theorem cbin61 : GoalInCb 0x61 := by cbin_op
theorem cbin62 : GoalInCb 0x62 := by cbin_op
theorem cbin63 : GoalInCb 0x63 := by cbin_op
theorem cbin64 : GoalInCb 0x64 := by cbin_op
theorem cbin65 : GoalInCb 0x65 := by cbin_op
theorem cbin66 : GoalInCb 0x66 := by cbin_op
theorem cbin67 : GoalInCb 0x67 := by cbin_op
theorem cbin68 : GoalInCb 0x68 := by cbin_op
theorem cbin69 : GoalInCb 0x69 := by cbin_op
theorem cbin6A : GoalInCb 0x6A := by cbin_op
theorem cbin6B : GoalInCb 0x6B := by cbin_op
theorem cbin6C : GoalInCb 0x6C := by cbin_op
theorem cbin6D : GoalInCb 0x6D := by cbin_op
theorem cbin6E : GoalInCb 0x6E := by cbin_op
theorem cbin6F : GoalInCb 0x6F := by cbin_op
theorem cbin70 : GoalInCb 0x70 := by cbin_op
theorem cbin71 : GoalInCb 0x71 := by cbin_op
theorem cbin72 : GoalInCb 0x72 := by cbin_op
theorem cbin73 : GoalInCb 0x73 := by cbin_op
theorem cbin74 : GoalInCb 0x74 := by cbin_op
theorem cbin75 : GoalInCb 0x75 := by cbin_op
theorem cbin76 : GoalInCb 0x76 := by cbin_op
theorem cbin77 : GoalInCb 0x77 := by cbin_op
theorem cbin78 : GoalInCb 0x78 := by cbin_op
theorem cbin79 : GoalInCb 0x79 := by cbin_op
theorem cbin7A : GoalInCb 0x7A := by cbin_op
theorem cbin7B : GoalInCb 0x7B := by cbin_op
theorem cbin7C : GoalInCb 0x7C := by cbin_op
theorem cbin7D : GoalInCb 0x7D := by cbin_op
theorem cbin7E : GoalInCb 0x7E := by cbin_op
theorem cbin7F : GoalInCb 0x7F := by cbin_op

end Ratboy.Quick.Block
