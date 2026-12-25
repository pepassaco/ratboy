/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockCpuRun
/-! Inside an instruction, CB second bytes $00-$3F (generated shape: one theorem each, one proof). -/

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

theorem cbin00 : GoalInCb 0x00 := by cbin_op
theorem cbin01 : GoalInCb 0x01 := by cbin_op
theorem cbin02 : GoalInCb 0x02 := by cbin_op
theorem cbin03 : GoalInCb 0x03 := by cbin_op
theorem cbin04 : GoalInCb 0x04 := by cbin_op
theorem cbin05 : GoalInCb 0x05 := by cbin_op
theorem cbin06 : GoalInCb 0x06 := by cbin_op
theorem cbin07 : GoalInCb 0x07 := by cbin_op
theorem cbin08 : GoalInCb 0x08 := by cbin_op
theorem cbin09 : GoalInCb 0x09 := by cbin_op
theorem cbin0A : GoalInCb 0x0A := by cbin_op
theorem cbin0B : GoalInCb 0x0B := by cbin_op
theorem cbin0C : GoalInCb 0x0C := by cbin_op
theorem cbin0D : GoalInCb 0x0D := by cbin_op
theorem cbin0E : GoalInCb 0x0E := by cbin_op
theorem cbin0F : GoalInCb 0x0F := by cbin_op
theorem cbin10 : GoalInCb 0x10 := by cbin_op
theorem cbin11 : GoalInCb 0x11 := by cbin_op
theorem cbin12 : GoalInCb 0x12 := by cbin_op
theorem cbin13 : GoalInCb 0x13 := by cbin_op
theorem cbin14 : GoalInCb 0x14 := by cbin_op
theorem cbin15 : GoalInCb 0x15 := by cbin_op
theorem cbin16 : GoalInCb 0x16 := by cbin_op
theorem cbin17 : GoalInCb 0x17 := by cbin_op
theorem cbin18 : GoalInCb 0x18 := by cbin_op
theorem cbin19 : GoalInCb 0x19 := by cbin_op
theorem cbin1A : GoalInCb 0x1A := by cbin_op
theorem cbin1B : GoalInCb 0x1B := by cbin_op
theorem cbin1C : GoalInCb 0x1C := by cbin_op
theorem cbin1D : GoalInCb 0x1D := by cbin_op
theorem cbin1E : GoalInCb 0x1E := by cbin_op
theorem cbin1F : GoalInCb 0x1F := by cbin_op
theorem cbin20 : GoalInCb 0x20 := by cbin_op
theorem cbin21 : GoalInCb 0x21 := by cbin_op
theorem cbin22 : GoalInCb 0x22 := by cbin_op
theorem cbin23 : GoalInCb 0x23 := by cbin_op
theorem cbin24 : GoalInCb 0x24 := by cbin_op
theorem cbin25 : GoalInCb 0x25 := by cbin_op
theorem cbin26 : GoalInCb 0x26 := by cbin_op
theorem cbin27 : GoalInCb 0x27 := by cbin_op
theorem cbin28 : GoalInCb 0x28 := by cbin_op
theorem cbin29 : GoalInCb 0x29 := by cbin_op
theorem cbin2A : GoalInCb 0x2A := by cbin_op
theorem cbin2B : GoalInCb 0x2B := by cbin_op
theorem cbin2C : GoalInCb 0x2C := by cbin_op
theorem cbin2D : GoalInCb 0x2D := by cbin_op
theorem cbin2E : GoalInCb 0x2E := by cbin_op
theorem cbin2F : GoalInCb 0x2F := by cbin_op
theorem cbin30 : GoalInCb 0x30 := by cbin_op
theorem cbin31 : GoalInCb 0x31 := by cbin_op
theorem cbin32 : GoalInCb 0x32 := by cbin_op
theorem cbin33 : GoalInCb 0x33 := by cbin_op
theorem cbin34 : GoalInCb 0x34 := by cbin_op
theorem cbin35 : GoalInCb 0x35 := by cbin_op
theorem cbin36 : GoalInCb 0x36 := by cbin_op
theorem cbin37 : GoalInCb 0x37 := by cbin_op
theorem cbin38 : GoalInCb 0x38 := by cbin_op
theorem cbin39 : GoalInCb 0x39 := by cbin_op
theorem cbin3A : GoalInCb 0x3A := by cbin_op
theorem cbin3B : GoalInCb 0x3B := by cbin_op
theorem cbin3C : GoalInCb 0x3C := by cbin_op
theorem cbin3D : GoalInCb 0x3D := by cbin_op
theorem cbin3E : GoalInCb 0x3E := by cbin_op
theorem cbin3F : GoalInCb 0x3F := by cbin_op

end Ratboy.Quick.Block
