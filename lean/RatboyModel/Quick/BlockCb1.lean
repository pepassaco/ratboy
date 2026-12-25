/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! `block.rt` = M-cycles, CB second bytes $40-$7F. -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "cb_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hr hex
  simp only [dispatch, u8Shr, UInt8.reduceToNat, high, u8And, high3, prefixed, imm, with_rd, hr] at hex
  block_side hex
  all_goals (try (rename_i h; simp [bne] at h))
  all_goals cpu_side))

theorem cb40 : GoalCb 0x40 := by cb_op
theorem cb41 : GoalCb 0x41 := by cb_op
theorem cb42 : GoalCb 0x42 := by cb_op
theorem cb43 : GoalCb 0x43 := by cb_op
theorem cb44 : GoalCb 0x44 := by cb_op
theorem cb45 : GoalCb 0x45 := by cb_op
theorem cb46 : GoalCb 0x46 := by cb_op
theorem cb47 : GoalCb 0x47 := by cb_op
theorem cb48 : GoalCb 0x48 := by cb_op
theorem cb49 : GoalCb 0x49 := by cb_op
theorem cb4A : GoalCb 0x4A := by cb_op
theorem cb4B : GoalCb 0x4B := by cb_op
theorem cb4C : GoalCb 0x4C := by cb_op
theorem cb4D : GoalCb 0x4D := by cb_op
theorem cb4E : GoalCb 0x4E := by cb_op
theorem cb4F : GoalCb 0x4F := by cb_op
theorem cb50 : GoalCb 0x50 := by cb_op
theorem cb51 : GoalCb 0x51 := by cb_op
theorem cb52 : GoalCb 0x52 := by cb_op
theorem cb53 : GoalCb 0x53 := by cb_op
theorem cb54 : GoalCb 0x54 := by cb_op
theorem cb55 : GoalCb 0x55 := by cb_op
theorem cb56 : GoalCb 0x56 := by cb_op
theorem cb57 : GoalCb 0x57 := by cb_op
theorem cb58 : GoalCb 0x58 := by cb_op
theorem cb59 : GoalCb 0x59 := by cb_op
theorem cb5A : GoalCb 0x5A := by cb_op
theorem cb5B : GoalCb 0x5B := by cb_op
theorem cb5C : GoalCb 0x5C := by cb_op
theorem cb5D : GoalCb 0x5D := by cb_op
theorem cb5E : GoalCb 0x5E := by cb_op
theorem cb5F : GoalCb 0x5F := by cb_op
theorem cb60 : GoalCb 0x60 := by cb_op
theorem cb61 : GoalCb 0x61 := by cb_op
theorem cb62 : GoalCb 0x62 := by cb_op
theorem cb63 : GoalCb 0x63 := by cb_op
theorem cb64 : GoalCb 0x64 := by cb_op
theorem cb65 : GoalCb 0x65 := by cb_op
theorem cb66 : GoalCb 0x66 := by cb_op
theorem cb67 : GoalCb 0x67 := by cb_op
theorem cb68 : GoalCb 0x68 := by cb_op
theorem cb69 : GoalCb 0x69 := by cb_op
theorem cb6A : GoalCb 0x6A := by cb_op
theorem cb6B : GoalCb 0x6B := by cb_op
theorem cb6C : GoalCb 0x6C := by cb_op
theorem cb6D : GoalCb 0x6D := by cb_op
theorem cb6E : GoalCb 0x6E := by cb_op
theorem cb6F : GoalCb 0x6F := by cb_op
theorem cb70 : GoalCb 0x70 := by cb_op
theorem cb71 : GoalCb 0x71 := by cb_op
theorem cb72 : GoalCb 0x72 := by cb_op
theorem cb73 : GoalCb 0x73 := by cb_op
theorem cb74 : GoalCb 0x74 := by cb_op
theorem cb75 : GoalCb 0x75 := by cb_op
theorem cb76 : GoalCb 0x76 := by cb_op
theorem cb77 : GoalCb 0x77 := by cb_op
theorem cb78 : GoalCb 0x78 := by cb_op
theorem cb79 : GoalCb 0x79 := by cb_op
theorem cb7A : GoalCb 0x7A := by cb_op
theorem cb7B : GoalCb 0x7B := by cb_op
theorem cb7C : GoalCb 0x7C := by cb_op
theorem cb7D : GoalCb 0x7D := by cb_op
theorem cb7E : GoalCb 0x7E := by cb_op
theorem cb7F : GoalCb 0x7F := by cb_op

end Ratboy.Quick.Block
