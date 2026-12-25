/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockCpuRun
/-! Inside an instruction, opcodes $40-$7F (generated shape: one theorem each, one proof). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "in_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hex
  block_side hex
  all_goals inside_side
  all_goals far_side))

theorem opin40 : GoalIn 0x40 := by in_op
theorem opin41 : GoalIn 0x41 := by in_op
theorem opin42 : GoalIn 0x42 := by in_op
theorem opin43 : GoalIn 0x43 := by in_op
theorem opin44 : GoalIn 0x44 := by in_op
theorem opin45 : GoalIn 0x45 := by in_op
theorem opin46 : GoalIn 0x46 := by in_op
theorem opin47 : GoalIn 0x47 := by in_op
theorem opin48 : GoalIn 0x48 := by in_op
theorem opin49 : GoalIn 0x49 := by in_op
theorem opin4A : GoalIn 0x4A := by in_op
theorem opin4B : GoalIn 0x4B := by in_op
theorem opin4C : GoalIn 0x4C := by in_op
theorem opin4D : GoalIn 0x4D := by in_op
theorem opin4E : GoalIn 0x4E := by in_op
theorem opin4F : GoalIn 0x4F := by in_op
theorem opin50 : GoalIn 0x50 := by in_op
theorem opin51 : GoalIn 0x51 := by in_op
theorem opin52 : GoalIn 0x52 := by in_op
theorem opin53 : GoalIn 0x53 := by in_op
theorem opin54 : GoalIn 0x54 := by in_op
theorem opin55 : GoalIn 0x55 := by in_op
theorem opin56 : GoalIn 0x56 := by in_op
theorem opin57 : GoalIn 0x57 := by in_op
theorem opin58 : GoalIn 0x58 := by in_op
theorem opin59 : GoalIn 0x59 := by in_op
theorem opin5A : GoalIn 0x5A := by in_op
theorem opin5B : GoalIn 0x5B := by in_op
theorem opin5C : GoalIn 0x5C := by in_op
theorem opin5D : GoalIn 0x5D := by in_op
theorem opin5E : GoalIn 0x5E := by in_op
theorem opin5F : GoalIn 0x5F := by in_op
theorem opin60 : GoalIn 0x60 := by in_op
theorem opin61 : GoalIn 0x61 := by in_op
theorem opin62 : GoalIn 0x62 := by in_op
theorem opin63 : GoalIn 0x63 := by in_op
theorem opin64 : GoalIn 0x64 := by in_op
theorem opin65 : GoalIn 0x65 := by in_op
theorem opin66 : GoalIn 0x66 := by in_op
theorem opin67 : GoalIn 0x67 := by in_op
theorem opin68 : GoalIn 0x68 := by in_op
theorem opin69 : GoalIn 0x69 := by in_op
theorem opin6A : GoalIn 0x6A := by in_op
theorem opin6B : GoalIn 0x6B := by in_op
theorem opin6C : GoalIn 0x6C := by in_op
theorem opin6D : GoalIn 0x6D := by in_op
theorem opin6E : GoalIn 0x6E := by in_op
theorem opin6F : GoalIn 0x6F := by in_op
theorem opin70 : GoalIn 0x70 := by in_op
theorem opin71 : GoalIn 0x71 := by in_op
theorem opin72 : GoalIn 0x72 := by in_op
theorem opin73 : GoalIn 0x73 := by in_op
theorem opin74 : GoalIn 0x74 := by in_op
theorem opin75 : GoalIn 0x75 := by in_op
theorem opin76 : GoalIn 0x76 := by in_op
theorem opin77 : GoalIn 0x77 := by in_op
theorem opin78 : GoalIn 0x78 := by in_op
theorem opin79 : GoalIn 0x79 := by in_op
theorem opin7A : GoalIn 0x7A := by in_op
theorem opin7B : GoalIn 0x7B := by in_op
theorem opin7C : GoalIn 0x7C := by in_op
theorem opin7D : GoalIn 0x7D := by in_op
theorem opin7E : GoalIn 0x7E := by in_op
theorem opin7F : GoalIn 0x7F := by in_op

end Ratboy.Quick.Block
