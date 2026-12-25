/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! `block.rt` = M-cycles, CB second bytes $00-$3F. -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "cb_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hr hex
  simp only [dispatch, u8Shr, UInt8.reduceToNat, high, u8And, high3, prefixed, imm, with_rd, hr] at hex
  block_side hex
  all_goals (try (rename_i h; simp [bne] at h))
  all_goals cpu_side))

theorem cb00 : GoalCb 0x00 := by cb_op
theorem cb01 : GoalCb 0x01 := by cb_op
theorem cb02 : GoalCb 0x02 := by cb_op
theorem cb03 : GoalCb 0x03 := by cb_op
theorem cb04 : GoalCb 0x04 := by cb_op
theorem cb05 : GoalCb 0x05 := by cb_op
theorem cb06 : GoalCb 0x06 := by cb_op
theorem cb07 : GoalCb 0x07 := by cb_op
theorem cb08 : GoalCb 0x08 := by cb_op
theorem cb09 : GoalCb 0x09 := by cb_op
theorem cb0A : GoalCb 0x0A := by cb_op
theorem cb0B : GoalCb 0x0B := by cb_op
theorem cb0C : GoalCb 0x0C := by cb_op
theorem cb0D : GoalCb 0x0D := by cb_op
theorem cb0E : GoalCb 0x0E := by cb_op
theorem cb0F : GoalCb 0x0F := by cb_op
theorem cb10 : GoalCb 0x10 := by cb_op
theorem cb11 : GoalCb 0x11 := by cb_op
theorem cb12 : GoalCb 0x12 := by cb_op
theorem cb13 : GoalCb 0x13 := by cb_op
theorem cb14 : GoalCb 0x14 := by cb_op
theorem cb15 : GoalCb 0x15 := by cb_op
theorem cb16 : GoalCb 0x16 := by cb_op
theorem cb17 : GoalCb 0x17 := by cb_op
theorem cb18 : GoalCb 0x18 := by cb_op
theorem cb19 : GoalCb 0x19 := by cb_op
theorem cb1A : GoalCb 0x1A := by cb_op
theorem cb1B : GoalCb 0x1B := by cb_op
theorem cb1C : GoalCb 0x1C := by cb_op
theorem cb1D : GoalCb 0x1D := by cb_op
theorem cb1E : GoalCb 0x1E := by cb_op
theorem cb1F : GoalCb 0x1F := by cb_op
theorem cb20 : GoalCb 0x20 := by cb_op
theorem cb21 : GoalCb 0x21 := by cb_op
theorem cb22 : GoalCb 0x22 := by cb_op
theorem cb23 : GoalCb 0x23 := by cb_op
theorem cb24 : GoalCb 0x24 := by cb_op
theorem cb25 : GoalCb 0x25 := by cb_op
theorem cb26 : GoalCb 0x26 := by cb_op
theorem cb27 : GoalCb 0x27 := by cb_op
theorem cb28 : GoalCb 0x28 := by cb_op
theorem cb29 : GoalCb 0x29 := by cb_op
theorem cb2A : GoalCb 0x2A := by cb_op
theorem cb2B : GoalCb 0x2B := by cb_op
theorem cb2C : GoalCb 0x2C := by cb_op
theorem cb2D : GoalCb 0x2D := by cb_op
theorem cb2E : GoalCb 0x2E := by cb_op
theorem cb2F : GoalCb 0x2F := by cb_op
theorem cb30 : GoalCb 0x30 := by cb_op
theorem cb31 : GoalCb 0x31 := by cb_op
theorem cb32 : GoalCb 0x32 := by cb_op
theorem cb33 : GoalCb 0x33 := by cb_op
theorem cb34 : GoalCb 0x34 := by cb_op
theorem cb35 : GoalCb 0x35 := by cb_op
theorem cb36 : GoalCb 0x36 := by cb_op
theorem cb37 : GoalCb 0x37 := by cb_op
theorem cb38 : GoalCb 0x38 := by cb_op
theorem cb39 : GoalCb 0x39 := by cb_op
theorem cb3A : GoalCb 0x3A := by cb_op
theorem cb3B : GoalCb 0x3B := by cb_op
theorem cb3C : GoalCb 0x3C := by cb_op
theorem cb3D : GoalCb 0x3D := by cb_op
theorem cb3E : GoalCb 0x3E := by cb_op
theorem cb3F : GoalCb 0x3F := by cb_op

end Ratboy.Quick.Block
