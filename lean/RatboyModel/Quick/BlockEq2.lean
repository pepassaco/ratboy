/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! `block.rt` = M-cycles, opcodes $80-$BF (generated shape: one theorem per opcode, one proof). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "block_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hex
  block_side hex
  all_goals cpu_side))

theorem op80 : Goal 0x80 := by block_op
theorem op81 : Goal 0x81 := by block_op
theorem op82 : Goal 0x82 := by block_op
theorem op83 : Goal 0x83 := by block_op
theorem op84 : Goal 0x84 := by block_op
theorem op85 : Goal 0x85 := by block_op
theorem op86 : Goal 0x86 := by block_op
theorem op87 : Goal 0x87 := by block_op
theorem op88 : Goal 0x88 := by block_op
theorem op89 : Goal 0x89 := by block_op
theorem op8A : Goal 0x8A := by block_op
theorem op8B : Goal 0x8B := by block_op
theorem op8C : Goal 0x8C := by block_op
theorem op8D : Goal 0x8D := by block_op
theorem op8E : Goal 0x8E := by block_op
theorem op8F : Goal 0x8F := by block_op
theorem op90 : Goal 0x90 := by block_op
theorem op91 : Goal 0x91 := by block_op
theorem op92 : Goal 0x92 := by block_op
theorem op93 : Goal 0x93 := by block_op
theorem op94 : Goal 0x94 := by block_op
theorem op95 : Goal 0x95 := by block_op
theorem op96 : Goal 0x96 := by block_op
theorem op97 : Goal 0x97 := by block_op
theorem op98 : Goal 0x98 := by block_op
theorem op99 : Goal 0x99 := by block_op
theorem op9A : Goal 0x9A := by block_op
theorem op9B : Goal 0x9B := by block_op
theorem op9C : Goal 0x9C := by block_op
theorem op9D : Goal 0x9D := by block_op
theorem op9E : Goal 0x9E := by block_op
theorem op9F : Goal 0x9F := by block_op
theorem opA0 : Goal 0xA0 := by block_op
theorem opA1 : Goal 0xA1 := by block_op
theorem opA2 : Goal 0xA2 := by block_op
theorem opA3 : Goal 0xA3 := by block_op
theorem opA4 : Goal 0xA4 := by block_op
theorem opA5 : Goal 0xA5 := by block_op
theorem opA6 : Goal 0xA6 := by block_op
theorem opA7 : Goal 0xA7 := by block_op
theorem opA8 : Goal 0xA8 := by block_op
theorem opA9 : Goal 0xA9 := by block_op
theorem opAA : Goal 0xAA := by block_op
theorem opAB : Goal 0xAB := by block_op
theorem opAC : Goal 0xAC := by block_op
theorem opAD : Goal 0xAD := by block_op
theorem opAE : Goal 0xAE := by block_op
theorem opAF : Goal 0xAF := by block_op
theorem opB0 : Goal 0xB0 := by block_op
theorem opB1 : Goal 0xB1 := by block_op
theorem opB2 : Goal 0xB2 := by block_op
theorem opB3 : Goal 0xB3 := by block_op
theorem opB4 : Goal 0xB4 := by block_op
theorem opB5 : Goal 0xB5 := by block_op
theorem opB6 : Goal 0xB6 := by block_op
theorem opB7 : Goal 0xB7 := by block_op
theorem opB8 : Goal 0xB8 := by block_op
theorem opB9 : Goal 0xB9 := by block_op
theorem opBA : Goal 0xBA := by block_op
theorem opBB : Goal 0xBB := by block_op
theorem opBC : Goal 0xBC := by block_op
theorem opBD : Goal 0xBD := by block_op
theorem opBE : Goal 0xBE := by block_op
theorem opBF : Goal 0xBF := by block_op

end Ratboy.Quick.Block
