/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! `block.rt` = M-cycles, opcodes $C0-$FF (generated shape: one theorem per opcode, one proof). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

set_option maxRecDepth 4000

local macro "block_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hex
  block_side hex
  all_goals cpu_side))

theorem opC0 : Goal 0xC0 := by block_op
theorem opC1 : Goal 0xC1 := by block_op
theorem opC2 : Goal 0xC2 := by block_op
theorem opC3 : Goal 0xC3 := by block_op
theorem opC4 : Goal 0xC4 := by block_op
theorem opC5 : Goal 0xC5 := by block_op
theorem opC6 : Goal 0xC6 := by block_op
theorem opC7 : Goal 0xC7 := by block_op
theorem opC8 : Goal 0xC8 := by block_op
theorem opC9 : Goal 0xC9 := by block_op
theorem opCA : Goal 0xCA := by block_op
theorem opCC : Goal 0xCC := by block_op
theorem opCD : Goal 0xCD := by block_op
theorem opCE : Goal 0xCE := by block_op
theorem opCF : Goal 0xCF := by block_op
theorem opD0 : Goal 0xD0 := by block_op
theorem opD1 : Goal 0xD1 := by block_op
theorem opD2 : Goal 0xD2 := by block_op
theorem opD3 : Goal 0xD3 := by block_op
theorem opD4 : Goal 0xD4 := by block_op
theorem opD5 : Goal 0xD5 := by block_op
theorem opD6 : Goal 0xD6 := by block_op
theorem opD7 : Goal 0xD7 := by block_op
theorem opD8 : Goal 0xD8 := by block_op
theorem opD9 : Goal 0xD9 := by block_op
theorem opDA : Goal 0xDA := by block_op
theorem opDB : Goal 0xDB := by block_op
theorem opDC : Goal 0xDC := by block_op
theorem opDD : Goal 0xDD := by block_op
theorem opDE : Goal 0xDE := by block_op
theorem opDF : Goal 0xDF := by block_op
theorem opE0 : Goal 0xE0 := by block_op
theorem opE1 : Goal 0xE1 := by block_op
theorem opE2 : Goal 0xE2 := by block_op
theorem opE3 : Goal 0xE3 := by block_op
theorem opE4 : Goal 0xE4 := by block_op
theorem opE5 : Goal 0xE5 := by block_op
theorem opE6 : Goal 0xE6 := by block_op
theorem opE7 : Goal 0xE7 := by block_op
theorem opE8 : Goal 0xE8 := by block_op
theorem opE9 : Goal 0xE9 := by block_op
theorem opEA : Goal 0xEA := by block_op
theorem opEB : Goal 0xEB := by block_op
theorem opEC : Goal 0xEC := by block_op
theorem opED : Goal 0xED := by block_op
theorem opEE : Goal 0xEE := by block_op
theorem opEF : Goal 0xEF := by block_op
theorem opF0 : Goal 0xF0 := by block_op
theorem opF1 : Goal 0xF1 := by block_op
theorem opF2 : Goal 0xF2 := by block_op
theorem opF3 : Goal 0xF3 := by block_op
theorem opF4 : Goal 0xF4 := by block_op
theorem opF5 : Goal 0xF5 := by block_op
theorem opF6 : Goal 0xF6 := by block_op
theorem opF7 : Goal 0xF7 := by block_op
theorem opF8 : Goal 0xF8 := by block_op
theorem opF9 : Goal 0xF9 := by block_op
theorem opFA : Goal 0xFA := by block_op
theorem opFB : Goal 0xFB := by block_op
theorem opFC : Goal 0xFC := by block_op
theorem opFD : Goal 0xFD := by block_op
theorem opFE : Goal 0xFE := by block_op
theorem opFF : Goal 0xFF := by block_op

end Ratboy.Quick.Block
