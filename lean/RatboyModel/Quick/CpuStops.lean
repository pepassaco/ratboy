/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachCpu
/-! Only STOP stops the CPU (`CaseQCycle.clock_ns`), for the case proofs of quick = cycle. -/

namespace Ratboy.Quick.CaseQCycle

/-! ## Only STOP stops the CPU -/

section Stops
open Ratboy.Cpu (Cpu Irq)

/-- Not STOP mode. -/
local notation "NS " c => Cpu.phase c ≠ Ratboy.Cpu.Phase.stopped

local macro "ns" h:ident : tactic =>
  `(tactic| (repeat' (first | split | dsimp only))
    <;> (try simp only [Ratboy.Cpu.finish, Ratboy.Cpu.idle, Ratboy.Cpu.read, Ratboy.Cpu.write,
          Ratboy.Cpu.read_imm, Ratboy.Cpu.pop, Ratboy.Cpu.push, Ratboy.Cpu.lock, Ratboy.Cpu.set_r_phase, Ratboy.Cpu.set_rr_phase,
          Ratboy.Cpu.arith_phase, Ratboy.Cpu.shift_phase, Ratboy.Cpu.step_value_phase, Ratboy.Cpu.apply_cb_phase])
    <;> first | exact $h | (intro e; cases e; done) | skip)

theorem ns_cb (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.exec_cb c d) := by
  unfold Ratboy.Cpu.exec_cb; ns h
theorem ns_load_rr (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.load_rr c d) := by
  unfold Ratboy.Cpu.load_rr; ns h
theorem ns_add_hl (c : Cpu) (h : NS c) : NS (Ratboy.Cpu.add_hl c) := by
  unfold Ratboy.Cpu.add_hl Ratboy.Cpu.add_hl_alu; ns h
theorem ns_load_indirect (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.load_indirect c d) := by
  unfold Ratboy.Cpu.load_indirect; ns h
theorem ns_inc_rr (c : Cpu) (h : NS c) : NS (Ratboy.Cpu.inc_rr c) := by
  unfold Ratboy.Cpu.inc_rr; ns h
theorem ns_inc_dec (c : Cpu) (d : UInt8) (b : Bool) (h : NS c) : NS (Ratboy.Cpu.inc_dec c d b) := by
  unfold Ratboy.Cpu.inc_dec; ns h
theorem ns_load_imm (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.load_imm c d) := by
  unfold Ratboy.Cpu.load_imm; ns h
theorem ns_accumulator (c : Cpu) (h : NS c) : NS (Ratboy.Cpu.accumulator c) := by
  unfold Ratboy.Cpu.accumulator Ratboy.Cpu.daa; ns h
theorem ns_store_sp (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.store_sp c d) := by
  unfold Ratboy.Cpu.store_sp; ns h
theorem ns_jr (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.jr c d) := by
  unfold Ratboy.Cpu.jr; ns h

theorem ns_low (c : Cpu) (d : UInt8) (irq : Irq) (hop : c.opcode ≠ 0x10) (h : NS c) :
    NS (Ratboy.Cpu.exec_low c d irq) := by
  have hop' : c.opcode.toNat ≠ 0x10 := fun e => hop (UInt8.toNat_inj.mp e)
  unfold Ratboy.Cpu.exec_low
  dsimp only
  split
  · unfold Ratboy.Cpu.row0_low
    split
    · intro e; cases e
    · exact ns_store_sp c d h
    · rename_i e; exact absurd e hop'
    · exact ns_jr c d h
  · split
    · exact ns_load_rr c d h
    · exact ns_add_hl c h
  · exact ns_load_indirect c d h
  · exact ns_inc_rr c h
  · exact ns_inc_dec c d _ h
  · exact ns_inc_dec c d _ h
  · exact ns_load_imm c d h
  · exact ns_accumulator c h

theorem ns_ctl (c : Cpu) (d : UInt8) (h : NS c) : NS (Ratboy.Cpu.exec_ctl c d) := by
  have ret_cond : NS (Ratboy.Cpu.ret_cond c d) := by unfold Ratboy.Cpu.ret_cond; ns h
  have high_imm : ∀ b, NS (Ratboy.Cpu.high_imm c d b) := by
    intro b; unfold Ratboy.Cpu.high_imm; ns h
  have add_sp : NS (Ratboy.Cpu.add_sp c d) := by
    unfold Ratboy.Cpu.add_sp Ratboy.Cpu.sp_offset; ns h
  have load_hl_sp : NS (Ratboy.Cpu.load_hl_sp c d) := by
    unfold Ratboy.Cpu.load_hl_sp Ratboy.Cpu.sp_offset; ns h
  have ret : ∀ b, NS (Ratboy.Cpu.ret c d b) := by
    intro b; unfold Ratboy.Cpu.ret; ns h
  have pop_rr : NS (Ratboy.Cpu.pop_rr c d) := by unfold Ratboy.Cpu.pop_rr; ns h
  have high_c : ∀ b, NS (Ratboy.Cpu.high_c c d b) := by
    intro b; unfold Ratboy.Cpu.high_c; ns h
  have absolute : ∀ b, NS (Ratboy.Cpu.absolute c d b) := by
    intro b; unfold Ratboy.Cpu.absolute; ns h
  have jump : ∀ b, NS (Ratboy.Cpu.jump c d b) := by
    intro b; unfold Ratboy.Cpu.jump; ns h
  have lock : NS (Ratboy.Cpu.lock c) := by intro e; cases e
  have call : ∀ b, NS (Ratboy.Cpu.call c d b) := by
    intro b; unfold Ratboy.Cpu.call; ns h
  have push_rr : NS (Ratboy.Cpu.push_rr c) := by unfold Ratboy.Cpu.push_rr; ns h
  have alu_imm : NS (Ratboy.Cpu.alu_imm c d) := by unfold Ratboy.Cpu.alu_imm; ns h
  have rst : NS (Ratboy.Cpu.rst c) := by unfold Ratboy.Cpu.rst; ns h
  unfold Ratboy.Cpu.exec_ctl
  split
  · unfold Ratboy.Cpu.row0; split
    · exact high_imm _
    · exact high_imm _
    · exact add_sp
    · exact load_hl_sp
    · exact ret_cond
  · unfold Ratboy.Cpu.row1; split
    · exact ret _
    · exact ret _
    · intro e; cases e
    · split
      · exact h
      · intro e; cases e
    · exact pop_rr
  · unfold Ratboy.Cpu.row2; split
    · exact high_c _
    · exact high_c _
    · exact absolute _
    · exact absolute _
    · exact jump _
  · unfold Ratboy.Cpu.row3; split
    · exact jump _
    · exact ns_cb c d h
    · intro e; cases e
    · intro e; cases e
    · exact lock
  · unfold Ratboy.Cpu.call_cond; split
    · exact lock
    · exact call _
  · unfold Ratboy.Cpu.row5; split
    · exact push_rr
    · split
      · exact call _
      · exact lock
  · exact alu_imm
  · exact rst

theorem ns_int_begin (c : Cpu) : NS (Ratboy.Cpu.int_begin c) := by intro e; cases e

theorem ns_exec (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq) (hop : c.opcode ≠ 0x10) (h : NS c)
    (hagain : ∀ x : Cpu, (NS x) → NS (again x)) : NS (Ratboy.Cpu.exec_with again c d irq) := by
  unfold Ratboy.Cpu.exec_with
  split
  · exact ns_low c d irq hop h
  · unfold Ratboy.Cpu.exec_load
    dsimp only
    split
    · unfold Ratboy.Cpu.halt Ratboy.Cpu.halt_hw
      split
      · ns h
      split
      · exact h
      split
      · intro e; cases e
      split
      · exact ns_int_begin _
      · exact hagain _ h
    · ns h
  · unfold Ratboy.Cpu.exec_arith; ns h
  · exact ns_ctl c d h

/-- A fetch starts an instruction at step 0, where nothing stops the CPU. -/
theorem ns_start (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq) (h0 : c.step = 0) (h : NS c)
    (hagain : ∀ x : Cpu, (NS x) → NS (again x)) : NS (Ratboy.Cpu.exec_with again c d irq) := by
  by_cases hop : c.opcode = 0x10
  · unfold Ratboy.Cpu.exec_with Ratboy.Cpu.exec_low Ratboy.Cpu.row0_low Ratboy.Cpu.stop
    rw [hop]
    show NS (if (c.step == 0) = true then Ratboy.Cpu.idle c else _)
    rw [if_pos (by rw [h0]; rfl)]
    exact h
  · exact ns_exec again c d irq hop h hagain

theorem ns_fetch (again : Cpu → Cpu) (c : Cpu) (d : UInt8) (irq : Irq)
    (hagain : ∀ x : Cpu, (NS x) → NS (again x)) : NS (Ratboy.Cpu.fetch_with again c d irq) := by
  unfold Ratboy.Cpu.fetch_with
  split
  · exact ns_int_begin _
  · exact ns_start again _ d irq rfl (by intro e; cases e) hagain

/-- Every CPU step but STOP keeps the CPU out of STOP mode; in a fetch whatever the old opcode. -/
theorem clock_ns (c : Cpu) (d : UInt8) (irq : Irq) (hop : c.phase ≠ .fetch → c.phase ≠ .interrupt → c.opcode ≠ 0x10)
    (h : NS c) : NS (Ratboy.Cpu.clock c d irq) := by
  have inner : ∀ x : Cpu, (NS x) → NS (Ratboy.Cpu.fetch_inner x d irq) :=
    fun x _ => ns_fetch _ x d irq (fun _ hx => hx)
  unfold Ratboy.Cpu.clock
  split
  · exact ns_fetch _ c d irq inner
  · rename_i e
    exact ns_exec _ c d irq (hop (by rw [e]; intro x; cases x) (by rw [e]; intro x; cases x)) h inner
  · unfold Ratboy.Cpu.int_step Ratboy.Cpu.acknowledge; ns h
  · unfold Ratboy.Cpu.halted_done; ns h
  · exact h
  · exact h

end Stops

end Ratboy.Quick.CaseQCycle
