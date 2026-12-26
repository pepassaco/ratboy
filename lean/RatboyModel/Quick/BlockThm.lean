/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockEq0
import RatboyModel.Quick.BlockEq1
import RatboyModel.Quick.BlockEq2
import RatboyModel.Quick.BlockEq3
import RatboyModel.Quick.BlockCb0
import RatboyModel.Quick.BlockCb1
import RatboyModel.Quick.BlockCb2
import RatboyModel.Quick.BlockCb3
/-! **One block step of `crates/quick` is that many M-cycles of `Cpu::clock`** over plain memory,
for every instruction the block executor accepts. -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

opcode_table cb_table "cb" : GoalCb

theorem goal_cb (cb : UInt8) : GoalCb cb := by
  have h := cb_table cb.toNat cb.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

theorem opCB : Goal 0xCB := by
  intro M B v irqs s x a d c' p hex
  cases hr : B.rd s x.pc with
  | none =>
    have : (dispatch ⟨B.rd s⟩ { x with opcode := 0xCB } { vram := v } 0xCB).2.2 = false := by
      simp (config := {decide := true}) only [dispatch, u8Shr, UInt8.reduceToNat, high, u8And,
        high3, prefixed, imm, with_rd, hr, ↓reduceIte]
    rw [hex] at this
    exact Bool.noConfusion this
  | some cb => exact goal_cb cb M B v irqs s x a d c' p hr hex

opcode_table op_table "op" : Goal

theorem goal_all (op : UInt8) : Goal op := by
  have h := op_table op.toNat op.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

/-- **The block executor is the CPU.** From an instruction boundary `c` (about to fetch at PC, no
HALT bug, no interrupt to dispatch), if `exec` accepts the instruction, then running the CPU
M-cycle by M-cycle over the same plain memory for `p.n` M-cycles (whatever the interrupt lines
do after the fetch) makes exactly the plain accesses, stays inside the instruction until the last,
and ends in the CPU and memory `block::run` leaves. -/
theorem block_eq {M : Type} (B : Bus M) (v : Bool) (irqs : Nat → Irq) (s : M) (c c' : Cpu)
    (p : Plan) (op : UInt8) (hhb : c.halt_bug = false)
    (hirq : ¬(c.ime = true ∧ ((irqs 0).pending &&& 0x1F != 0) = true))
    (hop : B.rd s c.pc = some op) (hex : exec ⟨B.rd s⟩ c { vram := v } op = (c', p, true)) :
    0 < p.n ∧
      busRun B v irqs p.n (finalize c, s) = some (finalize c', apply_writes B s p.writes) := by
  have parts : ∀ r : R, (r.1, r.2.1, r.2.2 && decide (r.2.1.n > 0)) = (c', p, true) →
      r = (c', p, true) ∧ 0 < p.n := by
    intro r h
    obtain ⟨x, y, z⟩ := r
    simp only [Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h1 h2 h3
    exact ⟨rfl, h4⟩
  obtain ⟨hd, hn⟩ := parts (dispatch ⟨B.rd s⟩ (fetched c op) { vram := v } op) hex
  have hop' : ({ fetched c op with opcode := op } : Cpu) = fetched c op := rfl
  have g := goal_all op M B v irqs s (fetched c op) c.pc op c' p (by rw [hop']; exact hd)
  have first : Cpu.clock (finalize c) op (irqs 0) =
      exec_with (fun x => fetch_inner x op (irqs 0)) (started (fetched c op) c.pc op) op (irqs 0) := by
    have nodisp : ¬((finalize c).ime && (irqs 0).pending &&& 0x1F != 0) = true := by
      rw [Bool.and_eq_true]; exact hirq
    have st : start_instr (finalize c) op = started (fetched c op) c.pc op := by
      unfold start_instr started fetched finalize
      cases h : c.ime_scheduled <;> simp [hhb, h]
    show fetch_done (finalize c) op (irqs 0) = _
    unfold fetch_done fetch_with
    rw [if_neg nodisp, st]
  refine ⟨hn, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, p.n = m + 1 := ⟨p.n - 1, by omega⟩
  have step : busStep B v (irqs 0) (finalize c, s) = some (Cpu.clock (finalize c) op (irqs 0), s) := by
    unfold busStep
    show (match B.rd s c.pc with
      | some d => some (Cpu.clock (finalize c) d (irqs 0), s)
      | none => none) = _
    rw [hop]
  unfold Tail at g
  rw [hm, Nat.add_sub_cancel, ← first] at g
  rw [hm]
  show (match busStep B v (irqs 0) (finalize c, s) with
    | some y => if m = 0 || y.1.phase == Phase.exec then busRun B v (fun k => irqs (k + 1)) m y else none
    | none => none) = _
  rw [step]
  exact g

end Ratboy.Quick.Block
