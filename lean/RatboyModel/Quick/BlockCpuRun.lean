/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! The CPU **inside** an instruction the block executor accepts: the opcode latch is the opcode,
and no address on the increment/decrement unit is in OAM's page when the registers are not near
it. The predicates and the tactics of the per-opcode proofs (`BlockCpu0`-`3`, `BlockCpuCb0`-`3`). -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

variable {M : Type}

/-- `v` is outside `[0xFDFD, 0xFF02)` (`near_oam` is false). -/
def Far (v : UInt16) : Prop := v.toNat < 0xFDFD ∨ 0xFF02 ≤ v.toNat

/-- `v` is outside OAM's page `0xFE00..0xFEFF`. -/
def Out (v : UInt16) : Prop := v.toNat < 0xFE00 ∨ 0xFEFF < v.toNat

/-- The registers of `x`, the CPU right after the fetch, are far from OAM. -/
def FarRegs (x : Cpu) : Prop :=
  Far (x.pc - 1) ∧ Far x.sp ∧ Far (pair x.b x.c) ∧ Far (pair x.d x.e) ∧ Far (pair x.h x.l)

def Good (F : Prop) (op : UInt8) (y : Cpu) : Prop :=
  y.opcode = op ∧ (F → ∀ z, y.idu_addr = some z → Out z)

/-- `Q` holds after each of the first `n - 1` of the next `n` M-cycles. -/
def Trace (Q : Cpu → Prop) (B : Bus M) (v : Bool) (irqs : Nat → Irq) : Nat → Cpu × M → Prop
  | 0, _ => True
  | n + 1, x => match busStep B v (irqs 0) x with
    | some y => n = 0 ∨ (Q y.1 ∧ Trace Q B v (fun k => irqs (k + 1)) n y)
    | none => True

/-- `Trace` from the state `y` the fetch leaves, for an instruction of `n` M-cycles. -/
def Inside (Q : Cpu → Prop) (B : Bus M) (v : Bool) (irqs : Nat → Irq) (s : M) (y : Cpu) (n : Nat) :
    Prop :=
  n - 1 = 0 ∨ (Q y ∧ Trace Q B v (fun k => irqs (k + 1)) (n - 1) (y, s))

def GoalIn (op : UInt8) : Prop :=
  ∀ (M : Type) (B : Bus M) (v : Bool) (irqs : Nat → Irq) (s : M) (x : Cpu) (a : UInt16) (d : UInt8)
    (c' : Cpu) (p : Plan),
    dispatch ⟨B.rd s⟩ { x with opcode := op } { vram := v } op = (c', p, true) →
    Inside (Good (FarRegs x) op) B v irqs s
      (exec_with (fun c => fetch_inner c d (irqs 0)) (started x a op) d (irqs 0)) p.n

def GoalInCb (cb : UInt8) : Prop :=
  ∀ (M : Type) (B : Bus M) (v : Bool) (irqs : Nat → Irq) (s : M) (x : Cpu) (a : UInt16) (d : UInt8)
    (c' : Cpu) (p : Plan), B.rd s x.pc = some cb →
    dispatch ⟨B.rd s⟩ { x with opcode := 0xCB } { vram := v } 0xCB = (c', p, true) →
    Inside (Good (FarRegs x) 0xCB) B v irqs s
      (exec_with (fun c => fetch_inner c d (irqs 0)) (started x a 0xCB) d (irqs 0)) p.n

theorem out_add (v k : UInt16) (h : Far v) (hk : k.toNat ≤ 2 ∨ 0xFFFE ≤ k.toNat) : Out (v + k) := by
  unfold Far at h; unfold Out
  have hv : v.toNat < 65536 := v.toBitVec.isLt
  have hk' : k.toNat < 65536 := k.toBitVec.isLt
  rw [UInt16.toNat_add]
  omega

theorem out0 {v : UInt16} (h : Far v) : Out v := by
  unfold Far at h; unfold Out; omega
theorem out1 {v : UInt16} (h : Far v) : Out (v + 1) := out_add v 1 h (Or.inl (by decide))
theorem out2 {v : UInt16} (h : Far v) : Out (v + 2) := out_add v 2 h (Or.inl (by decide))
theorem outm1 {v : UInt16} (h : Far v) : Out (v - 1) := by
  have e : v - 1 = v + 0xFFFF := by
    apply UInt16.toBitVec_inj.mp
    simp only [UInt16.toBitVec_sub, UInt16.toBitVec_add, UInt16.toBitVec_ofNat]
    bv_omega
  rw [e]; exact out_add v _ h (Or.inr (by decide))
theorem outm2 {v : UInt16} (h : Far v) : Out (v - 2) := by
  have e : v - 2 = v + 0xFFFE := by
    apply UInt16.toBitVec_inj.mp
    simp only [UInt16.toBitVec_sub, UInt16.toBitVec_add, UInt16.toBitVec_ofNat]
    bv_omega
  rw [e]; exact out_add v _ h (Or.inr (by decide))

theorem pc0 {v : UInt16} (h : Far (v - 1)) : Out v := by
  have := out1 h; rwa [UInt16.sub_add_cancel] at this
theorem pc1 {v : UInt16} (h : Far (v - 1)) : Out (v + 1) := by
  have := out2 h
  rw [← add_one_one, UInt16.sub_add_cancel] at this; exact this

/-- The CPU's side: run the M-cycles and check each state. -/
scoped macro "inside_side" : tactic => `(tactic| (
  simp [Inside, Trace, Good, started, busStep, add_write,
    finish, Cpu.clock, Cpu.exec, fetch_done, exec_with0, exec_with1, exec_with2, exec_with3, exec_low, exec_load, exec_arith,
    exec_ctl0, exec_ctl1, exec_ctl2, exec_ctl3, exec_ctl4, exec_ctl5, exec_ctl6, exec_ctl7,
    row0_low, store_sp, jr, stop, load_rr, Cpu.add_hl, load_indirect, inc_rr, Cpu.inc_dec,
    load_imm, Cpu.row0, ret_cond, high_imm, add_sp, load_hl_sp, Cpu.row1, ret, pop_rr, Cpu.row2,
    high_c, absolute, Cpu.jump, Cpu.row3, exec_cb, Cpu.call, call_cond, row5, push_rr, alu_imm,
    rst, lock, read_imm, Cpu.read, Cpu.write, idle, Cpu.pop, push, wz, hi8, lo8, wait,
    u8And, u8Shr, UInt8.reduceToNat, daa_a, daa_c, u8land, u8shr, pair_eq, get_rr_eq, set_rr_eq, get_r_eq, set_r_eq, cond_eq,
    flags_eq, signed_eq, add_hl_eq, sp_offset_eq, shift_eq, inc_dec_eq, arith_eq, daa_eq,
    FZ_eq, FN_eq, FH_eq, FC_eq, sub_one_one, add_one_one, accumulator, Cpu.accumulator, Cpu.arith, Cpu.add, Cpu.sub,
    set_a, logic, carry_in, Cpu.shift, Cpu.step_value, Cpu.inc, Cpu.dec, Cpu.daa, Cpu.sp_offset,
    add_hl_alu, apply, apply_cb, Cpu.bit, or_nh, hl, beq_iff_eq, bne_iff_ne, Cpu.get_r, Cpu.set_r, Cpu.get_rr, Cpu.set_rr, Cpu.condition, *]))

/-- What `inside_side` leaves: `Out` of a register plus or minus at most two. -/
scoped macro "far_side" : tactic => `(tactic| (
  repeat' (first | intro _ | apply And.intro)
  all_goals (rename_i hF; obtain ⟨f1, f2, f3, f4, f5⟩ := hF)
  all_goals first
    | exact pc0 f1 | exact pc1 f1
    | exact out0 f2 | exact out1 f2 | exact out2 f2 | exact outm1 f2 | exact outm2 f2
    | exact out0 f3 | exact out0 f4 | exact out0 f5
    | exact out1 f3 | exact out1 f4 | exact out1 f5))

scoped macro "in_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hex
  block_side hex
  all_goals inside_side
  all_goals far_side))

scoped macro "cbin_op" : tactic => `(tactic| (
  intro M B v irqs s x a d c' p hr hex
  simp only [dispatch, u8Shr, UInt8.reduceToNat, high, u8And, high3, prefixed, imm, with_rd, hr] at hex
  block_side hex
  all_goals (try (rename_i h; simp [bne] at h))
  all_goals inside_side
  all_goals far_side))

end Ratboy.Quick.Block
