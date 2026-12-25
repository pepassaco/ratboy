/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Block
/-! `block.rt` restates the ALU and register access of `crates/cpu`: here they are equal. -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

theorem pair_eq : pair = Cpu.pair := rfl
theorem get_rr_eq : get_rr = Cpu.get_rr := rfl
theorem set_rr_eq : set_rr = Cpu.set_rr := rfl
theorem get_r_eq : get_r = Cpu.get_r := rfl
theorem set_r_eq : set_r = Cpu.set_r := rfl
theorem cond_eq : cond = Cpu.condition := rfl
theorem flags_eq : flags = Cpu.flags := rfl
theorem signed_eq : signed = Cpu.signed := rfl
theorem add_hl_eq : add_hl = Cpu.add_hl_alu := rfl
theorem sp_offset_eq : sp_offset = Cpu.sp_offset := rfl

theorem shift_eq : shift = Cpu.shift := by
  funext c op v
  rfl

theorem inc_dec_eq (c : Cpu) (v : UInt8) (down : Bool) : inc_dec c v down = Cpu.step_value c v down := by
  cases down <;> rfl

theorem carry_and (c : Cpu) (b : Bool) :
    (if (c.f &&& FC) != 0 && b then (1 : UInt8) else 0) = if b then carry_in c else 0 := by
  cases b <;> simp [carry_in, FC, FLAG_C]

theorem arith_eq (c : Cpu) (op v : UInt8) : arith c op v = Cpu.arith c op v := by
  have h : (op &&& 7).toNat < 8 := by
    have : (op &&& 7).toNat = op.toNat &&& 7 := by simp [UInt8.toNat_and]
    have := Nat.and_le_right (n := op.toNat) (m := 7)
    omega
  have e : ∀ k : UInt8, ((op &&& 7) == k) = decide ((op &&& 7).toNat = k.toNat) := by
    intro k
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, UInt8.toNat_inj]
  have d : (op &&& 7 != 7) = decide ((op &&& 7).toNat ≠ 7) := by
    simp only [bne, e, decide_not]
    rfl
  unfold arith Cpu.arith
  simp only [carry_and, e, d]
  generalize (op &&& 7).toNat = n at h ⊢
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem daa_eq (c : Cpu) : daa c = Cpu.daa c := by
  unfold daa Cpu.daa daa_a daa_c
  simp only [show FN = FLAG_N from rfl, show FH = FLAG_H from rfl, show FC = FLAG_C from rfl,
    flags_eq]
  cases hn : (c.f &&& FLAG_N != 0) <;> cases hc : (c.f &&& FLAG_C != 0) <;>
    cases hh : (c.f &&& FLAG_H != 0) <;> simp

theorem FZ_eq : FZ = FLAG_Z := rfl
theorem FN_eq : FN = FLAG_N := rfl
theorem FH_eq : FH = FLAG_H := rfl
theorem FC_eq : FC = FLAG_C := rfl

theorem or_nh (x : UInt8) : x ||| FLAG_N ||| FLAG_H = x ||| (FLAG_N ||| FLAG_H) :=
  UInt8.or_assoc ..

theorem accumulator_eq (c : Cpu) (op : UInt8) (h : c.opcode = op) :
    finish (accumulator c op) = Cpu.accumulator c := by
  unfold Cpu.accumulator accumulator
  rw [h, daa_eq, shift_eq]
  simp only [FZ_eq, FN_eq, FH_eq, FC_eq, or_nh]
  generalize (op >>> 3 &&& 7).toNat = k
  match k with
  | 0 => simp only []
  | 1 => simp only []
  | 2 => simp only []
  | 3 => simp only []
  | 4 => simp only []
  | 5 => simp only []
  | 6 => simp only []
  | 7 => simp only []
  | k + 8 => simp only []

theorem apply_eq (c : Cpu) (cb v : UInt8) (h : c.cb_opcode = cb) : apply c cb v = apply_cb c v := by
  unfold apply apply_cb Cpu.bit
  rw [h, shift_eq]
  simp only [FC_eq, flags_eq]
  generalize (cb >>> 6).toNat = k
  match k with
  | 0 => simp only []
  | 1 => simp only [UInt8.and_assoc, UInt8.and_self]
  | 2 => simp only []
  | k + 3 => simp only []

end Ratboy.Quick.Block
