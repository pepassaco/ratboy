/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Alu
import RatboyModel.Cpu.KernelRfl
import RatboyModel.Spec.Alu
/-! The model's ALU is the specification's (`crates/cpu/specs/Alu.antt`, exported to
`RatboyModel.Spec.Alu`), which `crates/cpu/src/alu.rt` states in its `ensures` clauses.
So each theorem here relates the model to the implementation. -/

namespace Ratboy.Cpu

open RatboyModel
open RatboyModel.Prelude

theorem flags_eq (z n h c : Bool) : (flags z n h c).toNat = Spec.Alu.flags z n h c := by
  cases z <;> cases n <;> cases h <;> cases c <;> kernel_rfl

private theorem beq_zero (x : UInt8) : (x == 0) = Nat.beq x.toNat 0 := by
  rw [Bool.eq_iff_iff]
  simp [← UInt8.toNat_inj]

theorem carry_in_eq (cpu : Cpu) : (carry_in cpu).toNat = Spec.Alu.carry_in cpu.f.toNat := by
  have e : (cpu.f &&& FLAG_C != 0) = Spec.Alu.flag_c cpu.f.toNat := by
    rw [Bool.eq_iff_iff]
    simp [Spec.Alu.flag_c, FLAG_C, ← UInt8.toNat_inj, ← Bool.not_eq_true]
    rfl
  show _ = (match Spec.Alu.flag_c cpu.f.toNat with | true => 1 | false => 0)
  unfold carry_in
  rw [← e]
  cases (cpu.f &&& FLAG_C != 0) <;> rfl

private theorem and15 (x : UInt8) : (x &&& 0x0F).toNat = Nat.land x.toNat 15 := by
  rw [UInt8.toNat_and]; rfl

private theorem and15_le (n : Nat) : Nat.land n 15 ≤ 15 := Nat.and_le_right

/-- ADD and ADC: A is the sum modulo 256; Z, H (carry out of bit 3) and C (carry out of bit 7)
as the specification computes them. -/
theorem add_eq (cpu : Cpu) (v carry : UInt8) (hc : carry.toNat < 2) :
    (add cpu v carry).a.toNat = Spec.Alu.add_a cpu.a.toNat v.toNat carry.toNat ∧
    (add cpu v carry).f.toNat = Spec.Alu.add_f cpu.a.toNat v.toNat carry.toNat := by
  have ha := cpu.a.toNat_lt
  have hv := v.toNat_lt
  have hs : (cpu.a.toUInt16 + v.toUInt16 + carry.toUInt16).toNat =
      cpu.a.toNat + v.toNat + carry.toNat := by
    simp only [UInt16.toNat_add, UInt8.toNat_toUInt16]; omega
  have hr : ((cpu.a.toUInt16 + v.toUInt16 + carry.toUInt16).toUInt8).toNat =
      Spec.Alu.add_a cpu.a.toNat v.toNat carry.toNat := by
    rw [UInt16.toNat_toUInt8, hs]; rfl
  refine ⟨hr, ?_⟩
  show (flags _ false _ _).toNat = _
  rw [flags_eq]
  unfold Spec.Alu.add_f
  congr 1
  · rw [beq_zero, hr]
  · rw [Bool.eq_iff_iff]
    have h1 := and15_le cpu.a.toNat
    have h2 := and15_le v.toNat
    have hh : ((cpu.a &&& 0x0F) + (v &&& 0x0F) + carry).toNat =
        Nat.land cpu.a.toNat 15 + Nat.land v.toNat 15 + carry.toNat := by
      simp only [UInt8.toNat_add, and15]; omega
    simp [UInt8.lt_iff_toNat_lt, hh]
  · rw [Bool.eq_iff_iff]
    simp [UInt16.lt_iff_toNat_lt, hs]

/-- SUB, SBC and CP: the difference modulo 256, with H and C the borrows. -/
theorem sub_eq (cpu : Cpu) (v carry : UInt8) (hc : carry.toNat < 2) :
    (sub cpu v carry).2.toNat = Spec.Alu.sub_a cpu.a.toNat v.toNat carry.toNat ∧
    (sub cpu v carry).1.f.toNat = Spec.Alu.sub_f cpu.a.toNat v.toNat carry.toNat := by
  have ha := cpu.a.toNat_lt
  have hv := v.toNat_lt
  have hr : (cpu.a - v - carry).toNat = Spec.Alu.sub_a cpu.a.toNat v.toNat carry.toNat := by
    simp only [UInt8.toNat_sub, Spec.Alu.sub_a]; omega
  refine ⟨hr, ?_⟩
  show (flags _ true _ _).toNat = _
  rw [flags_eq]
  unfold Spec.Alu.sub_f
  congr 1
  · rw [beq_zero, hr]
  · rw [Bool.eq_iff_iff]
    have h1 := and15_le cpu.a.toNat
    have h2 := and15_le v.toNat
    have hl : ((cpu.a &&& 0x0F).toUInt16).toNat = Nat.land cpu.a.toNat 15 := by
      rw [UInt8.toNat_toUInt16, and15]
    have hh : ((v &&& 0x0F).toUInt16 + carry.toUInt16).toNat =
        Nat.land v.toNat 15 + carry.toNat := by
      simp only [UInt16.toNat_add, UInt8.toNat_toUInt16, and15]; omega
    rw [decide_eq_true_eq, UInt16.lt_iff_toNat_lt, hl, hh, Nat.blt_eq]
  · rw [Bool.eq_iff_iff]
    have hh : (v.toUInt16 + carry.toUInt16).toNat = v.toNat + carry.toNat := by
      simp only [UInt16.toNat_add, UInt8.toNat_toUInt16]; omega
    simp [UInt16.lt_iff_toNat_lt, hh]

theorem inc_eq (cpu : Cpu) (v : UInt8) :
    (inc cpu v).2.toNat = Spec.Alu.inc_value v.toNat ∧
    (inc cpu v).1.f.toNat = Spec.Alu.inc_f cpu.f.toNat v.toNat := by
  have hv := v.toNat_lt
  have hr : (v + 1).toNat = Spec.Alu.inc_value v.toNat := by
    simp [UInt8.toNat_add, Spec.Alu.inc_value]
  refine ⟨hr, ?_⟩
  show (flags _ false _ _).toNat = _
  rw [flags_eq]
  unfold Spec.Alu.inc_f
  congr 1
  · rw [beq_zero, hr]
  · rw [Bool.eq_iff_iff]
    simp [← UInt8.toNat_inj, ← and15]
  · rw [Bool.eq_iff_iff]
    simp [Spec.Alu.flag_c, FLAG_C, ← UInt8.toNat_inj, ← Bool.not_eq_true]
    rfl

theorem dec_eq (cpu : Cpu) (v : UInt8) :
    (dec cpu v).2.toNat = Spec.Alu.dec_value v.toNat ∧
    (dec cpu v).1.f.toNat = Spec.Alu.dec_f cpu.f.toNat v.toNat := by
  have hv := v.toNat_lt
  have hr : (v - 1).toNat = Spec.Alu.dec_value v.toNat := by
    simp only [UInt8.toNat_sub, Spec.Alu.dec_value, UInt8.toNat_one]; omega
  refine ⟨hr, ?_⟩
  show (flags _ true _ _).toNat = _
  rw [flags_eq]
  unfold Spec.Alu.dec_f
  congr 1
  · rw [beq_zero, hr]
  · rw [Bool.eq_iff_iff]
    simp [← UInt8.toNat_inj, ← and15]
  · rw [Bool.eq_iff_iff]
    simp [Spec.Alu.flag_c, FLAG_C, ← UInt8.toNat_inj, ← Bool.not_eq_true]
    rfl

set_option maxRecDepth 2000 in
theorem signed_eq : ∀ e < 256, (signed (UInt8.ofNat e)).toNat = Spec.Alu.signed e := by
  intro e he
  iterate 256
    cases e with
    | zero => kernel_rfl
    | succ e => ?_
  omega

end Ratboy.Cpu
