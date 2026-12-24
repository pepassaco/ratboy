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

namespace Ratboy.Cpu

open RatboyModel
open RatboyModel.Prelude

theorem flag_z_eq (f : UInt8) : (f &&& FLAG_Z != 0) = Spec.Alu.flag_z f.toNat := by
  rw [Bool.eq_iff_iff]
  simp [Spec.Alu.flag_z, FLAG_Z, ← UInt8.toNat_inj, ← Bool.not_eq_true]
  rfl

theorem flag_n_eq (f : UInt8) : (f &&& FLAG_N != 0) = Spec.Alu.flag_n f.toNat := by
  rw [Bool.eq_iff_iff]
  simp [Spec.Alu.flag_n, FLAG_N, ← UInt8.toNat_inj, ← Bool.not_eq_true]
  rfl

theorem flag_h_eq (f : UInt8) : (f &&& FLAG_H != 0) = Spec.Alu.flag_h f.toNat := by
  rw [Bool.eq_iff_iff]
  simp [Spec.Alu.flag_h, FLAG_H, ← UInt8.toNat_inj, ← Bool.not_eq_true]
  rfl

theorem flag_c_eq (f : UInt8) : (f &&& FLAG_C != 0) = Spec.Alu.flag_c f.toNat := by
  rw [Bool.eq_iff_iff]
  simp [Spec.Alu.flag_c, FLAG_C, ← UInt8.toNat_inj, ← Bool.not_eq_true]
  rfl

theorem pair_eq (hi lo : UInt8) : (pair hi lo).toNat = Spec.Alu.pair hi.toNat lo.toNat := by
  have h := hi.toNat_lt
  have e : (hi.toUInt16 <<< 8).toNat = hi.toNat * 256 := by
    simp [UInt16.toNat_shiftLeft, Nat.shiftLeft_eq]; omega
  show (hi.toUInt16 <<< 8 ||| lo.toUInt16).toNat = Nat.lor (hi.toNat * 256) lo.toNat
  rw [UInt16.toNat_or, e, UInt8.toNat_toUInt16]; rfl

/-- ADD HL,rr. -/
theorem add_hl_eq (cpu : Cpu) (v : UInt16) :
    let x := Spec.Alu.pair cpu.h.toNat cpu.l.toNat
    (add_hl_alu cpu v).h.toNat = Spec.Alu.add_hl_value x v.toNat / 256 ∧
    (add_hl_alu cpu v).l.toNat = Spec.Alu.add_hl_value x v.toNat % 256 ∧
    (add_hl_alu cpu v).f.toNat = Spec.Alu.add_hl_f cpu.f.toNat x v.toNat := by
  intro x
  have hx : (hl cpu).toNat = x := pair_eq cpu.h cpu.l
  have hxl : x < 65536 := hx ▸ (hl cpu).toNat_lt
  have hv := v.toNat_lt
  have hr : (hl cpu + v).toNat = Spec.Alu.add_hl_value x v.toNat := by
    rw [UInt16.toNat_add, hx]; rfl
  have hr' : Spec.Alu.add_hl_value x v.toNat < 65536 := by
    show (x + v.toNat) % 65536 < 65536
    omega
  refine ⟨?_, ?_, ?_⟩
  · show (hi8 (hl cpu + v)).toNat = _
    simp [hi8, UInt16.toNat_shiftRight, hr, Nat.shiftRight_eq_div_pow]
    rw [show Spec.Alu.add_hl_value x v.toNat = (x + v.toNat) % 65536 from rfl] at hr' ⊢
    omega
  · show (lo8 (hl cpu + v)).toNat = _
    simp only [lo8, UInt16.toNat_toUInt8, hr]
  · show (flags _ false _ _).toNat = _
    rw [flags_eq]
    unfold Spec.Alu.add_hl_f
    congr 1
    · exact flag_z_eq cpu.f
    · rw [Bool.eq_iff_iff]
      have h12 : ∀ y : UInt16, (y &&& 0x0FFF).toNat = Nat.land y.toNat 4095 := by
        intro y; rw [UInt16.toNat_and]; rfl
      have b1 : Nat.land x 4095 ≤ 4095 := Nat.and_le_right
      have b2 : Nat.land v.toNat 4095 ≤ 4095 := Nat.and_le_right
      have hh : ((hl cpu &&& 0x0FFF) + (v &&& 0x0FFF)).toNat =
          Nat.land x 4095 + Nat.land v.toNat 4095 := by
        rw [UInt16.toNat_add, h12, h12, hx]; omega
      rw [decide_eq_true_eq, gt_iff_lt, UInt16.lt_iff_toNat_lt, hh, Nat.blt_eq]; rfl
    · rw [Bool.eq_iff_iff]
      have hh : ((hl cpu).toUInt32 + v.toUInt32).toNat = x + v.toNat := by
        rw [UInt32.toNat_add, UInt16.toNat_toUInt32, UInt16.toNat_toUInt32, hx]; omega
      rw [decide_eq_true_eq, gt_iff_lt, UInt32.lt_iff_toNat_lt, hh, Nat.blt_eq]; rfl

/-- ADD SP,e and LD HL,SP+e. -/
theorem sp_offset_eq (cpu : Cpu) (e : UInt8) :
    (sp_offset cpu e).2.toNat = Spec.Alu.sp_offset_value cpu.sp.toNat e.toNat ∧
    (sp_offset cpu e).1.f.toNat = Spec.Alu.sp_offset_f cpu.sp.toNat e.toNat := by
  have he := e.toNat_lt
  have hsp := cpu.sp.toNat_lt
  have hs : (signed e).toNat = Spec.Alu.signed e.toNat := by
    have h := signed_eq e.toNat he
    rwa [UInt8.ofNat_toNat] at h
  have hlo : (lo8 cpu.sp).toNat = cpu.sp.toNat % 256 := by simp [lo8]
  refine ⟨?_, ?_⟩
  · show (cpu.sp + signed e).toNat = _
    rw [UInt16.toNat_add, hs]; rfl
  · show (flags false false _ _).toNat = _
    rw [flags_eq]
    unfold Spec.Alu.sp_offset_f
    congr 1
    · rw [Bool.eq_iff_iff]
      have b1 : Nat.land (cpu.sp.toNat % 256) 15 ≤ 15 := Nat.and_le_right
      have b2 : Nat.land e.toNat 15 ≤ 15 := Nat.and_le_right
      have hh : ((lo8 cpu.sp &&& 0x0F) + (e &&& 0x0F)).toNat =
          Nat.land (cpu.sp.toNat % 256) 15 + Nat.land e.toNat 15 := by
        have a15 : ∀ y : UInt8, (y &&& 0x0F).toNat = Nat.land y.toNat 15 := by
          intro y; rw [UInt8.toNat_and]; rfl
        rw [UInt8.toNat_add, a15, a15, hlo]; omega
      rw [decide_eq_true_eq, gt_iff_lt, UInt8.lt_iff_toNat_lt, hh, Nat.blt_eq]; rfl
    · rw [Bool.eq_iff_iff]
      have hh : ((lo8 cpu.sp).toUInt16 + e.toUInt16).toNat = cpu.sp.toNat % 256 + e.toNat := by
        rw [UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16, hlo]; omega
      rw [decide_eq_true_eq, gt_iff_lt, UInt16.lt_iff_toNat_lt, hh, Nat.blt_eq]; rfl

private theorem gt_99 (a : UInt8) : decide (a > 0x99) = Nat.blt 153 a.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
  exact UInt8.lt_iff_toNat_lt

private theorem gt_9 (a : UInt8) : decide (a &&& 0x0F > 0x09) = Nat.blt 9 (Nat.land a.toNat 15) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
  show (0x09 : UInt8) < a &&& 0x0F ↔ _
  rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_and]; rfl

theorem daa_a_eq (cpu : Cpu) : (daa_a cpu).toNat = Spec.Alu.daa_a cpu.f.toNat cpu.a.toNat := by
  have ha := cpu.a.toNat_lt
  unfold daa_a Spec.Alu.daa_a Spec.Alu.daa_sub_high Spec.Alu.daa_add_high
  simp only [flag_n_eq, flag_h_eq, flag_c_eq, gt_99, gt_9]
  cases Spec.Alu.flag_n cpu.f.toNat <;> cases Spec.Alu.flag_h cpu.f.toNat <;>
    cases Spec.Alu.flag_c cpu.f.toNat <;> cases Nat.blt 153 cpu.a.toNat <;>
    cases Nat.blt 9 (Nat.land cpu.a.toNat 15) <;>
    simp [UInt8.toNat_add, UInt8.toNat_sub] <;> omega

/-- DAA. -/
theorem daa_eq (cpu : Cpu) :
    (daa cpu).a.toNat = Spec.Alu.daa_a cpu.f.toNat cpu.a.toNat ∧
    (daa cpu).f.toNat = Spec.Alu.daa_f cpu.f.toNat cpu.a.toNat := by
  refine ⟨daa_a_eq cpu, ?_⟩
  show (flags _ _ false _).toNat = _
  rw [flags_eq]
  unfold Spec.Alu.daa_f
  congr 1
  · rw [beq_zero, daa_a_eq]
  · exact flag_n_eq cpu.f
  · unfold daa_c Spec.Alu.daa_c
    simp only [flag_n_eq, flag_c_eq, gt_99]
    cases Spec.Alu.flag_n cpu.f.toNat <;> rfl

/-- BIT n. -/
theorem bit_eq (cpu : Cpu) (n v : UInt8) :
    (bit cpu n v).f.toNat = Spec.Alu.bit_f cpu.f.toNat n.toNat v.toNat := by
  have hk : Nat.land n.toNat 7 ≤ 7 := Nat.and_le_right
  have e : (v &&& ((1 : UInt8) <<< (n &&& 7))).toNat =
      Nat.land v.toNat (2 ^ Nat.land n.toNat 7) := by
    have h7 : (n &&& 7).toNat = Nat.land n.toNat 7 := by rw [UInt8.toNat_and]; rfl
    have hp : 2 ^ Nat.land n.toNat 7 < 256 :=
      Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hk) (by decide)
    have hs : ((1 : UInt8) <<< (n &&& 7)).toNat = 2 ^ Nat.land n.toNat 7 := by
      rw [UInt8.toNat_shiftLeft, h7, Nat.mod_eq_of_lt (by omega : Nat.land n.toNat 7 < 8),
        UInt8.toNat_one, Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt hp]
    rw [UInt8.toNat_and, hs]; rfl
  show (flags _ false true _).toNat = _
  rw [flags_eq]
  unfold Spec.Alu.bit_f
  congr 1
  · rw [beq_zero, e]
  · exact flag_c_eq cpu.f

/-- The CB shift field. -/
theorem shift_eq (cpu : Cpu) (op v : UInt8) :
    let k := Nat.land op.toNat 7
    let c := Spec.Alu.carry_in cpu.f.toNat
    (shift cpu op v).2.toNat = Spec.Alu.shift_value k v.toNat c ∧
    (shift cpu op v).1.f.toNat = Spec.Alu.shift_f k v.toNat c := by
  intro k c
  have hv := v.toNat_lt
  have hk : k < 8 := Nat.lt_succ_of_le Nat.and_le_right
  have h7 : (op &&& 7).toNat = k := by rw [UInt8.toNat_and]; rfl
  have hc : (carry_in cpu).toNat = c := carry_in_eq cpu
  have hc2 : c < 2 := by
    show Spec.Alu.carry_in cpu.f.toNat < 2
    dsimp only [Spec.Alu.carry_in]
    cases Spec.Alu.flag_c cpu.f.toNat <;> decide
  have top : (v &&& 0x80 != 0) = Bool.not (Nat.beq (Nat.land v.toNat 128) 0) := by
    rw [show (v &&& 0x80 != 0) = !(v &&& 0x80 == 0) from rfl, beq_zero, UInt8.toNat_and]; rfl
  have bottom : (v &&& 0x01 != 0) = Bool.not (Nat.beq (Nat.land v.toNat 1) 0) := by
    rw [show (v &&& 0x01 != 0) = !(v &&& 0x01 == 0) from rfl, beq_zero, UInt8.toNat_and]; rfl
  have value : (shift cpu op v).2.toNat = Spec.Alu.shift_value k v.toNat c := by
    unfold shift Spec.Alu.shift_value
    simp only [h7]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> simp only [h] <;>
      simp [UInt8.toNat_or, UInt8.toNat_shiftLeft, UInt8.toNat_shiftRight, UInt8.toNat_and,
        Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, hc] <;> rfl
  refine ⟨value, ?_⟩
  have f : (shift cpu op v).1.f =
      flags ((shift cpu op v).2 == 0) false false
        (if k = 6 then false else if k = 0 ∨ k = 2 ∨ k = 4 then v &&& 0x80 != 0
          else v &&& 0x01 != 0) := by
    unfold shift
    simp only [h7]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> simp [h]
  rw [f, flags_eq]
  unfold Spec.Alu.shift_f Spec.Alu.shift_carry
  congr 1
  · rw [beq_zero, value]
  · have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases this with h | h | h | h | h | h | h | h <;> rw [h] <;> first | exact top | exact bottom | rfl

end Ratboy.Cpu
