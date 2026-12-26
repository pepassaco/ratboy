/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Apu.Link
import RatboyModel.Spec.ApuGsr
/-! What the links need: the exporter's integer operations are Lean's, `apu_wrap32` is `Int32`'s
arithmetic, and the bit tests of the model on the numbers of the specification. -/

namespace Ratboy.Apu

open RatboyModel.Prelude
open RatboyModel.Spec

/-! ## The exporter's integers -/

export Ratboy (intDifference_eq)

export Ratboy (intNegative_eq)

export Ratboy (intNeg_eq)

export Ratboy (intAdd_eq)

export Ratboy (intSub_eq)

theorem parts (a : Int) : a = (intPositivePart a : Int) - (intNegativePart a : Int) :=
  Ratboy.int_parts a

export Ratboy (intEqb_eq)

export Ratboy (intLeb_eq)

export Ratboy (intLtb_eq)

export Ratboy (intModulo_eq)

/-! ## `apu_wrap32` is two's complement -/

theorem signed32_eq (x : Nat) :
    ApuUnits.apu_signed32 x = if x < 2147483648 then (x : Int) else (x : Int) - 4294967296 := by
  unfold ApuUnits.apu_signed32
  by_cases h : x < 2147483648
  · have b : Nat.blt x 2147483648 = true := by rw [Nat.blt_eq]; exact h
    simp only [b]
    rw [if_pos h]
    rfl
  · have b : Nat.blt x 2147483648 = false := by
      rw [Bool.eq_false_iff]; intro c; rw [Nat.blt_eq] at c; exact h c
    simp only [b]
    rw [if_neg h, intDifference_eq]
    rfl

theorem wrap32_eq (n : Int) : ApuUnits.apu_wrap32 n = n.bmod 4294967296 := by
  have m := intModulo_eq n 4294967296 (by decide)
  show ApuUnits.apu_signed32 (intModulo n 4294967296) = _
  rw [signed32_eq, Int.bmod_def, ← m]
  generalize intModulo n 4294967296 = x
  have half : (((4294967296 : Nat) : Int) + 1) / 2 = 2147483648 := by decide
  rw [half]
  by_cases h : x < 2147483648
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]
    rfl

theorem wrap32_add (a b : Int32) : ApuUnits.apu_wrap32 (a.toInt + b.toInt) = (a + b).toInt := by
  rw [wrap32_eq, Int32.toInt_add]

theorem wrap32_sub (a b : Int32) : ApuUnits.apu_wrap32 (a.toInt - b.toInt) = (a - b).toInt := by
  rw [wrap32_eq, Int32.toInt_sub]

theorem wrap32_id (a : Int) (h1 : -2147483648 ≤ a) (h2 : a < 2147483648) :
    ApuUnits.apu_wrap32 a = a := by
  rw [wrap32_eq]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem off_toInt : ApuUnits.apu_off = OFF.toInt := by decide

theorem eqb_off (cd : Int32) : intEqb cd.toInt ApuUnits.apu_off = (cd == OFF) := by
  rw [intEqb_eq, off_toInt]
  by_cases h : cd = OFF
  · rw [beq_off_true h, h]
    exact decide_eq_true rfl
  · rw [beq_off_false h]
    exact decide_eq_false (fun c => h (Int32.toInt_inj.mp c))

theorem bne_off (cd : Int32) : (!intEqb cd.toInt ApuUnits.apu_off) = (cd != OFF) := by
  rw [eqb_off]; rfl

/-! ## Bit tests -/

export Ratboy (and8)
export Ratboy (and16)
export Ratboy (or8)
theorem or16 (x y : UInt16) : (x ||| y).toNat = Nat.lor x.toNat y.toNat := by
  rw [UInt16.toNat_or]; rfl
export Ratboy (xor8)
theorem xor16 (x y : UInt16) : (x ^^^ y).toNat = Nat.xor x.toNat y.toNat := by
  rw [UInt16.toNat_xor]; rfl

export Ratboy (zero8)
export Ratboy (some8)
theorem zero16 (x m : UInt16) : (x &&& m == 0) = Nat.beq (Nat.land x.toNat m.toNat) 0 := by
  rw [Ratboy.beq16, and16]; rfl
theorem some16 (x m : UInt16) : (x &&& m != 0) = !Nat.beq (Nat.land x.toNat m.toNat) 0 := by
  unfold bne; rw [zero16]

/-- An `if` on a `Bool` as the specification's `match`. -/
theorem ite_bool {α : Type} (c : Bool) (a b : α) :
    (if c = true then a else b) = (match c with | true => a | false => b) := by
  cases c <;> rfl

theorem toInt_i32u8 (x : UInt8) : (i32u8 x).toInt = x.toNat := by
  have := x.toNat_lt
  unfold i32u8
  exact Int32.toInt_ofNat_of_lt (by omega)

/-! ## Shifts, truncation and complement without `Classical.choice`

core's lemmas `toInt_sshiftRight`, `signExtend_eq_setWidth_of_le` and `toNat_not` use it. -/

theorem toInt_sshr (x : Int32) (k : Nat) :
    (x.toBitVec.sshiftRight k).toInt = x.toInt / ((2 ^ k : Nat) : Int) := by
  have b := int32_bounds x
  show (BitVec.ofInt 32 (x.toBitVec.toInt >>> k)).toInt = _
  have e : x.toBitVec.toInt = x.toInt := rfl
  rw [BitVec.toInt_ofInt, Int.shiftRight_eq_div_pow, e]
  have p : (0 : Int) < ((2 ^ k : Nat) : Int) := by
    have := Nat.pow_pos (n := k) (show 0 < 2 by omega)
    omega
  have lo : -2147483648 ≤ x.toInt / ((2 ^ k : Nat) : Int) := by
    apply Int.le_ediv_of_mul_le p
    have h : -2147483648 * ((2 ^ k : Nat) : Int) ≤ -2147483648 * 1 :=
      Int.mul_le_mul_of_nonpos_left (by omega) (by omega)
    omega
  have hi : x.toInt / ((2 ^ k : Nat) : Int) < 2147483648 := by
    apply Int.ediv_lt_of_lt_mul p
    have h : 2147483648 * 1 ≤ 2147483648 * ((2 ^ k : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- `x as u16` of an `i32`. -/
theorem trunc16 (y : Int32) : (y.toInt16.toUInt16).toNat = intModulo y.toInt 65536 := by
  have m := intModulo_eq y.toInt 65536 (by decide)
  show (BitVec.ofInt 16 y.toBitVec.toInt).toNat = _
  have e : y.toBitVec.toInt = y.toInt := rfl
  rw [BitVec.toNat_ofInt, e]
  have p : ((2 ^ 16 : Nat) : Int) = ((65536 : Nat) : Int) := by decide
  rw [p, ← m]
  exact Int.toNat_natCast _

end Ratboy.Apu
