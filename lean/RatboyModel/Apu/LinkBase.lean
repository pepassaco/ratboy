/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Apu.Link
import RatboyModel.Spec.ApuGsr
/-! What the links need: the exporter's integer operations are Lean's, `apu_wrap32` is `Int32`'s
arithmetic, and the bit tests of the model on the numbers of the specification. -/

namespace Ratboy.Apu

open RatboyModel.Prelude
open RatboyModel.Spec

/-! ## The exporter's integers -/

theorem intDifference_eq (m n : Nat) : intDifference m n = (m : Int) - n := by
  unfold intDifference
  split
  · rename_i h
    have := Nat.le_of_ble_eq_true h
    show ((m - n : Nat) : Int) = _
    omega
  · rename_i h
    have : ¬ n ≤ m := fun c => by rw [Nat.ble_eq_true_of_le c] at h; exact Bool.noConfusion h
    rw [Int.negSucc_eq]
    omega

theorem intNegative_eq (n : Nat) : intNegative n = -(n : Int) := by
  cases n
  · rfl
  · show Int.negSucc _ = _
    rw [Int.negSucc_eq]; omega

theorem intNeg_eq (a : Int) : intNeg a = -a := by
  cases a with
  | ofNat n => exact intNegative_eq n
  | negSucc n =>
    show ((n + 1 : Nat) : Int) = _
    rw [Int.negSucc_eq]; omega

theorem intAdd_eq (a b : Int) : intAdd a b = a + b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => rfl
    | negSucc n =>
      show intDifference m (n + 1) = (m : Int) + Int.negSucc n
      rw [intDifference_eq, Int.negSucc_eq]; omega
  | negSucc m =>
    cases b with
    | ofNat n =>
      show intDifference n (m + 1) = Int.negSucc m + (n : Int)
      rw [intDifference_eq, Int.negSucc_eq]; omega
    | negSucc n =>
      show Int.negSucc (Nat.succ (m + n)) = _
      rw [Int.negSucc_eq, Int.negSucc_eq, Int.negSucc_eq]; omega

theorem intSub_eq (a b : Int) : intSub a b = a - b := by
  unfold intSub
  rw [intAdd_eq, intNeg_eq, Int.sub_eq_add_neg]

theorem parts (a : Int) : a = (intPositivePart a : Int) - (intNegativePart a : Int) := by
  cases a with
  | ofNat n => show (n : Int) = (n : Int) - 0; omega
  | negSucc n => show Int.negSucc n = 0 - ((n + 1 : Nat) : Int); rw [Int.negSucc_eq]; omega

theorem intEqb_eq (a b : Int) : intEqb a b = decide (a = b) := by
  unfold intEqb
  have pa := parts a
  have pb := parts b
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]
  constructor
  · intro h; omega
  · intro h; omega

theorem intLeb_eq (a b : Int) : intLeb a b = decide (a ≤ b) := by
  unfold intLeb
  have pa := parts a
  have pb := parts b
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
  constructor
  · intro h; omega
  · intro h; omega

theorem intLtb_eq (a b : Int) : intLtb a b = decide (a < b) := by
  unfold intLtb
  have pa := parts a
  have pb := parts b
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
  constructor
  · intro h; omega
  · intro h; omega

theorem intModulo_eq (a : Int) (n : Nat) (hn : 0 < n) : (intModulo a n : Int) = a % (n : Int) := by
  cases a with
  | ofNat m => exact Int.natCast_emod m n
  | negSucc m =>
    show ((n - Nat.succ (m % n) : Nat) : Int) = _
    have h1 : m % n < n := Nat.mod_lt _ hn
    have e : Int.negSucc m = ((n - Nat.succ (m % n) : Nat) : Int) + (n : Int) * (-((m / n : Nat) : Int) - 1) := by
      have d : n * (m / n) + m % n = m := Nat.div_add_mod m n
      have d' : (n : Int) * ((m / n : Nat) : Int) + ((m % n : Nat) : Int) = (m : Int) := by
        exact_mod_cast d
      rw [Int.negSucc_eq, Int.mul_sub, Int.mul_neg, Int.mul_one]
      omega
    rw [e, Int.add_mul_emod_self_left]
    exact (Int.emod_eq_of_lt (by omega) (by omega)).symm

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

theorem and8 (x y : UInt8) : (x &&& y).toNat = Nat.land x.toNat y.toNat := by
  rw [UInt8.toNat_and]; rfl
theorem and16 (x y : UInt16) : (x &&& y).toNat = Nat.land x.toNat y.toNat := by
  rw [UInt16.toNat_and]; rfl
theorem or8 (x y : UInt8) : (x ||| y).toNat = Nat.lor x.toNat y.toNat := by
  rw [UInt8.toNat_or]; rfl
theorem or16 (x y : UInt16) : (x ||| y).toNat = Nat.lor x.toNat y.toNat := by
  rw [UInt16.toNat_or]; rfl
theorem xor8 (x y : UInt8) : (x ^^^ y).toNat = Nat.xor x.toNat y.toNat := by
  rw [UInt8.toNat_xor]; rfl
theorem xor16 (x y : UInt16) : (x ^^^ y).toNat = Nat.xor x.toNat y.toNat := by
  rw [UInt16.toNat_xor]; rfl

/-- `x & m == 0` on the numbers. -/
theorem zero8 (x m : UInt8) : (x &&& m == 0) = Nat.beq (Nat.land x.toNat m.toNat) 0 := by
  rw [u8_beq_toNat, and8]; rfl
theorem some8 (x m : UInt8) : (x &&& m != 0) = !Nat.beq (Nat.land x.toNat m.toNat) 0 := by
  unfold bne; rw [zero8]
theorem zero16 (x m : UInt16) : (x &&& m == 0) = Nat.beq (Nat.land x.toNat m.toNat) 0 := by
  rw [u16_beq_toNat, and16]; rfl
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
