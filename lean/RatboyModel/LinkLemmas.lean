/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Prelude
import RatboyModel.Mem
/-! Facts about machine integers, `Nat` tests, the exporter's integer operations and lists that the
links of several components need. -/

namespace Ratboy

open RatboyModel.Prelude

theorem and8 (x y : UInt8) : (x &&& y).toNat = Nat.land x.toNat y.toNat := by
  rw [UInt8.toNat_and]; rfl

theorem and16 (x y : UInt16) : (x &&& y).toNat = Nat.land x.toNat y.toNat := by
  rw [UInt16.toNat_and]; rfl

theorem or8 (x y : UInt8) : (x ||| y).toNat = Nat.lor x.toNat y.toNat := by
  rw [UInt8.toNat_or]; rfl

theorem xor8 (x y : UInt8) : (x ^^^ y).toNat = Nat.xor x.toNat y.toNat := by
  rw [UInt8.toNat_xor]; rfl

theorem beq8 (x y : UInt8) : (x == y) = Nat.beq x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, UInt8.toNat_inj]

theorem beq16 (x y : UInt16) : (x == y) = Nat.beq x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, UInt16.toNat_inj]

theorem nbeq8 (x y : UInt8) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt8.toNat_inj]

theorem bne8 (x y : UInt8) : (x != y) = !Nat.beq x.toNat y.toNat := by
  show (!(x == y)) = _; rw [beq8]

theorem le8 (x y : UInt8) : decide (x ≤ y) = Nat.ble x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq, UInt8.le_iff_toNat_le]

theorem le16 (x y : UInt16) : decide (x ≤ y) = Nat.ble x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq, UInt16.le_iff_toNat_le]

theorem lt16 (a b : UInt16) : decide (a < b) = Nat.blt a.toNat b.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq, UInt16.lt_iff_toNat_lt]

set_option maxRecDepth 4000 in
theorem not8 (x : UInt8) : (~~~x).toNat = 255 - x.toNat := by
  have all : ∀ n < 256, (~~~(UInt8.ofNat n)).toNat = 255 - n := by decide
  have h := all x.toNat x.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

theorem shr4 (x : UInt8) : (x >>> 4).toNat = x.toNat / 16 := by
  simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem zero8 (x m : UInt8) : (x &&& m == 0) = Nat.beq (Nat.land x.toNat m.toNat) 0 := by
  rw [beq8, and8]; rfl

theorem some8 (x m : UInt8) : (x &&& m != 0) = !Nat.beq (Nat.land x.toNat m.toNat) 0 := by
  unfold bne; rw [zero8]

theorem succ8 (x : UInt8) : (x + 1).toNat = (x.toNat + 1) % 256 := by simp [UInt8.toNat_add]

theorem nbeq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b with
  | false => rfl
  | true => exact absurd (Nat.eq_of_beq_eq_true e) h

theorem blt_false {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b
  · rfl
  · exact absurd (Nat.ble_eq.mp e) h

theorem blt_true {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq.mpr h

theorem ble_dec (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · rw [decide_eq_true h, Nat.ble_eq_true_of_le h]
  · rw [decide_eq_false h]
    cases e : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true e) h

theorem blt_dec (a b : Nat) : Nat.blt a b = decide (a < b) := ble_dec (a + 1) b

theorem beq_dec (a b : Nat) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; rw [Nat.beq_refl, decide_eq_true rfl]
  · rw [decide_eq_false h]
    cases e : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true e) h

theorem beq32 (a b : UInt32) : (a == b) = Nat.beq a.toNat b.toNat := by
  cases h : Nat.beq a.toNat b.toNat
  · apply beq_eq_false_iff_ne.mpr
    intro hc
    exact Nat.ne_of_beq_eq_false h (congrArg UInt32.toNat hc)
  · exact beq_iff_eq.mpr (UInt32.toNat_inj.mp (Nat.eq_of_beq_eq_true h))

theorem nbeq64 (x y : UInt64) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [beq_dec]
  by_cases h : x = y
  · rw [h, decide_eq_true rfl]; exact (beq_iff_eq.mpr rfl).symm
  · have m : x.toNat ≠ y.toNat := fun c => h (UInt64.toNat_inj.mp c)
    rw [beq_false_of_ne h, decide_eq_false m]

theorem blt64 (a b : UInt64) : Nat.blt a.toNat b.toNat = decide (a < b) := by
  rw [blt_dec]
  exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt.symm

theorem ble64 (a b : UInt64) : Nat.ble a.toNat b.toNat = decide (b ≥ a) := by
  rw [ble_dec]
  exact decide_eq_decide.mpr UInt64.le_iff_toNat_le.symm

theorem pos32 (x : UInt32) : (decide (x > 0)) = !Nat.beq x.toNat 0 := by
  rw [show Nat.beq x.toNat 0 = (x == 0) from (beq32 x 0).symm]
  by_cases h : x = 0
  · subst h; rfl
  · have n : x.toNat ≠ 0 := fun c => h (UInt32.toNat_inj.mp c)
    have l : x > 0 := UInt32.lt_iff_toNat_lt.mpr (show 0 < x.toNat by omega)
    rw [beq_false_of_ne h]
    exact decide_eq_true l

theorem u8_ofNat_toNat (v : UInt8) : UInt8.ofNat v.toNat = v := by
  apply UInt8.toNat_inj.mp
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt v.toNat_lt]

theorem intNegative_eq (n : Nat) : intNegative n = -(n : Int) := by
  cases n
  · rfl
  · show Int.negSucc _ = _
    rw [Int.negSucc_eq]; omega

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

theorem int_parts (a : Int) : a = (intPositivePart a : Int) - (intNegativePart a : Int) := by
  cases a with
  | ofNat n => show (n : Int) = (n : Int) - 0; omega
  | negSucc n => show Int.negSucc n = 0 - ((n + 1 : Nat) : Int); rw [Int.negSucc_eq]; omega

theorem intEqb_eq (a b : Int) : intEqb a b = decide (a = b) := by
  unfold intEqb
  have pa := int_parts a
  have pb := int_parts b
  rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]
  constructor
  · intro h; omega
  · intro h; omega

theorem intLeb_eq (a b : Int) : intLeb a b = decide (a ≤ b) := by
  unfold intLeb
  have pa := int_parts a
  have pb := int_parts b
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
  constructor
  · intro h; omega
  · intro h; omega

theorem intLtb_eq (a b : Int) : intLtb a b = decide (a < b) := by
  unfold intLtb
  have pa := int_parts a
  have pb := int_parts b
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

theorem listGetElem?_eq {A : Type} (l : List A) (i : Nat) : listGetElem? l i = l[i]? := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem int32_bounds (x : Int32) : -2147483648 ≤ x.toInt ∧ x.toInt < 2147483648 := by
  have h := x.toBitVec.isLt
  have e : x.toInt = x.toBitVec.toInt := rfl
  rw [e, BitVec.toInt_eq_toNat_cond]
  by_cases c : 2 * x.toBitVec.toNat < 2 ^ 32
  · rw [if_pos c]; constructor <;> omega
  · rw [if_neg c]; constructor <;> omega

theorem land_one (n : Nat) : Nat.land n 1 = n % 2 := Nat.and_one_is_mod n

/-- `UInt64.one_mul` without its classical proof. -/
theorem one_mul64 (x : UInt64) : 1 * x = x := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mul, show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul]
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

theorem sum_step (t x : UInt64) (n : Nat) :
    t + x + UInt64.ofNat n * x = t + UInt64.ofNat (n + 1) * x := by
  rw [UInt64.ofNat_add, UInt64.add_mul, show UInt64.ofNat 1 = 1 from rfl, one_mul64,
    UInt64.add_assoc, UInt64.add_comm x]

theorem sum_one (t : UInt64) (n : Nat) : t + 1 + UInt64.ofNat n = t + UInt64.ofNat (n + 1) := by
  rw [UInt64.ofNat_add, show UInt64.ofNat 1 = 1 from rfl, UInt64.add_assoc, UInt64.add_comm 1]

end Ratboy
