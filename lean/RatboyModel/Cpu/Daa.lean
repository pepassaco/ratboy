/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Alu
/-! DAA does what it is for: after ADD/ADC or SUB/SBC of two packed-BCD bytes, it leaves the BCD
result, with C the decimal carry or borrow. Checked over every pair of two-digit numbers and both
carries in, through the two digit sums. -/

namespace Ratboy.Cpu

/-- The two decimal digits of `n % 100`, packed. -/
def bcd (n : Nat) : UInt8 := UInt8.ofNat (n / 10 % 10 * 16 + n % 10)

def daaAddOk (x y c : Nat) : Bool :=
  let r := daa (add { a := bcd x } (bcd y) (UInt8.ofNat c))
  r.a == bcd (x + y + c) && (r.f &&& FLAG_C != 0) == decide (x + y + c ≥ 100) &&
    (r.f &&& FLAG_Z != 0) == ((x + y + c) % 100 == 0)

def daaSubOk (x y c : Nat) : Bool :=
  let r := daa (sub { a := bcd x } (bcd y) (UInt8.ofNat c) |> set_a)
  r.a == bcd (100 + x - y - c) && (r.f &&& FLAG_C != 0) == decide (x < y + c) &&
    (r.f &&& FLAG_Z != 0) == ((100 + x - y - c) % 100 == 0)

/-! The flags and A after the ADD/ADC depend only on the sum `t` of the tens digits and the sum
`s` of the units digits (with the carry), after the SUB/SBC only on the two differences (offset
here to `t`, `s`): 19 × 20 states each instead of 100 × 100 × 2. -/

/-- The state ADD/ADC leaves when the digit sums are `t` and `s`. -/
private def added (t s : Nat) : Cpu :=
  { a := UInt8.ofNat (16 * t + s),
    f := flags (UInt8.ofNat (16 * t + s) == 0) false (decide (s > 15)) (decide (16 * t + s > 255)) }

/-- The state SUB/SBC leaves when the digit differences are `t - 9` and `s - 10`. -/
private def subtracted (t s : Nat) : Cpu :=
  { a := UInt8.ofNat (16 * t + s + 102),
    f := flags (UInt8.ofNat (16 * t + s + 102) == 0) true (decide (s < 10))
      (decide (16 * t + s < 154)) }

/-- DAA of `r` leaves the two digits of `n` in A, carry `cy`, and Z for `00`. -/
private def daaGives (r : Cpu) (n : Nat) (cy : Bool) : Bool :=
  (daa r).a == bcd n && ((daa r).f &&& FLAG_C != 0) == cy &&
    ((daa r).f &&& FLAG_Z != 0) == (n % 100 == 0)

private theorem added_ok : ∀ t < 19, ∀ s < 20,
    daaGives (added t s) (10 * t + s) (decide (10 * t + s ≥ 100)) = true := by
  decide +kernel

private theorem subtracted_ok : ∀ t < 19, ∀ s < 20,
    daaGives (subtracted t s) (10 * t + s) (decide (10 * t + s < 100)) = true := by
  decide +kernel

private theorem bcd_toNat (t i : Nat) (ht : t < 10) (hi : i < 10) :
    (bcd (10 * t + i)).toNat = 16 * t + i := by
  simp only [bcd, UInt8.toNat_ofNat']; omega

private theorem low_nibble (v : UInt8) : (v &&& 0x0F).toNat = v.toNat % 16 := by
  have h : ∀ n < 256, n &&& 15 = n % 16 := by decide +kernel
  rw [UInt8.toNat_and]
  exact h _ v.toNat_lt

private theorem add_bcd (t i u j c : Nat) (ht : t < 10) (hi : i < 10) (hu : u < 10) (hj : j < 10)
    (hc : c < 2) :
    add { a := bcd (10 * t + i) } (bcd (10 * u + j)) (UInt8.ofNat c) = added (t + u) (i + j + c) := by
  have hx := bcd_toNat t i ht hi
  have hy := bcd_toNat u j hu hj
  have hc' : (UInt8.ofNat c).toNat = c := by rw [UInt8.toNat_ofNat']; omega
  have sum : ((bcd (10 * t + i)).toUInt16 + (bcd (10 * u + j)).toUInt16 +
      (UInt8.ofNat c).toUInt16).toNat = 16 * (t + u) + (i + j + c) := by
    simp only [UInt16.toNat_add, UInt8.toNat_toUInt16, hx, hy, hc']; omega
  have res : ((bcd (10 * t + i)).toUInt16 + (bcd (10 * u + j)).toUInt16 +
      (UInt8.ofNat c).toUInt16).toUInt8 = UInt8.ofNat (16 * (t + u) + (i + j + c)) := by
    apply UInt8.toNat_inj.mp
    rw [UInt16.toNat_toUInt8, sum, UInt8.toNat_ofNat']
  have half : decide ((bcd (10 * t + i) &&& 0x0F) + (bcd (10 * u + j) &&& 0x0F) + UInt8.ofNat c
      > 0x0F) = decide (i + j + c > 15) := by
    apply decide_eq_decide.mpr
    show (15 : UInt8) < _ ↔ _
    rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_add, UInt8.toNat_add, low_nibble, low_nibble, hx, hy, hc',
      show (15 : UInt8).toNat = 15 from rfl]
    constructor <;> intro <;> omega
  have full : decide ((bcd (10 * t + i)).toUInt16 + (bcd (10 * u + j)).toUInt16 +
      (UInt8.ofNat c).toUInt16 > 0xFF) = decide (16 * (t + u) + (i + j + c) > 255) := by
    apply decide_eq_decide.mpr
    show (255 : UInt16) < _ ↔ _
    rw [UInt16.lt_iff_toNat_lt, sum, show (255 : UInt16).toNat = 255 from rfl]
  simp only [add, added, res, half, full]

private theorem sub_bcd (t i u j c : Nat) (ht : t < 10) (hi : i < 10) (hu : u < 10) (hj : j < 10)
    (hc : c < 2) :
    set_a (sub { a := bcd (10 * t + i) } (bcd (10 * u + j)) (UInt8.ofNat c)) =
      subtracted (t + 9 - u) (i + 10 - j - c) := by
  have hx := bcd_toNat t i ht hi
  have hy := bcd_toNat u j hu hj
  have hc' : (UInt8.ofNat c).toNat = c := by rw [UInt8.toNat_ofNat']; omega
  have res : bcd (10 * t + i) - bcd (10 * u + j) - UInt8.ofNat c =
      UInt8.ofNat (16 * (t + 9 - u) + (i + 10 - j - c) + 102) := by
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_sub, UInt8.toNat_sub, hx, hy, hc', UInt8.toNat_ofNat']
    omega
  have half : decide ((bcd (10 * t + i) &&& 0x0F).toUInt16 <
      (bcd (10 * u + j) &&& 0x0F).toUInt16 + (UInt8.ofNat c).toUInt16) =
      decide (i + 10 - j - c < 10) := by
    apply decide_eq_decide.mpr
    rw [UInt16.lt_iff_toNat_lt, UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16,
      UInt8.toNat_toUInt16, low_nibble, low_nibble, hx, hy, hc']
    constructor <;> intro <;> omega
  have full : decide ((bcd (10 * t + i)).toUInt16 <
      (bcd (10 * u + j)).toUInt16 + (UInt8.ofNat c).toUInt16) =
      decide (16 * (t + 9 - u) + (i + 10 - j - c) < 154) := by
    apply decide_eq_decide.mpr
    rw [UInt16.lt_iff_toNat_lt, UInt16.toNat_add, UInt8.toNat_toUInt16, UInt8.toNat_toUInt16,
      UInt8.toNat_toUInt16, hx, hy, hc']
    constructor <;> intro <;> omega
  simp only [set_a, sub, subtracted, res, half, full]

/-- DAA after ADD/ADC of two-digit BCD numbers. -/
theorem daa_add : ∀ x < 100, ∀ y < 100, ∀ c < 2, daaAddOk x y c = true := by
  intro x hx y hy c hc
  obtain ⟨t, i, ht, hi, rfl⟩ : ∃ t i, t < 10 ∧ i < 10 ∧ x = 10 * t + i :=
    ⟨x / 10, x % 10, by omega, by omega, by omega⟩
  obtain ⟨u, j, hu, hj, rfl⟩ : ∃ u j, u < 10 ∧ j < 10 ∧ y = 10 * u + j :=
    ⟨y / 10, y % 10, by omega, by omega, by omega⟩
  have e : 10 * t + i + (10 * u + j) + c = 10 * (t + u) + (i + j + c) := by omega
  unfold daaAddOk
  rw [add_bcd t i u j c ht hi hu hj hc, e]
  exact added_ok (t + u) (by omega) (i + j + c) (by omega)

/-- DAA after SUB/SBC of two-digit BCD numbers. -/
theorem daa_sub : ∀ x < 100, ∀ y < 100, ∀ c < 2, daaSubOk x y c = true := by
  intro x hx y hy c hc
  obtain ⟨t, i, ht, hi, rfl⟩ : ∃ t i, t < 10 ∧ i < 10 ∧ x = 10 * t + i :=
    ⟨x / 10, x % 10, by omega, by omega, by omega⟩
  obtain ⟨u, j, hu, hj, rfl⟩ : ∃ u j, u < 10 ∧ j < 10 ∧ y = 10 * u + j :=
    ⟨y / 10, y % 10, by omega, by omega, by omega⟩
  have e : 100 + (10 * t + i) - (10 * u + j) - c = 10 * (t + 9 - u) + (i + 10 - j - c) := by omega
  have b : decide (10 * t + i < 10 * u + j + c) =
      decide (10 * (t + 9 - u) + (i + 10 - j - c) < 100) := by
    apply decide_eq_decide.mpr; constructor <;> intro <;> omega
  unfold daaSubOk
  simp only [sub_bcd t i u j c ht hi hu hj hc, e, b]
  exact subtracted_ok (t + 9 - u) (by omega) (i + 10 - j - c) (by omega)

end Ratboy.Cpu
