/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Alu
import RatboyModel.Cpu.KernelRfl
/-! DAA does what it is for: after ADD/ADC or SUB/SBC of two packed-BCD bytes, it leaves the BCD
result, with C the decimal carry or borrow. Checked over every pair of two-digit numbers and both
carries in. -/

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

/-- `p 0 ∧ … ∧ p 9`, spelled so that the kernel evaluates it without recursion. -/
private def all10 (p : Nat → Bool) : Bool :=
  p 0 && p 1 && p 2 && p 3 && p 4 && p 5 && p 6 && p 7 && p 8 && p 9

private theorem all10_spec {p : Nat → Bool} (h : all10 p = true) : ∀ i < 10, p i = true := by
  simp only [all10, Bool.and_eq_true] at h
  intro i hi
  match i, hi with
  | 0, _ => exact h.1.1.1.1.1.1.1.1.1
  | 1, _ => exact h.1.1.1.1.1.1.1.1.2
  | 2, _ => exact h.1.1.1.1.1.1.1.2
  | 3, _ => exact h.1.1.1.1.1.1.2
  | 4, _ => exact h.1.1.1.1.1.2
  | 5, _ => exact h.1.1.1.1.2
  | 6, _ => exact h.1.1.1.2
  | 7, _ => exact h.1.1.2
  | 8, _ => exact h.1.2
  | 9, _ => exact h.2

/-- All `x`, `y` below 100 whose tens digits are `t` and `u`. -/
private def block (ok : Nat → Nat → Nat → Bool) (t u : Nat) : Bool :=
  all10 fun i => all10 fun j => ok (10 * t + i) (10 * u + j) 0 && ok (10 * t + i) (10 * u + j) 1

private theorem of_blocks (ok : Nat → Nat → Nat → Bool)
    (h : ∀ t < 10, ∀ u < 10, block ok t u = true) :
    ∀ x < 100, ∀ y < 100, ∀ c < 2, ok x y c = true := by
  intro x hx y hy c hc
  have hb := h (x / 10) (by omega) (y / 10) (by omega)
  have h1 := all10_spec (all10_spec hb (x % 10) (by omega)) (y % 10) (by omega)
  rw [Bool.and_eq_true, Nat.div_add_mod, Nat.div_add_mod] at h1
  match c, hc with
  | 0, _ => exact h1.1
  | 1, _ => exact h1.2

private theorem add_blocks : ∀ t < 10, ∀ u < 10, block daaAddOk t u = true := by
  intro t ht u hu
  match t, ht with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => kernel_rfl

private theorem sub_blocks : ∀ t < 10, ∀ u < 10, block daaSubOk t u = true := by
  intro t ht u hu
  match t, ht with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ =>
    match u, hu with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => kernel_rfl

/-- DAA after ADD/ADC of two-digit BCD numbers. -/
theorem daa_add : ∀ x < 100, ∀ y < 100, ∀ c < 2, daaAddOk x y c = true :=
  of_blocks _ add_blocks

/-- DAA after SUB/SBC of two-digit BCD numbers. -/
theorem daa_sub : ∀ x < 100, ∀ y < 100, ∀ c < 2, daaSubOk x y c = true :=
  of_blocks _ sub_blocks

end Ratboy.Cpu
