/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Mem
import RatboyModel.Cart.Huc3
/-! The HuC3 clock only moves forward. -/

namespace Ratboy.Cart

open Ratboy.Mem

theorem nibble_ofNat : ∀ n, n < 16 → (UInt8.ofNat n &&& (0x0F : UInt8)).toNat = n := by
  decide +kernel

theorem Huc3.set_field_size (m : Huc3) (p v : Nat) : (m.set_field p v).io.size = m.io.size := by
  simp [Huc3.set_field, size_set!]

theorem Huc3.set_field_sub (m : Huc3) (p v : Nat) : (m.set_field p v).sub = m.sub := rfl

theorem Huc3.field_set_field (m : Huc3) (p v : Nat) (h : p + 2 < m.io.size) :
    (m.set_field p v).field p = v % 4096 := by
  unfold Huc3.field Huc3.set_field
  dsimp only
  rw [get!_set!_ne _ (p + 2) p _ (by omega), get!_set!_ne _ (p + 1) p _ (by omega),
    get!_set!_eq _ p _ (by omega),
    get!_set!_ne _ (p + 2) (p + 1) _ (by omega),
    get!_set!_eq _ (p + 1) _ (by simp [size_set!]; omega),
    get!_set!_eq _ (p + 2) _ (by simp [size_set!]; omega),
    nibble_ofNat _ (by omega), nibble_ofNat _ (by omega), nibble_ofNat _ (by omega)]
  omega

theorem Huc3.field_set_field_ne (m : Huc3) (p q v : Nat) (h : p + 2 < q ∨ q + 2 < p) :
    (m.set_field p v).field q = m.field q := by
  unfold Huc3.field Huc3.set_field
  dsimp only
  have k : ∀ i, q ≤ i → i ≤ q + 2 →
      (((m.io.set! p (UInt8.ofNat (v % 16))).set! (p + 1) (UInt8.ofNat (v / 16 % 16))).set! (p + 2)
        (UInt8.ofNat (v / 256 % 16))).get! i = m.io.get! i := by
    intro i h1 h2
    rw [get!_set!_ne _ (p + 2) i _ (by omega), get!_set!_ne _ (p + 1) i _ (by omega),
      get!_set!_ne _ p i _ (by omega)]
  rw [k q (by omega) (by omega), k (q + 1) (by omega) (by omega), k (q + 2) (by omega) (by omega)]

theorem Huc3.field_lt (m : Huc3) (p : Nat) : m.field p < 4096 := by
  have h : ∀ x : UInt8, (x &&& (0x0F : UInt8)).toNat < 16 := by
    intro x
    rw [UInt8.toNat_and]
    exact Nat.lt_succ_of_le Nat.and_le_right
  have a := h (m.io.get! p)
  have b := h (m.io.get! (p + 1))
  have c := h (m.io.get! (p + 2))
  unfold Huc3.field
  omega

/-- The clock as the chip itself leaves it: a minute of the day and a fraction of a minute. -/
def Huc3.InRange (m : Huc3) : Prop :=
  m.io.size = 256 ∧ m.field 0x10 < 1440 ∧ m.sub.toNat < 1966080

/-- Crystal periods since day 0, 00:00. -/
def Huc3.time (m : Huc3) : Nat := (m.field 0x13 * 1440 + m.field 0x10) * 1966080 + m.sub.toNat

/-- 4096 days: where the 12-bit day counter wraps. -/
def HUC3_PERIOD : Nat := 4096 * 1440 * 1966080

theorem Huc3.minute (m : Huc3) (hr : m.InRange) (hz : m.sub = 0) :
    (m.advance_minutes 1).InRange ∧
      (m.advance_minutes 1).time = (m.time + 1966080) % HUC3_PERIOD := by
  obtain ⟨hs, hm, _⟩ := hr
  have hd := Huc3.field_lt m 0x13
  have e : m.advance_minutes 1 = (m.set_field 0x10 ((m.field 0x10 + 1) % 1440)).set_field 0x13
      (m.field 0x13 + (m.field 0x10 + 1) / 1440) := by
    simp [Huc3.advance_minutes]
  have f10 : (m.advance_minutes 1).field 0x10 = (m.field 0x10 + 1) % 1440 := by
    rw [e, Huc3.field_set_field_ne _ _ _ _ (by omega),
      Huc3.field_set_field _ _ _ (by omega)]
    omega
  have f13 : (m.advance_minutes 1).field 0x13
      = (m.field 0x13 + (m.field 0x10 + 1) / 1440) % 4096 := by
    rw [e, Huc3.field_set_field _ _ _ (by rw [Huc3.set_field_size]; omega)]
  have sz : (m.advance_minutes 1).io.size = 256 := by
    rw [e, Huc3.set_field_size, Huc3.set_field_size, hs]
  have sub : (m.advance_minutes 1).sub = 0 := by
    rw [e, Huc3.set_field_sub, Huc3.set_field_sub, hz]
  refine ⟨⟨sz, by rw [f10]; omega, by rw [sub]; decide⟩, ?_⟩
  unfold Huc3.time HUC3_PERIOD
  rw [f10, f13, sub, hz]
  simp only [UInt32.toNat_zero]
  omega

/-- A tick of an in-range HuC3 clock moves it forward by one crystal period, wrapping after 4096
days. -/
theorem Huc3.tick_time (m : Huc3) (hr : m.InRange) :
    m.tick.InRange ∧ m.tick.time = (m.time + 1) % HUC3_PERIOD := by
  have hr' := hr
  obtain ⟨hs, hm, hsub⟩ := hr
  have hd := Huc3.field_lt m 0x13
  have hadd : (m.sub + 1).toNat = m.sub.toNat + 1 := by
    rw [UInt32.toNat_add]
    show (m.sub.toNat + 1) % 4294967296 = _
    omega
  by_cases c : m.sub.toNat + 1 = 1966080
  · have hle : TICKS_PER_MINUTE ≤ m.sub + 1 := by
      rw [UInt32.le_iff_toNat_le, hadd]
      show 1966080 ≤ _
      omega
    have e : m.tick = Huc3.advance_minutes { m with sub := 0 } 1 := by simp [Huc3.tick, hle]
    have f := Huc3.minute { m with sub := 0 } ⟨hs, hm, (by show (0 : UInt32).toNat < _; decide)⟩ rfl
    have et : ({ m with sub := 0 } : Huc3).time + 1966080 = m.time + 1 := by
      show (m.field 0x13 * 1440 + m.field 0x10) * 1966080 + (0 : UInt32).toNat + 1966080 = _
      simp only [Huc3.time, UInt32.toNat_zero]
      omega
    rw [e]
    exact ⟨f.1, by rw [f.2, et]⟩
  · have hlt : ¬(TICKS_PER_MINUTE ≤ m.sub + 1) := by
      rw [UInt32.le_iff_toNat_le, hadd]
      show ¬(1966080 ≤ _)
      omega
    have e : m.tick = { m with sub := m.sub + 1 } := by simp [Huc3.tick, hlt]
    rw [e]
    refine ⟨⟨hs, hm, ?_⟩, ?_⟩
    · show (m.sub + 1).toNat < 1966080
      omega
    · show (m.field 0x13 * 1440 + m.field 0x10) * 1966080 + (m.sub + 1).toNat = _
      simp only [Huc3.time, hadd, HUC3_PERIOD]
      omega

end Ratboy.Cart
