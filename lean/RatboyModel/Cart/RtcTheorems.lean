/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cart.Rtc
/-! The MBC3 clock only moves forward. -/

namespace Ratboy.Cart

/-- Registers as the clock itself leaves them (a program can write others). -/
def Rtc.InRange (r : Rtc) : Prop :=
  r.seconds.toNat < 60 ∧ r.minutes.toNat < 60 ∧ r.hours.toNat < 24 ∧ r.sub.toNat < 32768

/-- Crystal periods since day 0, 00:00:00. -/
def Rtc.time (r : Rtc) : Nat :=
  (((r.days * 24 + r.hours.toNat) * 60 + r.minutes.toNat) * 60 + r.seconds.toNat) * 32768 +
    r.sub.toNat

/-- 512 days in crystal periods: where the day counter wraps. -/
def RTC_PERIOD : Nat := 512 * 86400 * 32768

/-- The sticky day-carry bit. -/
def Rtc.carry (r : Rtc) : Bool := r.days_high &&& 0x80 != 0

theorem days_high_bits : ∀ n, n < 256 → ∀ k, k < 2 →
    let h := UInt8.ofNat n
    let x := (h &&& 0xC0) ||| UInt8.ofNat k
    (x &&& 0x01).toNat = k ∧ x &&& 0x40 = h &&& 0x40 ∧ x &&& 0x80 = h &&& 0x80 := by
  decide +kernel

theorem carry_set_bits : ∀ n, n < 256 →
    let h := UInt8.ofNat n
    (h ||| 0x80) &&& 0x40 = h &&& 0x40 ∧ (h ||| 0x80) &&& 0x80 = 0x80 := by
  decide +kernel

theorem add_days_facts (r : Rtc) (n : Nat) :
    (r.add_days n).days = (r.days + n) % 512 ∧
    (r.add_days n).halted = r.halted ∧
    (r.add_days n).carry = (r.carry || decide (512 ≤ r.days + n)) ∧
    (r.add_days n).seconds = r.seconds ∧ (r.add_days n).minutes = r.minutes ∧
    (r.add_days n).hours = r.hours ∧ (r.add_days n).sub = r.sub := by
  have hlow : (UInt8.ofNat ((r.days + n) % 256)).toNat = (r.days + n) % 256 := by
    simp [UInt8.toNat_ofNat']
  have hk : (r.days + n) / 256 % 2 < 2 := Nat.mod_lt _ (by decide)
  have key : ∀ h : UInt8,
      ((h &&& 0xC0 ||| UInt8.ofNat ((r.days + n) / 256 % 2)) &&& 0x01).toNat
          = (r.days + n) / 256 % 2 ∧
      (h &&& 0xC0 ||| UInt8.ofNat ((r.days + n) / 256 % 2)) &&& 0x40 = h &&& 0x40 ∧
      (h &&& 0xC0 ||| UInt8.ofNat ((r.days + n) / 256 % 2)) &&& 0x80 = h &&& 0x80 := by
    intro h
    have := days_high_bits h.toNat h.toNat_lt _ hk
    simpa using this
  have set : (r.days_high ||| 0x80) &&& 0x40 = r.days_high &&& 0x40 ∧
      (r.days_high ||| 0x80) &&& 0x80 = 0x80 := by
    have := carry_set_bits r.days_high.toNat r.days_high.toNat_lt
    simpa using this
  refine ⟨?_, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · show (_ &&& (0x01 : UInt8)).toNat * 256 + _ = _
    simp only [Rtc.add_days]
    rw [(key _).1, hlow]
    omega
  · simp only [Rtc.add_days, Rtc.halted]
    rw [(key _).2.1]
    split
    · rw [set.1]
    · rfl
  · simp only [Rtc.add_days, Rtc.carry]
    rw [(key _).2.2]
    by_cases h : 512 ≤ r.days + n
    · rw [if_pos h, set.2]; simp [h]
    · rw [if_neg h]; simp [h]

theorem days_lt (r : Rtc) : r.days < 512 := by
  have h1 : (r.days_high &&& 0x01).toNat ≤ 1 := by
    rw [UInt8.toNat_and]
    exact Nat.and_le_right
  have h2 := r.days_low.toNat_lt
  unfold Rtc.days
  omega

/- By evaluation: the library's `Nat.and_two_pow_sub_one_eq_mod` would bring in `Classical`. -/
theorem inc_mask6_table : ∀ n, n < 60 → ((UInt8.ofNat n + 1) &&& 0x3F).toNat = n + 1 := by
  decide +kernel

theorem inc_mask5_table : ∀ n, n < 24 → ((UInt8.ofNat n + 1) &&& 0x1F).toNat = n + 1 := by
  decide +kernel

theorem toNat_inc_mask6 (x : UInt8) (h : x.toNat < 60) : ((x + 1) &&& 0x3F).toNat = x.toNat + 1 := by
  simpa using inc_mask6_table x.toNat h

theorem toNat_inc_mask5 (x : UInt8) (h : x.toNat < 24) : ((x + 1) &&& 0x1F).toNat = x.toNat + 1 := by
  simpa using inc_mask5_table x.toNat h

theorem bne_toNat (x y : UInt8) : (x != y) = (x.toNat != y.toNat) := by
  by_cases h : x = y
  · simp [h]
  · have : x.toNat ≠ y.toNat := fun e => h (UInt8.toNat_inj.mp e)
    simp only [bne, beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr this]

/-- One second on in-range registers (the sub-second count is zero). -/
theorem second_time (r : Rtc) (hs : r.seconds.toNat < 60) (hm : r.minutes.toNat < 60)
    (hh : r.hours.toNat < 24) (hz : r.sub = 0) :
    r.second.InRange ∧ r.second.time = (r.time + 32768) % RTC_PERIOD ∧
    r.second.halted = r.halted ∧
    r.second.carry = (r.carry || decide (r.time + 32768 = RTC_PERIOD)) := by
  have hd := days_lt r
  have hsub : r.sub.toNat = 0 := by rw [hz]; rfl
  have es := toNat_inc_mask6 _ hs
  have em := toNat_inc_mask6 _ hm
  have eh := toNat_inc_mask5 _ hh
  unfold Rtc.second
  by_cases c1 : r.seconds.toNat + 1 = 60
  case neg =>
    have : ((r.seconds + 1) &&& 0x3F != 60) = true := by
      rw [bne_toNat, es]; simpa using c1
    simp only [this, if_true]
    have hcarry : ¬(r.time + 32768 = RTC_PERIOD) := fun e => by
      simp only [Rtc.time, RTC_PERIOD] at e; omega
    refine ⟨?_, ?_, rfl, ?_⟩
    · simp only [Rtc.InRange, es]
      exact ⟨by omega, hm, hh, by omega⟩
    · simp only [Rtc.time, RTC_PERIOD, Rtc.days] at hd ⊢; rw [es]; omega
    · simp only [hcarry, decide_false, Bool.or_false]; rfl
  have b1 : ((r.seconds + 1) &&& 0x3F != 60) = false := by
    rw [bne_toNat, es]; simpa using c1
  simp only [b1, Bool.false_eq_true, if_false]
  by_cases c2 : r.minutes.toNat + 1 = 60
  case neg =>
    have : ((r.minutes + 1) &&& 0x3F != 60) = true := by
      rw [bne_toNat, em]; simpa using c2
    simp only [this, if_true]
    have hcarry : ¬(r.time + 32768 = RTC_PERIOD) := fun e => by
      simp only [Rtc.time, RTC_PERIOD] at e; omega
    refine ⟨?_, ?_, rfl, ?_⟩
    · simp only [Rtc.InRange, em]
      refine ⟨by decide, by omega, hh, by omega⟩
    · simp only [Rtc.time, RTC_PERIOD, Rtc.days] at hd ⊢
      rw [em]
      show _ = _
      simp only [UInt8.toNat_zero]
      omega
    · simp only [hcarry, decide_false, Bool.or_false]; rfl
  have b2 : ((r.minutes + 1) &&& 0x3F != 60) = false := by
    rw [bne_toNat, em]; simpa using c2
  simp only [b2, Bool.false_eq_true, if_false]
  by_cases c3 : r.hours.toNat + 1 = 24
  case neg =>
    have : ((r.hours + 1) &&& 0x1F != 24) = true := by
      rw [bne_toNat, eh]; simpa using c3
    simp only [this, if_true]
    have hcarry : ¬(r.time + 32768 = RTC_PERIOD) := fun e => by
      simp only [Rtc.time, RTC_PERIOD] at e; omega
    refine ⟨?_, ?_, rfl, ?_⟩
    · simp only [Rtc.InRange, eh]
      refine ⟨by decide, by decide, by omega, by omega⟩
    · simp only [Rtc.time, RTC_PERIOD, Rtc.days] at hd ⊢
      rw [eh]
      simp only [UInt8.toNat_zero]
      omega
    · simp only [hcarry, decide_false, Bool.or_false]; rfl
  have b3 : ((r.hours + 1) &&& 0x1F != 24) = false := by
    rw [bne_toNat, eh]; simpa using c3
  simp only [b3, Bool.false_eq_true, if_false]
  have f := add_days_facts { r with seconds := 0, minutes := 0, hours := 0 } 1
  obtain ⟨fd, fh, fc, fs, fm, fhr, fsub⟩ := f
  have ed : ({ r with seconds := 0, minutes := 0, hours := 0 } : Rtc).days = r.days := rfl
  refine ⟨?_, ?_, fh, ?_⟩
  · simp only [Rtc.InRange, fs, fm, fhr, fsub]
    refine ⟨by decide, by decide, by decide, by omega⟩
  · unfold Rtc.time RTC_PERIOD
    rw [fd, fs, fm, fhr, fsub, ed]
    simp only [UInt8.toNat_zero]
    omega
  · have ec : ({ r with seconds := 0, minutes := 0, hours := 0 } : Rtc).carry = r.carry := rfl
    have iff : (512 ≤ r.days + 1) ↔ (r.time + 32768 = RTC_PERIOD) := by
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> simp only [Rtc.time, RTC_PERIOD] at e ⊢ <;> omega
    rw [fc, ed, ec, decide_eq_decide.mpr iff]

/-- A halted clock does not move. -/
theorem Rtc.tick_halted (r : Rtc) (h : r.halted = true) : r.tick = r := by
  simp [Rtc.tick, h]

/-- A running clock with in-range registers moves forward by one crystal period, wrapping after
512 days, and then sets the carry bit. -/
theorem Rtc.tick_time (r : Rtc) (hr : r.InRange) (h : r.halted = false) :
    r.tick.InRange ∧ r.tick.halted = false ∧ r.tick.time = (r.time + 1) % RTC_PERIOD ∧
    r.tick.carry = (r.carry || decide (r.time + 1 = RTC_PERIOD)) := by
  obtain ⟨hs, hm, hh, hsub⟩ := hr
  have hd := days_lt r
  have hadd : (r.sub + 1).toNat = r.sub.toNat + 1 := by
    rw [UInt32.toNat_add]
    show (r.sub.toNat + 1) % 4294967296 = _
    omega
  by_cases c : r.sub.toNat + 1 = 32768
  · have hle : TICKS_PER_SECOND ≤ r.sub + 1 := by
      rw [UInt32.le_iff_toNat_le, hadd]
      show 32768 ≤ _
      omega
    have e : r.tick = Rtc.second { r with sub := 0 } := by simp [Rtc.tick, h, hle]
    have f := second_time { r with sub := 0 } hs hm hh rfl
    have et : ({ r with sub := 0 } : Rtc).time + 32768 = r.time + 1 := by
      have : ({ r with sub := 0 } : Rtc).days = r.days := rfl
      simp only [Rtc.time, this, UInt32.toNat_zero]
      omega
    rw [e]
    refine ⟨f.1, f.2.2.1.trans h, ?_, ?_⟩
    · rw [f.2.1, et]
    · rw [f.2.2.2, et]; rfl
  · have hlt : ¬(TICKS_PER_SECOND ≤ r.sub + 1) := by
      rw [UInt32.le_iff_toNat_le, hadd]
      show ¬(32768 ≤ _)
      omega
    have e : r.tick = { r with sub := r.sub + 1 } := by simp [Rtc.tick, h, hlt]
    have ed : ({ r with sub := r.sub + 1 } : Rtc).days = r.days := rfl
    have hcarry : ¬(r.time + 1 = RTC_PERIOD) := by simp only [Rtc.time, RTC_PERIOD]; omega
    rw [e]
    refine ⟨⟨hs, hm, hh, ?_⟩, h, ?_, ?_⟩
    · show (r.sub + 1).toNat < 32768
      omega
    · simp only [Rtc.time, ed, hadd, RTC_PERIOD] at hd ⊢
      omega
    · simp only [hcarry, decide_false, Bool.or_false]; rfl

def Rtc.ticks (r : Rtc) : Nat → Rtc
  | 0 => r
  | n + 1 => (r.ticks n).tick

/-- `n` periods move the clock by exactly `n`. -/
theorem Rtc.ticks_time (r : Rtc) (hr : r.InRange) (h : r.halted = false) (n : Nat) :
    (r.ticks n).InRange ∧ (r.ticks n).halted = false ∧
      (r.ticks n).time = (r.time + n) % RTC_PERIOD := by
  induction n with
  | zero =>
    refine ⟨hr, h, ?_⟩
    obtain ⟨hs, hm, hh, hsub⟩ := hr
    have hd := days_lt r
    simp only [Rtc.ticks, Rtc.time, RTC_PERIOD]
    omega
  | succ n ih =>
    obtain ⟨hi, hh, ht⟩ := ih
    have f := Rtc.tick_time _ hi hh
    refine ⟨f.1, f.2.1, ?_⟩
    show (r.ticks n).tick.time = _
    rw [f.2.2.1, ht]
    simp only [RTC_PERIOD]
    omega

end Ratboy.Cart
