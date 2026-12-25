/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cart.Cart
import RatboyModel.Cpu.KernelRfl
import RatboyModel.Spec.CartBoard
/-! The cartridge model is the specification. `crates/cart` proves its functions equal to
`crates/cart/specs/*.antt` (exported to `RatboyModel.Spec.Cart*`); the theorems here prove the
model's functions equal to the same, so theorems about the model are about the implementation.
`abs*` are the Lean twins of `specs/CartAbs.antt`. -/

namespace Ratboy.Cart

open RatboyModel
open RatboyModel.Prelude
open RatboyModel.Spec

def absWindow : Window → CartState.CartWindow
  | .Open => .WOpen | .Ram i => .WRam i | .RamRo i => .WRamRo i | .Nibble i => .WNibble i
  | .Rtc r => .WRtc r.toNat | .Ir => .WIr | .Huc3 => .WHuc3

def bytes (b : ByteArray) : List Nat := b.data.toList.map UInt8.toNat

def absMbc1 (m : Mbc1) : CartState.Mbc1 :=
  { ram_enable := m.ram_enable, bank1 := m.bank1.toNat, bank2 := m.bank2.toNat, mode := m.mode,
    multicart := m.multicart }

def absMbc2 (m : Mbc2) : CartState.Mbc2 := { ram_enable := m.ram_enable, bank := m.bank.toNat }

def absLatched (l : Latched) : List Nat :=
  [l.seconds.toNat, l.minutes.toNat, l.hours.toNat, l.days_low.toNat, l.days_high.toNat]

def absRtc (r : Rtc) : CartState.Rtc :=
  { seconds := r.seconds.toNat, minutes := r.minutes.toNat, hours := r.hours.toNat,
    days_low := r.days_low.toNat, days_high := r.days_high.toNat, sub := r.sub.toNat,
    latched := absLatched r.latched, armed := r.armed }

def absMbc3 (m : Mbc3) : CartState.Mbc3 :=
  { ram_enable := m.ram_enable, bank := m.bank.toNat, select := m.select.toNat, mbc30 := m.mbc30,
    has_rtc := m.has_rtc, rtc := absRtc m.rtc }

def absMbc5 (m : Mbc5) : CartState.Mbc5 :=
  { ram_enable := m.ram_enable, bank_low := m.bank_low.toNat, bank_top := m.bank_top.toNat,
    ram_bank := m.ram_bank.toNat, has_rumble := m.has_rumble, motor := m.motor }

def absHuc1 (m : Huc1) : CartState.Huc1 :=
  { ir_mode := m.ir_mode, bank := m.bank.toNat, ram_bank := m.ram_bank.toNat, led := m.led }

def absHuc3 (m : Huc3) : CartState.Huc3 :=
  { mode := m.mode.toNat, bank := m.bank.toNat, ram_bank := m.ram_bank.toNat, io := bytes m.io,
    index := m.index.toNat, mailbox := m.mailbox.toNat, high_read_only := m.high_read_only,
    sub := m.sub.toNat }

def absMmm01 (m : Mmm01) : CartState.Mmm01 :=
  { r0 := m.r0.toNat, r1 := m.r1.toNat, r2 := m.r2.toNat, r3 := m.r3.toNat }

/-! ## Numbers -/

theorem and8 (x y : UInt8) : (x &&& y).toNat = Nat.land x.toNat y.toNat := by
  rw [UInt8.toNat_and]; rfl
theorem or8 (x y : UInt8) : (x ||| y).toNat = Nat.lor x.toNat y.toNat := by
  rw [UInt8.toNat_or]; rfl
theorem and16 (x y : UInt16) : (x &&& y).toNat = Nat.land x.toNat y.toNat := by
  rw [UInt16.toNat_and]; rfl
theorem beq8 (x y : UInt8) : (x == y) = Nat.beq x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt8.toNat_inj]
theorem beq16 (x y : UInt16) : (x == y) = Nat.beq x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt16.toNat_inj]
theorem bne8 (x y : UInt8) : (x != y) = !Nat.beq x.toNat y.toNat := by
  show (!(x == y)) = _; rw [beq8]
theorem le16 (x y : UInt16) : decide (x ≤ y) = Nat.ble x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq, UInt16.le_iff_toNat_le]
theorem le8 (x y : UInt8) : decide (x ≤ y) = Nat.ble x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq, UInt8.le_iff_toNat_le]
theorem shr13 (a : UInt16) : (a >>> 13).toNat = a.toNat / 8192 := by
  simp [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
theorem shr12 (a : UInt16) : (a >>> 12).toNat = a.toNat / 4096 := by
  simp [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

/-! ## window.rt, mbc5.rt, mbc1.rt, mbc2.rt, huc1.rt -/

-- Core's `Nat.and_two_pow_sub_one_eq_mod` brings in `Classical.choice`.
theorem and_mask (n k : Nat) (m : Nat) (hm : ∀ i < k, m.testBit i = true) (hl : m < 2 ^ k) :
    n &&& m = n % 2 ^ k := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases h : i < k
  · simp [h, hm i h]
  · have : m.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hl (Nat.pow_le_pow_right (by decide) (by omega)))
    simp [h, this]

theorem and255n (n : Nat) : n &&& 255 = n % 256 :=
  and_mask n 8 255 (by decide) (by decide)

theorem ram_window_abs (len bank : Nat) (addr : UInt16) :
    absWindow (ram_window len bank addr) =
      CartMbc.ram_window len bank addr.toNat := by
  have e : (addr &&& 0x1FFF).toNat = Nat.land addr.toNat 8191 := by rw [and16]; rfl
  have b : bank % 256 = Nat.land bank 255 := (and255n bank).symm
  have z : (len == 0) = Nat.beq len 0 := by
    cases len <;> rfl
  unfold ram_window CartMbc.ram_window
  dsimp only
  rw [z, e, b]
  cases Nat.beq len 0 <;> rfl

theorem mbc5_write_abs (m : Mbc5) (addr : UInt16) (v : UInt8) :
    absMbc5 (m.write addr v) = CartMbc.mbc5_write (absMbc5 m) addr.toNat v.toNat := by
  obtain ⟨en, lo, top, rb, rumble, motor⟩ := m
  have en' : (v == 0x0A) = Nat.beq v.toNat 10 := beq8 _ _
  have t : (v &&& 0x01).toNat = Nat.land v.toNat 1 := by rw [and8]; rfl
  have mo : (v &&& 0x08 != 0) = !Nat.beq (Nat.land v.toNat 8) 0 := by rw [bne8, and8]; rfl
  have r7 : (v &&& 0x07).toNat = Nat.land v.toNat 7 := by rw [and8]; rfl
  have r15 : (v &&& 0x0F).toNat = Nat.land v.toNat 15 := by rw [and8]; rfl
  have hk : addr.toNat / 4096 < 16 := by have := addr.toNat_lt; omega
  unfold Mbc5.write CartMbc.mbc5_write
  dsimp only
  rw [shr12]
  generalize addr.toNat / 4096 = k at hk ⊢
  cases rumble <;>
  · match k, hk with
    | 0, _ => simp [absMbc5, CartMbc.mbc5_ram_bank, en', t, mo, r7, r15] <;> kernel_rfl
    | 1, _ => simp [absMbc5, CartMbc.mbc5_ram_bank, en', t, mo, r7, r15] <;> kernel_rfl
    | 2, _ => simp [absMbc5, CartMbc.mbc5_ram_bank, en', t, mo, r7, r15] <;> kernel_rfl
    | 3, _ => simp [absMbc5, CartMbc.mbc5_ram_bank, en', t, mo, r7, r15] <;> kernel_rfl
    | 4, _ => simp [absMbc5, CartMbc.mbc5_ram_bank, en', t, mo, r7, r15] <;> kernel_rfl
    | 5, _ => simp [absMbc5, CartMbc.mbc5_ram_bank, en', t, mo, r7, r15] <;> kernel_rfl
    | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => kernel_rfl
    | _ + 16, h => exact absurd h (by omega)

theorem or_shift8 (hi lo : Nat) (h : lo < 256) : Nat.lor (hi * 256) lo = hi * 256 + lo := by
  have := Nat.two_pow_add_eq_or_of_lt (i := 8) h hi
  rw [Nat.mul_comm] at this
  exact this.symm

theorem mbc5_bank_high_abs (m : Mbc5) : m.bank_high = CartMbc.mbc5_bank_high (absMbc5 m) :=
  (or_shift8 _ _ m.bank_low.toNat_lt).symm

theorem mbc5_window_abs (m : Mbc5) (len : Nat) (addr : UInt16) :
    absWindow (m.window len addr) = CartMbc.mbc5_window (absMbc5 m) len addr.toNat := by
  obtain ⟨en, lo, top, rb, rumble, motor⟩ := m
  cases en
  · rfl
  · exact ram_window_abs len rb.toNat addr

theorem mbc1_power_cycle_abs (m : Mbc1) :
    absMbc1 m.power_cycle = CartMbc.mbc1_power_cycle (absMbc1 m) := rfl

theorem mbc1_write_abs (m : Mbc1) (addr : UInt16) (v : UInt8) :
    absMbc1 (m.write addr v) = CartMbc.mbc1_write (absMbc1 m) addr.toNat v.toNat := by
  obtain ⟨en, b1, b2, mode, multi⟩ := m
  have en' : (v &&& 0x0F == 0x0A) = Nat.beq (Nat.land v.toNat 15) 10 := by rw [beq8, and8]; rfl
  have b31 : (v &&& 0x1F).toNat = Nat.land v.toNat 31 := by rw [and8]; rfl
  have z : (v &&& 0x1F == 0) = Nat.beq (Nat.land v.toNat 31) 0 := by rw [beq8, b31]; rfl
  have b3 : (v &&& 0x03).toNat = Nat.land v.toNat 3 := by rw [and8]; rfl
  have md : (v &&& 0x01 != 0) = !Nat.beq (Nat.land v.toNat 1) 0 := by rw [bne8, and8]; rfl
  have hk : addr.toNat / 8192 < 8 := by have := addr.toNat_lt; omega
  unfold Mbc1.write CartMbc.mbc1_write
  dsimp only
  rw [shr13]
  generalize addr.toNat / 8192 = k at hk ⊢
  match k, hk with
  | 0, _ => simp [absMbc1, en'] <;> kernel_rfl
  | 1, _ =>
    show absMbc1 _ = { absMbc1 _ with bank1 := match Nat.beq (Nat.land v.toNat 31) 0 with
      | true => 1
      | false => Nat.land v.toNat 31 }
    rw [z]
    cases Nat.beq (Nat.land v.toNat 31) 0
    · simp [absMbc1, b31]
    · rfl
  | 2, _ => simp [absMbc1, b3] <;> kernel_rfl
  | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => simp [absMbc1, md] <;> kernel_rfl

theorem mbc1_high_abs (m : Mbc1) : m.high = CartMbc.mbc1_high (absMbc1 m) := by
  obtain ⟨en, b1, b2, mode, multi⟩ := m
  cases multi <;> rfl

theorem mbc1_bank_low_abs (m : Mbc1) : m.bank_low = CartMbc.mbc1_bank_low (absMbc1 m) := by
  obtain ⟨en, b1, b2, mode, multi⟩ := m
  cases mode <;> cases multi <;> rfl

theorem mbc1_bank_high_abs (m : Mbc1) : m.bank_high = CartMbc.mbc1_bank_high (absMbc1 m) := by
  obtain ⟨en, b1, b2, mode, multi⟩ := m
  unfold Mbc1.bank_high CartMbc.mbc1_bank_high Mbc1.high CartMbc.mbc1_high
  cases multi <;>
  · simp only [absMbc1, Bool.false_eq_true, ↓reduceIte, and8]
    kernel_rfl

theorem mbc1_window_abs (m : Mbc1) (len : Nat) (addr : UInt16) :
    absWindow (m.window len addr) = CartMbc.mbc1_window (absMbc1 m) len addr.toNat := by
  obtain ⟨en, b1, b2, mode, multi⟩ := m
  cases en
  · rfl
  · cases mode
    · exact ram_window_abs len 0 addr
    · exact ram_window_abs len b2.toNat addr

theorem mbc2_write_abs (m : Mbc2) (addr : UInt16) (v : UInt8) :
    absMbc2 (m.write addr v) = CartMbc.mbc2_write (absMbc2 m) addr.toNat v.toNat := by
  obtain ⟨en, bank⟩ := m
  have hi : decide (0x4000 ≤ addr) = Nat.ble 16384 addr.toNat := le16 _ _
  have a8 : (addr &&& 0x0100 == 0) = Nat.beq (Nat.land addr.toNat 256) 0 := by
    rw [beq16, and16]; rfl
  have en' : (v &&& 0x0F == 0x0A) = Nat.beq (Nat.land v.toNat 15) 10 := by rw [beq8, and8]; rfl
  have b15 : (v &&& 0x0F).toNat = Nat.land v.toNat 15 := by rw [and8]; rfl
  have z : (v &&& 0x0F == 0) = Nat.beq (Nat.land v.toNat 15) 0 := by rw [beq8, b15]; rfl
  unfold Mbc2.write CartMbc.mbc2_write
  dsimp only
  rw [← hi, ← a8]
  by_cases h : 0x4000 ≤ addr
  · simp [h]
  · simp only [h, decide_false, ↓reduceIte]
    cases e : (addr &&& 0x0100 == 0)
    · have : Nat.beq (Nat.land v.toNat 15) 0 = (v &&& 0x0F == 0) := z.symm
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [this]
      cases e2 : (v &&& 0x0F == 0)
      · simp [absMbc2, b15]
      · rfl
    · simp only [↓reduceIte]
      rw [← en']
      rfl

theorem mbc2_window_abs (m : Mbc2) (len : Nat) (addr : UInt16) :
    absWindow (m.window len addr) = CartMbc.mbc2_window (absMbc2 m) addr.toNat := by
  obtain ⟨en, bank⟩ := m
  have e : (addr &&& 0x01FF).toNat = Nat.land addr.toNat 511 := by rw [and16]; rfl
  cases en
  · rfl
  · show CartState.CartWindow.WNibble (addr &&& 0x01FF).toNat = _
    rw [e]; rfl

theorem huc1_write_abs (m : Huc1) (addr : UInt16) (v : UInt8) :
    absHuc1 (m.write addr v) = CartMbc.huc1_write (absHuc1 m) addr.toNat v.toNat := by
  obtain ⟨ir, bank, rb, led⟩ := m
  have ir' : (v &&& 0x0F == 0x0E) = Nat.beq (Nat.land v.toNat 15) 14 := by rw [beq8, and8]; rfl
  have b63 : (v &&& 0x3F).toNat = Nat.land v.toNat 63 := by rw [and8]; rfl
  have b3 : (v &&& 0x03).toNat = Nat.land v.toNat 3 := by rw [and8]; rfl
  have hk : addr.toNat / 8192 < 8 := by have := addr.toNat_lt; omega
  unfold Huc1.write CartMbc.huc1_write
  dsimp only
  rw [shr13]
  generalize addr.toNat / 8192 = k at hk ⊢
  match k, hk with
  | 0, _ => simp [absHuc1, ir'] <;> kernel_rfl
  | 1, _ => simp [absHuc1, b63] <;> kernel_rfl
  | 2, _ => simp [absHuc1, b3] <;> kernel_rfl
  | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem huc1_window_abs (m : Huc1) (len : Nat) (addr : UInt16) :
    absWindow (m.window len addr) = CartMbc.huc1_window (absHuc1 m) len addr.toNat := by
  obtain ⟨ir, bank, rb, led⟩ := m
  cases ir
  · exact ram_window_abs len rb.toNat addr
  · rfl


/-! ## rtc.rt and mbc3.rt -/

theorem add_succ8 (x : UInt8) : (x + 1).toNat = (x.toNat + 1) % 256 := by simp [UInt8.toNat_add]

theorem and255 (n : Nat) : Nat.land n 255 = n % 256 := and255n n

theorem and1 (n : Nat) : Nat.land n 1 = n % 2 := Nat.and_one_is_mod n

theorem days_abs (r : Rtc) : r.days = CartRtc.days (absRtc r) := by
  have e : (r.days_high &&& 0x01).toNat = Nat.land r.days_high.toNat 1 := by rw [and8]; rfl
  show (r.days_high &&& 0x01).toNat * 256 + r.days_low.toNat =
    Nat.lor (Nat.land r.days_high.toNat 1 * 256) r.days_low.toNat
  rw [or_shift8 _ _ r.days_low.toNat_lt, e]

theorem days_lt512 (r : Rtc) : r.days < 512 := by
  have h : (r.days_high &&& 0x01).toNat < 2 := by
    rw [and8]; exact Nat.lt_succ_of_le Nat.and_le_right
  have := r.days_low.toNat_lt
  unfold Rtc.days
  omega

theorem add_days_abs (r : Rtc) (n : Nat) (hn : n < 9223372036854775808) :
    absRtc (r.add_days n) = CartRtc.add_days (absRtc r) n := by
  have hd := days_lt512 r
  have hm : (CartRtc.days (absRtc r) + n) % 18446744073709551616 = r.days + n := by
    rw [← days_abs]; omega
  have lo : (UInt8.ofNat ((r.days + n) % 256)).toNat = Nat.land (r.days + n) 255 := by
    rw [and255, UInt8.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))]
  have bit : (UInt8.ofNat ((r.days + n) / 256 % 2)).toNat = Nat.land ((r.days + n) / 256) 1 := by
    have : (r.days + n) / 256 % 2 < 2 := Nat.mod_lt _ (by decide)
    rw [and1, UInt8.toNat_ofNat_of_lt' (show (r.days + n) / 256 % 2 < UInt8.size by
      unfold UInt8.size; omega)]
  have le : Nat.ble 512 (r.days + n) = decide (512 ≤ r.days + n) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq]
  unfold CartRtc.add_days
  dsimp only
  rw [hm, le]
  unfold Rtc.add_days
  by_cases h : 512 ≤ r.days + n
  · simp only [h, ↓reduceIte, decide_true]
    have hi : ((r.days_high ||| 0x80) &&& 0xC0).toNat =
        Nat.land (Nat.lor r.days_high.toNat 128) 192 := by rw [and8, or8]; rfl
    simp only [absRtc, lo, or8, bit, hi]

  · simp only [h, ↓reduceIte, decide_false]
    have hi : (r.days_high &&& 0xC0).toNat = Nat.land r.days_high.toNat 192 := by rw [and8]; rfl
    simp only [absRtc, lo, or8, bit, hi]


/-- `second`'s three carries, each a test of the incremented register. -/
private theorem step_field (x m k : UInt8) :
    (((x + 1) &&& m != k) = !Nat.beq (Nat.land ((x.toNat + 1) % 256) m.toNat) k.toNat) ∧
    ((x + 1) &&& m).toNat = Nat.land ((x.toNat + 1) % 256) m.toNat := by
  refine ⟨?_, ?_⟩
  · rw [bne8, and8, add_succ8]
  · rw [and8, add_succ8]

theorem second_abs (r : Rtc) : absRtc r.second = CartRtc.second (absRtc r) := by
  have s := step_field r.seconds 0x3F 60
  have m := step_field r.minutes 0x3F 60
  have h := step_field r.hours 0x1F 24
  unfold Rtc.second CartRtc.second
  dsimp only
  show _ = (match Bool.not (Nat.beq (Nat.land ((r.seconds.toNat + 1) % 256) 63) 60) with
    | true => _
    | false => _)
  rw [show (63 : Nat) = (0x3F : UInt8).toNat from rfl, show (60 : Nat) = (60 : UInt8).toNat from rfl,
    ← s.1]
  cases e1 : ((r.seconds + 1) &&& 0x3F != 60) with
  | true =>
    simp only [↓reduceIte]
    show _ = { absRtc r with seconds := Nat.land ((r.seconds.toNat + 1) % 256) (0x3F : UInt8).toNat }
    rw [← s.2]; rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    unfold CartRtc.second_minutes
    dsimp only
    show _ = (match Bool.not (Nat.beq (Nat.land ((r.minutes.toNat + 1) % 256) (0x3F : UInt8).toNat)
        (60 : UInt8).toNat) with
      | true => _
      | false => _)
    rw [← m.1]
    cases e2 : ((r.minutes + 1) &&& 0x3F != 60) with
    | true =>
      simp only [↓reduceIte]
      show _ = { absRtc r with seconds := 0, minutes := Nat.land ((r.minutes.toNat + 1) % 256) 63 }
      rw [show (63 : Nat) = (0x3F : UInt8).toNat from rfl, ← m.2]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold CartRtc.second_hours
      dsimp only
      show _ = (match Bool.not (Nat.beq (Nat.land ((r.hours.toNat + 1) % 256) (0x1F : UInt8).toNat)
          (24 : UInt8).toNat) with
        | true => _
        | false => _)
      rw [← h.1]
      cases e3 : ((r.hours + 1) &&& 0x1F != 24) with
      | true =>
        simp only [↓reduceIte]
        show _ = { absRtc r with seconds := 0, minutes := 0, hours := Nat.land ((r.hours.toNat + 1) % 256) 31 }
        rw [show (31 : Nat) = (0x1F : UInt8).toNat from rfl, ← h.2]; rfl
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact add_days_abs _ 1 (by decide)

theorem out_of_range_abs (r : Rtc) : r.out_of_range = CartRtc.out_of_range (absRtc r) := by
  unfold Rtc.out_of_range CartRtc.out_of_range
  dsimp only
  rw [le8, le8, le8]; rfl

theorem add_seconds_abs (r : Rtc) (left : Nat) (hl : left < 1000000000000000000) :
    absRtc (r.add_seconds_in_range left) = CartRtc.add_in_range (absRtc r) left := by
  have a := r.seconds.toNat_lt
  have b := r.minutes.toNat_lt
  have c := r.hours.toNat_lt
  have u : ∀ n, n < 256 → (UInt8.ofNat n).toNat = n := fun n h => UInt8.toNat_ofNat_of_lt' h
  unfold Rtc.add_seconds_in_range CartRtc.add_in_range
  dsimp only
  rw [add_days_abs _ _ (by omega)]
  apply congrArg (fun x => CartRtc.add_days x _)
  show absRtc { r with seconds := _, minutes := _, hours := _ } = { absRtc r with
    seconds := CartRtc.total_seconds (absRtc r) left % 60,
    minutes := CartRtc.total_seconds (absRtc r) left / 60 % 60,
    hours := CartRtc.total_seconds (absRtc r) left / 3600 % 24 }
  have t : CartRtc.total_seconds (absRtc r) left =
      r.seconds.toNat + 60 * r.minutes.toNat + 3600 * r.hours.toNat + left % 86400 := rfl
  simp only [absRtc, t]
  rw [u _ (by omega), u _ (by omega), u _ (by omega)]
  rfl

theorem advance_seconds_abs (r : Rtc) (n : Nat) (hn : n < 1000000000000000000) :
    absRtc (r.advance_seconds n) = CartRtc.advance_seconds n (absRtc r) := by
  induction n generalizing r with
  | zero => exact add_seconds_abs r 0 hn
  | succ left ih =>
    unfold Rtc.advance_seconds CartRtc.advance_seconds
    rw [out_of_range_abs]
    cases CartRtc.out_of_range (absRtc r) with
    | true =>
      show absRtc (Rtc.advance_seconds r.second left) = CartRtc.advance_seconds left _
      rw [ih _ (by omega), second_abs]
    | false => exact add_seconds_abs r (left + 1) hn

theorem halted_abs (r : Rtc) : r.halted = CartRtc.halted (absRtc r) := by
  unfold Rtc.halted CartRtc.halted
  rw [bne8, and8]; rfl

theorem rtc_tick_abs (r : Rtc) : absRtc r.tick = CartRtc.tick (absRtc r) := by
  have s : (r.sub + 1).toNat = (r.sub.toNat + 1) % 4294967296 := by simp [UInt32.toNat_add]
  have le : decide (TICKS_PER_SECOND ≤ r.sub + 1) =
      Nat.ble 32768 ((r.sub.toNat + 1) % 4294967296) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq, UInt32.le_iff_toNat_le, s]; rfl
  unfold Rtc.tick CartRtc.tick
  dsimp only
  rw [halted_abs]
  cases CartRtc.halted (absRtc r) with
  | true => rfl
  | false =>
    show absRtc (if TICKS_PER_SECOND ≤ r.sub + 1 then Rtc.second { r with sub := 0 }
        else { r with sub := r.sub + 1 }) =
      (match Nat.ble 32768 ((r.sub.toNat + 1) % 4294967296) with
        | true => CartRtc.second { absRtc r with sub := 0 }
        | false => { absRtc r with sub := (r.sub.toNat + 1) % 4294967296 })
    rw [← le]
    by_cases h : TICKS_PER_SECOND ≤ r.sub + 1
    · simp only [h, ↓reduceIte, decide_true]
      exact second_abs _
    · simp only [h, ↓reduceIte, decide_false]
      rw [← s]; rfl

theorem rtc_advance_abs (r : Rtc) (ticks : Nat) (ht : ticks < 1000000000000000000) :
    absRtc (r.advance ticks) = CartRtc.advance (absRtc r) ticks := by
  have hs := r.sub.toNat_lt
  unfold Rtc.advance CartRtc.advance
  dsimp only
  rw [halted_abs]
  cases CartRtc.halted (absRtc r) with
  | true => rfl
  | false =>
    show absRtc (Rtc.advance_seconds _ _) = CartRtc.advance_seconds _ _
    rw [advance_seconds_abs _ _ (by omega)]
    apply congrArg
    have u : (UInt32.ofNat ((r.sub.toNat + ticks % 32768) % 32768)).toNat =
        (r.sub.toNat + ticks % 32768) % 32768 :=
      UInt32.toNat_ofNat_of_lt' (show _ < UInt32.size by unfold UInt32.size; omega)
    simp only [absRtc, u]


theorem latch_abs (r : Rtc) : absRtc r.latch = CartRtc.latch (absRtc r) := rfl

theorem rtc_read_abs (r : Rtc) (reg : UInt8) :
    (r.read reg).toNat = CartRtc.read (absRtc r) reg.toNat := by
  obtain ⟨s, m, h, dl, dh, sub, ⟨ls, lm, lh, ldl, ldh⟩⟩ := r
  have hk := reg.toNat_lt
  unfold Rtc.read CartRtc.read
  dsimp only
  generalize reg.toNat = k at hk ⊢
  match k with
  | 0 => show (ls &&& 0x3F).toNat = Nat.land ls.toNat 63; rw [and8]; rfl
  | 1 => show (lm &&& 0x3F).toNat = Nat.land lm.toNat 63; rw [and8]; rfl
  | 2 => show (lh &&& 0x1F).toNat = Nat.land lh.toNat 31; rw [and8]; rfl
  | 3 => rfl
  | _ + 4 => show (ldh &&& 0xC1).toNat = Nat.land ldh.toNat 193; rw [and8]; rfl

theorem rtc_write_abs (r : Rtc) (reg v : UInt8) :
    absRtc (r.write reg v) = CartRtc.write (absRtc r) reg.toNat v.toNat := by
  have a : (v &&& 0x3F).toNat = Nat.land v.toNat 63 := by rw [and8]; rfl
  have b : (v &&& 0x1F).toNat = Nat.land v.toNat 31 := by rw [and8]; rfl
  have c : (v &&& 0xC1).toNat = Nat.land v.toNat 193 := by rw [and8]; rfl
  unfold Rtc.write CartRtc.write
  dsimp only
  generalize reg.toNat = k
  match k with
  | 0 => show _ = { absRtc r with seconds := Nat.land v.toNat 63, sub := 0 }; rw [← a]; rfl
  | 1 => show _ = { absRtc r with minutes := Nat.land v.toNat 63 }; rw [← a]; rfl
  | 2 => show _ = { absRtc r with hours := Nat.land v.toNat 31 }; rw [← b]; rfl
  | 3 => rfl
  | _ + 4 => show _ = { absRtc r with days_high := Nat.land v.toNat 193 }; rw [← c]; rfl

theorem latch_write_abs (r : Rtc) (v : UInt8) :
    absRtc (Mbc3.latch_write r v) = CartMbc.mbc3_latch_write (absRtc r) v.toNat := by
  have one : (v == 1) = Nat.beq v.toNat 1 := by rw [beq8]; rfl
  have zero : (v == 0) = Nat.beq v.toNat 0 := by rw [beq8]; rfl
  unfold Mbc3.latch_write CartMbc.mbc3_latch_write
  rw [one, zero]
  show _ = { (match r.armed && Nat.beq v.toNat 1 with
    | true => CartRtc.latch (absRtc r)
    | false => absRtc r) with armed := Nat.beq v.toNat 0 }
  cases r.armed && Nat.beq v.toNat 1 <;> rfl

theorem mbc3_power_cycle_abs (m : Mbc3) :
    absMbc3 m.power_cycle = CartMbc.mbc3_power_cycle (absMbc3 m) := rfl

theorem mbc3_write_abs (m : Mbc3) (addr : UInt16) (v : UInt8) :
    absMbc3 (m.write addr v) = CartMbc.mbc3_write (absMbc3 m) addr.toNat v.toNat := by
  obtain ⟨en, bank, sel, m30, rtc, clk⟩ := m
  have en' : (v &&& 0x0F == 0x0A) = Nat.beq (Nat.land v.toNat 15) 10 := by rw [beq8, and8]; rfl
  have b7 : (v &&& 0x7F).toNat = Nat.land v.toNat 127 := by rw [and8]; rfl
  have b15 : (v &&& 0x0F).toNat = Nat.land v.toNat 15 := by rw [and8]; rfl
  have hk : addr.toNat / 8192 < 8 := by have := addr.toNat_lt; omega
  unfold Mbc3.write CartMbc.mbc3_write
  dsimp only
  rw [shr13]
  generalize addr.toNat / 8192 = k at hk ⊢
  match k, hk with
  | 0, _ => simp [absMbc3, en'] <;> kernel_rfl
  | 1, _ => cases m30 <;> simp [absMbc3, b7] <;> kernel_rfl
  | 2, _ => simp [absMbc3, b15] <;> kernel_rfl
  | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    cases rtc
    · rfl
    · show absMbc3 ⟨en, bank, sel, m30, true, Mbc3.latch_write clk v⟩ =
        { absMbc3 ⟨en, bank, sel, m30, true, clk⟩ with
          rtc := CartMbc.mbc3_latch_write (absRtc clk) v.toNat }
      rw [← latch_write_abs]
      rfl

theorem mbc3_bank_high_abs (m : Mbc3) (banks : Nat) :
    m.bank_high banks = CartMbc.mbc3_bank_high (absMbc3 m) := by
  have e : (m.bank == 0) = Nat.beq m.bank.toNat 0 := beq8 _ _
  unfold Mbc3.bank_high CartMbc.mbc3_bank_high
  dsimp only
  show _ = (match Nat.beq m.bank.toNat 0 with | true => 1 | false => m.bank.toNat)
  rw [e]
  cases Nat.beq m.bank.toNat 0 <;> rfl

theorem mbc3_window_abs (m : Mbc3) (len : Nat) (addr : UInt16) :
    absWindow (m.window len addr) = CartMbc.mbc3_window (absMbc3 m) len addr.toNat := by
  obtain ⟨en, bank, sel, m30, rtc, clk⟩ := m
  have ge : decide (8 ≤ sel) = Nat.ble 8 sel.toNat := le8 _ _
  have le : decide (sel ≤ 0x0C) = Nat.ble sel.toNat 12 := le8 _ _
  have lb : decide (len / 0x2000 ≤ sel.toNat) = Nat.ble (len / 8192) sel.toNat := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]
  have a7 : (sel &&& 0x07).toNat = Nat.land sel.toNat 7 := by rw [and8]; rfl
  cases en with
  | false => rfl
  | true =>
    show absWindow (if (rtc && decide (8 ≤ sel)) = true then
          (if sel ≤ 0x0C then Window.Rtc (sel - 8) else .Open)
        else if (rtc && decide (len / 0x2000 ≤ sel.toNat)) = true then .Open
        else ram_window len (sel &&& 0x07).toNat addr) =
      (match rtc && Nat.ble 8 sel.toNat with
        | true => CartMbc.mbc3_clock_window (absMbc3 ⟨true, bank, sel, m30, rtc, clk⟩)
        | false => match rtc && Nat.ble (len / 8192) sel.toNat with
          | true => .WOpen
          | false => CartMbc.ram_window len (Nat.land sel.toNat 7) addr.toNat)
    rw [← ge, ← lb, ← a7, ← ram_window_abs]
    cases h1 : (rtc && decide (8 ≤ sel)) with
    | true =>
      simp only [↓reduceIte]
      have h8 : 8 ≤ sel.toNat := by
        have : 8 ≤ sel := by simp at h1; exact h1.2
        exact UInt8.le_iff_toNat_le.mp this
      have sub : (sel - 8).toNat = sel.toNat - 8 := by
        have := sel.toNat_lt
        rw [UInt8.toNat_sub, show (8 : UInt8).toNat = 8 from rfl]; omega
      show _ = (match Nat.ble sel.toNat 12 with
        | true => CartState.CartWindow.WRtc (sel.toNat - 8)
        | false => .WOpen)
      rw [← le, ← sub]
      by_cases h : sel ≤ 0x0C
      · simp only [h, ↓reduceIte, decide_true]; rfl
      · simp only [h, ↓reduceIte, decide_false]; rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases rtc && decide (len / 0x2000 ≤ sel.toNat) <;> rfl

/-! ## mmm01.rt -/

theorem mmm01_mapped_abs (m : Mmm01) : m.mapped = CartMbc.mmm01_mapped (absMmm01 m) := by
  unfold Mmm01.mapped CartMbc.mmm01_mapped
  rw [bne8, and8]; rfl

theorem mmm01_rom_mask_abs (m : Mmm01) :
    m.rom_mask.toNat = CartMbc.mmm01_rom_mask (absMmm01 m) := by
  have s : (m.r3 >>> 1).toNat = m.r3.toNat / 2 := by
    simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  show ((m.r3 >>> 1) &&& 0x1E).toNat = Nat.land (m.r3.toNat / 2) 30
  rw [and8, s]; rfl

theorem mmm01_ram_mask_abs (m : Mmm01) :
    m.ram_mask.toNat = CartMbc.mmm01_ram_mask (absMmm01 m) := by
  have s : (m.r0 >>> 4).toNat = m.r0.toNat / 16 := by
    simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  show ((m.r0 >>> 4) &&& 0x03).toNat = Nat.land (m.r0.toNat / 16) 3
  rw [and8, s]; rfl

set_option maxRecDepth 4000 in
theorem not8 (x : UInt8) : (~~~x).toNat = 255 - x.toNat := by
  have all : ∀ n < 256, (~~~(UInt8.ofNat n)).toNat = 255 - n := by decide
  have h := all x.toNat x.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

theorem mmm01_write_abs (m : Mmm01) (addr : UInt16) (v : UInt8) :
    absMmm01 (m.write addr v) = CartMbc.mmm01_write (absMmm01 m) addr.toNat v.toNat := by
  have rm := mmm01_rom_mask_abs m
  have am := mmm01_ram_mask_abs m
  have mp := mmm01_mapped_abs m
  have c (x : UInt8) (k : UInt8) : (x &&& k).toNat = Nat.land x.toNat k.toNat := and8 x k
  have hk : addr.toNat / 8192 < 8 := by have := addr.toNat_lt; omega
  have z : (m.r2 &&& 0x40 == 0) = Nat.beq (Nat.land m.r2.toNat 64) 0 := by rw [beq8, and8]; rfl
  unfold Mmm01.write CartMbc.mmm01_write
  dsimp only
  rw [shr13]
  generalize addr.toNat / 8192 = k at hk ⊢
  match k, hk with
  | 0, _ =>
    show _ = CartMbc.mmm01_write0 (absMmm01 m) v.toNat
    unfold CartMbc.mmm01_write0
    dsimp only
    rw [← mp]
    cases m.mapped <;> simp only [absMmm01, or8, c, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true] <;> kernel_rfl
  | 1, _ =>
    show _ = CartMbc.mmm01_write1 (absMmm01 m) v.toNat
    unfold CartMbc.mmm01_write1
    dsimp only
    rw [← mp, ← rm]
    cases m.mapped <;> simp only [absMmm01, or8, c, not8, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true] <;> kernel_rfl
  | 2, _ =>
    show _ = CartMbc.mmm01_write2 (absMmm01 m) v.toNat
    unfold CartMbc.mmm01_write2
    dsimp only
    rw [← mp, ← am]
    cases m.mapped <;> simp only [absMmm01, or8, c, not8, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true] <;> kernel_rfl
  | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
    show _ = CartMbc.mmm01_write3 (absMmm01 m) v.toNat
    unfold CartMbc.mmm01_write3
    dsimp only
    have r3 : (if (!m.mapped) = true then (m.r3 &&& 0x01) ||| (v &&& 0x7E) else m.r3).toNat =
        CartMbc.mmm01_r3 (absMmm01 m) v.toNat := by
      show _ = (match Bool.not (CartMbc.mmm01_mapped (absMmm01 m)) with
        | true => Nat.lor (Nat.land m.r3.toNat 1) (Nat.land v.toNat 126)
        | false => m.r3.toNat)
      rw [← mp]
      cases m.mapped <;> simp only [or8, c, ↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true] <;> kernel_rfl
    have z' : (m.r2 &&& 0x40 == 0) = Nat.beq (Nat.land (absMmm01 m).r2 64) 0 := z
    rw [← z', ← r3]
    generalize (if (!m.mapped) = true then (m.r3 &&& 0x01) ||| (v &&& 0x7E) else m.r3) = x
    cases m.r2 &&& 0x40 == 0 <;> simp only [absMmm01, or8, c, ↓reduceIte, Bool.false_eq_true] <;> kernel_rfl

theorem mmm01_multiplex_abs (m : Mmm01) : m.multiplex = CartMbc.mmm01_multiplex (absMmm01 m) := by
  unfold Mmm01.multiplex CartMbc.mmm01_multiplex
  rw [bne8, and8]; rfl

theorem mmm01_mode_abs (m : Mmm01) : m.mode = CartMbc.mmm01_mode (absMmm01 m) := by
  unfold Mmm01.mode CartMbc.mmm01_mode
  rw [bne8, and8]; rfl

theorem mmm01_mid_abs (m : Mmm01) : m.mid = CartMbc.mmm01_mid (absMmm01 m) := by
  have s : (m.r1 >>> 5).toNat = m.r1.toNat / 32 := by
    simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  show ((m.r1 >>> 5) &&& 0x03).toNat = Nat.land (m.r1.toNat / 32) 3
  rw [and8, s]; rfl

theorem mmm01_high_abs (m : Mmm01) : m.high = CartMbc.mmm01_high (absMmm01 m) := by
  have s : (m.r2 >>> 4).toNat = m.r2.toNat / 16 := by
    simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  show ((m.r2 >>> 4) &&& 0x03).toNat = Nat.land (m.r2.toNat / 16) 3
  rw [and8, s]; rfl

theorem mmm01_ram_low_abs (m : Mmm01) : m.ram_low = CartMbc.mmm01_ram_low (absMmm01 m) := by
  have a : (m.r2 &&& 0x03).toNat = Nat.land m.r2.toNat 3 := by rw [and8]; rfl
  have b : (m.r2 &&& m.ram_mask).toNat = Nat.land m.r2.toNat (CartMbc.mmm01_ram_mask (absMmm01 m)) := by
    rw [and8, mmm01_ram_mask_abs]
  unfold Mmm01.ram_low CartMbc.mmm01_ram_low
  rw [mmm01_mode_abs]
  show _ = (match CartMbc.mmm01_mode (absMmm01 m) with
    | true => Nat.land m.r2.toNat 3
    | false => Nat.land m.r2.toNat (CartMbc.mmm01_ram_mask (absMmm01 m)))
  cases CartMbc.mmm01_mode (absMmm01 m) <;> simp [a, b]

theorem shl_or (a b i : Nat) : a ||| (b <<< i) = Nat.lor a (b * 2 ^ i) := by
  rw [Nat.shiftLeft_eq]; rfl

theorem mmm01_bank_low_abs (m : Mmm01) : m.bank_low = CartMbc.mmm01_bank_low (absMmm01 m) := by
  have f : (m.r1 &&& m.rom_mask).toNat = Nat.land m.r1.toNat (CartMbc.mmm01_rom_mask (absMmm01 m)) := by
    rw [and8, mmm01_rom_mask_abs]
  unfold Mmm01.bank_low CartMbc.mmm01_bank_low
  dsimp only
  rw [mmm01_mapped_abs, mmm01_multiplex_abs, mmm01_ram_low_abs, mmm01_mid_abs, mmm01_high_abs]
  cases CartMbc.mmm01_mapped (absMmm01 m) with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, f, shl_or]
    cases CartMbc.mmm01_multiplex (absMmm01 m) <;> kernel_rfl

theorem mmm01_five_abs (m : Mmm01) :
    (if ((m.r1 &&& 0x1F) &&& ~~~m.rom_mask == 0) = true then (m.r1 &&& 0x1F) ||| 1
      else m.r1 &&& 0x1F).toNat = CartMbc.mmm01_five (absMmm01 m) := by
  have l : (m.r1 &&& 0x1F).toNat = Nat.land m.r1.toNat 31 := by rw [and8]; rfl
  have z : ((m.r1 &&& 0x1F) &&& ~~~m.rom_mask == 0) =
      Nat.beq (Nat.land (Nat.land m.r1.toNat 31)
        (255 - CartMbc.mmm01_rom_mask (absMmm01 m))) 0 := by
    rw [beq8, and8, not8, l, mmm01_rom_mask_abs]; rfl
  unfold CartMbc.mmm01_five
  show _ = (match Nat.beq (Nat.land (Nat.land m.r1.toNat 31)
      (255 - CartMbc.mmm01_rom_mask (absMmm01 m))) 0 with
    | true => Nat.lor (Nat.land m.r1.toNat 31) 1
    | false => Nat.land m.r1.toNat 31)
  rw [← z, ← l]
  cases (m.r1 &&& 0x1F) &&& ~~~m.rom_mask == 0 <;> simp [or8] <;> rfl

theorem mmm01_bank_high_abs (m : Mmm01) : m.bank_high = CartMbc.mmm01_bank_high (absMmm01 m) := by
  have a : (m.r2 &&& 0x03).toNat = Nat.land m.r2.toNat 3 := by rw [and8]; rfl
  unfold Mmm01.bank_high CartMbc.mmm01_bank_high
  dsimp only
  rw [mmm01_mapped_abs, mmm01_multiplex_abs, mmm01_mid_abs, mmm01_high_abs]
  cases CartMbc.mmm01_mapped (absMmm01 m) with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, mmm01_five_abs, shl_or, a]
    show _ = Nat.lor (Nat.lor (CartMbc.mmm01_five (absMmm01 m))
      ((match CartMbc.mmm01_multiplex (absMmm01 m) with
        | true => Nat.land m.r2.toNat 3
        | false => CartMbc.mmm01_mid (absMmm01 m)) * 32)) (CartMbc.mmm01_high (absMmm01 m) * 128)
    cases CartMbc.mmm01_multiplex (absMmm01 m) <;> kernel_rfl

theorem mmm01_window_abs (m : Mmm01) (len : Nat) (addr : UInt16) :
    absWindow (m.window len addr) = CartMbc.mmm01_window (absMmm01 m) len addr.toNat := by
  have t : (m.r0 &&& 0x0F != 0x0A) = !Nat.beq (Nat.land m.r0.toNat 15) 10 := by rw [bne8, and8]; rfl
  have s : (m.r2 >>> 2).toNat = m.r2.toNat / 4 := by
    simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have h : ((m.r2 >>> 2) &&& 0x03).toNat = Nat.land (m.r2.toNat / 4) 3 := by rw [and8, s]; rfl
  unfold Mmm01.window CartMbc.mmm01_window
  dsimp only
  rw [t]
  show _ = (match Bool.not (Nat.beq (Nat.land m.r0.toNat 15) 10) with
    | true => CartState.CartWindow.WOpen
    | false => CartMbc.ram_window len (Nat.lor (match CartMbc.mmm01_multiplex (absMmm01 m) with
        | true => CartMbc.mmm01_mid (absMmm01 m)
        | false => CartMbc.mmm01_ram_low (absMmm01 m)) (Nat.land (m.r2.toNat / 4) 3 * 4)) addr.toNat)
  cases Nat.beq (Nat.land m.r0.toNat 15) 10 with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, shl_or, h]
    rw [ram_window_abs, mmm01_multiplex_abs, mmm01_mid_abs, mmm01_ram_low_abs]
    cases CartMbc.mmm01_multiplex (absMmm01 m) <;> rfl


/-! ## huc3.rt -/

theorem listGet_eq (l : List Nat) (i : Nat) : listGetElem? l i = l[i]? := by
  induction l generalizing i with
  | nil => rfl
  | cons a t ih =>
    cases i with
    | zero => rfl
    | succ i => simp [listGetElem?, ih]

theorem byte_at_eq (l : List Nat) (i : Nat) : CartHuc3.byte_at l i = (l[i]?).getD 0 := by
  unfold CartHuc3.byte_at
  dsimp only
  rw [listGet_eq]
  cases l[i]? <;> rfl

theorem bytes_length (b : ByteArray) : (bytes b).length = b.size := by
  simp [bytes, ByteArray.size]

theorem get_bang (b : ByteArray) (i : Nat) : (b.get! i).toNat = ((bytes b)[i]?).getD 0 := by
  cases b with
  | mk d =>
    show (d[i]!).toNat = _
    simp only [bytes, List.getElem?_map, Array.getElem?_toList]
    rw [getElem!_def]
    cases d[i]? <;> rfl

theorem byte_at_bytes (b : ByteArray) (i : Nat) :
    CartHuc3.byte_at (bytes b) i = (b.get! i).toNat := by
  rw [byte_at_eq, get_bang]

theorem bytes_set (b : ByteArray) (i : Nat) (v : UInt8) :
    bytes (b.set! i v) = (bytes b).set i v.toNat := by
  cases b with
  | mk d =>
    show (d.set! i v).toList.map _ = _
    simp [bytes, Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]

theorem huc3_power_cycle_abs (m : Huc3) :
    absHuc3 m.power_cycle = CartHuc3.huc3_power_cycle (absHuc3 m) := rfl

theorem huc3_write_abs (m : Huc3) (addr : UInt16) (v : UInt8) :
    absHuc3 (m.write addr v) = CartHuc3.huc3_write (absHuc3 m) addr.toNat v.toNat := by
  have a : (v &&& 0x0F).toNat = Nat.land v.toNat 15 := by rw [and8]; rfl
  have b : (v &&& 0x7F).toNat = Nat.land v.toNat 127 := by rw [and8]; rfl
  have c : (v &&& 0x03).toNat = Nat.land v.toNat 3 := by rw [and8]; rfl
  have hk : addr.toNat / 8192 < 8 := by have := addr.toNat_lt; omega
  unfold Huc3.write CartHuc3.huc3_write
  dsimp only
  rw [shr13]
  generalize addr.toNat / 8192 = k at hk ⊢
  match k, hk with
  | 0, _ => show _ = { absHuc3 m with mode := Nat.land v.toNat 15 }; rw [← a]; rfl
  | 1, _ => show _ = { absHuc3 m with bank := Nat.land v.toNat 127 }; rw [← b]; rfl
  | 2, _ => show _ = { absHuc3 m with ram_bank := Nat.land v.toNat 3 }; rw [← c]; rfl
  | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl

theorem huc3_window_abs (m : Huc3) (len : Nat) (addr : UInt16) :
    absWindow (m.window len addr) = CartHuc3.huc3_window (absHuc3 m) len addr.toNat := by
  have hk := m.mode.toNat_lt
  unfold Huc3.window CartHuc3.huc3_window
  dsimp only
  show _ = (match Nat.beq m.mode.toNat 0 with
    | true => CartHuc3.read_only (CartMbc.ram_window len m.ram_bank.toNat addr.toNat)
    | false => match Nat.beq m.mode.toNat 10 with
      | true => CartMbc.ram_window len m.ram_bank.toNat addr.toNat
      | false => match Nat.ble 11 m.mode.toNat && Nat.ble m.mode.toNat 14 with
        | true => CartState.CartWindow.WHuc3
        | false => CartState.CartWindow.WOpen)
  generalize m.mode.toNat = k at hk ⊢
  rw [← ram_window_abs]
  match k with
  | 0 =>
    show absWindow (match ram_window len m.ram_bank.toNat addr with
      | .Ram i => .RamRo i
      | _ => .Open) = CartHuc3.read_only (absWindow (ram_window len m.ram_bank.toNat addr))
    unfold ram_window
    cases len == 0 <;> rfl
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | 10 => rfl
  | 11 | 12 | 13 | 14 => rfl
  | _ + 15 =>
    have : Nat.ble (‹Nat› + 15) 14 = false := by
      cases h : Nat.ble (‹Nat› + 15) 14 with
      | false => rfl
      | true => rw [Nat.ble_eq] at h; omega
    simp only [this, Bool.and_false]
    rfl

theorem huc3_register_abs (m : Huc3) :
    m.register.toNat = CartHuc3.huc3_register (absHuc3 m) := by
  have hk := m.mode.toNat_lt
  have o : (0x80 ||| m.mailbox).toNat = Nat.lor 128 m.mailbox.toNat := by rw [or8]; rfl
  unfold Huc3.register CartHuc3.huc3_register
  dsimp only
  show _ = (match Nat.beq m.mode.toNat 11 || Nat.beq m.mode.toNat 12 with
    | true => Nat.lor 128 m.mailbox.toNat
    | false => match Nat.beq m.mode.toNat 13 with
      | true => 255
      | false => 192)
  generalize m.mode.toNat = k at hk ⊢
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => rfl
  | 11 | 12 => exact o
  | 13 => rfl
  | _ + 14 => rfl

theorem copy_abs (io : ByteArray) (frm dst k : Nat) :
    bytes ((List.range k).foldl (fun io i => io.set! (dst + i) (io.get! (frm + i))) io) =
      CartHuc3.copy_nibbles k (bytes io) frm dst := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [bytes_set, ← byte_at_bytes, ih]
    rfl

theorem huc3_extended_abs (m : Huc3) (arg : UInt8) :
    absHuc3 (m.extended arg) = CartHuc3.huc3_extended (absHuc3 m) arg.toNat := by
  have e0 : (arg == 0) = Nat.beq arg.toNat 0 := beq8 _ _
  have e1 : (arg == 1) = Nat.beq arg.toNat 1 := beq8 _ _
  have e2 : (arg == 2) = Nat.beq arg.toNat 2 := beq8 _ _
  have c0 : bytes (copy7 m.io 0x10 0) = CartHuc3.copy_nibbles 7 (bytes m.io) 16 0 :=
    copy_abs m.io 16 0 7
  have c1 : bytes (copy7 m.io 0 0x10) = CartHuc3.copy_nibbles 7 (bytes m.io) 0 16 :=
    copy_abs m.io 0 16 7
  unfold Huc3.extended CartHuc3.huc3_extended CartHuc3.extended_io
  dsimp only
  rw [show (absHuc3 m).io = bytes m.io from rfl, ← e0, ← e1, ← e2, ← c0, ← c1]
  cases arg == 0 with
  | true => kernel_rfl
  | false =>
    cases arg == 1 with
    | true => kernel_rfl
    | false => kernel_rfl

theorem huc3_execute_abs (m : Huc3) :
    absHuc3 m.execute = CartHuc3.huc3_execute (absHuc3 m) := by
  have arg : (m.mailbox &&& 0x0F).toNat = Nat.land m.mailbox.toNat 15 := by rw [and8]; rfl
  have op : (m.mailbox >>> 4).toNat = m.mailbox.toNat / 16 := by
    simp [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have hk : m.mailbox.toNat / 16 < 16 := by have := m.mailbox.toNat_lt; omega
  have nx : (m.index + 1).toNat = (m.index.toNat + 1) % 256 := add_succ8 _
  unfold Huc3.execute CartHuc3.huc3_execute
  dsimp only
  rw [op, show (absHuc3 m).mailbox / 16 = m.mailbox.toNat / 16 from rfl]
  generalize m.mailbox.toNat / 16 = k at hk ⊢
  match k with
  | 1 =>
    show absHuc3 { m with
        mailbox := (m.mailbox &&& 0x70) ||| (m.io.get! m.index.toNat &&& 0x0F)
        index := m.index + 1 } = CartHuc3.execute_read (absHuc3 m)
    have v : ((m.mailbox &&& 0x70) ||| (m.io.get! m.index.toNat &&& 0x0F)).toNat =
        Nat.lor (Nat.land m.mailbox.toNat 112)
          (Nat.land (CartHuc3.byte_at (bytes m.io) m.index.toNat) 15) := by
      rw [or8, and8, and8, byte_at_bytes]; rfl
    unfold CartHuc3.execute_read CartHuc3.next_index
    dsimp only
    show _ = { absHuc3 m with
      mailbox := (Nat.lor (Nat.land m.mailbox.toNat 112) (Nat.land (CartHuc3.byte_at (bytes m.io) m.index.toNat) 15))
      index := ((m.index.toNat + 1) % 256) }
    rw [← v, ← nx]; rfl
  | 3 =>
    have c : decide (m.index < 32) = Nat.blt m.index.toNat 32 := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq, UInt8.lt_iff_toNat_lt]; rfl
    have w : ∀ b : Bool,
        absHuc3 { m with
          io := (if b = true then m.io.set! m.index.toNat (m.mailbox &&& 15) else m.io)
          index := m.index + 1 } =
        { absHuc3 m with
          io := (match b with
            | true => (bytes m.io).set m.index.toNat (Nat.land m.mailbox.toNat 15)
            | false => bytes m.io)
          index := ((m.index.toNat + 1) % 256) } := by
      intro b
      rw [← nx, ← arg, ← bytes_set]
      cases b <;> rfl
    refine Eq.trans (b := absHuc3 { m with
        io := (if (decide (m.index < 32) || !m.high_read_only) = true
          then m.io.set! m.index.toNat (m.mailbox &&& 15) else m.io)
        index := m.index + 1 }) (by kernel_rfl) ((w _).trans ?_)
    rw [c]
    kernel_rfl
  | 4 =>
    have v : ((m.index &&& 0xF0) ||| (m.mailbox &&& 0x0F)).toNat =
        Nat.lor (Nat.land m.index.toNat 240) (Nat.land m.mailbox.toNat 15) := by
      rw [or8, and8, arg]; rfl
    refine Eq.trans (b := { absHuc3 m with
        index := ((m.index &&& 0xF0) ||| (m.mailbox &&& 0x0F)).toNat }) (by kernel_rfl)
      (Eq.trans (congrArg (fun i => ({ absHuc3 m with index := i } : CartState.Huc3)) v)
        (by kernel_rfl))
  | 5 =>
    have s : ((m.mailbox &&& 0x0F) <<< (4 : UInt8)).toNat = (Nat.land m.mailbox.toNat 15 * 16) % 256 := by
      rw [UInt8.toNat_shiftLeft, arg]
      simp [Nat.shiftLeft_eq]
    have v : ((m.index &&& (0x0F : UInt8)) ||| ((m.mailbox &&& 0x0F) <<< (4 : UInt8))).toNat =
        Nat.lor (Nat.land m.index.toNat 15) ((Nat.land m.mailbox.toNat 15 * 16) % 256) := by
      rw [or8, and8, s]; rfl
    refine Eq.trans (b := { absHuc3 m with
        index := ((m.index &&& (0x0F : UInt8)) ||| ((m.mailbox &&& 0x0F) <<< (4 : UInt8))).toNat })
      (by kernel_rfl)
      (Eq.trans (congrArg (fun i => ({ absHuc3 m with index := i } : CartState.Huc3)) v)
        (by kernel_rfl))
  | 6 =>
    show absHuc3 (m.extended (m.mailbox &&& 0x0F)) =
      CartHuc3.huc3_extended (absHuc3 m) (Nat.land m.mailbox.toNat 15)
    rw [huc3_extended_abs, arg]
  | 0 | 2 => rfl
  | _ + 7 => rfl

theorem huc3_write_register_abs (m : Huc3) (v : UInt8) :
    absHuc3 (m.write_register v) = CartHuc3.huc3_write_register (absHuc3 m) v.toNat := by
  have a : (v &&& 0x7F).toNat = Nat.land v.toNat 127 := by rw [and8]; rfl
  have z : (v &&& 0x01 == 0) = Nat.beq (Nat.land v.toNat 1) 0 := by rw [beq8, and8]; rfl
  have hk := m.mode.toNat_lt
  unfold Huc3.write_register CartHuc3.huc3_write_register
  dsimp only
  show _ = (match Nat.beq m.mode.toNat 11 with
    | true => { absHuc3 m with mailbox := Nat.land v.toNat 127 }
    | false => match Nat.beq m.mode.toNat 13 with
      | true => match Nat.beq (Nat.land v.toNat 1) 0 with
        | true => CartHuc3.huc3_execute (absHuc3 m)
        | false => absHuc3 m
      | false => absHuc3 m)
  generalize m.mode.toNat = k at hk ⊢
  match k with
  | 11 => show _ = { absHuc3 m with mailbox := Nat.land v.toNat 127 }; rw [← a]; rfl
  | 13 =>
    show absHuc3 (if (v &&& 0x01 == 0) = true then m.execute else m) =
      (match Nat.beq (Nat.land v.toNat 1) 0 with
        | true => CartHuc3.huc3_execute (absHuc3 m)
        | false => absHuc3 m)
    rw [z]
    cases Nat.beq (Nat.land v.toNat 1) 0
    · rfl
    · exact huc3_execute_abs m
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 12 => rfl
  | _ + 14 => rfl

theorem lor_add (a b i : Nat) (h : a < 2 ^ i) : Nat.lor a (b * 2 ^ i) = a + b * 2 ^ i := by
  have e := Nat.two_pow_add_eq_or_of_lt (i := i) h b
  have : b * 2 ^ i ||| a = b * 2 ^ i + a := by rw [Nat.mul_comm]; exact e.symm
  rw [Nat.or_comm, Nat.add_comm] at this
  exact this

theorem huc3_field_abs (m : Huc3) (at_ : Nat) :
    m.field at_ = CartHuc3.huc3_field (bytes m.io) at_ := by
  have n : ∀ i, (m.io.get! i &&& (0x0F : UInt8)).toNat = Nat.land (CartHuc3.byte_at (bytes m.io) i) 15 := by
    intro i; rw [and8, byte_at_bytes]; rfl
  have lt : ∀ i, Nat.land (CartHuc3.byte_at (bytes m.io) i) 15 < 16 :=
    fun i => Nat.lt_succ_of_le Nat.and_le_right
  have a := lt at_
  have b := lt (at_ + 1)
  have c := lt (at_ + 2)
  unfold Huc3.field CartHuc3.huc3_field
  dsimp only
  rw [n, n, n, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [lor_add _ _ 4 a, lor_add _ _ 8 (by omega)]

theorem huc3_set_field_abs (m : Huc3) (at_ v : Nat) :
    absHuc3 (m.set_field at_ v) = CartHuc3.huc3_set_field (absHuc3 m) at_ v := by
  have u : ∀ n, n < 16 → (UInt8.ofNat n).toNat = n :=
    fun n h => UInt8.toNat_ofNat_of_lt' (show n < UInt8.size by unfold UInt8.size; omega)
  have a : ∀ n, Nat.land n 15 = n % 16 := fun n => and_mask n 4 15 (by decide) (by decide)
  have io : bytes (((m.io.set! at_ (UInt8.ofNat (v % 16))).set! (at_ + 1)
        (UInt8.ofNat (v / 16 % 16))).set! (at_ + 2) (UInt8.ofNat (v / 256 % 16))) =
      CartHuc3.set_field_io (bytes m.io) at_ v := by
    unfold CartHuc3.set_field_io
    dsimp only
    rw [bytes_set, bytes_set, bytes_set, u _ (Nat.mod_lt _ (by decide)),
      u _ (Nat.mod_lt _ (by decide)), u _ (Nat.mod_lt _ (by decide)), a, a, a]
  show _ = { absHuc3 m with io := CartHuc3.set_field_io (bytes m.io) at_ v }
  rw [← io]; rfl

theorem huc3_field_lt (io : List Nat) (at_ : Nat) : CartHuc3.huc3_field io at_ < 4096 := by
  have lt : ∀ i, Nat.land (CartHuc3.byte_at io i) 15 < 16 :=
    fun i => Nat.lt_succ_of_le Nat.and_le_right
  have a := lt at_
  have b := lt (at_ + 1)
  have c := lt (at_ + 2)
  unfold CartHuc3.huc3_field
  dsimp only
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), lor_add _ _ 4 a,
    lor_add _ _ 8 (by omega)]
  omega

theorem huc3_advance_minutes_abs (m : Huc3) (n : Nat) (hn : n < 1000000000000000000) :
    absHuc3 (m.advance_minutes n) = CartHuc3.huc3_advance_minutes (absHuc3 m) n := by
  have f := huc3_field_lt (bytes m.io) 16
  have g := huc3_field_lt (bytes m.io) 19
  have z : (n == 0) = Nat.beq n 0 := by cases n <;> rfl
  have mt : CartHuc3.minute_total (absHuc3 m) n = m.field 0x10 + n % 1440 := by
    show (CartHuc3.huc3_field (bytes m.io) 16 + n % 1440) % 18446744073709551616 = _
    rw [huc3_field_abs]; omega
  have dt : CartHuc3.day_total (absHuc3 m) n =
      m.field 0x13 + n / 1440 + (m.field 0x10 + n % 1440) / 1440 := by
    show ((CartHuc3.huc3_field (bytes m.io) 19 + n / 1440) % 18446744073709551616 +
      CartHuc3.minute_total (absHuc3 m) n / 1440) % 18446744073709551616 = _
    rw [mt, huc3_field_abs, huc3_field_abs]; omega
  unfold Huc3.advance_minutes CartHuc3.huc3_advance_minutes
  dsimp only
  rw [z, mt, dt]
  cases Nat.beq n 0 with
  | true => rfl
  | false =>
    show absHuc3 ((m.set_field 0x10 _).set_field 0x13 _) = CartHuc3.huc3_set_field
      (CartHuc3.huc3_set_field (absHuc3 m) 16 _) 19 _
    rw [huc3_set_field_abs, huc3_set_field_abs]

theorem huc3_tick_abs (m : Huc3) : absHuc3 m.tick = CartHuc3.huc3_tick (absHuc3 m) := by
  have s : (m.sub + 1).toNat = (m.sub.toNat + 1) % 4294967296 := by simp [UInt32.toNat_add]
  have le : decide (TICKS_PER_MINUTE ≤ m.sub + 1) =
      Nat.ble 1966080 ((m.sub.toNat + 1) % 4294967296) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq, UInt32.le_iff_toNat_le, s]; rfl
  unfold Huc3.tick CartHuc3.huc3_tick
  dsimp only
  show _ = (match Nat.ble 1966080 ((m.sub.toNat + 1) % 4294967296) with
    | true => CartHuc3.huc3_advance_minutes { absHuc3 m with sub := 0 } 1
    | false => { absHuc3 m with sub := (m.sub.toNat + 1) % 4294967296 })
  rw [← le]
  by_cases h : TICKS_PER_MINUTE ≤ m.sub + 1
  · simp only [h, ↓reduceIte, decide_true]
    exact huc3_advance_minutes_abs { m with sub := 0 } 1 (by decide)
  · simp only [h, ↓reduceIte, decide_false]
    rw [← s]; rfl

theorem huc3_advance_abs (m : Huc3) (ticks : Nat) (ht : ticks < 1000000000000000000) :
    absHuc3 (m.advance ticks) = CartHuc3.huc3_advance (absHuc3 m) ticks := by
  have hs := m.sub.toNat_lt
  have u : (UInt32.ofNat ((m.sub.toNat + ticks % 1966080) % 1966080)).toNat =
      (m.sub.toNat + ticks % 1966080) % 1966080 :=
    UInt32.toNat_ofNat_of_lt' (show _ < UInt32.size by unfold UInt32.size; omega)
  unfold Huc3.advance CartHuc3.huc3_advance
  dsimp only
  rw [huc3_advance_minutes_abs _ _ (by omega)]
  apply congrArg (fun x => CartHuc3.huc3_advance_minutes x _)
  show _ = { absHuc3 m with sub := (m.sub.toNat + ticks % 1966080) % 1966080 }
  simp only [absHuc3, u]

/-! ## lib.rt -/

def absMbc : Mbc → CartState.CartMbc
  | .Plain m => .MPlain m.enable
  | .Mbc1 m => .M1 (absMbc1 m)
  | .Mbc2 m => .M2 (absMbc2 m)
  | .Mbc3 m => .M3 (absMbc3 m)
  | .Mbc5 m => .M5 (absMbc5 m)
  | .Huc1 m => .MHuc1 (absHuc1 m)
  | .Huc3 m => .MHuc3 (absHuc3 m)
  | .Mmm01 m => .MMmm01 (absMmm01 m)

def absCart (c : Cart) : CartState.CartCore :=
  { rom := bytes c.rom, cart_type := c.header.cart_type.toNat,
    ram_size_code := c.header.ram_size_code.toNat, mbc := absMbc c.mbc, ram := bytes c.ram,
    battery := c.battery, rtc_stamp := c.rtc_stamp.toNat }

theorem rom_bank_low_abs (c : Cart) : c.rom_bank_low = CartBoard.rom_bank_low (absMbc c.mbc) := by
  unfold Cart.rom_bank_low
  cases c.mbc with
  | Mbc1 m => exact mbc1_bank_low_abs m
  | Mmm01 m => exact mmm01_bank_low_abs m
  | _ => rfl

theorem rom_bank_high_abs (c : Cart) : c.rom_bank_high = CartBoard.rom_bank_high (absMbc c.mbc) := by
  unfold Cart.rom_bank_high
  cases c.mbc with
  | Mbc1 m => exact mbc1_bank_high_abs m
  | Mbc3 m => exact mbc3_bank_high_abs m _
  | Mbc5 m => exact mbc5_bank_high_abs m
  | Mmm01 m => exact mmm01_bank_high_abs m
  | _ => rfl

theorem rom_offset_abs (c : Cart) (addr : UInt16) :
    c.rom_offset addr = CartBoard.rom_offset (absCart c) addr.toNat := by
  have lt : decide (addr < 0x4000) = Nat.blt addr.toNat 16384 := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq, UInt16.lt_iff_toNat_lt]; rfl
  have a : (addr &&& 0x3FFF).toNat = Nat.land addr.toNat 16383 := by rw [and16]; rfl
  have bank : (if addr < 0x4000 then c.rom_bank_low else c.rom_bank_high) =
      CartBoard.bank_at (absCart c) addr.toNat := by
    show _ = (match Nat.blt addr.toNat 16384 with
      | true => CartBoard.rom_bank_low (absMbc c.mbc)
      | false => CartBoard.rom_bank_high (absMbc c.mbc))
    rw [← lt]
    by_cases h : addr < 0x4000
    · simp only [h, ↓reduceIte, decide_true, rom_bank_low_abs]
    · simp only [h, ↓reduceIte, decide_false, rom_bank_high_abs]
  unfold Cart.rom_offset CartBoard.rom_offset
  dsimp only
  rw [bank, a, show (absCart c).rom = bytes c.rom from rfl, bytes_length]
  rfl

theorem window_abs (c : Cart) (addr : UInt16) :
    absWindow (c.window addr) = CartBoard.window (absCart c) addr.toNat := by
  have l : (absCart c).ram = bytes c.ram := rfl
  have e : (absCart c).mbc = absMbc c.mbc := rfl
  unfold Cart.window CartBoard.window
  dsimp only
  rw [l, e, bytes_length]
  cases c.mbc with
  | Plain m => exact ram_window_abs _ 0 addr
  | Mbc1 m => exact mbc1_window_abs m _ addr
  | Mbc2 m => exact mbc2_window_abs m _ addr
  | Mbc3 m => exact mbc3_window_abs m _ addr
  | Mbc5 m => exact mbc5_window_abs m _ addr
  | Huc1 m => exact huc1_window_abs m _ addr
  | Huc3 m => exact huc3_window_abs m _ addr
  | Mmm01 m => exact mmm01_window_abs m _ addr

theorem read_window_abs (c : Cart) (w : Window) :
    (c.read_window w).map UInt8.toNat = CartBoard.read_window (absCart c) (absWindow w) := by
  have b : ∀ i, (c.ram.get! i).toNat = CartHuc3.byte_at (bytes c.ram) i :=
    fun i => (byte_at_bytes _ i).symm
  cases w with
  | Open => rfl
  | Ram i => exact congrArg some (b i)
  | RamRo i => exact congrArg some (b i)
  | Nibble i =>
    show some (0xF0 ||| c.ram.get! i).toNat = some (Nat.lor 240 (CartHuc3.byte_at (bytes c.ram) i))
    rw [or8, b]; rfl
  | Rtc reg =>
    show (match c.mbc with
      | .Mbc3 m => some (m.rtc.read reg)
      | _ => none).map UInt8.toNat = CartBoard.rtc_register (absMbc c.mbc) reg.toNat
    cases c.mbc with
    | Mbc3 m => exact congrArg some (rtc_read_abs m.rtc reg)
    | _ => rfl
  | Ir => rfl
  | Huc3 =>
    show (match c.mbc with
      | .Huc3 m => some m.register
      | _ => none).map UInt8.toNat = CartBoard.mailbox_register (absMbc c.mbc)
    cases c.mbc with
    | Huc3 m => exact congrArg some (huc3_register_abs m)
    | _ => rfl

private theorem hi_range (addr : UInt16) :
    (decide (0xA000 ≤ addr) && decide (addr < 0xC000)) =
      (Nat.ble 40960 addr.toNat && Nat.blt addr.toNat 49152) := by
  have a : decide (0xA000 ≤ addr) = Nat.ble 40960 addr.toNat := le16 _ _
  have b : decide (addr < 0xC000) = Nat.blt addr.toNat 49152 := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq, UInt16.lt_iff_toNat_lt]; rfl
  rw [a, b]

private theorem lo_range (addr : UInt16) : decide (addr < 0x8000) = Nat.blt addr.toNat 32768 := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq, UInt16.lt_iff_toNat_lt]; rfl

theorem read_driven_abs (c : Cart) (addr : UInt16) :
    (c.read_driven addr).map UInt8.toNat = CartBoard.read_driven (absCart c) addr.toNat := by
  unfold Cart.read_driven CartBoard.read_driven
  dsimp only
  show _ = (match Nat.blt addr.toNat 32768 with
    | true => some (CartHuc3.byte_at (bytes c.rom) (CartBoard.rom_offset (absCart c) addr.toNat))
    | false => match Nat.ble 40960 addr.toNat && Nat.blt addr.toNat 49152 with
      | true => CartBoard.read_window (absCart c) (CartBoard.window (absCart c) addr.toNat)
      | false => none)
  rw [← lo_range, ← hi_range, ← rom_offset_abs, ← window_abs, ← read_window_abs, byte_at_bytes]
  by_cases h : addr < 0x8000
  · simp only [h, ↓reduceIte, decide_true]; rfl
  · simp only [h, ↓reduceIte, decide_false]
    cases decide (0xA000 ≤ addr) && decide (addr < 0xC000) <;> rfl

theorem read_abs (c : Cart) (addr : UInt16) :
    (c.read addr).toNat = CartBoard.or_open (CartBoard.read_driven (absCart c) addr.toNat) := by
  rw [← read_driven_abs]
  unfold Cart.read
  cases c.read_driven addr <;> rfl

theorem write_register_abs (c : Cart) (addr : UInt16) (v : UInt8) :
    absCart (c.write_register addr v) =
      { absCart c with mbc := CartBoard.register_write (absMbc c.mbc) addr.toNat v.toNat } := by
  have m : absMbc (c.write_register addr v).mbc =
      CartBoard.register_write (absMbc c.mbc) addr.toNat v.toNat := by
    unfold Cart.write_register
    dsimp only
    cases c.mbc with
    | Plain m => rfl
    | Mbc1 m => exact congrArg _ (mbc1_write_abs m addr v)
    | Mbc2 m => exact congrArg _ (mbc2_write_abs m addr v)
    | Mbc3 m => exact congrArg _ (mbc3_write_abs m addr v)
    | Mbc5 m => exact congrArg _ (mbc5_write_abs m addr v)
    | Huc1 m => exact congrArg _ (huc1_write_abs m addr v)
    | Huc3 m => exact congrArg _ (huc3_write_abs m addr v)
    | Mmm01 m => exact congrArg _ (mmm01_write_abs m addr v)
  rw [← m]; rfl

private theorem with_mbc (c : Cart) (m : Mbc) :
    absCart { c with mbc := m } = { absCart c with mbc := absMbc m } := rfl

theorem write_window_abs (c : Cart) (w : Window) (v : UInt8) :
    absCart (c.write_window w v) = CartBoard.write_window (absCart c) (absWindow w) v.toNat := by
  have ram : ∀ r, absCart { c with ram := r } = { absCart c with ram := bytes r } := fun _ => rfl
  have nothing : ∀ m : Mbc, m = c.mbc → absCart c = { absCart c with mbc := absMbc m } := by
    intro m h; subst h; rfl
  cases w with
  | Open => rfl
  | Ram i =>
    show absCart { c with ram := c.ram.set! i v } =
      { absCart c with ram := (bytes c.ram).set i v.toNat }
    rw [ram, bytes_set]
  | RamRo i => rfl
  | Nibble i =>
    show absCart { c with ram := c.ram.set! i (v &&& 0x0F) } =
      { absCart c with ram := (bytes c.ram).set i (Nat.land v.toNat 15) }
    rw [ram, bytes_set, and8]; rfl
  | Rtc reg =>
    show absCart (match c.mbc with
        | .Mbc3 m => { c with mbc := .Mbc3 { m with rtc := m.rtc.write reg v } }
        | _ => c) =
      { absCart c with mbc := CartBoard.clock_write (absMbc c.mbc) reg.toNat v.toNat }
    cases h : c.mbc with
    | Mbc3 m =>
      show absCart { c with mbc := .Mbc3 { m with rtc := m.rtc.write reg v } } = _
      rw [with_mbc]
      show _ = { absCart c with mbc := .M3 { absMbc3 m with
        rtc := CartRtc.write (absRtc m.rtc) reg.toNat v.toNat } }
      rw [← rtc_write_abs]; rfl
    | _ => exact nothing _ h.symm
  | Ir =>
    show absCart (match c.mbc with
        | .Huc1 m => { c with mbc := .Huc1 { m with led := v &&& 0x01 != 0 } }
        | _ => c) = { absCart c with mbc := CartBoard.led_write (absMbc c.mbc) v.toNat }
    have l : (v &&& 0x01 != 0) = !Nat.beq (Nat.land v.toNat 1) 0 := by rw [bne8, and8]; rfl
    cases h : c.mbc with
    | Huc1 m =>
      show absCart { c with mbc := .Huc1 { m with led := v &&& 0x01 != 0 } } = _
      rw [with_mbc, l]; rfl
    | _ => exact nothing _ h.symm
  | Huc3 =>
    show absCart (match c.mbc with
        | .Huc3 m => { c with mbc := .Huc3 (m.write_register v) }
        | _ => c) = { absCart c with mbc := CartBoard.mailbox_write (absMbc c.mbc) v.toNat }
    cases h : c.mbc with
    | Huc3 m =>
      show absCart { c with mbc := .Huc3 (m.write_register v) } = _
      rw [with_mbc]
      show { absCart c with mbc := .MHuc3 (absHuc3 (m.write_register v)) } =
        { absCart c with mbc := .MHuc3 (CartHuc3.huc3_write_register (absHuc3 m) v.toNat) }
      rw [huc3_write_register_abs]
    | _ => exact nothing _ h.symm

/-- **A CPU write to the cartridge** is the specification's. -/
theorem write_abs (c : Cart) (addr : UInt16) (v : UInt8) :
    absCart (c.write addr v) = CartBoard.cart_write (absCart c) addr.toNat v.toNat := by
  unfold Cart.write CartBoard.cart_write
  dsimp only
  show _ = (match Nat.blt addr.toNat 32768 with
    | true => { absCart c with mbc := CartBoard.register_write (absMbc c.mbc) addr.toNat v.toNat }
    | false => match Nat.ble 40960 addr.toNat && Nat.blt addr.toNat 49152 with
      | true => CartBoard.write_window (absCart c) (CartBoard.window (absCart c) addr.toNat) v.toNat
      | false => absCart c)
  rw [← lo_range, ← hi_range, ← window_abs, ← write_window_abs, ← write_register_abs]
  by_cases h : addr < 0x8000
  · simp only [h, ↓reduceIte, decide_true]
  · simp only [h, ↓reduceIte, decide_false]
    cases decide (0xA000 ≤ addr) && decide (addr < 0xC000) <;> rfl

theorem tick_abs (c : Cart) : absCart c.tick = CartBoard.cart_tick (absCart c) := by
  have same : ∀ m : Mbc, c.mbc = m → CartBoard.board_tick (absMbc m) = absMbc m →
      absCart c = { absCart c with mbc := CartBoard.board_tick (absMbc c.mbc) } := by
    intro m h e; rw [h, e, ← h]; rfl
  show _ = { absCart c with mbc := CartBoard.board_tick (absMbc c.mbc) }
  unfold Cart.tick
  cases h : c.mbc with
  | Mbc3 m =>
    obtain ⟨en, bank, sel, m30, rtc, clk⟩ := m
    cases rtc with
    | false => exact (same _ h rfl).trans (by rw [h])
    | true =>
      show absCart { c with mbc := _ } = _
      rw [with_mbc]
      show _ = { absCart c with mbc := .M3 { absMbc3 ⟨en, bank, sel, m30, true, clk⟩ with
        rtc := CartRtc.tick (absRtc clk) } }
      rw [← rtc_tick_abs]; rfl
  | Huc3 m =>
    show absCart { c with mbc := .Huc3 m.tick } = _
    rw [with_mbc]
    show { absCart c with mbc := .MHuc3 (absHuc3 m.tick) } =
      { absCart c with mbc := .MHuc3 (CartHuc3.huc3_tick (absHuc3 m)) }
    rw [huc3_tick_abs]
  | _ => exact (same _ h rfl).trans (by rw [h])

theorem advance_abs (c : Cart) (t : Nat) (ht : t < 1000000000000000000) :
    absCart (c.advance t) = CartBoard.cart_advance (absCart c) t := by
  have same : ∀ m : Mbc, c.mbc = m → CartBoard.board_advance (absMbc m) t = absMbc m →
      absCart c = { absCart c with mbc := CartBoard.board_advance (absMbc c.mbc) t } := by
    intro m h e; rw [h, e, ← h]; rfl
  show _ = { absCart c with mbc := CartBoard.board_advance (absMbc c.mbc) t }
  unfold Cart.advance
  cases h : c.mbc with
  | Mbc3 m =>
    obtain ⟨en, bank, sel, m30, rtc, clk⟩ := m
    cases rtc with
    | false => exact (same _ h rfl).trans (by rw [h])
    | true =>
      show absCart { c with mbc := _ } = _
      rw [with_mbc]
      show _ = { absCart c with mbc := .M3 { absMbc3 ⟨en, bank, sel, m30, true, clk⟩ with
        rtc := CartRtc.advance (absRtc clk) t } }
      rw [← rtc_advance_abs _ _ ht]; rfl
  | Huc3 m =>
    show absCart { c with mbc := .Huc3 (m.advance t) } = _
    rw [with_mbc]
    show { absCart c with mbc := .MHuc3 (absHuc3 (m.advance t)) } =
      { absCart c with mbc := .MHuc3 (CartHuc3.huc3_advance (absHuc3 m) t) }
    rw [huc3_advance_abs _ _ ht]
  | _ => exact (same _ h rfl).trans (by rw [h])

theorem reset_abs (c : Cart) :
    absMbc c.reset_registers.mbc = CartBoard.reset_board (absMbc c.mbc) := by
  unfold Cart.reset_registers
  dsimp only
  cases c.mbc <;> rfl

theorem reset_registers_abs (c : Cart) :
    absCart c.reset_registers =
      { absCart c with mbc := CartBoard.reset_board (absMbc c.mbc) } := by
  rw [← reset_abs]; rfl

theorem fill_to_eq (l : List Nat) (v : Nat) :
    ∀ k ≤ l.length, CartBoard.fill_to k l v = List.replicate k v ++ l.drop k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    show (CartBoard.fill_to k l v).set k v = _
    rw [ih (by omega), List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self,
      List.drop_eq_getElem_cons (by omega : k < l.length), List.set_cons_zero, List.replicate_succ']
    simp

theorem fill_abs (m : Mbc) (h : Header) :
    (ram_shape h m).2.toNat = CartBoard.fill_of (absMbc m) := by
  cases m <;> rfl

theorem power_cycle_abs (c : Cart) :
    absCart c.power_cycle = CartBoard.power_cycle (absCart c) := by
  have len : (bytes c.ram).length = c.ram.size := bytes_length _
  show _ = (match c.battery with
    | true => { absCart c with mbc := CartBoard.reset_board (absMbc c.mbc) }
    | false => { absCart c with
        mbc := CartBoard.reset_board (absMbc c.mbc),
        ram := CartBoard.fill_to (bytes c.ram).length (bytes c.ram)
          (CartBoard.fill_of (CartBoard.reset_board (absMbc c.mbc))) })
  have filled : ∀ v : UInt8, bytes ⟨Array.replicate c.ram.size v⟩ =
      CartBoard.fill_to (bytes c.ram).length (bytes c.ram) v.toNat := by
    intro v
    rw [fill_to_eq _ _ _ (Nat.le_refl _), List.drop_length, List.append_nil, len]
    simp [bytes]
  have key : ∀ b : Bool,
      absCart (if b = true then c.reset_registers
        else { c.reset_registers with
          ram := ⟨Array.replicate c.ram.size (ram_shape c.header c.reset_registers.mbc).2⟩ }) =
      (match b with
        | true => { absCart c with mbc := CartBoard.reset_board (absMbc c.mbc) }
        | false => { absCart c with
            mbc := CartBoard.reset_board (absMbc c.mbc),
            ram := CartBoard.fill_to (bytes c.ram).length (bytes c.ram)
              (CartBoard.fill_of (CartBoard.reset_board (absMbc c.mbc))) }) := by
    intro b
    cases b with
    | true => exact reset_registers_abs c
    | false =>
      show { absCart c.reset_registers with
          ram := bytes ⟨Array.replicate c.ram.size (ram_shape c.header c.reset_registers.mbc).2⟩ } = _
      rw [filled, fill_abs, reset_abs, reset_registers_abs]
  exact key c.battery

end Ratboy.Cart
