/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cart.Cart
/-! Size bounds of the ROM that `Cart.new` accepts. -/

namespace Ratboy.Cart

theorem new_size_extract (a : ByteArray) (i j : Nat) :
    (a.extract i j).size = min j a.size - i := by
  have e : (a.extract i j).data = a.data.extract i (i + (j - i)) := by
    unfold ByteArray.extract ByteArray.copySlice
    simp [ByteArray.empty, ByteArray.emptyWithCapacity]
  show (a.extract i j).data.size = min j a.data.size - i
  rw [e, Array.size_extract]
  omega

theorem new_size_append (a c : ByteArray) : (a ++ c).size = a.size + c.size := by
  show (ByteArray.copySlice c 0 a a.size c.size false).data.size = a.data.size + c.data.size
  unfold ByteArray.copySlice
  show (a.data.extract 0 a.data.size ++ c.data.extract 0 (0 + c.data.size)
    ++ a.data.extract (a.data.size + min c.data.size (c.data.size - 0)) a.data.size).size = _
  rw [Array.size_append, Array.size_append, Array.size_extract, Array.size_extract,
    Array.size_extract]
  omega

theorem filled_go_size_ge (n : Nat) (fuel : Nat) (b : ByteArray) (h : n ≤ b.size * 2 ^ fuel) :
    n ≤ (filled.go n fuel b).size := by
  induction fuel generalizing b with
  | zero =>
    simp only [filled.go]
    simpa using h
  | succ fuel ih =>
    simp only [filled.go]
    split
    · apply ih
      have e : (b ++ b).size * 2 ^ fuel = b.size * 2 ^ (fuel + 1) := by
        rw [new_size_append, ← Nat.two_mul, Nat.pow_succ, Nat.mul_comm 2 b.size,
          Nat.mul_assoc, Nat.mul_comm 2 (2 ^ fuel)]
      rw [e]; exact h
    · omega

theorem filled_size_ge (n : Nat) (v : UInt8) (hn : n ≤ 2 ^ 64) : n ≤ (filled n v).size := by
  have hb : (ByteArray.empty.push v).size = 1 := rfl
  have h : n ≤ (filled.go n 64 (ByteArray.empty.push v)).size :=
    filled_go_size_ge n 64 _ (by rw [hb, Nat.one_mul]; exact hn)
  unfold filled
  rw [new_size_extract]
  omega

theorem filled_size_le (n : Nat) (v : UInt8) : (filled n v).size ≤ n := by
  unfold filled
  rw [new_size_extract]
  omega

theorem pad_size_ge (len fuel size : Nat) : size ≤ pad_size len fuel size := by
  induction fuel generalizing size with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    unfold pad_size
    split
    · have := ih (size * 2)
      omega
    · exact Nat.le_refl _

theorem pad_size_le (len fuel size : Nat) (hl : len ≤ 2 ^ 23) (hs : size ≤ 2 ^ 24) :
    pad_size len fuel size ≤ 2 ^ 24 := by
  induction fuel generalizing size with
  | zero => exact hs
  | succ fuel ih =>
    unfold pad_size
    split
    · apply ih
      omega
    · exact hs

theorem pad_size_bounds (image : ByteArray) (h : image.size ≤ 2 ^ 23) :
    2 * BANK ≤ (pad image).size ∧ (pad image).size ≤ 2 ^ 24 := by
  have hB : 2 * BANK = 32768 := rfl
  have h1 := pad_size_ge image.size 16 (2 * BANK)
  have h2 := pad_size_le image.size 16 (2 * BANK) h (by rw [hB]; decide)
  unfold pad
  dsimp only
  rw [new_size_append]
  generalize pad_size image.size 16 (2 * BANK) = s at h1 h2 ⊢
  have h3 := filled_size_le (s - image.size) 0xFF
  have h4 := filled_size_ge (s - image.size) 0xFF (by
    have : (2:Nat) ^ 24 ≤ 2 ^ 64 := by decide
    omega)
  constructor
  · omega
  · omega

theorem menu_to_end_size (rom : ByteArray) (h : 2 * BANK ≤ rom.size) :
    (menu_to_end rom).size = rom.size := by
  unfold menu_to_end
  dsimp only
  rw [new_size_append, new_size_extract, new_size_extract]
  omega

/-- The ROM of a loaded cartridge holds at least two banks and at most 16 MiB. -/
theorem new_rom_size (image : ByteArray) (c : Cart) (h : Cart.new image = .ok c) :
    2 * BANK ≤ c.rom.size ∧ c.rom.size ≤ 2 ^ 24 := by
  unfold Cart.new at h
  split at h
  · cases h
  split at h
  · cases h
  next hbig =>
  have hlen : image.size ≤ 2 ^ 23 := by
    have : 512 * BANK = 2 ^ 23 := rfl
    omega
  have hp := pad_size_bounds image hlen
  dsimp only at h
  generalize pad image = p at h hp
  obtain ⟨q, hq⟩ : ∃ q : ByteArray × Nat,
      (if mmm01_at_end p = true then (p, p.size - 2 * BANK)
        else
          if (decide (0x0B ≤ p.get! 0x147) && decide (p.get! 0x147 ≤ 0x0D)
              && decide (2 * BANK < p.size)) = true then
            (menu_to_end p, (menu_to_end p).size - 2 * BANK)
          else (p, 0)) = q := ⟨_, rfl⟩
  have hsize : q.1.size = p.size := by
    rw [← hq]
    split
    · rfl
    split
    · exact menu_to_end_size p hp.1
    · rfl
  rw [hq] at h
  split at h
  · cases h
  cases h
  show 2 * BANK ≤ q.1.size ∧ q.1.size ≤ 2 ^ 24
  rw [hsize]
  exact hp

theorem new_rom_bounds (image : ByteArray) (c : Cart) (h : Cart.new image = .ok c) :
    BANK ≤ c.rom.size ∧ c.rom.size < 2 ^ 62 := by
  have hs := new_rom_size image c h
  have : (2:Nat) ^ 24 < 2 ^ 62 := by decide
  have hB : BANK ≤ 2 * BANK := by decide
  exact ⟨Nat.le_trans hB hs.1, Nat.lt_of_le_of_lt hs.2 this⟩

end Ratboy.Cart
