/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cart.Cart
import RatboyModel.Quick.Behind
import RatboyModel.Quick.Frame
/-! # The cartridge crystal does not move ROM

quick reads ROM through its own map (`Quick::rom_lo`/`rom_hi`) while the cartridge crystal stands
behind. Its ticks (the MBC3 clock, the HuC3 microcontroller's clock) never change the ROM or its
bank registers, so a ROM read is the same before and after them. -/

namespace Ratboy.Quick.CartRom

open Ratboy.Cart

theorem huc3_set_field_bank (m : Huc3) (i v : Nat) : (m.set_field i v).bank = m.bank := by
  unfold Huc3.set_field; repeat' split
  all_goals rfl

theorem huc3_tick_bank (m : Huc3) : (Huc3.tick m).bank = m.bank := by
  unfold Huc3.tick Huc3.advance_minutes
  dsimp only
  split
  · split
    · rfl
    · rw [huc3_set_field_bank, huc3_set_field_bank]
  · rfl

theorem tick_rom (c : Cart) : (Cart.tick c).rom = c.rom := by
  unfold Cart.tick; split
  · split <;> rfl
  · rfl
  · rfl

theorem tick_rom_offset (c : Cart) (a : UInt16) : (Cart.tick c).rom_offset a = c.rom_offset a := by
  unfold Cart.rom_offset
  have hl : (Cart.tick c).rom_bank_low = c.rom_bank_low := by
    unfold Cart.tick; split
    · split
      · rename_i m hm _; unfold Cart.rom_bank_low; rw [hm]
      · rfl
    · rename_i m hm; unfold Cart.rom_bank_low; rw [hm]
    · rfl
  have hh : (Cart.tick c).rom_bank_high = c.rom_bank_high := by
    unfold Cart.tick; split
    · split
      · rename_i m hm _; unfold Cart.rom_bank_high; rw [hm]; rfl
      · rfl
    · rename_i m hm; unfold Cart.rom_bank_high; rw [hm]; dsimp only; unfold Huc3.bank_high
      rw [huc3_tick_bank]
    · rfl
  rw [hl, hh, tick_rom]

theorem iter_tick_rom (n : Nat) (c : Cart) :
    (Behind.iter Cart.tick n c).rom = c.rom ∧
      ∀ a, (Behind.iter Cart.tick n c).rom_offset a = c.rom_offset a := by
  induction n generalizing c with
  | zero => exact ⟨rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih (Cart.tick c)
    exact ⟨h1.trans (tick_rom c), fun a => (h2 a).trans (tick_rom_offset c a)⟩

end Ratboy.Quick.CartRom

namespace Ratboy.Quick.CartRom
open Ratboy.Gb Ratboy.Gb.Clock
open Ratboy.Cart (Cart)

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- The ROM as the CPU maps it. -/
def SameRom (c c' : Cart) : Prop := c'.rom = c.rom ∧ ∀ a, c'.rom_offset a = c.rom_offset a

theorem SameRom.refl (c : Cart) : SameRom c c := ⟨rfl, fun _ => rfl⟩
theorem SameRom.trans {a b c : Cart} (x : SameRom a b) (y : SameRom b c) : SameRom a c :=
  ⟨y.1.trans x.1, fun i => (y.2 i).trans (x.2 i)⟩
theorem same_tick (c : Cart) : SameRom c (Cart.tick c) := ⟨tick_rom c, tick_rom_offset c⟩

theorem take_cart (g : Gb P A) : (take_ppu_irqs g).cart = g.cart := by
  unfold take_ppu_irqs; dsimp only; repeat' split
  all_goals rfl

theorem count_frame_cart (g : Gb P A) : (count_frame g).cart = g.cart := by
  unfold count_frame blit paint_blank; dsimp only; repeat' split
  all_goals rfl

theorem dot_cart (g : Gb P A) : (dot g).cart = g.cart := by
  unfold dot; dsimp only
  have h1 := take_cart { g with ppu := DmaPpu.dot g.ppu }
  generalize take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu } = x at h1
  have h2 : (if DmaPpu.vblank_started x.ppu = true then count_frame x else x).cart = g.cart := by
    split
    · rw [count_frame_cart]; exact h1
    · exact h1
  generalize (if DmaPpu.vblank_started x.ppu = true then count_frame x else x) = y at h2
  split
  · exact h2
  · exact h2

theorem tick_cart (g : Gb P A) : SameRom g.cart (tick g).cart := by
  rw [Frame.tick_parts3]
  have hb : (Frame.bump g).cart = g.cart := rfl
  generalize Frame.bump g = x at hb
  have hd : (Frame.dot_step x).cart = g.cart := by
    unfold Frame.dot_step; split
    · rw [dot_cart, hb]
    · exact hb
  generalize Frame.dot_step x = y at hd
  unfold Frame.cart_step; split
  · show SameRom g.cart (Cart.tick y.cart); rw [hd]; exact same_tick _
  · rw [hd]; exact SameRom.refl _

theorem counter_t_cart (g : Gb P A) : (counter_t g).cart = g.cart := by
  unfold counter_t apply_edges; dsimp only; repeat' split
  all_goals rfl

theorem ticks_n_cart (n : Nat) (g : Gb P A) : SameRom g.cart (ticks_n n g).cart := by
  induction n generalizing g with
  | zero => exact SameRom.refl _
  | succ n ih => exact (tick_cart g).trans (ih (tick g))

/-- **The T-cycles keep the ROM map.** -/
theorem run_t_rom (n : Nat) (g : Gb P A) : SameRom g.cart (run_t n g).cart := by
  induction n generalizing g with
  | zero => exact SameRom.refl _
  | succ n ih =>
    have h1 : SameRom g.cart (t_cycle g).cart := by
      unfold t_cycle; dsimp only
      have := ticks_n_cart (ticks_per_t (counter_t g)) (counter_t g)
      rw [counter_t_cart] at this; exact this
    exact h1.trans (ih (t_cycle g))

theorem iter_rom (n : Nat) (c : Cart) : SameRom c (Behind.iter Cart.tick n c) :=
  ⟨(iter_tick_rom n c).1, (iter_tick_rom n c).2⟩

end Ratboy.Quick.CartRom
