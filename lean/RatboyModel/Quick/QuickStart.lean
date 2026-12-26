/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodPower
import RatboyModel.Ppu.GoodLy
/-! # The display unit runs at single speed after `Gb::power_on`

So `GoodLy.G k` (a double-speed condition) holds there. The proofs follow `GoodPower.good_fresh`. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

section Gb
variable {A : Type} [ApuPort A]
set_option linter.unusedSectionVars false

theorem ds_boot_ppu (W : WriteLaw) (gb : Gb Unit A) (c : BootChoice) (dmg : Bool) (h : Pre1 gb.ppu) :
    (boot_ppu gb c dmg).ppu.ppu.ds = false := by
  unfold boot_ppu
  dsimp only
  have hp : Pre1 (if dmg then
      PpuPort.write (PpuPort.write (write_palette (write_palette (write_palette
        (PpuPort.write (PpuPort.write gb.ppu 0xFF47 0xFC) 0xFF6C 0x01) 0xFF68 0 c.bg) 0xFF6A 0 c.obj0)
        0xFF6A 1 c.obj1) 0xFF68 0x88) 0xFF6A 0x90
      else PpuPort.write gb.ppu 0xFF47 0xFC) := by
    have h1 := pre1_write W gb.ppu 0xFF47 0xFC h.pre0
    split
    · exact pre1_write W _ _ _ (pre1_write W _ _ _ (pre1_palette W _ _ _ _ (pre1_palette W _ _ _ _
        (pre1_palette W _ _ _ _ (pre1_write W _ _ _ h1.pre0)))).pre0).pre0
    · exact h1
  generalize (if dmg then _ else _) = p at hp
  have hn := (c.lcd_dots + agb_t gb.config.is_agb).toNat_lt
  exact (good_boot_lcd W p (c.lcd_dots + agb_t gb.config.is_agb).toNat hp.good hp.ds (by rw [hp.cc]; unfold ROOM; simp only [UInt64.toNat_zero]; omega)).2.1

set_option maxRecDepth 100000 in
theorem ds_post_boot (W : WriteLaw) (gb : Gb Unit A) (h : Pre1 gb.ppu) : (post_boot gb).ppu.ppu.ds = false := by
  unfold post_boot
  dsimp only
  generalize hd : (gb.config.is_cgb && Cart_header_byte gb.cart 0x0143 &&& 0x80 == 0) = dmg
  generalize boot_choice _ _ _ _ _ _ dmg = c
  have h1 : Pre1 (boot_start gb dmg c).ppu := by
    have k : (boot_start gb dmg c).ppu = gb.ppu := by
      unfold boot_start; dsimp only; repeat' split
      all_goals rfl
    rw [k]; exact h
  have h2 : Pre1 (if gb.config.is_cgb then boot_clear (boot_start gb dmg c) else boot_start gb dmg c).ppu := by
    split
    · unfold boot_clear; dsimp only
      exact pre1_load_palettes _ _ _ (pre1_set_oam _ _ h1)
    · exact h1
  generalize (if gb.config.is_cgb then boot_clear (boot_start gb dmg c) else boot_start gb dmg c) = g2 at h2
  have h3 : Pre1 (boot_memory g2 dmg c.title_b).ppu := by
    unfold boot_memory; dsimp only; exact pre1_set_vram _ _ h2
  have g4 := ds_boot_ppu W (boot_memory g2 dmg c.title_b) c dmg h3
  generalize boot_ppu (boot_memory g2 dmg c.title_b) c dmg = g4' at g4
  have k : (boot_finish g4' dmg c).ppu =
      PpuPort.set_compat g4'.ppu (g4'.config.is_cgb && g4'.key0 &&& 0x04 != 0) := by
    unfold boot_finish; dsimp only; repeat' split
    all_goals rfl
  rw [k]
  exact (set_compat_same g4'.ppu.ppu _).ds.trans g4

set_option maxRecDepth 100000 in
theorem ds_fresh (W : WriteLaw) (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) : (fresh cart boot init config counters : Gb Unit A).ppu.ppu.ds = false := by
  unfold fresh
  dsimp only
  have st : ∀ (g : Gb Unit A) (has : Bool), Pre0 g.ppu →
      (if !has then post_boot (apply_io g init) else apply_io g init).ppu.ppu.ds = false := by
    intro g has h
    have h1 := pre1_apply_io W g init h
    cases has
    · exact ds_post_boot W _ h1
    · exact h1.ds
  refine st _ _ ?_
  have k := pre0_fresh_ppu config.is_cgb init
  generalize (fresh_ppu config.is_cgb init : Unit) = p0 at k ⊢
  exact k

theorem ds_power_on (W : WriteLaw) (cart : Cart.Cart) (boot : ByteArray) (init : InitData)
    (config : PowerOn) : (Ratboy.Gb.power_on cart boot init config : Gb Unit A).ppu.ppu.ds = false :=
  ds_fresh W _ _ _ _ _

end Gb

end Ratboy.Ppu.GoodPpu
