/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodHdma
/-! **`Kc` through the simple register and VRAM writes**: the palette writes, SCY, the field-only
registers and a CPU write to VRAM. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

set_option maxRecDepth 4000

attribute [local irreducible] Lcd.update Lcd.cgbp_accessible Lcd.vram_writable
  Lcd.m0_time_of_current_line Predict.predicted_next_xpos_time

theorem kc_vram_writable (cc : UInt64) (q : Core) : Kc cc q (Lcd.vram_writable q cc).1 := by
  unfold Lcd.vram_writable
  dsimp only
  refine (kc_update cc q).trans ?_
  split
  · exact Kc.refl _ _
  · split
    · exact Kc.refl _ _
    · split
      · exact Kc.refl _ _
      · exact kc_m0 _ _

/-- A step that changes only the palette arrays. -/
theorem kc_pal (cc : UInt64) (q : Core) (a b : ByteArray) (c d : Array UInt16) :
    Kc cc q { q with bg_pal := a, obj_pal := b, bg_palette := c, sp_palette := d } :=
  Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)

/-- `set_dmg` changes only the two colour arrays. -/
theorem set_dmg_go_shape (which data : UInt8) : ∀ (fuel i : Nat) (p : Core),
    ∃ c d, Palette.set_dmg.go which data fuel i p = { p with bg_palette := c, sp_palette := d } := by
  intro fuel
  induction fuel with
  | zero => intro i p; exact ⟨p.bg_palette, p.sp_palette, by unfold Palette.set_dmg.go; rfl⟩
  | succ n ih =>
    intro i p
    unfold Palette.set_dmg.go
    split
    · dsimp only
      split
      all_goals
        obtain ⟨c, d, h⟩ := ih (i + 1) _
        exact ⟨c, d, h.trans rfl⟩
    · exact ⟨p.bg_palette, p.sp_palette, rfl⟩

theorem kc_set_dmg (cc : UInt64) (q : Core) (which data : UInt8) : Kc cc q (Palette.set_dmg q which data) := by
  unfold Palette.set_dmg
  obtain ⟨c, d, h⟩ := set_dmg_go_shape which data 4 0 q
  rw [h]
  exact kc_pal cc q q.bg_pal q.obj_pal c d

theorem kc_dmg_palette_change (cc : UInt64) (q : Core) (which v : UInt8) :
    Kc cc q (Palette.dmg_palette_change q which v) := by
  unfold Palette.dmg_palette_change
  dsimp only
  refine Kc.trans ?_ (kc_set_dmg cc _ which v)
  split
  · exact kc_pal cc q _ q.obj_pal q.bg_palette q.sp_palette
  · exact kc_pal cc q q.bg_pal _ q.bg_palette q.sp_palette
  · exact kc_pal cc q q.bg_pal _ q.bg_palette q.sp_palette

theorem kc_cgb_color_change (cc : UInt64) (q : Core) (bg : Bool) (index : Nat) (v : UInt8) :
    Kc cc q (Palette.cgb_color_change q bg index v) := by
  unfold Palette.cgb_color_change
  dsimp only
  split
  · exact kc_pal cc q _ q.obj_pal _ q.sp_palette
  · exact kc_pal cc q q.bg_pal _ q.bg_palette _

theorem kc_write_dmg_palette (q : Core) (which v : UInt8) :
    Kc q.cc q (Lcd.write_dmg_palette q which v q.cc) := by
  unfold Lcd.write_dmg_palette
  dsimp only
  have K : Kc q.cc q (if !q.cgb || q.cgb_dmg then
      Palette.dmg_palette_change (Lcd.update q q.cc) which v else q) :=
    Kc.ite ((kc_update q.cc q).trans (kc_dmg_palette_change q.cc _ which v)) (Kc.refl _ q)
  generalize (if !q.cgb || q.cgb_dmg then
      Palette.dmg_palette_change (Lcd.update q q.cc) which v else q) = p at K ⊢
  refine K.trans ?_
  split <;> exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)

theorem kc_write_color (q : Core) (bg : Bool) (v : UInt8) : Kc q.cc q (Lcd.write_color q bg v q.cc) := by
  unfold Lcd.write_color
  split
  · exact Kc.refl _ q
  · dsimp only
    generalize (if bg = true then q.io_bcps else q.io_ocps) = reg
    generalize (if bg = true then q.bg_pal.get! (reg &&& 0x3F).toNat
      else q.obj_pal.get! (reg &&& 0x3F).toNat) = current
    have K : Kc q.cc q (if current != v then
        if (Lcd.cgbp_accessible q q.cc).2 then
          Palette.cgb_color_change (Lcd.update (Lcd.cgbp_accessible q q.cc).1 q.cc) bg (reg &&& 0x3F).toNat v
        else (Lcd.cgbp_accessible q q.cc).1
        else q) := by
      refine Kc.ite (Kc.ite ?_ (kc_cgbp q.cc q)) (Kc.refl _ q)
      exact ((kc_cgbp q.cc q).trans (kc_update q.cc _)).trans (kc_cgb_color_change q.cc _ bg _ v)
    generalize (if current != v then
        if (Lcd.cgbp_accessible q q.cc).2 then
          Palette.cgb_color_change (Lcd.update (Lcd.cgbp_accessible q q.cc).1 q.cc) bg (reg &&& 0x3F).toNat v
        else (Lcd.cgbp_accessible q q.cc).1
        else q) = p at K ⊢
    refine K.trans ?_
    refine Kc.ite ?_ ?_ <;> exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)

theorem kc_scy (q : Core) (v : UInt8) : Kc q.cc q { Lcd.scy_change q v q.cc with io_scy := v } := by
  intro ec r d G
  have h2 : (2 * Lcd.cgbu q).toNat ≤ 2 := by unfold Lcd.cgbu; split <;> decide
  have hadd : (q.cc + 2 * Lcd.cgbu q).toNat = q.cc.toNat + (2 * Lcd.cgbu q).toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  have K : Kc q.cc q { Lcd.scy_change q v q.cc with io_scy := v } := by
    unfold Lcd.scy_change
    refine (kc_update_at q.cc (q.cc + 2 * Lcd.cgbu q) q ?_ ?_).trans
      (Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl))
    · rw [hadd]; exact Nat.le_add_right _ _
    · rw [hadd]; exact Nat.add_le_add_left h2 _
  exact K ec r d G

theorem kc_write_reg_simple (q : Core) (a : UInt16) (v : UInt8)
    (ha : a = 0xFF46 ∨ a = 0xFF4F ∨ a = 0xFF68 ∨ a = 0xFF6A ∨ a = 0xFF6C ∨ a = 0xFF42 ∨ a = 0xFF47 ∨
      a = 0xFF48 ∨ a = 0xFF49 ∨ a = 0xFF69 ∨ a = 0xFF6B) : Kc q.cc q (Lcd.write_reg q a v q.cc) := by
  have F : ∀ q' : Core, q'.r717_pixels = q.r717_pixels → q'.pend_n = q.pend_n → q'.ly = q.ly →
      q'.lcdc = q.lcdc → q'.cc = q.cc → q'.ds = q.ds → q'.now = q.now → q'.cycles = q.cycles →
      q'.ly_time = q.ly_time → q'.ev = q.ev → q'.lyc_time = q.lyc_time → q'.ev_ly = q.ev_ly →
      (RunBounds.Bnd q → RunBounds.Bnd q') → Kc q.cc q q' :=
    fun _ a b c d e f g h i j k l m => Kc.fields a b c d e f g h i j k l m
  rcases ha with h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact F _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)
  · show Kc q.cc q (if q.cgb && !q.cgb_dmg then { q with vram_bank := v &&& 1, io_vbk := 0xFE ||| v } else q)
    exact Kc.ite (F _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)) (Kc.refl _ q)
  · show Kc q.cc q (if q.cgb then { q with io_bcps := v ||| 0x40 } else q)
    exact Kc.ite (F _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)) (Kc.refl _ q)
  · show Kc q.cc q (if q.cgb then { q with io_ocps := v ||| 0x40 } else q)
    exact Kc.ite (F _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)) (Kc.refl _ q)
  · show Kc q.cc q (if q.cgb then { q with io_opri := v ||| 0xFE } else q)
    exact Kc.ite (F _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)) (Kc.refl _ q)
  · exact kc_scy q v
  · exact kc_write_dmg_palette q 0 v
  · exact kc_write_dmg_palette q 1 v
  · exact kc_write_dmg_palette q 2 v
  · exact kc_write_color q true v
  · exact kc_write_color q false v

theorem kc_write_reg_other (q : Core) (a : UInt16) (v : UInt8)
    (h : a ∉ ([0xFF40, 0xFF41, 0xFF42, 0xFF43, 0xFF45, 0xFF46, 0xFF47, 0xFF48, 0xFF49, 0xFF4A, 0xFF4B,
      0xFF4F, 0xFF68, 0xFF6A, 0xFF69, 0xFF6B, 0xFF6C] : List UInt16)) :
    Kc q.cc q (Lcd.write_reg q a v q.cc) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  apply Kc.of_eq
  -- `split` on the address match times out; unfold the matcher to its `if` chain instead
  delta Lcd.write_reg
  unfold Lcd.write_reg.match_1
  rw [dif_neg h1, dif_neg h2, dif_neg h3, dif_neg h4, dif_neg h5, dif_neg h6, dif_neg h7, dif_neg h8, dif_neg h9, dif_neg h10, dif_neg h11, dif_neg h12, dif_neg h13, dif_neg h14, dif_neg h15, dif_neg h16, dif_neg h17]

theorem kc_cpu_write_vram (q : Core) (a : UInt16) (v : UInt8) (ha : (a ≥ 0x8000 && a ≤ 0x9FFF) = true) :
    Kc q.cc q (Lcd.cpu_write q a v) := by
  unfold Lcd.cpu_write
  dsimp only
  rw [if_pos ha]
  refine Kc.ite ?_ (kc_vram_writable q.cc q)
  refine ((kc_vram_writable q.cc q).trans (kc_update q.cc _)).trans ?_
  generalize Lcd.update (Lcd.vram_writable q q.cc).1 q.cc = p
  exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)

end Ratboy.Ppu.GoodPpu
