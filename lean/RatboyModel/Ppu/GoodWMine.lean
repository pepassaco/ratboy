/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodWr
import RatboyModel.Ppu.GoodWSimple
/-! **`GC` through the scroll and window writers and the CPU's OAM write**: catch-ups to at most
`cc + 2`, register fields, the mode-3 re-prediction and the sprite-map schedule. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

set_option maxRecDepth 4000

/-- A catch-up to a target within two of the clock (computed under the room). -/
theorem kc_upd_near (q : Core) (c : UInt64)
    (hc : q.cc.toNat + 8 < 2 ^ 60 → q.cc.toNat ≤ c.toNat ∧ c.toNat ≤ q.cc.toNat + 2) :
    Kc q.cc q (Lcd.update q c) := by
  intro ec r d G
  have h := hc r
  exact kc_update_at q.cc c q h.1 h.2 ec r d G

/-- After that catch-up the core is settled. -/
theorem sett_upd_near (q : Core) (c : UInt64)
    (hc : q.cc.toNat + 8 < 2 ^ 60 → q.cc.toNat ≤ c.toNat ∧ c.toNat ≤ q.cc.toNat + 2)
    (r : q.cc.toNat + 8 < 2 ^ 60) (d : q.ds = true → (q.lcdc &&& 0x80 == 0) = false → 2 ≤ q.cc.toNat)
    (G : GC q) : Sett (Lcd.update q c) := by
  intro lc
  have lc' : (q.lcdc &&& 0x80 == 0) = false := by
    by_cases h : (q.lcdc &&& 0x80 == 0) = true
    · have e : Lcd.update q c = q := by unfold Lcd.update; rw [if_pos h]
      rw [e] at lc; exact lc
    · exact Bool.eq_false_iff.mpr h
  have h := hc r
  obtain ⟨_, e1, _, _, _, n2⟩ := settle_update (G.on lc') c r (fun x => d x lc') h.1 h.2
  rw [e1]; omega

theorem cgbu_toNat (q : Core) : (Lcd.cgbu q).toNat ≤ 1 := by unfold Lcd.cgbu; split <;> decide

theorem dsu_toNat (q : Core) : (Lcd.dsu q).toNat ≤ 1 := by unfold Lcd.dsu; split <;> decide

theorem tgt2 (q : Core) (r : q.cc.toNat + 8 < 2 ^ 60) :
    q.cc.toNat ≤ (q.cc + 2 * Lcd.cgbu q).toNat ∧ (q.cc + 2 * Lcd.cgbu q).toNat ≤ q.cc.toNat + 2 := by
  have h2 : (2 * Lcd.cgbu q).toNat ≤ 2 := by unfold Lcd.cgbu; split <;> decide
  have hadd : (q.cc + 2 * Lcd.cgbu q).toNat = q.cc.toNat + (2 * Lcd.cgbu q).toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  rw [hadd]; exact ⟨by omega, by omega⟩

theorem tgt1 (q : Core) (r : q.cc.toNat + 8 < 2 ^ 60) :
    q.cc.toNat ≤ (q.cc + 1 + Lcd.cgbu q).toNat ∧ (q.cc + 1 + Lcd.cgbu q).toNat ≤ q.cc.toNat + 2 := by
  have h1 := cgbu_toNat q
  have hadd : (q.cc + 1 + Lcd.cgbu q).toNat = q.cc.toNat + 1 + (Lcd.cgbu q).toNat := by
    rw [UInt64.toNat_add, UInt64.toNat_add]
    show ((q.cc.toNat + 1) % 2 ^ 64 + _) % 2 ^ 64 = _
    rw [Nat.mod_eq_of_lt (by omega : q.cc.toNat + 1 < 2 ^ 64)]; exact Nat.mod_eq_of_lt (by omega)
  rw [hadd]; exact ⟨by omega, by omega⟩

theorem tgt0 (q : Core) (r : q.cc.toNat + 8 < 2 ^ 60) :
    q.cc.toNat ≤ (q.cc + 2).toNat ∧ (q.cc + 2).toNat ≤ q.cc.toNat + 2 := by
  have hadd : (q.cc + 2).toNat = q.cc.toNat + 2 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show q.cc.toNat + 2 < 2 ^ 64; omega)
  rw [hadd]; exact ⟨by omega, by omega⟩

/-- A register field after a catch-up. -/
theorem kc_fld {cc : UInt64} {q q' : Core} (a : q'.r717_pixels = q.r717_pixels) (b : q'.pend_n = q.pend_n)
    (c : q'.ly = q.ly) (d : q'.lcdc = q.lcdc) (e : q'.cc = q.cc) (f : q'.ds = q.ds) (g : q'.now = q.now)
    (h : q'.cycles = q.cycles) (i : q'.ly_time = q.ly_time) (j : q'.ev = q.ev) (k : q'.lyc_time = q.lyc_time)
    (l : q'.ev_ly = q.ev_ly) (m : q'.sprite_num = q.sprite_num) (n : q'.sp_x = q.sp_x)
    (o : q'.next_sprite = q.next_sprite) (s : q'.xpos = q.xpos) (t : q'.endx = q.endx)
    (w : q'.current_sprite = q.current_sprite) (x : q'.state = q.state) : Kc cc q q' :=
  Kc.fields a b c d e f g h i j k l (fun hb => hb.congr m n o s t w x)

/-! ## SCX and WX -/

attribute [local irreducible] Lcd.update Lcd.mode3_cycles_change in
theorem kc_scx (q : Core) (v : UInt8) : Kc q.cc q { Lcd.scx_change q v q.cc with io_scx := v } := by
  refine Kc.trans (b := Lcd.scx_change q v q.cc) ?_ (kc_fld rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  unfold Lcd.scx_change
  have hc := fun r => tgt2 q r
  exact kc_mode3 q _ ((kc_upd_near q _ hc).trans
    (kc_fld rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
    (fun r d G => (sett_upd_near q _ hc r d G).keep rfl rfl rfl rfl)

attribute [local irreducible] Lcd.update Lcd.mode3_cycles_change in
theorem kc_wx (q : Core) (v : UInt8) : Kc q.cc q { Lcd.wx_change q v q.cc with io_wx := v } := by
  refine Kc.trans (b := Lcd.wx_change q v q.cc) ?_ (kc_fld rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  unfold Lcd.wx_change
  have hc := fun r => tgt1 q r
  exact kc_mode3 q _ ((kc_upd_near q _ hc).trans
    (kc_fld rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
    (fun r d G => (sett_upd_near q _ hc r d G).keep rfl rfl rfl rfl)

/-! ## WY -/

attribute [local irreducible] Lcd.update Lcd.mode3_cycles_change in
theorem kc_wy (q : Core) (v : UInt8) : Kc q.cc q { Lcd.wy_change q v q.cc with io_wy := v } := by
  refine Kc.trans (b := Lcd.wy_change q v q.cc) ?_ (kc_fld rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  unfold Lcd.wy_change
  have hc := fun r => tgt1 q r
  have K1 : Kc q.cc q { Lcd.update q (q.cc + 1 + Lcd.cgbu q) with wy := v } := (kc_upd_near q _ hc).trans
    (kc_fld rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  have hn : q.cc.toNat + 8 < 2 ^ 60 → (q.ds = true → (q.lcdc &&& 0x80 == 0) = false → 2 ≤ q.cc.toNat) → GC q →
      (q.lcdc &&& 0x80 == 0) = false → (Lcd.update q (q.cc + 1 + Lcd.cgbu q)).now.toNat ≤ q.cc.toNat + 2 := by
    intro r d G lc
    have h := hc r
    obtain ⟨_, _, _, _, n1, _⟩ := settle_update (G.on lc) _ r (fun x => d x lc) h.1 h.2
    omega
  generalize hy : ({ Lcd.update q (q.cc + 1 + Lcd.cgbu q) with wy := v } : Core) = y at K1 ⊢
  have yn : q.cc.toNat + 8 < 2 ^ 60 → (q.ds = true → (q.lcdc &&& 0x80 == 0) = false → 2 ≤ q.cc.toNat) → GC q →
      (q.lcdc &&& 0x80 == 0) = false → y.now.toNat ≤ q.cc.toNat + 2 := by
    rw [← hy]; exact hn
  dsimp only
  split
  · -- CGB with the LCD on: the WY2 one-shot
    intro ec r d G
    obtain ⟨G1, e1, l1, d1⟩ := K1 ec r d G
    have K := kc_set_ev q.cc y EV_ONESHOT_UPDATEWY2 (by decide) (by decide) (by decide) (q.cc + 6 - Lcd.dsu y)
      (fun lc => by
        have hy2 := yn r d G (by rw [← l1]; exact lc)
        have hd := dsu_toNat y
        have hw : (q.cc + 6 - Lcd.dsu y).toNat = q.cc.toNat + 6 - (Lcd.dsu y).toNat := by
          have h6 : (q.cc + 6).toNat = q.cc.toNat + 6 := by
            rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by show q.cc.toNat + 6 < 2 ^ 64; omega)
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, h6]; omega), h6]
        rw [hw, e1]; exact ⟨by omega, by omega⟩)
    obtain ⟨G2, e2, l2, d2⟩ := K e1 r (fun a b => d (d1 ▸ a) (l1 ▸ b)) G1
    exact ⟨G2, e2, l2.trans l1, d2.trans d1⟩
  · -- otherwise: catch up to cc + 2, latch WY2, re-predict
    intro ec r d G
    obtain ⟨G1, e1, l1, d1⟩ := K1 ec r d G
    have hc2 : y.cc.toNat + 8 < 2 ^ 60 → y.cc.toNat ≤ (q.cc + 2).toNat ∧ (q.cc + 2).toNat ≤ y.cc.toNat + 2 :=
      fun r' => by rw [e1]; exact tgt0 q r
    have d' : y.ds = true → (y.lcdc &&& 0x80 == 0) = false → 2 ≤ y.cc.toNat :=
      fun a b => by rw [e1]; exact d (d1 ▸ a) (l1 ▸ b)
    have K2 : Kc y.cc y (Lcd.mode3_cycles_change { Lcd.update y (q.cc + 2) with wy2 := (Lcd.update y (q.cc + 2)).wy }) :=
      kc_mode3 y _ ((kc_upd_near y _ hc2).trans
        (kc_fld rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
        (fun r' d'' G' => (sett_upd_near y _ hc2 r' d'' G').keep rfl rfl rfl rfl)
    rw [e1] at K2
    obtain ⟨G2, e2, l2, d2⟩ := K2 e1 r (fun a b => by rw [← e1]; exact d' a b) G1
    exact ⟨G2, e2, l2.trans l1, d2.trans d1⟩

/-! ## The CPU's OAM write -/

attribute [local irreducible] Lcd.update Sprites.change Sprites.reader_update in
theorem kc_oam_change (cc : UInt64) (q : Core) : Kc cc q (Lcd.oam_change q cc) := by
  unfold Lcd.oam_change
  split
  · intro ec r d G
    obtain ⟨G1, e1, l1, d1⟩ := ((kc_update cc q).trans (kc_change cc cc (Lcd.update q cc))) ec r d G
    have en : (Sprites.change (Lcd.update q cc) cc).now = (Lcd.update q cc).now :=
      GoodKeeps.rp_nw (change_rp _ _)
    generalize hc : Sprites.change (Lcd.update q cc) cc = c at G1 e1 l1 d1 en
    have K := kc_set_ev cc c EV_SPRITEMAP (by decide) (by decide) (by decide) (Sprites.schedule c cc)
      (fun lc => by
        have lq : (q.lcdc &&& 0x80 == 0) = false := by rw [← l1]; exact lc
        have hro : q.cc.toNat + 8 < 2 ^ 60 := by rw [ec]; exact r
        have F := far_update (G.on lq) cc hro (fun x => by rw [ec]; exact d x lq)
          (by rw [ec]; exact Nat.le_refl _) (by rw [ec]; omega)
        have hn := F.1
        have el : c.ly_time = (Lcd.update q cc).ly_time := by
          rw [← hc]; exact congrArg LcdView.ly_time (Sprites.change_lcdView _ _)
        have ha : cc.toNat < c.ly_time.toNat := by rw [el]; exact F.2.2.1
        have hT := (G1.on lc).tm
        have hs := hT.soon; have hss := stepN_cases c
        rw [e1] at hs ⊢
        unfold Sprites.schedule
        have L := line_sched c 80 cc (by decide) (by omega) ha
          (by rcases hss with e | e <;> rw [e] at hs <;> omega)
        rw [en]; exact ⟨L.1, by omega⟩)
    obtain ⟨G2, e2, l2, d2⟩ := K e1 r (fun a b => d (d1 ▸ a) (l1 ▸ b)) G1
    exact ⟨G2, e2, l2.trans l1, d2.trans d1⟩
  · exact Kc.refl cc q

theorem kc_cpu_write_oam (q : Core) (a : UInt16) (v : UInt8) :
    Kc q.cc q (let a' := (a &&& 0xFF).toNat
      let r := Lcd.oam_writable q q.cc
      if (r.2 && !r.1.oam_dma && (decide (a' < 160) || r.1.cgb)) = true then
        let p := Lcd.oam_change r.1 q.cc
        if a' < 160 then { p with oam := p.oam.set! a' v }
        else { p with extra_oam := p.extra_oam.set! (a' - 160) v }
      else r.1) := by
  dsimp only
  refine (kc_oam_writable q.cc q).trans (Kc.ite ((kc_oam_change q.cc _).trans (Kc.ite ?_ ?_)) (Kc.refl _ _))
  · exact kc_fld rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · exact kc_fld rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

end Ratboy.Ppu.GoodPpu
