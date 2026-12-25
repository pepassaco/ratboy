/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodRead
import RatboyModel.Ppu.GoodIrq
import RatboyModel.Ppu.GoodLyOps
import RatboyModel.Ppu.FrameLaw
/-! **`Good` through `set_oam_dma`**, and the pieces the register writers share: the OAM reader
touches only its own fields, the line-cycle schedule lies after its clock and within a line of
`ly_time`, and a catch-up to `c` leaves the renderer clock at most `c`. -/

namespace Ratboy.Ppu.GoodPpu

set_option maxRecDepth 4000
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

/-! ## The OAM reader touches only its own fields -/

/-- A step that keeps the LCD view, the pending pixels and the renderer fields keeps `GC`. -/
theorem kc_of_kept (cc : UInt64) {q q' : Core} (hk : q'.kept = q.kept) (hr : GoodKeeps.rp q' = GoodKeeps.rp q)
    (hb : RunBounds.Bnd q → RunBounds.Bnd q') : Kc cc q q' := by
  have hv := congrArg Kept.view hk
  intro ec r d G
  have hpend : q'.pend_n = q.pend_n := by
    have e := congrArg Kept.pend hk
    have r1 : q'.r717_pixels = false := (congrArg LcdView.r717_pixels hv).trans G.r717
    unfold Core.kept at e
    rw [r1, G.r717] at e
    simp only [Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e
    exact e.1
  exact Kc.fields (congrArg LcdView.r717_pixels hv) hpend (congrArg LcdView.ly hv)
    (congrArg LcdView.lcdc hv) (congrArg LcdView.cc hv) (congrArg LcdView.ds hv)
    (GoodKeeps.rp_nw hr) (GoodKeeps.rp_cy hr) (congrArg LcdView.ly_time hv)
    (congrArg LcdView.ev hv) (congrArg LcdView.lyc_time hv) (congrArg LcdView.ev_ly hv) hb ec r d G

theorem change_rp (q : Core) (t : UInt64) : GoodKeeps.rp (Sprites.change q t) = GoodKeeps.rp q := by
  have e := GoodKeeps.reader_rp q t
  unfold Sprites.change
  generalize Sprites.reader_update q t = x at e ⊢
  rw [← e]; rfl

attribute [local irreducible] Sprites.reader_update Sprites.change in
theorem kc_change (cc t : UInt64) (q : Core) : Kc cc q (Sprites.change q t) := by
  have hr := change_rp q t
  exact kc_of_kept cc (Sprites.change_kept q t) hr (RunBounds.change_bnd q t)

attribute [local irreducible] Sprites.reader_update Sprites.change in
theorem kc_ocs (cc t : UInt64) (q : Core) (dma : Bool) : Kc cc q (Sprites.oam_change_source q dma t) := by
  unfold Sprites.oam_change_source
  refine (kc_change cc t q).trans ?_
  exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)

/-! ## The line-cycle schedule -/

/-- `next_line_cycle lc t` is after `t` and at most a line before `ly_time`'s next line. -/
theorem line_sched (p : Core) (lc t : UInt64) (hlc : lc.toNat < 456) (ht : t.toNat < 2 ^ 61)
    (h1 : t.toNat < p.ly_time.toNat) (hly : p.ly_time.toNat < 2 ^ 61) :
    t.toNat < (Lycnt.next_line_cycle p lc t).toNat ∧
      p.ly_time.toNat ≤ (Lycnt.next_line_cycle p lc t).toNat + 456 * stepN p := by
  have hS := FrameLaw.S_cases p
  have hSN : FrameLaw.S p = stepN p := rfl
  have htmp : (p.ly_time + Render.shl_ds p lc).toNat = p.ly_time.toNat + FrameLaw.S p * lc.toNat := by
    rw [FrameLaw.add_shl_toNat]
    · omega
    · omega
  have hlt : (Lycnt.line_time p).toNat = FrameLaw.S p * 456 := by
    unfold Lycnt.line_time FrameLaw.S; split <;> rfl
  rw [← hSN]
  unfold Lycnt.next_line_cycle
  dsimp only
  generalize p.ly_time + Render.shl_ds p lc = tmp at htmp ⊢
  have hle : t ≤ tmp := by
    rw [UInt64.le_iff_toNat_le, htmp]; omega
  have hsub : (tmp - t).toNat = tmp.toNat - t.toNat := UInt64.toNat_sub_of_le _ _ hle
  split
  · rename_i hc
    have hc' := UInt64.lt_iff_toNat_lt.mp hc
    rw [hsub, hlt, htmp] at hc'
    have hle2 : Lycnt.line_time p ≤ tmp := by
      rw [UInt64.le_iff_toNat_le, hlt, htmp]; rcases hS with e | e <;> rw [e] at hc' ⊢ <;> omega
    rw [UInt64.toNat_sub_of_le _ _ hle2, hlt, htmp]
    rcases hS with e | e <;> rw [e] at hc' ⊢ <;> exact ⟨by omega, by omega⟩
  · rw [htmp]; rcases hS with e | e <;> rw [e] <;> exact ⟨by omega, by omega⟩

/-! ## The renderer clock after a catch-up -/

theorem update_now_le {q : Core} (P : Pre q) (c : UInt64) (room : q.cc.toNat + 8 < 2 ^ 60)
    (dsc : q.ds = true → 2 ≤ q.cc.toNat) (hc1 : q.cc.toNat ≤ c.toNat) (hc2 : c.toNat ≤ q.cc.toNat + 8) :
    (Lcd.update q c).now.toNat ≤ c.toNat :=
  (far_update P c room dsc hc1 hc2).1

/-! ## Setting a slot other than LYC -/

/-- Setting slot `i ∉ {2, 3}` to a time after the clock and the renderer. -/
theorem kc_set_ev (cc : UInt64) (q : Core) (i : Nat) (hi : i < 8) (h3 : i ≠ 3) (h2 : i ≠ 2) (w : UInt64)
    (hw : (q.lcdc &&& 0x80 == 0) = false →
      q.cc.toNat < w.toNat ∧ q.now.toNat < w.toNat) :
    Kc cc q (Lcd.set_ev q i w) := by
  intro ec r _ G
  refine ⟨⟨G.r717, G.pend, G.ly, G.bnd.congr rfl rfl rfl rfl rfl rfl rfl, fun lc => ?_⟩, ec, rfl, rfl⟩
  have P := G.on lc
  obtain ⟨w1, w2⟩ := hw lc
  refine ⟨P.lcd, P.r717, P.bnd.congr rfl rfl rfl rfl rfl rfl rfl, P.ly, P.evly,
    tm_set_ev P.tm i hi h3 w ⟨w1, w2⟩, ?_⟩
  show ((Lcd.set_ev q i w).evAt EV_M1IRQ).toNat ≤ q.cc.toNat + M1_AHEAD
  rw [evAt_set_ev q i EV_M1IRQ w (by unfold EV_M1IRQ; omega)]; exact P.m1

/-! ## A pipeline edit that keeps its clock -/

/-- A new core and a pipeline with the same clock: `Good` from `Good` of the core change alone. -/
theorem good_core_fifo (u : Unit) (c : Core) (f : Fifo) (hf : f.cc = u.ppu.fifo.cc)
    (g : Good { u with ppu := { u.ppu with toCore := c } }) :
    Good { u with ppu := { toCore := c, render := u.ppu.render, fifo := f } } := by
  obtain ⟨U, C⟩ := g
  refine ⟨⟨U.r717, U.pend, U.ly, U.evly, U.refreshed, U.bnd, U.irq⟩, fun r => ?_⟩
  have k := C r
  obtain ⟨hp, hl⟩ := FifoSplit.pipe_of_cc (p := { u.ppu with toCore := c })
    (q := { toCore := c, render := u.ppu.render, fifo := f }) rfl rfl rfl hf k.pipe k.fal
  exact ⟨k.tm, k.m1, hp, k.dsc, hl⟩

/-! ## `set_oam_dma` -/

theorem ocs_irq (q : Core) (a : Bool) (t : UInt64) :
    (Sprites.oam_change_source q a t).irq = q.irq ∧ (Sprites.oam_change_source q a t).irq_time = q.irq_time :=
  ⟨congrArg LcdView.irq (Sprites.change_lcdView q t), congrArg LcdView.irq_time (Sprites.change_lcdView q t)⟩

/-- Scheduling the sprite map after a step whose renderer clock is at most the clock. -/
theorem kc_sched (q c : Core) (hc : Kc q.cc q c)
    (hnow : q.cc.toNat + 8 < 2 ^ 60 → (q.ds = true → (q.lcdc &&& 0x80 == 0) = false → 2 ≤ q.cc.toNat) →
      GC q → (q.lcdc &&& 0x80 == 0) = false → c.now.toNat ≤ q.cc.toNat ∧ q.cc.toNat < c.ly_time.toNat) :
    Kc q.cc q (if c.lcdc &&& 0x80 != 0 then Lcd.set_ev c EV_SPRITEMAP (Sprites.schedule c q.cc) else c) := by
  intro ec r d G
  obtain ⟨G1, e1, l1, d1⟩ := hc ec r d G
  have K : Kc q.cc c (if c.lcdc &&& 0x80 != 0 then Lcd.set_ev c EV_SPRITEMAP (Sprites.schedule c q.cc) else c) := by
    refine Kc.ite (kc_set_ev q.cc c EV_SPRITEMAP (by decide) (by decide) (by decide) _ (fun lc => ?_))
      (Kc.refl q.cc c)
    have P := G1.on lc
    have hT := P.tm
    have h1 := (hnow r d G (by rw [← l1]; exact lc)).1
    have ha := (hnow r d G (by rw [← l1]; exact lc)).2
    have hro : q.cc.toNat + 8 < 2 ^ 60 := r
    have hs := hT.soon; have hss := stepN_cases c
    rw [e1] at hs ⊢
    unfold Sprites.schedule
    have L := line_sched c 80 q.cc (by decide) (by omega) ha (by rcases hss with e | e <;> rw [e] at hs <;> omega)
    exact ⟨L.1, by omega⟩
  obtain ⟨G2, e2, l2, d2⟩ := K e1 r (fun x y => d (d1 ▸ x) (l1 ▸ y)) G1
  exact ⟨G2, e2, l2.trans l1, d2.trans d1⟩

attribute [local irreducible] Lcd.update Sprites.change Sprites.reader_update in
theorem kc_oam_dma (q : Core) (a : Bool) :
    Kc q.cc q (if (Sprites.oam_change_source (Lcd.update q q.cc) a q.cc).lcdc &&& 0x80 != 0 then
      Lcd.set_ev (Sprites.oam_change_source (Lcd.update q q.cc) a q.cc) EV_SPRITEMAP
        (Sprites.schedule (Sprites.oam_change_source (Lcd.update q q.cc) a q.cc) q.cc)
      else Sprites.oam_change_source (Lcd.update q q.cc) a q.cc) := by
  refine kc_sched q _ ((kc_update q.cc q).trans (kc_ocs q.cc q.cc (Lcd.update q q.cc) a)) ?_
  intro r d G lc
  have F := far_update (G.on lc) q.cc r (fun x => d x lc) (Nat.le_refl _) (by omega)
  have e : (Sprites.oam_change_source (Lcd.update q q.cc) a q.cc).now = (Lcd.update q q.cc).now :=
    GoodKeeps.rp_nw (change_rp _ _)
  have e2 : (Sprites.oam_change_source (Lcd.update q q.cc) a q.cc).ly_time = (Lcd.update q q.cc).ly_time :=
    congrArg LcdView.ly_time (Sprites.change_lcdView _ _)
  rw [e, e2]; exact ⟨F.1, F.2.2.1⟩

attribute [local irreducible] Lcd.update Sprites.change Sprites.reader_update Sprites.oam_change_source in
theorem good_set_oam_dma (u : Unit) (a : Bool) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) :
    Good (DmaPpu.set_oam_dma u a) := by
  show Good { u with ppu := Ppu.set_oam_dma u.ppu a }
  unfold Ppu.set_oam_dma
  refine good_core_fifo u _ _ (by split <;> rfl) ?_
  split
  · exact good_ppu rfl g
  · refine good_kc u _ g room (kc_oam_dma u.ppu.toCore a) (fun h => ?_)
    have e := ocs_irq (Lcd.update u.ppu.toCore u.ppu.cc) a u.ppu.cc
    have h1 := GoodIrq.ik_update h u.ppu.cc
    generalize Sprites.oam_change_source (Lcd.update u.ppu.toCore u.ppu.cc) a u.ppu.cc = c at e ⊢
    have h2 : GoodIrq.IrqOk c := h1.keep e.1 e.2
    exact GoodIrq.ik_ite (GoodIrq.ik_set_ev h2 _ _) h2

end Ratboy.Ppu.GoodPpu
