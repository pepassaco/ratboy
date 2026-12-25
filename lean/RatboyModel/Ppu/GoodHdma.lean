/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodOam
import RatboyModel.Ppu.PredictPos
/-! **`Good` through `enable_hdma`**, and the facts every slot-setting LCD operation uses: after a
catch-up to `c` the renderer clock is in `(c − s, c]`, and the mode-3 predictor answers at least a
dot after the renderer clock. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

set_option maxRecDepth 4000

/-- A catch-up to `c ∈ [cc, cc + 2]`: `Pre` again, and the renderer clock in `(c − s, c]`. -/
theorem settle_update {q : Core} (P : Pre q) (c : UInt64) (room : q.cc.toNat + 8 < 2 ^ 60)
    (dsc : q.ds = true → 2 ≤ q.cc.toNat) (hc1 : q.cc.toNat ≤ c.toNat) (hc2 : c.toNat ≤ q.cc.toNat + 2) :
    Pre (Lcd.update q c) ∧ (Lcd.update q c).cc = q.cc ∧ (Lcd.update q c).lcdc = q.lcdc ∧
      (Lcd.update q c).ds = q.ds ∧ (Lcd.update q c).now.toNat ≤ c.toNat ∧
      c.toNat < (Lcd.update q c).now.toNat + stepN (Lcd.update q c) := by
  obtain ⟨P', e1, e2, e3⟩ := pre_update P c room dsc hc1 hc2
  have F := far_update P c room dsc hc1 (by omega)
  have hs : stepN (Lcd.update q c) = stepN q := by unfold stepN; rw [e3]
  exact ⟨P', e1, e2, e3, F.1, by rw [hs]; exact F.2.1⟩

/-- The predictor's answer from a `Pre` core is at least a dot after its renderer clock. -/
theorem pred_ge {y : Core} (P : Pre y) (room : y.cc.toNat + 8 < 2 ^ 60) (xp : UInt32) (hx : xp = 166 ∨ xp = 167) :
    y.now.toNat + stepN y ≤ (Predict.predicted_next_xpos_time y xp).2.toNat := by
  have T := P.tm
  have h1 := T.nowly; have h2 := T.soon; have h3 := T.lead; have h4 := T.big; have h5 := T.lo
  have h6 := T.neg
  have hss := stepN_cases y
  have hp : PredictPos.HP y := ⟨P.r717, Nat.le_of_lt h1, by rcases hss with e | e <;> rw [e] at h2 <;> omega,
    P.ly, h4, by rcases hss with e | e <;> rw [e] at h2 <;> omega⟩
  have hl : -(2 ^ 30) ≤ y.cycles.toInt := by
    generalize y.cycles.toInt = z at h5 h6 ⊢
    generalize stepN y = s at h5 hss ⊢
    rcases hss with e | e <;> subst e <;> omega
  exact (PredictPos.predict_gt y xp hp P.bnd h6 hl hx).1

/-- `flag_hdma_video` only raises the HDMA request and the HBlank edge. -/
theorem kc_flag_hdma (cc : UInt64) (q : Core) : Kc cc q (Lcd.flag_hdma_video q) := by
  unfold Lcd.flag_hdma_video
  exact Kc.ite (Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl))
    (Kc.refl cc q)

theorem flag_hdma_now (q : Core) : (Lcd.flag_hdma_video q).now = q.now := by
  unfold Lcd.flag_hdma_video; split <;> rfl

theorem flag_hdma_m0 (q : Core) : (Lcd.flag_hdma_video q).next_m0_time = q.next_m0_time := by
  unfold Lcd.flag_hdma_video; split <;> rfl

/-- Setting the HDMA slot to `next_m0_time` after a step whose renderer clock is before it. -/
theorem kc_hdma_slot (q c : Core) (hc : Kc q.cc q c)
    (hnow : q.cc.toNat + 8 < 2 ^ 60 → (q.ds = true → (q.lcdc &&& 0x80 == 0) = false → 2 ≤ q.cc.toNat) →
      GC q → (q.lcdc &&& 0x80 == 0) = false →
        q.cc.toNat < c.next_m0_time.toNat ∧ c.now.toNat < c.next_m0_time.toNat) :
    Kc q.cc q (Lcd.set_ev c EV_HDMA c.next_m0_time) := by
  intro ec r d G
  obtain ⟨G1, e1, l1, d1⟩ := hc ec r d G
  have K := kc_set_ev q.cc c EV_HDMA (by decide) (by decide) (by decide) c.next_m0_time
    (fun lc => by rw [e1]; exact hnow r d G (by rw [← l1]; exact lc))
  obtain ⟨G2, e2, l2, d2⟩ := K e1 r (fun x y => d (d1 ▸ x) (l1 ▸ y)) G1
  exact ⟨G2, e2, l2.trans l1, d2.trans d1⟩

attribute [local irreducible] Lcd.update Predict.predicted_next_xpos_time Lcd.flag_hdma_video in
/-- The core step of `enable_hdma` with the LCD on. -/
theorem kc_enable_on (q : Core) :
    Kc q.cc q (let r := Lcd.m0_time_of_current_line (Lcd.update q q.cc) q.cc
      let p := if Lcd.hdma_period r.1 r.2 (q.cc + 4) then Lcd.flag_hdma_video r.1 else r.1
      Lcd.set_ev p EV_HDMA p.next_m0_time) := by
  dsimp only
  generalize hr : Lcd.m0_time_of_current_line (Lcd.update q q.cc) q.cc = r
  have K1 : Kc q.cc q r.1 := by rw [← hr]; exact (kc_update q.cc q).trans (kc_m0 q.cc _)
  have K2 : Kc q.cc q (if Lcd.hdma_period r.1 r.2 (q.cc + 4) then Lcd.flag_hdma_video r.1 else r.1) :=
    K1.trans (Kc.ite (kc_flag_hdma q.cc r.1) (Kc.refl q.cc r.1))
  refine kc_hdma_slot q _ K2 (fun rm d G lc => ?_)
  have e0 : ∀ x : Core, (if Lcd.hdma_period r.1 r.2 (q.cc + 4) then Lcd.flag_hdma_video x else x).now = x.now ∧
      (if Lcd.hdma_period r.1 r.2 (q.cc + 4) then Lcd.flag_hdma_video x else x).next_m0_time = x.next_m0_time := by
    intro x; split
    · exact ⟨flag_hdma_now x, flag_hdma_m0 x⟩
    · exact ⟨rfl, rfl⟩
  rw [(e0 r.1).1, (e0 r.1).2]
  have P := G.on lc
  obtain ⟨Py, ey, ly, dy, ny1, ny2⟩ := settle_update P q.cc rm (fun x => d x lc) (Nat.le_refl _) (by omega)
  rw [← hr]
  unfold Lcd.m0_time_of_current_line
  generalize Lcd.update q q.cc = y at Py ey ly dy ny1 ny2
  dsimp only
  split
  · -- re-predicted
    have rm' : y.cc.toNat + 8 < 2 ^ 60 := by rw [ey]; exact rm
    obtain ⟨Pz, ez, lz, dz, nz1, nz2⟩ := settle_update Py q.cc rm' (fun x => by rw [dy] at x; rw [ey]; exact d x lc)
      (by rw [ey]; exact Nat.le_refl _) (by rw [ey]; omega)
    generalize Lcd.update y q.cc = z at Pz ez lz dz nz1 nz2
    have rz : z.cc.toNat + 8 < 2 ^ 60 := by rw [ez, ey]; exact rm
    have hg := pred_ge Pz rz 167 (Or.inr rfl)
    have hn : (Predict.predicted_next_xpos_time z 167).1.now = z.now :=
      GoodKeeps.rp_nw (GoodKeeps.predicted_pres z 167).ren
    show q.cc.toNat < (Predict.predicted_next_xpos_time z 167).2.toNat ∧
      (Predict.predicted_next_xpos_time z 167).1.now.toNat < (Predict.predicted_next_xpos_time z 167).2.toNat
    rw [hn]
    exact ⟨by omega, by have := stepN_cases z; omega⟩
  · rename_i hk
    have hk' : q.cc.toNat < y.next_m0_time.toNat := by
      have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp hk); exact this
    exact ⟨hk', by omega⟩

theorem kc_enable_hdma (q : Core) : Kc q.cc q (Lcd.enable_hdma q) := by
  unfold Lcd.enable_hdma
  dsimp only
  split
  · exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)
  · exact kc_enable_on q

/-- **`Good` is kept by `enable_hdma`.** -/
theorem good_enable_hdma (u : Unit) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM) :
    Good (DmaPpu.enable_hdma u) :=
  good_kc u _ g room (kc_enable_hdma u.ppu.toCore) (fun h => GoodIrq.ik_enable_hdma h)

end Ratboy.Ppu.GoodPpu
