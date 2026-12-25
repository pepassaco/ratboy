/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodSync
import RatboyModel.Ppu.LoopEnds
/-! **`Lcd.update` to a clock at most 8 ahead**, at core level so that a register write can chain
several updates with field edits in between. `Pre` is the core part of `Good` with the LCD on. -/

namespace Ratboy.Ppu.GoodDot
open Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodPpu

/-- The core part of `Good` with the LCD on. -/
structure Pre (q : Core) : Prop where
  lcd : (q.lcdc &&& 0x80 == 0) = false
  r717 : q.r717_pixels = false
  bnd : RunBounds.Bnd q
  ly : q.ly.toNat < 154
  evly : EvLy q
  tm : Tm q
  m1 : (q.evAt EV_M1IRQ).toNat ≤ q.cc.toNat + M1_AHEAD

/-- The loop invariant at the start of an update to `c ∈ [cc, cc + 8]`, for any bound `B` between
`max (c, cc + 8) + 456·s` and `c + 920`. -/
theorem li_of_tm {q : Core} (T : Tm q) (hr : q.r717_pixels = false) (hb : RunBounds.Bnd q)
    (hly : q.ly.toNat < 154) (hev : EvLy q) (c : UInt64) (B : Nat) (hc1 : q.cc.toNat ≤ c.toNat)
    (hc2 : c.toNat ≤ q.cc.toNat + 8) (room : c.toNat < 2 ^ 60) (hB1 : c.toNat + 456 * stepN q ≤ B)
    (hB2 : q.cc.toNat + 456 * stepN q + 8 ≤ B) (hB3 : B ≤ c.toNat + 920) : LI c B q := by
  have hss := stepN_cases q
  have hl := T.lo
  refine ⟨hr, hb, hly, hev, T.neg, ?_, ?_, ?_, Nat.le_of_lt T.nowly, ?_, T.big, T.par,
    fun i hi => T.evs i hi, room, T.lyc, hB1, hB3, T.sz, T.lyev,
    fun hd => Or.inl (by
      have h1 : stepN q = 1 := by unfold stepN; rw [hd]; rfl
      have := T.soon1 hd; rw [h1] at hB2; omega), ⟨by omega, T.cyc⟩, T.cpar⟩
  · generalize (q.cycles.toInt) = y at hl ⊢
    generalize stepN q = s at hl hB2 hss ⊢
    rcases hss with e | e <;> subst e <;> omega
  · have := T.lag; omega
  · have := T.lead; omega
  · have := T.soon; omega

theorem lcd_update_on (q : Core) (c : UInt64) (h : (q.lcdc &&& 0x80 == 0) = false) :
    Lcd.update q c = Render.update (Lcd.update_loop 10000 q c) c := by
  unfold Lcd.update; rw [if_neg (by rw [h]; exact Bool.false_ne_true)]

/-- What the loop leaves for the last renderer call. -/
theorem loop_out {q : Core} {c : UInt64} {B : Nat} (L : LI c B q) :
    LI c B (Lcd.update_loop 10000 q c) ∧ c.toNat < (Lcd.update_loop 10000 q c).ly_time.toNat ∧
      (∀ i < NUM_EVENTS, c.toNat < ((Lcd.update_loop 10000 q c).evAt i).toNat) := by
  have ms := memStep_of c B (LoopEnds.evs_step c B)
  have L' := loop_inv c B ms 10000 q L
  have he := LoopEnds.loop_ends q L
  have E := evmin_bounds (Lcd.update_loop 10000 q c)
  refine ⟨L', ?_, fun i hi => ?_⟩
  · rw [← L'.evly]; omega
  · have := E.2 i hi; omega

/-- **`Lcd.update` to `c ∈ [cc, cc + 2]` keeps `Pre`** and the clock, LCDC and speed. -/
theorem pre_update {q : Core} (P : Pre q) (c : UInt64)
    (room : q.cc.toNat + 8 < 2 ^ 60) (dsc : q.ds = true → 2 ≤ q.cc.toNat)
    (hc1 : q.cc.toNat ≤ c.toNat) (hc2 : c.toNat ≤ q.cc.toNat + 2) :
    Pre (Lcd.update q c) ∧ (Lcd.update q c).cc = q.cc ∧ (Lcd.update q c).lcdc = q.lcdc ∧
      (Lcd.update q c).ds = q.ds := by
  have hss := stepN_cases q
  have L := li_of_tm P.tm P.r717 P.bnd P.ly P.evly c (q.cc.toNat + 456 * stepN q + 8) hc1 (by omega)
    (by omega) (by omega) (Nat.le_refl _) (by rcases hss with e | e <;> rw [e] <;> omega)
  obtain ⟨L', hly, hev⟩ := loop_out L
  have K := update_loop_keeps c 10000 q P.evly
  obtain ⟨k1, kcc, klc, kds, _, _, _⟩ := K
  have hsq : stepN (Lcd.update_loop 10000 q c) = stepN q := by unfold stepN; rw [kds]
  have hv := Render.update_lcdView (Lcd.update_loop 10000 q c) c
  have ecc : (Lcd.update q c).cc = q.cc := by
    rw [lcd_update_on q c P.lcd]; exact (congrArg LcdView.cc hv).trans kcc
  have elc : (Lcd.update q c).lcdc = q.lcdc := by
    rw [lcd_update_on q c P.lcd]; exact (congrArg LcdView.lcdc hv).trans klc
  have eds : (Lcd.update q c).ds = q.ds := by
    rw [lcd_update_on q c P.lcd]; exact (congrArg LcdView.ds hv).trans kds
  have T : Tm (Lcd.update q c) := by
    rw [lcd_update_on q c P.lcd]
    exact tm_sync L' (by rw [kcc, hsq]; exact Nat.le_refl _) (fun hd => by rw [kds] at hd; have := dsc hd; omega)
      (by rw [kcc]; exact hc1) (by rw [kcc]; exact hc2) hly hev _ rfl rfl rfl rfl rfl rfl rfl
  have evl : EvLy (Lcd.update q c) := by
    show (Lcd.update q c).ev_ly = (Lcd.update q c).ly_time
    rw [lcd_update_on q c P.lcd]
    exact (congrArg LcdView.ev_ly hv).trans (k1.trans (congrArg LcdView.ly_time hv).symm)
  have hm := update_m1 q c (q.cc.toNat + M1_AHEAD) (by unfold M1_FRAME M1_AHEAD; omega)
    (by unfold M1_AHEAD; omega) P.m1
  refine ⟨⟨by rw [elc]; exact P.lcd, by rw [bk_update_r717]; exact P.r717,
    GoodKeeps.lcd_update_bnd q c P.bnd, bk_update_ly q c P.ly, evl, T, by rw [ecc]; exact hm⟩, ecc, elc, eds⟩

/-- **`Lcd.update` to `c ∈ [cc, cc + 8]`** (the speed switch's catch-up at `cc + 8`): the renderer
clock ends in `(c − s, c]`, before `ly_time ≤ max (c, cc + 8) + 456·s`, with the parity at double
speed. -/
theorem far_update {q : Core} (P : Pre q) (c : UInt64)
    (room : q.cc.toNat + 8 < 2 ^ 60) (dsc : q.ds = true → 2 ≤ q.cc.toNat)
    (hc1 : q.cc.toNat ≤ c.toNat) (hc2 : c.toNat ≤ q.cc.toNat + 8) :
    (Lcd.update q c).now.toNat ≤ c.toNat ∧ c.toNat < (Lcd.update q c).now.toNat + stepN q ∧
      c.toNat < (Lcd.update q c).ly_time.toNat ∧
      (Lcd.update q c).ly_time.toNat ≤ max c.toNat (q.cc.toNat + 8) + 456 * stepN q ∧
      (Lcd.update q c).cycles.toInt < 0 ∧ RunBounds.Bnd (Lcd.update q c) ∧
      (q.ds = true → (Lcd.update q c).now.toNat % 2 = (Lcd.update q c).ly_time.toNat % 2) ∧
      (Lcd.update q c).cc = q.cc ∧ (Lcd.update q c).lcdc = q.lcdc ∧ (Lcd.update q c).ds = q.ds ∧
      (Lcd.update q c).ly.toNat < 154 ∧ EvLy (Lcd.update q c) ∧
      (Lcd.update q c).r717_pixels = false ∧ 6 * CatchUp.stepN (Lcd.update q c) ≤ (Lcd.update q c).ly_time.toNat := by
  have hss := stepN_cases q
  have L := li_of_tm P.tm P.r717 P.bnd P.ly P.evly c (max c.toNat (q.cc.toNat + 8) + 456 * stepN q) hc1
    hc2 (by omega) (by omega) (by omega) (by rcases hss with e | e <;> rw [e] <;> omega)
  obtain ⟨L', hly, hev⟩ := loop_out L
  have K := update_loop_keeps c 10000 q P.evly
  obtain ⟨_, kcc, klc, kds, _, _, _⟩ := K
  have hsq : stepN (Lcd.update_loop 10000 q c) = stepN q := by unfold stepN; rw [kds]
  have hds2 : (Lcd.update_loop 10000 q c).ds = true → 2 ≤ c.toNat :=
    fun hd => by rw [kds] at hd; have := dsc hd; omega
  obtain ⟨hk, h1, h2, h3, _, h5, h6⟩ := li_final L' hds2 hly hev
  obtain ⟨e1, e2, e3, _, e5, e6, e7, e8⟩ := kept_fields hk
  rw [lcd_update_on q c P.lcd]
  have hsn := L'.soon
  have hbg := L'.big
  rw [hsq] at h2
  exact ⟨h1, h2, by rw [e2]; exact hly, by rw [e2]; exact hsn, h3, h5,
    fun hd => by rw [e2]; exact h6 (by rw [kds]; exact hd), by rw [e6, kcc], by rw [e8, klc],
    by rw [e5, kds], by rw [e1]; exact L'.ly, by show _ = _; rw [e3, e2]; exact L'.evly,
    by rw [e7]; exact L'.r717, by rw [e2]; unfold CatchUp.stepN; rw [e5]; exact hbg⟩

end Ratboy.Ppu.GoodDot
