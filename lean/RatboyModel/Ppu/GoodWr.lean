/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodHdma
/-! Pieces for **`Good` through the register writes**: predicted slots after a catch-up, the mode-3
re-prediction (`mode3_cycles_change`), and rebuilding `Good` after a write that may change LCDC. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

set_option maxRecDepth 4000

/-! ## The writers' step relation

`Kw cc q q'`: a step at clock `cc` that keeps `GC`, the clock and the speed, given the room, the
double-speed clock floor (unconditional: a write may turn the LCD on) and the small lag of the LY
event that the LYC schedule tolerates. LCDC may change. -/

/-- The lag of the LY event the register writers tolerate: 2 at single speed, 4 at double speed. -/
def Lag (q : Core) : Prop :=
  (q.lcdc &&& 0x80 == 0) = false → q.ly_time.toNat ≤ q.cc.toNat + 456 * stepN q + (if q.ds then 4 else 2)

def Kw (cc : UInt64) (q q' : Core) : Prop :=
  q.cc = cc → cc.toNat + 8 < 2 ^ 60 → (q.ds = true → 2 ≤ cc.toNat) → GC q → Lag q →
    GC q' ∧ q'.cc = cc ∧ q'.ds = q.ds

theorem Kw.of_kc {cc : UInt64} {q q' : Core} (k : Kc cc q q') : Kw cc q q' := fun ec r d G _ =>
  let h := k ec r (fun x _ => d x) G; ⟨h.1, h.2.1, h.2.2.2⟩

theorem Kw.ite {cc : UInt64} {c0 : Prop} [Decidable c0] {q x y : Core} (hx : Kw cc q x) (hy : Kw cc q y) :
    Kw cc q (if c0 then x else y) := by
  split <;> assumption

/-- A `Kc` step followed by a `Kw` step, given that the `Kc` step keeps the lag. -/
theorem Kw.kc_trans {cc : UInt64} {a b c : Core} (h : Kc cc a b) (hl : Lag a → Lag b) (k : Kw cc b c) :
    Kw cc a c := by
  intro ec r d G L
  obtain ⟨g1, e1, l1, d1⟩ := h ec r (fun x _ => d x) G
  obtain ⟨g2, e2, d2⟩ := k e1 r (fun x => d (d1 ▸ x)) g1 (hl L)
  exact ⟨g2, e2, d2.trans d1⟩

/-- `q` is settled at its clock: the renderer is less than a dot behind it. -/
def Sett (q : Core) : Prop := (q.lcdc &&& 0x80 == 0) = false → q.cc.toNat < q.now.toNat + stepN q

theorem pred_now (q : Core) (xp : UInt32) : (Predict.predicted_next_xpos_time q xp).1.now = q.now :=
  GoodKeeps.rp_nw (GoodKeeps.predicted_pres q xp).ren

theorem pred_view (q : Core) (xp : UInt32) :
    (Predict.predicted_next_xpos_time q xp).1.cc = q.cc ∧ (Predict.predicted_next_xpos_time q xp).1.ds = q.ds ∧
      (Predict.predicted_next_xpos_time q xp).1.lcdc = q.lcdc := by
  have hv := Predict.predicted_next_xpos_time_lcdView q xp
  exact ⟨congrArg LcdView.cc hv, congrArg LcdView.ds hv, congrArg LcdView.lcdc hv⟩

attribute [local irreducible] Predict.predicted_next_xpos_time in
/-- A slot set to a fresh prediction from a settled core. -/
theorem kc_pred_slot (cc : UInt64) (q : Core) (xp : UInt32) (hx : xp = 166 ∨ xp = 167) (i : Nat) (hi : i < 8)
    (h3 : i ≠ 3) (h2 : i ≠ 2) (hs : Sett q) (m : Bool) :
    Kc cc q (Lcd.set_ev (if m then { (Predict.predicted_next_xpos_time q xp).1 with
        next_m0_time := (Predict.predicted_next_xpos_time q xp).2 } else (Predict.predicted_next_xpos_time q xp).1)
      i (Predict.predicted_next_xpos_time q xp).2) := by
  intro ec r d G
  have K0 : Kc cc q (if m then { (Predict.predicted_next_xpos_time q xp).1 with
        next_m0_time := (Predict.predicted_next_xpos_time q xp).2 } else (Predict.predicted_next_xpos_time q xp).1) :=
    Kc.ite ((kc_predict cc q xp).trans (kc_m0set cc _ _)) (kc_predict cc q xp)
  obtain ⟨G1, e1, l1, d1⟩ := K0 ec r d G
  have hn : (if m then { (Predict.predicted_next_xpos_time q xp).1 with
        next_m0_time := (Predict.predicted_next_xpos_time q xp).2 } else (Predict.predicted_next_xpos_time q xp).1).now =
      q.now := by split <;> exact pred_now q xp
  have K := kc_set_ev cc _ i hi h3 h2 (Predict.predicted_next_xpos_time q xp).2 (fun lc => by
    rw [l1] at lc
    have P := G.on lc
    have hg := pred_ge P (by rw [ec]; exact r) xp hx
    have hq := hs lc
    rw [e1, hn, ← ec]
    exact ⟨by omega, by have := stepN_cases q; omega⟩)
  obtain ⟨G2, e2, l2, d2⟩ := K e1 r (fun x y => d (d1 ▸ x) (l1 ▸ y)) G1
  exact ⟨G2, e2, l2.trans l1, d2.trans d1⟩

/-- `Sett` survives a step that keeps the clock, the renderer clock, the speed and LCDC. -/
theorem Sett.keep {p q : Core} (h : Sett p) (a : q.cc = p.cc) (b : q.now = p.now) (c : q.ds = p.ds)
    (e : q.lcdc = p.lcdc) : Sett q := by
  intro lc
  have hs : stepN q = stepN p := by unfold stepN; rw [c]
  rw [a, b, hs]; exact h (by rw [← e]; exact lc)

attribute [local irreducible] Predict.predicted_next_xpos_time in
/-- **`mode3_cycles_change` from a settled core.** -/
theorem kc_mode3_of (cc : UInt64) (x : Core) (hs : Sett x) : Kc cc x (Lcd.mode3_cycles_change x) := by
  unfold Lcd.mode3_cycles_change
  dsimp only
  have K1 := kc_m0set cc x 0
  have s1 : Sett { x with next_m0_time := 0 } := hs.keep rfl rfl rfl rfl
  generalize ({ x with next_m0_time := 0 } : Core) = p1 at K1 s1
  have K2 : Kc cc p1 (if p1.evAt EV_M0IRQ != DISABLED && p1.evAt EV_M0IRQ > x.now then
      Lcd.set_ev (Predict.predicted_next_xpos_time p1 166).1 EV_M0IRQ (Predict.predicted_next_xpos_time p1 166).2
      else p1) :=
    Kc.ite (by
        have k := kc_pred_slot cc p1 166 (Or.inl rfl) EV_M0IRQ (by decide) (by decide) (by decide) s1 false
        rw [if_neg (by decide)] at k; exact k)
      (Kc.refl cc p1)
  have s2 : Sett (if p1.evAt EV_M0IRQ != DISABLED && p1.evAt EV_M0IRQ > x.now then
      Lcd.set_ev (Predict.predicted_next_xpos_time p1 166).1 EV_M0IRQ (Predict.predicted_next_xpos_time p1 166).2
      else p1) := by
    split
    · have v := pred_view p1 166
      exact s1.keep v.1 (pred_now p1 166) v.2.1 v.2.2
    · exact s1
  generalize (if p1.evAt EV_M0IRQ != DISABLED && p1.evAt EV_M0IRQ > x.now then
      Lcd.set_ev (Predict.predicted_next_xpos_time p1 166).1 EV_M0IRQ (Predict.predicted_next_xpos_time p1 166).2
      else p1) = p2 at K2 s2
  have k5 := kc_pred_slot cc p2 167 (Or.inr rfl) EV_HDMA (by decide) (by decide) (by decide) s2 true
  rw [if_pos rfl] at k5
  exact (K1.trans K2).trans (Kc.ite k5 (Kc.refl cc p2))

theorem kc_mode3 (q x : Core) (hx : Kc q.cc q x)
    (hs : q.cc.toNat + 8 < 2 ^ 60 → (q.ds = true → (q.lcdc &&& 0x80 == 0) = false → 2 ≤ q.cc.toNat) →
      GC q → Sett x) : Kc q.cc q (Lcd.mode3_cycles_change x) := by
  intro ec r d G
  obtain ⟨G1, e1, l1, d1⟩ := hx ec r d G
  obtain ⟨G2, e2, l2, d2⟩ := kc_mode3_of q.cc x (hs r d G) e1 r (fun a b => d (d1 ▸ a) (l1 ▸ b)) G1
  exact ⟨G2, e2, l2.trans l1, d2.trans d1⟩

/-! ## The LYC schedule with a small lag

`Irqs.schedule` aims at frame cycle `lyc·456 − 2` (or `153·456 + 6`). It lies after its clock `t`,
and (what `Tm.lyev` needs) at most a line before `ly_time`, as long as `ly_time` is at most
`t + 456·s + 2` at single speed or `t + 456·s + 4` at double speed: the frame subtraction can only
land within the lag of a line boundary, and the target's line cycle (454 or 6) is not that close. -/

theorem frame_sched_lag (p : Core) (fc t : UInt64) (k : Nat) (hly : p.ly.toNat < 154)
    (hfc : fc.toNat < 70224) (hk : fc.toNat + 2 = 456 * k ∨ fc.toNat = 153 * 456 + 6) (ht : t.toNat < 2 ^ 61)
    (h1 : t.toNat < p.ly_time.toNat)
    (h2 : p.ly_time.toNat ≤ t.toNat + FrameLaw.S p * 456 + (if p.ds then 4 else 2)) :
    t.toNat < (Lycnt.next_frame_cycle p fc t).toNat ∧
      p.ly_time.toNat ≤ (Lycnt.next_frame_cycle p fc t).toNat + 456 * stepN p := by
  have hS := FrameLaw.S_cases p
  have hSN : FrameLaw.S p = stepN p := rfl
  have hdsS : (if p.ds then 4 else 2) = 2 * FrameLaw.S p := by unfold FrameLaw.S; split <;> rfl
  rw [hdsS] at h2
  rw [← hSN]
  have hahead : ((153 - p.ly.toUInt64) * 456 + fc).toNat = (153 - p.ly.toNat) * 456 + fc.toNat := by
    have hl : p.ly.toUInt64.toNat = p.ly.toNat := UInt8.toNat_toUInt64 _
    have h153 : (153 - p.ly.toUInt64).toNat = 153 - p.ly.toNat := by
      rw [UInt64.toNat_sub_of_le]
      · rw [hl]; rfl
      · rw [UInt64.le_iff_toNat_le, hl]; show p.ly.toNat ≤ 153; omega
    rw [UInt64.toNat_add, UInt64.toNat_mul, h153]
    show (((153 - p.ly.toNat) * 456) % 2 ^ 64 + fc.toNat) % 2 ^ 64 = _
    omega
  have htmp : (p.ly_time + Render.shl_ds p ((153 - p.ly.toUInt64) * 456 + fc)).toNat
      = p.ly_time.toNat + FrameLaw.S p * ((153 - p.ly.toNat) * 456 + fc.toNat) := by
    rw [FrameLaw.add_shl_toNat, hahead]
    · rcases hS with e | e <;> rw [e] at h2 <;> omega
    · rw [hahead]; omega
  have hframe : (Render.shl_ds p FRAME_CYCLES).toNat = FrameLaw.S p * 70224 := by
    rw [FrameLaw.shl_toNat]
    · rfl
    · show (70224 : Nat) < _; omega
  unfold Lycnt.next_frame_cycle
  dsimp only
  generalize htm : p.ly_time + Render.shl_ds p ((153 - p.ly.toUInt64) * 456 + fc) = tmp at htmp
  generalize hfr : Render.shl_ds p FRAME_CYCLES = frame at hframe
  have hle : t ≤ tmp := by
    rw [UInt64.le_iff_toNat_le, htmp]; omega
  have hsub : (tmp - t).toNat = tmp.toNat - t.toNat := UInt64.toNat_sub_of_le _ _ hle
  split
  · rename_i hc
    have hc' : frame.toNat < (tmp - t).toNat := UInt64.lt_iff_toNat_lt.mp hc
    rw [hsub, hframe, htmp] at hc'
    have hle2 : frame ≤ tmp := by
      rw [UInt64.le_iff_toNat_le, hframe, htmp]; omega
    rw [UInt64.toNat_sub_of_le _ _ hle2, hframe, htmp]
    rcases hS with e | e <;> rw [e] at h2 hc' ⊢ <;> exact ⟨by omega, by omega⟩
  · rename_i hc
    have hc' : ¬ frame.toNat < (tmp - t).toNat := fun h => hc (UInt64.lt_iff_toNat_lt.mpr h)
    rw [hsub, hframe, htmp] at hc'
    rw [htmp]
    rcases hS with e | e <;> rw [e] at h2 hc' ⊢ <;> exact ⟨by omega, by omega⟩

theorem lyc_sched_lag (p : Core) (stat lyc : UInt8) (t : UInt64) (hly : p.ly.toNat < 154)
    (ht : t.toNat < 2 ^ 61) (h1 : t.toNat < p.ly_time.toNat)
    (h2 : p.ly_time.toNat ≤ t.toNat + 456 * stepN p + (if p.ds then 4 else 2)) :
    t.toNat < (Irqs.schedule p stat lyc t).toNat ∧
      p.ly_time.toNat ≤ (Irqs.schedule p stat lyc t).toNat + 456 * stepN p := by
  have hSN : FrameLaw.S p = stepN p := rfl
  unfold Irqs.schedule
  split
  · rename_i h
    dsimp only
    have hlyc : lyc.toNat < 154 := by
      have := (Bool.and_eq_true _ _).mp h
      have h' := of_decide_eq_true this.2
      have := UInt64.lt_iff_toNat_lt.mp h'
      rw [UInt8.toNat_toUInt64] at this
      exact this
    split
    · rename_i hz
      have hz' : lyc.toNat ≠ 0 := by
        intro e
        have : lyc = 0 := UInt8.toNat_inj.mp (by rw [e]; rfl)
        rw [this] at hz
        exact absurd hz (by decide)
      have hm : (lyc.toUInt64 * 456).toNat = lyc.toNat * 456 := by
        rw [UInt64.toNat_mul, UInt8.toNat_toUInt64]
        show (lyc.toNat * 456) % 2 ^ 64 = _
        omega
      have hle : (2 : UInt64) ≤ lyc.toUInt64 * 456 := by
        rw [UInt64.le_iff_toNat_le, hm]; show (2 : Nat) ≤ _; omega
      have hf : (lyc.toUInt64 * 456 - 2).toNat = lyc.toNat * 456 - 2 := by
        rw [UInt64.toNat_sub_of_le _ _ hle, hm]; rfl
      exact frame_sched_lag p _ t lyc.toNat hly (by rw [hf]; omega) (Or.inl (by rw [hf]; omega)) ht h1
        (by rw [hSN, Nat.mul_comm]; exact h2)
    · exact frame_sched_lag p _ t 0 hly (by decide) (Or.inr rfl) ht h1 (by rw [hSN, Nat.mul_comm]; exact h2)
  · have hd := dis_toNat
    have := stepN_cases p
    have := p.ly_time.toNat_lt
    exact ⟨by rw [hd]; omega, by rw [hd]; omega⟩

end Ratboy.Ppu.GoodPpu
