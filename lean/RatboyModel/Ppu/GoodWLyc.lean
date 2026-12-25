/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodWr
/-! **`Good` through the STAT and LYC writes** (`write_stat`, `lyc_change`). Both catch up to the
clock, change the LYC schedule and then set the LYC slot: in between, slot 3 is not `lyc_time`, so
the post-write core is related to the settled one directly (`Win`), not by a `Kc` chain. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

set_option maxRecDepth 4000

/-! ## A settled core does not move -/

theorem next_mem_event_gt (x : Core) (c : UInt64) :
    ∀ (n i : Nat) (best : UInt64) (idx : Nat), c.toNat < best.toNat →
      (∀ j, i ≤ j → j < i + n → c.toNat < (x.evAt j).toNat) →
      c.toNat < (Lcd.next_mem_event_go x n i best idx).1.toNat := by
  intro n
  induction n with
  | zero => intro i best idx h _; exact h
  | succ n ih =>
    intro i best idx h k
    simp only [Lcd.next_mem_event_go]
    split
    · exact ih _ _ _ (k i (Nat.le_refl _) (by omega)) (fun j a b => k j (by omega) (by omega))
    · exact ih _ _ _ h (fun j a b => k j (by omega) (by omega))

theorem render_update_fix (x : Core) (c : UInt64) (h1 : x.now.toNat ≤ c.toNat)
    (h2 : c.toNat < x.now.toNat + stepN x) (neg : x.cycles.toInt < 0) : Render.update x c = x := by
  have hsub : (c - x.now).toNat = c.toNat - x.now.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1)
  have hd : (if x.ds then (c - x.now).toInt64 >>> 1 else (c - x.now).toInt64) = 0 := by
    cases hds : x.ds
    · have e : c - x.now = 0 := by
        apply UInt64.toNat_inj.mp
        have : stepN x = 1 := by unfold stepN; rw [hds]; rfl
        rw [hsub]; show _ = 0; omega
      rw [e]; rfl
    · have : stepN x = 2 := by unfold stepN; rw [hds]; rfl
      have e : c - x.now = 0 ∨ c - x.now = 1 := by
        rcases (show c.toNat - x.now.toNat = 0 ∨ c.toNat - x.now.toNat = 1 by omega) with e | e
        · exact Or.inl (UInt64.toNat_inj.mp (by rw [hsub, e]; rfl))
        · exact Or.inr (UInt64.toNat_inj.mp (by rw [hsub, e]; rfl))
      rcases e with e | e <;> rw [e] <;> rfl
  have hs : Render.shl_ds x (0 : Int64).toUInt64 = 0 := by
    unfold Render.shl_ds; split <;> rfl
  have hc : ¬ x.cycles ≥ 0 := by
    intro h
    have h' := Int64.le_iff_toInt_le.mp h
    have z : (0 : Int64).toInt = 0 := by decide
    omega
  unfold Render.update
  dsimp only
  rw [hd, hs, UInt64.add_zero, Int64.add_zero]
  exact if_neg hc

theorem update_fix (x : Core) (c : UInt64) (on : (x.lcdc &&& 0x80 == 0) = false) (room : c.toNat < 2 ^ 60)
    (hly : c.toNat < x.ev_ly.toNat) (evs : ∀ i < NUM_EVENTS, c.toNat < (x.evAt i).toNat)
    (h1 : x.now.toNat ≤ c.toNat) (h2 : c.toNat < x.now.toNat + stepN x) (neg : x.cycles.toInt < 0) :
    Lcd.update x c = x := by
  have hme : c.toNat < (Lcd.next_mem_event x).1.toNat := by
    unfold Lcd.next_mem_event
    refine next_mem_event_gt x c _ _ _ _ (by rw [dis_toNat]; omega) (fun j _ h => evs j (by omega))
  have hl : Lcd.update_loop 10000 x c = x := by
    rw [show (10000 : Nat) = 9999 + 1 from rfl, Lcd.update_loop]
    refine if_pos ?_
    rw [UInt64.lt_iff_toNat_lt]
    split
    · exact hly
    · exact hme
  unfold Lcd.update
  rw [if_neg (by rw [on]; decide), hl]
  exact render_update_fix x c h1 h2 neg

/-! ## The window between the LYC schedule and its slot -/

/-- `q` differs from the settled core `x` only in fields `Good` does not read, the LYC schedule, and
slots set past the clock and the renderer. -/
structure Win (x q : Core) : Prop where
  r717 : q.r717_pixels = x.r717_pixels
  pend : q.pend_n = x.pend_n
  ly : q.ly = x.ly
  lcdc : q.lcdc = x.lcdc
  cc : q.cc = x.cc
  ds : q.ds = x.ds
  now : q.now = x.now
  cy : q.cycles = x.cycles
  lyt : q.ly_time = x.ly_time
  evly : q.ev_ly = x.ev_ly
  sz : q.ev.size = x.ev.size
  bnd : RunBounds.Bnd x → RunBounds.Bnd q
  m1 : q.evAt EV_M1IRQ = x.evAt EV_M1IRQ
  evs : ∀ i, q.evAt i = x.evAt i ∨ (x.cc.toNat < (q.evAt i).toNat ∧ x.now.toNat < (q.evAt i).toNat)

theorem Win.refl (x : Core) : Win x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, rfl, fun _ => Or.inl rfl⟩

/-- A change of fields outside `Win`. -/
theorem Win.fields {x q q' : Core} (W : Win x q) (a : q'.r717_pixels = q.r717_pixels) (b : q'.pend_n = q.pend_n)
    (c : q'.ly = q.ly) (d : q'.lcdc = q.lcdc) (e : q'.cc = q.cc) (f : q'.ds = q.ds) (g : q'.now = q.now)
    (h : q'.cycles = q.cycles) (i : q'.ly_time = q.ly_time) (j : q'.ev = q.ev) (l : q'.ev_ly = q.ev_ly)
    (m : RunBounds.Bnd q → RunBounds.Bnd q') : Win x q' :=
  ⟨a.trans W.r717, b.trans W.pend, c.trans W.ly, d.trans W.lcdc, e.trans W.cc, f.trans W.ds,
    g.trans W.now, h.trans W.cy, i.trans W.lyt, l.trans W.evly, (by rw [j]; exact W.sz),
    fun k => m (W.bnd k), (evAt_of_ev j _).trans W.m1, fun k => by rw [evAt_of_ev j]; exact W.evs k⟩

theorem Win.set_ev {x q : Core} (W : Win x q) (i : Nat) (h2 : i ≠ EV_M1IRQ) (w : UInt64)
    (hi : i < q.ev.size) (hw : x.cc.toNat < w.toNat ∧ x.now.toNat < w.toNat) : Win x (Lcd.set_ev q i w) := by
  refine ⟨W.r717, W.pend, W.ly, W.lcdc, W.cc, W.ds, W.now, W.cy, W.lyt, W.evly,
    (by rw [FrameLaw.set_ev_size]; exact W.sz), fun k => (W.bnd k).congr rfl rfl rfl rfl rfl rfl rfl,
    (evAt_set_ev q i _ w h2).trans W.m1, fun k => ?_⟩
  by_cases h : i = k
  · subst h; rw [evAt_set_ev_self q i w hi]; exact Or.inr hw
  · rw [evAt_set_ev q i k w h]; exact W.evs k

/-- What the LYC slot needs of its new time. -/
def LycOk (x : Core) (t : UInt64) : Prop :=
  x.cc.toNat < t.toNat ∧ x.now.toNat < t.toNat ∧ x.ly_time.toNat ≤ t.toNat + 456 * stepN x

/-- **Setting the LYC slot closes the window.** -/
theorem Win.close {x q : Core} (P : Pre x) (W : Win x q) (L : LycOk x q.lyc_time) :
    Pre (Lcd.set_ev q EV_LYCIRQ q.lyc_time) := by
  have T := P.tm
  have hs : stepN (Lcd.set_ev q EV_LYCIRQ q.lyc_time) = stepN x := by
    show (if q.ds then 2 else 1) = _; rw [W.ds]; rfl
  have h3 : EV_LYCIRQ < q.ev.size := by rw [W.sz, T.sz]; decide
  have e3 : (Lcd.set_ev q EV_LYCIRQ q.lyc_time).evAt 3 = q.lyc_time := evAt_set_ev_self q _ _ h3
  have ev : ∀ i < NUM_EVENTS, x.now.toNat ≤ ((Lcd.set_ev q EV_LYCIRQ q.lyc_time).evAt i).toNat := by
    intro i hi
    by_cases h : EV_LYCIRQ = i
    · subst h; rw [evAt_set_ev_self q _ _ h3]; exact Nat.le_of_lt L.2.1
    · rw [evAt_set_ev q _ i _ h]
      rcases W.evs i with e | e
      · rw [e]; exact T.evs i hi
      · exact Nat.le_of_lt e.2
  have tm : Tm (Lcd.set_ev q EV_LYCIRQ q.lyc_time) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show q.cycles.toInt < 0; rw [W.cy]; exact T.neg
    · show (q.now.toNat : Int) - _ * q.cycles.toInt ≤ q.cc.toNat + 2 ^ 20
      rw [hs, W.now, W.cy, W.cc]; exact T.lo
    · show q.now.toNat ≤ q.cc.toNat + 8; rw [W.now, W.cc]; exact T.lag
    · show q.cc.toNat ≤ q.now.toNat + 2; rw [W.now, W.cc]; exact T.lead
    · show q.cc.toNat ≤ q.ly_time.toNat; rw [W.cc, W.lyt]; exact T.ahead
    · show q.now.toNat < q.ly_time.toNat; rw [W.now, W.lyt]; exact T.nowly
    · show q.ly_time.toNat ≤ q.cc.toNat + 456 * stepN (Lcd.set_ev q EV_LYCIRQ q.lyc_time) + 8; rw [hs, W.cc, W.lyt]; exact T.soon
    · show 6 * stepN (Lcd.set_ev q EV_LYCIRQ q.lyc_time) ≤ q.ly_time.toNat; rw [hs, W.lyt]; exact T.big
    · show q.ds = true → q.now.toNat % 2 = q.ly_time.toNat % 2
      rw [W.ds, W.now, W.lyt]; exact T.par
    · intro i hi
      have := ev i hi
      show q.now.toNat ≤ _
      rw [W.now]; exact this
    · show q.ds = true → q.now.toNat ≤ q.cc.toNat + 8
      rw [W.ds, W.now, W.cc]; exact T.dsl
    · exact e3
    · rw [FrameLaw.set_ev_size, W.sz]; exact T.sz
    · show q.ly_time.toNat ≤ ((Lcd.set_ev q EV_LYCIRQ q.lyc_time).evAt 3).toNat + 456 * stepN (Lcd.set_ev q EV_LYCIRQ q.lyc_time)
      rw [hs, e3, W.lyt]; exact L.2.2
    · show q.ds = false → q.ly_time.toNat ≤ q.cc.toNat + 456 + 2
      rw [W.ds, W.lyt, W.cc]; exact T.soon1
    · show (q.now.toNat : Int) - stepN (Lcd.set_ev q EV_LYCIRQ q.lyc_time) * q.cycles.toInt ≤
        q.cc.toNat + 2 ^ 18 * stepN (Lcd.set_ev q EV_LYCIRQ q.lyc_time)
      rw [hs, W.now, W.cy, W.cc]; exact T.cyc
    · show q.ds = true → q.cc.toNat % 2 = q.ly_time.toNat % 2
      rw [W.ds, W.cc, W.lyt]; exact T.cpar
  refine ⟨?_, ?_, (W.bnd P.bnd).congr rfl rfl rfl rfl rfl rfl rfl, ?_, ?_, tm, ?_⟩
  · show (q.lcdc &&& 0x80 == 0) = false; rw [W.lcdc]; exact P.lcd
  · show q.r717_pixels = false; rw [W.r717]; exact P.r717
  · show q.ly.toNat < 154; rw [W.ly]; exact P.ly
  · show q.ev_ly = q.ly_time; rw [W.evly, W.lyt]; exact P.evly
  · show ((Lcd.set_ev q EV_LYCIRQ q.lyc_time).evAt EV_M1IRQ).toNat ≤ q.cc.toNat + M1_AHEAD
    rw [evAt_set_ev q EV_LYCIRQ EV_M1IRQ _ (by decide), W.m1, W.cc]; exact P.m1

theorem Win.gc {x q : Core} (G : GC x) (P : Pre x) (W : Win x q) (L : LycOk x q.lyc_time) :
    GC (Lcd.set_ev q EV_LYCIRQ q.lyc_time) := by
  have P' := W.close P L
  refine ⟨P'.r717, ?_, P'.ly, P'.bnd, fun _ => P'⟩
  show q.pend_n = 0; rw [W.pend]; exact G.pend

/-! ## The LYC schedule's registers -/

/-- `lyc_reg_change` changes only the LYC schedule. -/
theorem reg_win {x q : Core} (W : Win x q) (stat lyc : UInt8) (cc : UInt64) :
    Win x (Irqs.lyc_reg_change q stat lyc cc) := by
  unfold Irqs.lyc_reg_change
  dsimp only
  repeat' split
  all_goals exact W.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun b => b.congr rfl rfl rfl rfl rfl rfl rfl)

theorem reg_time (q : Core) (stat lyc : UInt8) (cc : UInt64) :
    (Irqs.lyc_reg_change q stat lyc cc).lyc_time =
      if Irqs.schedule q stat lyc cc < q.lyc_time then Irqs.schedule q stat lyc cc else q.lyc_time := by
  unfold Irqs.lyc_reg_change
  dsimp only
  repeat' split
  all_goals first | rfl | (exfalso; contradiction)

/-- The settled core a write starts from. -/
structure Stl (cc : UInt64) (x : Core) : Prop where
  gc : GC x
  ecc : x.cc = cc
  room : cc.toNat + 8 < 2 ^ 60
  on : (x.lcdc &&& 0x80 == 0) = false
  now : x.now.toNat ≤ cc.toNat
  near : cc.toNat < x.now.toNat + stepN x
  lag : Lag x
  /-- the catch-up ran every event up to the clock -/
  ahead : cc.toNat < x.ly_time.toNat
  evs : ∀ i < NUM_EVENTS, cc.toNat < (x.evAt i).toNat

theorem Stl.pre {cc : UInt64} {x : Core} (S : Stl cc x) : Pre x := S.gc.on S.on

theorem reg_lycOk {cc : UInt64} {x q : Core} (S : Stl cc x) (stat lyc : UInt8) (a : q.ly = x.ly)
    (b : q.ly_time = x.ly_time) (c : q.ds = x.ds) (d : q.lyc_time = x.lyc_time) :
    LycOk x (Irqs.lyc_reg_change q stat lyc cc).lyc_time := by
  have P := S.pre
  have T := P.tm
  have hcc := S.ecc
  have hn := S.now
  have hr := S.room
  have ha : cc.toNat < x.ly_time.toNat := S.ahead
  have hs : stepN q = stepN x := by unfold stepN; rw [c]
  have hl : x.ly_time.toNat ≤ cc.toNat + 456 * stepN x + (if x.ds then 4 else 2) := by
    rw [← hcc]; exact S.lag S.on
  have k := lyc_sched_lag q stat lyc cc (by rw [a]; exact P.ly) (by omega) (by rw [b]; exact ha)
    (by rw [b, hs, c]; exact hl)
  rw [b, hs] at k
  rw [reg_time, d]
  unfold LycOk
  rw [hcc]
  split
  · exact ⟨k.1, by omega, k.2⟩
  · have h3 : x.evAt 3 = x.lyc_time := T.lyc
    have h := S.evs 3 (by decide)
    rw [h3] at h
    exact ⟨h, by omega, by have := T.lyev; rwa [h3] at this⟩

theorem ms_lyc_win {x q : Core} (W : Win x q) (v : UInt8) (cc : UInt64) :
    Win x (Irqs.ms_lyc_change q v cc) ∧ (Irqs.ms_lyc_change q v cc).lyc_time = q.lyc_time := by
  unfold Irqs.ms_lyc_change
  dsimp only
  by_cases h : cc + (if q.cgb then 5 else 0) + 1 - (if q.ds then 1 else 0) <
      (if q.evAt EV_M0IRQ < q.evAt EV_M2IRQ then q.evAt EV_M0IRQ else q.evAt EV_M2IRQ)
  · rw [if_pos h]
    exact ⟨W.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun b => b.congr rfl rfl rfl rfl rfl rfl rfl), rfl⟩
  · rw [if_neg h]; exact ⟨W, rfl⟩

theorem kc_ms_stat (cc : UInt64) (q : Core) (v : UInt8) (c : UInt64) : Kc cc q (Irqs.ms_stat_change q v c) := by
  unfold Irqs.ms_stat_change
  dsimp only
  by_cases h : c + (if q.cgb then 2 else 0) < Irqs.min3 (q.evAt EV_M0IRQ) (q.evAt EV_M1IRQ) (q.evAt EV_M2IRQ)
  · rw [if_pos h]
    exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun b => b.congr rfl rfl rfl rfl rfl rfl rfl)
  · rw [if_neg h]; exact Kc.refl _ _

theorem kc_flag_irq (cc : UInt64) (q : Core) (b : UInt8) (t : UInt64) : Kc cc q (Lcd.flag_irq q b t) :=
  Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)

/-- After a catch-up every event is past its target. -/
theorem update_evs_gt {q : Core} (P : Pre q) (c : UInt64) (room : q.cc.toNat + 8 < 2 ^ 60)
    (hc1 : q.cc.toNat ≤ c.toNat) (hc2 : c.toNat ≤ q.cc.toNat + 8) :
    ∀ i < NUM_EVENTS, c.toNat < ((Lcd.update q c).evAt i).toNat := by
  have hss := stepN_cases q
  have L := li_of_tm P.tm P.r717 P.bnd P.ly P.evly c (max c.toNat (q.cc.toNat + 8) + 456 * stepN q) hc1
    hc2 (by omega) (by omega) (by omega) (by rcases hss with e | e <;> rw [e] <;> omega)
  obtain ⟨_, _, hev⟩ := loop_out L
  have e : (Lcd.update q c).ev = (Lcd.update_loop 10000 q c).ev := by
    rw [lcd_update_on q c P.lcd]
    exact congrArg LcdView.ev (Render.update_lcdView _ _)
  intro i hi
  rw [evAt_of_ev e]; exact hev i hi

/-- The catch-up a write starts with, LCD on. -/
theorem stl_update {q : Core} (cc : UInt64) (ec : q.cc = cc) (r : cc.toNat + 8 < 2 ^ 60)
    (d : q.ds = true → 2 ≤ cc.toNat) (G : GC q) (L : Lag q) (on : (q.lcdc &&& 0x80 == 0) = false) :
    Stl cc (Lcd.update q cc) ∧ (Lcd.update q cc).ds = q.ds := by
  have P := G.on on
  obtain ⟨_, e1, e2, e3, e4, e5⟩ := settle_update P cc (by rw [ec]; exact r) (by rw [ec]; exact d)
    (by rw [ec]; exact Nat.le_refl _) (by rw [ec]; exact Nat.le_add_right _ _)
  obtain ⟨G', _⟩ := kc_update cc q ec r (fun x _ => d x) G
  have hs : stepN (Lcd.update q cc) = stepN q := by unfold stepN; rw [e3]
  have F := far_update P cc (by rw [ec]; exact r) (by rw [ec]; exact d)
    (by rw [ec]; exact Nat.le_refl _) (by rw [ec]; omega)
  have EV := update_evs_gt P cc (by rw [ec]; exact r) (by rw [ec]; exact Nat.le_refl _) (by rw [ec]; omega)
  refine ⟨⟨G', e1.trans ec, r, by rw [e2]; exact on, e4, e5, fun _ => ?_, F.2.2.1, EV⟩, e3⟩
  have hl : q.ly_time.toNat ≤ cc.toNat + 456 * stepN q + (if q.ds then 4 else 2) := by
    rw [← ec]; exact L on
  have k := (GoodSpeed.loop_soon cc (cc.toNat + 456 * stepN q + (if q.ds then 4 else 2)) (by omega) 10000 q
    P.evly (by omega) hl).1
  have e : (Lcd.update q cc).ly_time = (Lcd.update_loop 10000 q cc).ly_time := by
    unfold Lcd.update
    rw [if_neg (by rw [on]; decide)]
    exact congrArg LcdView.ly_time (Render.update_lcdView _ _)
  rw [e, e1, ec, hs, e3]
  exact k

/-! ## `lyc_change` -/

theorem kc_after_slot (cc : UInt64) (data : UInt8) (z : Core) (old : UInt8) (hz : (z.lcdc &&& 0x80 == 0) = false →
    cc.toNat + 8 < 2 ^ 60 → cc.toNat < (cc + 5).toNat ∧ z.now.toNat < (cc + 5).toNat) (hr : cc.toNat + 8 < 2 ^ 60)
    (ec : z.cc = cc) :
    Kc cc z (if Lcd.lyc_triggers z old data cc then
      if z.cgb && !z.ds then Lcd.set_ev z EV_ONESHOT_STATIRQ (cc + 5) else Lcd.flag_irq z 2 0 else z) := by
  refine Kc.ite (Kc.ite ?_ (kc_flag_irq _ _ _ _)) (Kc.refl _ _)
  exact kc_set_ev cc z EV_ONESHOT_STATIRQ (by decide) (by decide) (by decide) _ (fun lc => by
    rw [ec]; exact hz lc hr)

theorem kw_lyc (q : Core) (v : UInt8) : Kw q.cc q { Lcd.lyc_change q v q.cc with io_lyc := v } := by
  have io : ∀ z : Core, Kc q.cc z { z with io_lyc := v } := fun z =>
    Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)
  intro _ r d G L
  generalize hc : q.cc = cc at r d ⊢
  have fin : GC (Lcd.lyc_change q v cc) ∧ (Lcd.lyc_change q v cc).cc = cc ∧ (Lcd.lyc_change q v cc).ds = q.ds := by
    unfold Lcd.lyc_change
    dsimp only
    split
    · exact ⟨G, hc, rfl⟩
    by_cases on : (q.lcdc &&& 0x80 == 0) = false
    · obtain ⟨S, ds⟩ := stl_update cc hc r d G L on
      generalize Lcd.update q cc = x at S ds ⊢
      have W0 := reg_win (Win.refl x) x.lyc_stat_src v cc
      have L0 := reg_lycOk (q := x) S x.lyc_stat_src v rfl rfl rfl rfl
      obtain ⟨W, et⟩ := ms_lyc_win W0 v cc
      rw [← et] at L0
      change Win x (Irqs.ms_lyc_change (Irqs.lyc_lyc_change x v cc) v cc) at W
      change LycOk x (Irqs.ms_lyc_change (Irqs.lyc_lyc_change x v cc) v cc).lyc_time at L0
      generalize Irqs.ms_lyc_change (Irqs.lyc_lyc_change x v cc) v cc = y at W L0 ⊢
      have hon : (y.lcdc != 0) = (y.lcdc != 0) := rfl
      have lc : (y.lcdc &&& 0x80 != 0) = true := by
        have := S.on; rw [← W.lcdc] at this
        simp only [bne, this, Bool.not_false]
      rw [if_pos lc]
      have G' := W.gc S.gc S.pre L0
      have e1 : (Lcd.set_ev y EV_LYCIRQ y.lyc_time).cc = cc := W.cc.trans S.ecc
      have e2 : (Lcd.set_ev y EV_LYCIRQ y.lyc_time).ds = q.ds := W.ds.trans ds
      have e3 : (Lcd.set_ev y EV_LYCIRQ y.lyc_time).now = x.now := W.now
      generalize Lcd.set_ev y EV_LYCIRQ y.lyc_time = z at G' e1 e2 e3 ⊢
      have h5 : (cc + 5).toNat = cc.toNat + 5 := by
        rw [UInt64.toNat_add]; show (cc.toNat + 5) % 2 ^ 64 = _; omega
      have K := kc_after_slot cc v z q.lyc_src (fun _ _ => by
        rw [h5, e3]; have := S.now; exact ⟨by omega, by omega⟩) r e1
      obtain ⟨g, c1, _, c2⟩ := K e1 r (fun a _ => d (e2 ▸ a)) G'
      exact ⟨g, c1, c2.trans e2⟩
    · have off : (q.lcdc &&& 0x80 == 0) = true := by simpa using on
      have eu : Lcd.update q cc = q := by unfold Lcd.update; rw [if_pos off]
      rw [eu]
      have W0 := reg_win (Win.refl q) q.lyc_stat_src v cc
      obtain ⟨W, _⟩ := ms_lyc_win W0 v cc
      change Win q (Irqs.ms_lyc_change (Irqs.lyc_lyc_change q v cc) v cc) at W
      generalize Irqs.ms_lyc_change (Irqs.lyc_lyc_change q v cc) v cc = y at W ⊢
      have lc : (y.lcdc &&& 0x80 != 0) = false := by
        have := off; rw [← W.lcdc] at this
        simp only [bne, this, Bool.not_true]
      rw [if_neg (by rw [lc]; decide)]
      refine ⟨⟨W.r717.trans G.r717, W.pend.trans G.pend, by rw [W.ly]; exact G.ly, W.bnd G.bnd,
        fun h => absurd (W.lcdc ▸ h : (q.lcdc &&& 0x80 == 0) = false) on⟩, W.cc.trans hc, W.ds⟩
  obtain ⟨g, c1, c2⟩ := fin
  obtain ⟨g', c1', _, c2'⟩ := io _ (c1.trans hc.symm) (hc ▸ r) (fun a _ => hc ▸ d (c2 ▸ a)) g
  exact ⟨g', c1'.trans hc, c2'.trans c2⟩

/-! ## `write_stat` -/

theorem mode2_after {cc : UInt64} {x q : Core} (S : Stl cc x) (W : Win x q) (stat : UInt8) :
    cc.toNat < (Lcd.mode2_irq_schedule q stat cc).toNat := by
  have P := S.pre
  have T := P.tm
  have hr := S.room
  have ha : cc.toNat < x.ly_time.toNat := S.ahead
  have hs : stepN q = stepN x := by unfold stepN; rw [W.ds]
  have hl : x.ly_time.toNat ≤ cc.toNat + 456 * stepN x + (if x.ds then 4 else 2) := by
    rw [← S.ecc]; exact S.lag S.on
  have hst : stepN x ≤ 2 := by rcases stepN_cases x with e | e <;> omega
  have hlt : x.ly_time.toNat < 2 ^ 61 := by
    have : (if x.ds then 4 else 2) ≤ 4 := by split <;> omega
    omega
  unfold Lcd.mode2_irq_schedule
  split
  · rw [dis_toNat]; omega
  · dsimp only
    split
    · exact (frame_sched_lag q _ cc 154 (by rw [W.ly]; exact P.ly) (by decide) (Or.inl (by decide))
        (by omega) (by rw [W.lyt]; exact ha)
        (by rw [W.lyt, W.ds, show FrameLaw.S q = stepN x from hs, Nat.mul_comm]; exact hl)).1
    · exact (line_sched q 452 cc (by decide) (by omega) (by rw [W.lyt]; exact ha) (by rw [W.lyt]; exact hlt)).1

/-- The mode-0 prediction from a core in the window is past the renderer's next dot. -/
theorem pred_win {cc : UInt64} {x q : Core} (S : Stl cc x) (W : Win x q) (xp : UInt32)
    (hx : xp = 166 ∨ xp = 167) :
    x.now.toNat + stepN x ≤ (Predict.predicted_next_xpos_time q xp).2.toNat := by
  have P := S.pre
  have T := P.tm
  have h1 := T.nowly; have h2 := T.soon; have h3 := T.lead; have h4 := T.big; have h5 := T.lo
  have h6 := T.neg
  have hr := S.room
  rw [S.ecc] at h2 h3 h5
  have hs : stepN q = stepN x := by unfold stepN; rw [W.ds]
  have hss := stepN_cases x
  have hp : PredictPos.HP q := by
    refine ⟨W.r717.trans P.r717, by rw [W.now, W.lyt]; exact Nat.le_of_lt h1, ?_, by rw [W.ly]; exact P.ly,
      by rw [W.lyt, hs]; exact h4, ?_⟩
    · rw [W.now, W.lyt]; rcases hss with e | e <;> rw [e] at h2 <;> omega
    · rw [W.lyt]; rcases hss with e | e <;> rw [e] at h2 <;> omega
  have hl : -(2 ^ 30) ≤ q.cycles.toInt := by
    rw [W.cy]
    generalize x.cycles.toInt = z at h5 h6 ⊢
    generalize stepN x = s at h5 hss
    rcases hss with e | e <;> subst e <;> omega
  have k := (PredictPos.predict_gt q xp hp (W.bnd P.bnd) (by rw [W.cy]; exact h6) hl hx).1
  rw [W.now, hs] at k
  exact k

attribute [local irreducible] Predict.predicted_next_xpos_time in
theorem pred_win_slot {cc : UInt64} {x q : Core} (S : Stl cc x) (W : Win x q) :
    let r := Predict.predicted_next_xpos_time q 166
    Win x (Lcd.set_ev r.1 EV_M0IRQ r.2) ∧ (Lcd.set_ev r.1 EV_M0IRQ r.2).lyc_time = q.lyc_time := by
  intro r
  have hk := Predict.predicted_next_xpos_time_kept q 166
  have hv := congrArg Kept.view hk
  have hp := GoodKeeps.predicted_pres q 166
  have hpend : r.1.pend_n = q.pend_n := by
    have e := congrArg Kept.pend hk
    have r0 : q.r717_pixels = false := W.r717.trans S.pre.r717
    have r1 : (Predict.predicted_next_xpos_time q 166).1.r717_pixels = false :=
      (congrArg LcdView.r717_pixels hv).trans r0
    unfold Core.kept at e
    rw [r1, r0] at e
    simp only [Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at e
    exact e.1
  have W1 : Win x r.1 := W.fields (congrArg LcdView.r717_pixels hv) hpend (congrArg LcdView.ly hv)
    (congrArg LcdView.lcdc hv) (congrArg LcdView.cc hv) (congrArg LcdView.ds hv)
    (GoodKeeps.rp_nw hp.ren) (GoodKeeps.rp_cy hp.ren) (congrArg LcdView.ly_time hv)
    (congrArg LcdView.ev hv) (congrArg LcdView.ev_ly hv) (fun b => GoodKeeps.Bnd.pres b hp)
  have hg := pred_win S W 166 (Or.inl rfl)
  have hn := S.near
  have hst : 1 ≤ stepN x := by rcases stepN_cases x with e | e <;> omega
  refine ⟨W1.set_ev EV_M0IRQ (by decide) _ (by rw [W1.sz, S.pre.tm.sz]; decide) ?_,
    congrArg LcdView.lyc_time hv⟩
  rw [S.ecc]
  change x.now.toNat + stepN x ≤ r.2.toNat at hg
  exact ⟨by omega, by omega⟩

theorem kc_triggers_dmg (cc : UInt64) (q : Core) (old : UInt8) : Kc cc q (Lcd.stat_triggers_dmg q old cc).1 := by
  unfold Lcd.stat_triggers_dmg
  dsimp only
  split
  · rw [apply_ite (fun p : Core × Bool => p.1)]
    have e : ∀ (c : Prop) [Decidable c] (a : Core) (b : UInt64),
        Kc cc q a → Kc cc q (if c then Predict.predicted_next_xpos_time (Lcd.update q cc) 166 else (a, b)).1 := by
      intro c _ a b h
      split
      · exact (kc_update cc q).trans (kc_predict cc _ 166)
      · exact h
    exact Kc.ite (e _ q _ (Kc.refl cc q)) (e _ q _ (Kc.refl cc q))
  · exact Kc.refl _ _

theorem kw_lcdstat (q : Core) (v : UInt8) : Kw q.cc q (Lcd.lcdstat_change q v q.cc) := by
  intro _ r d G L
  generalize hc : q.cc = cc at r d ⊢
  unfold Lcd.lcdstat_change
  dsimp only
  by_cases on : (q.lcdc &&& 0x80 == 0) = false
  · obtain ⟨S, ds⟩ := stl_update cc hc r d G L on
    generalize Lcd.update q cc = x at S ds ⊢
    have P := S.pre
    have T := P.tm
    have W0 : Win x { x with stat_reg := v } := (Win.refl x).fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun b => b.congr rfl rfl rfl rfl rfl rfl rfl)
    have W := reg_win W0 v x.lyc_src cc
    have L0 := reg_lycOk (q := { x with stat_reg := v }) S v x.lyc_src rfl rfl rfl rfl
    have ev : (Irqs.lyc_reg_change { x with stat_reg := v } v x.lyc_src cc).ev = x.ev := by
      unfold Irqs.lyc_reg_change
      dsimp only
      repeat' split
      all_goals rfl
    change Win x (Irqs.lyc_stat_change { x with stat_reg := v } v cc) at W
    change LycOk x (Irqs.lyc_stat_change { x with stat_reg := v } v cc).lyc_time at L0
    change (Irqs.lyc_stat_change { x with stat_reg := v } v cc).ev = x.ev at ev
    generalize Irqs.lyc_stat_change { x with stat_reg := v } v cc = y at W L0 ev ⊢
    have lc : (y.lcdc &&& 0x80 != 0) = true := by
      have := S.on; rw [← W.lcdc] at this
      simp only [bne, this, Bool.not_false]
    rw [if_pos lc]
    have fix : Lcd.update y cc = y := by
      refine update_fix y cc (by rw [W.lcdc]; exact S.on) (by omega) ?_ (fun i hi => ?_) (by rw [W.now]; exact S.now)
        (by rw [W.now]; unfold stepN; rw [W.ds]; exact S.near) (by rw [W.cy]; exact T.neg)
      · rw [W.evly, show x.ev_ly = x.ly_time from P.evly]; exact S.ahead
      · rw [evAt_of_ev ev]; exact S.evs i hi
    rw [fix]
    have step : ∀ (c : Bool),
        let z := if c then
          Lcd.set_ev (Predict.predicted_next_xpos_time y 166).1 EV_M0IRQ (Predict.predicted_next_xpos_time y 166).2
          else y
        Win x z ∧ z.lyc_time = y.lyc_time := by
      intro c
      cases c
      · exact ⟨W, rfl⟩
      · exact pred_win_slot S W
    have h1 := step (v &&& 0x08 != 0 && y.evAt EV_M0IRQ == DISABLED)
    dsimp only at h1
    obtain ⟨W1, t1⟩ := h1
    generalize (if (v &&& 0x08 != 0 && y.evAt EV_M0IRQ == DISABLED) = true then
      Lcd.set_ev (Predict.predicted_next_xpos_time y 166).1 EV_M0IRQ (Predict.predicted_next_xpos_time y 166).2
      else y) = z at W1 t1 ⊢
    have m2 := mode2_after S W1 v
    have W2 := W1.set_ev EV_M2IRQ (by decide) (Lcd.mode2_irq_schedule z v cc) (by rw [W1.sz, T.sz]; decide)
      (by rw [S.ecc]; have := S.now; exact ⟨m2, by omega⟩)
    have t2 : (Lcd.set_ev z EV_M2IRQ (Lcd.mode2_irq_schedule z v cc)).lyc_time = y.lyc_time := t1
    generalize Lcd.set_ev z EV_M2IRQ (Lcd.mode2_irq_schedule z v cc) = w at W2 t2 ⊢
    rw [← t2] at L0
    have G' := W2.gc S.gc P L0
    have e1 : (Lcd.set_ev w EV_LYCIRQ w.lyc_time).cc = cc := W2.cc.trans S.ecc
    have e2 : (Lcd.set_ev w EV_LYCIRQ w.lyc_time).ds = q.ds := W2.ds.trans ds
    generalize Lcd.set_ev w EV_LYCIRQ w.lyc_time = u at G' e1 e2 ⊢
    have K : Kc cc u (Irqs.ms_stat_change
        (if (if u.cgb = true then (u, Lcd.stat_triggers_cgb u x.stat_reg v cc)
              else Lcd.stat_triggers_dmg u x.stat_reg cc).2 = true
          then Lcd.flag_irq (if u.cgb = true then (u, Lcd.stat_triggers_cgb u x.stat_reg v cc)
              else Lcd.stat_triggers_dmg u x.stat_reg cc).1 2 0
          else (if u.cgb = true then (u, Lcd.stat_triggers_cgb u x.stat_reg v cc)
              else Lcd.stat_triggers_dmg u x.stat_reg cc).1) v cc) := by
      have K0 : Kc cc u (if u.cgb = true then (u, Lcd.stat_triggers_cgb u x.stat_reg v cc)
          else Lcd.stat_triggers_dmg u x.stat_reg cc).1 := by
        rw [apply_ite (fun p : Core × Bool => p.1)]
        exact Kc.ite (Kc.refl _ _) (kc_triggers_dmg cc u _)
      generalize (if u.cgb = true then (u, Lcd.stat_triggers_cgb u x.stat_reg v cc)
          else Lcd.stat_triggers_dmg u x.stat_reg cc) = res at K0 ⊢
      refine Kc.trans ?_ (kc_ms_stat _ _ _ _)
      exact Kc.ite (K0.trans (kc_flag_irq _ _ _ _)) K0
    obtain ⟨g, c1, _, c2⟩ := K e1 r (fun a _ => d (e2 ▸ a)) G'
    exact ⟨g, c1, c2.trans e2⟩
  · have off : (q.lcdc &&& 0x80 == 0) = true := by simpa using on
    have eu : Lcd.update q cc = q := by unfold Lcd.update; rw [if_pos off]
    rw [eu]
    have W0 : Win q { q with stat_reg := v } := (Win.refl q).fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (fun b => b.congr rfl rfl rfl rfl rfl rfl rfl)
    have W := reg_win W0 v q.lyc_src cc
    change Win q (Irqs.lyc_stat_change { q with stat_reg := v } v cc) at W
    generalize Irqs.lyc_stat_change { q with stat_reg := v } v cc = y at W ⊢
    have lc : (y.lcdc &&& 0x80 != 0) = false := by
      have := off; rw [← W.lcdc] at this
      simp only [bne, this, Bool.not_true]
    rw [if_neg (by rw [lc]; decide)]
    have G' : GC y := ⟨W.r717.trans G.r717, W.pend.trans G.pend, by rw [W.ly]; exact G.ly, W.bnd G.bnd,
      fun h => absurd (W.lcdc ▸ h : (q.lcdc &&& 0x80 == 0) = false) on⟩
    have e1 : y.cc = cc := W.cc.trans hc
    obtain ⟨g, c1, _, c2⟩ := kc_ms_stat cc y v cc e1 r (fun a _ => d (W.ds ▸ a)) G'
    exact ⟨g, c1, c2.trans W.ds⟩

theorem kw_write_stat (q : Core) (v : UInt8) : Kw q.cc q (Lcd.write_stat q v q.cc) := by
  intro ec r d G L
  obtain ⟨G1, c1, d1⟩ := kw_lcdstat q v ec r d G L
  unfold Lcd.write_stat
  dsimp only
  generalize Lcd.lcdstat_change q v q.cc = y at G1 c1 d1 ⊢
  have K : ∀ (c : Prop) [Decidable c] (s : UInt8),
      Kc q.cc y { (if c then Lcd.flag_irq y 2 0 else y) with io_stat := s } := by
    intro c _ s
    refine Kc.trans (Kc.ite (c0 := c) (kc_flag_irq q.cc y 2 0) (Kc.refl q.cc y)) ?_
    exact Kc.fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => h.congr rfl rfl rfl rfl rfl rfl rfl)
  have io : (if (y.io_lcdc &&& 0x80 == 0 && y.io_stat &&& 0x04 != 0 &&
        (~~~y.io_stat &&& 0x40 &&& (if y.cgb then v else 0xFF)) != 0) = true then Lcd.flag_irq y 2 0 else y).io_stat
      = y.io_stat := by
    rw [apply_ite (fun p : Core => p.io_stat)]; exact ite_self _
  rw [io]
  obtain ⟨g, e1, _, e2⟩ := K ((y.io_lcdc &&& 0x80 == 0 && y.io_stat &&& 0x04 != 0 &&
    (~~~y.io_stat &&& 0x40 &&& (if y.cgb then v else 0xFF)) != 0) = true)
    ((y.io_stat &&& 0x87) ||| (v &&& 0x78)) c1 r (fun a _ => d (d1 ▸ a)) G1
  exact ⟨g, e1, e2.trans d1⟩

end Ratboy.Ppu.GoodPpu
