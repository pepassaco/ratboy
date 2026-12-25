/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodRead
import RatboyModel.Ppu.LoopEnds
import RatboyModel.Ppu.FrameLaw
import RatboyModel.Ppu.GoodNm0
/-! **`Pre` from scratch after `schedule_all`** (the speed switch and the LCD-on edge): from plain
facts about the clocks of a core, the rescheduled core satisfies the invariant with the LCD on. -/

namespace Ratboy.Ppu.GoodSched
open Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Ppu.GoodPpu Ratboy.Quick.Behind
open Ratboy.Ppu.LoopEnds Ratboy.Ppu.FrameLaw

attribute [local irreducible] Predict.predicted_next_xpos_time Lcd.schedule_all
  Irqs.schedule Lcd.mode1_irq_schedule Lcd.mode2_irq_schedule Sprites.schedule

/-- What a step of `schedule_all` keeps. -/
structure Kp (x s : Core) : Prop where
  rel : Rel x s
  now : s.now = x.now
  cycles : s.cycles = x.cycles
  cc : s.cc = x.cc
  lcdc : s.lcdc = x.lcdc
  pend : s.pend_n = x.pend_n
  size : s.ev.size = x.ev.size

theorem Kp.refl (x : Core) : Kp x x := ⟨Rel.refl x, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem Kp.set {x s : Core} (h : Kp x s) (i : Nat) (v : UInt64) : Kp x (Lcd.set_ev s i v) :=
  ⟨h.rel.set i v, h.now, h.cycles, h.cc, h.lcdc, h.pend, (set_ev_size s i v).trans h.size⟩

theorem pred_pend (s : Core) (xp : UInt32) (h : s.r717_pixels = false) :
    (Predict.predicted_next_xpos_time s xp).1.pend_n = s.pend_n :=
  ((GoodPend.BkP.predict (n := s.pend_n) ⟨h, rfl⟩ xp)).n

theorem Kp.pred {x s : Core} (h : Kp x s) (r : x.r717_pixels = false) (xp : UInt32) :
    Kp x (Predict.predicted_next_xpos_time s xp).1 := by
  have v := predict_view s xp
  have p := GoodKeeps.predicted_pres s xp
  exact ⟨h.rel.pred xp, (GoodKeeps.rp_nw p.ren).trans h.now, (GoodKeeps.rp_cy p.ren).trans h.cycles,
    (congrArg View.cc v).trans h.cc, (congrArg View.lcdc v).trans h.lcdc,
    (pred_pend s xp (h.rel.r717.trans r)).trans h.pend, (congrArg (fun w => w.ev.size) v).trans h.size⟩

/-- The mode-0 slot of `schedule_all`, whatever decides it. -/
def m0step (b : Bool) (p : Core) : Core :=
  if b = true then
    Lcd.set_ev (Predict.predicted_next_xpos_time p 166).1 EV_M0IRQ (Predict.predicted_next_xpos_time p 166).2
  else p

def m0on (p : Core) (from_m0 : Bool) : Bool :=
  if from_m0 then p.evAt EV_M0IRQ != DISABLED else p.stat_reg &&& 0x08 != 0

unseal Lcd.schedule_all in
theorem schedule_all_steps (x : Core) (t : UInt64) (f : Bool) :
    Lcd.schedule_all x t f =
      saH (m0step (m0on (sa4 (pbS4 (Irqs.lyc_reschedule (pbS1 x) t)) t) f)
        (sa4 (pbS4 (Irqs.lyc_reschedule (pbS1 x) t)) t)) := rfl

/-- **`Pre` after `schedule_all` at the renderer clock.** -/
theorem pre_schedule_all (x : Core) (f : Bool) (lcd : (x.lcdc &&& 0x80 == 0) = false)
    (r717 : x.r717_pixels = false) (bnd : RunBounds.Bnd x) (ly : x.ly.toNat < 154)
    (room : x.cc.toNat + 8 < 2 ^ 60) (lag : x.now.toNat ≤ x.cc.toNat + 8) (lead : x.cc.toNat ≤ x.now.toNat + 2)
    (ahead : x.cc.toNat ≤ x.ly_time.toNat) (nowly : x.now.toNat < x.ly_time.toNat)
    (line : x.ly_time.toNat ≤ x.now.toNat + 456 * stepN x)
    (soon : x.ly_time.toNat ≤ x.cc.toNat + 456 * stepN x + 8)
    (soon1 : x.ds = false → x.ly_time.toNat ≤ x.cc.toNat + 458) (big : 6 * CatchUp.stepN x ≤ x.ly_time.toNat)
    (neg : x.cycles.toInt < 0)
    (cyc : (x.now.toNat : Int) - stepN x * x.cycles.toInt ≤ x.cc.toNat + 2 ^ 18 * stepN x)
    (par : x.ds = true → x.now.toNat % 2 = x.ly_time.toNat % 2)
    (cpar : x.ds = true → x.cc.toNat % 2 = x.ly_time.toNat % 2) (sz : x.ev.size = 8)
    (e0 : x.now.toNat ≤ (x.evAt 0).toNat) (e1 : x.now.toNat ≤ (x.evAt 1).toNat)
    (e7 : x.now.toNat ≤ (x.evAt 7).toNat) :
    let q := Lcd.schedule_all x x.now f
    GoodDot.Pre q ∧ q.cc = x.cc ∧ q.ds = x.ds ∧ q.lcdc = x.lcdc ∧ q.pend_n = x.pend_n := by
  show GoodDot.Pre (Lcd.schedule_all x x.now f) ∧ _ ∧ _ ∧ _ ∧ _
  generalize hq : Lcd.schedule_all x x.now f = q
  have hss := stepN_cases x
  have hS : S x = stepN x := rfl
  have htop : x.now.toNat < 13835058055282000000 := by omega
  -- the first prediction and the LYC time
  have k1 : Kp x (pbS1 x) := by
    have k := (Kp.refl x).pred r717 167
    exact ⟨k.rel.nm _, k.now, k.cycles, k.cc, k.lcdc, k.pend, k.size⟩
  have ev1 : (pbS1 x).ev = x.ev := (congrArg View.ev (predict_view x 167) : _)
  have nm1 : (pbS1 x).next_m0_time = (Predict.predicted_next_xpos_time x 167).2 := rfl
  have A : At x x.now := by
    refine ⟨⟨r717, Nat.le_of_lt nowly, by rcases hss with e | e <;> rw [e] at line <;> omega, ly, big,
      by rcases hss with e | e <;> rw [e] at soon <;> omega⟩, bnd, neg, ?_, by rcases hss with e | e <;> omega,
      by omega, sz⟩
    generalize x.cycles.toInt = z at cyc neg ⊢
    rcases hss with e | e <;> rw [e] at cyc <;> omega
  have hm0 : x.now.toNat < (pbS1 x).next_m0_time.toNat := by
    rw [nm1]; exact pred_after A (Rel.refl x) 167 (Or.inr rfl)
  have eq0 : q = saH (m0step (m0on (sa4 (pbS4 (Irqs.lyc_reschedule (pbS1 x) x.now)) x.now) f)
      (sa4 (pbS4 (Irqs.lyc_reschedule (pbS1 x) x.now)) x.now)) := hq.symm.trans (schedule_all_steps x x.now f)
  clear hq
  generalize pbS1 x = b at k1 ev1 hm0 eq0
  have k2 : Kp x (pbS4 (Irqs.lyc_reschedule b x.now)) :=
    ⟨⟨k1.rel.pres.trans (GoodKeeps.pres_of rfl rfl), k1.rel.r717, k1.rel.ly, k1.rel.ly_time, k1.rel.ds⟩,
      k1.now, k1.cycles, k1.cc, k1.lcdc, k1.pend, k1.size⟩
  have hbS : S b = stepN x := by unfold S stepN; rw [k1.rel.ds]
  have h1b : x.now.toNat < b.ly_time.toNat := by rw [k1.rel.ly_time]; exact nowly
  have h2b : b.ly_time.toNat ≤ x.now.toNat + S b * 456 := by
    rw [k1.rel.ly_time, hbS]; omega
  have hlyc := lyc_reschedule_gt b x.now (by omega) (by rw [k1.rel.ly]; exact ly) h1b h2b
  have e2ev : (pbS4 (Irqs.lyc_reschedule b x.now)).ev = x.ev := by
    show b.ev = x.ev; exact ev1
  have e2lyc : (pbS4 (Irqs.lyc_reschedule b x.now)).lyc_time = (Irqs.lyc_reschedule b x.now).lyc_time := rfl
  have e2m0 : (pbS4 (Irqs.lyc_reschedule b x.now)).next_m0_time = b.next_m0_time := rfl
  have e2evly : (pbS4 (Irqs.lyc_reschedule b x.now)).ev_ly = (pbS4 (Irqs.lyc_reschedule b x.now)).ly_time := rfl
  rw [← e2lyc] at hlyc
  rw [← e2m0] at hm0
  generalize hs2 : pbS4 (Irqs.lyc_reschedule b x.now) = s2 at k2 e2ev e2evly eq0 hm0 hlyc e2lyc
  have s2ly : s2.ly_time = x.ly_time := k2.rel.ly_time
  have s2S : S s2 = stepN x := by unfold S stepN; rw [k2.rel.ds]
  have s2ly' : s2.ly.toNat < 154 := by rw [k2.rel.ly]; exact ly
  have s2a : x.now.toNat < s2.ly_time.toNat := by rw [s2ly]; exact nowly
  have s2b : s2.ly_time.toNat ≤ x.now.toNat + S s2 * 456 := by rw [s2ly, s2S]; omega
  -- the four fixed slots
  obtain ⟨same, l3, _, a3, a2, a4, a6, arest⟩ := sa4_spec s2 x.now (by rw [e2ev]; exact sz)
  have k3 : Kp x (sa4 s2 x.now) := by
    unfold sa4; dsimp only; exact (((k2.set _ _).set _ _).set _ _).set _ _
  have h2 : x.now.toNat < ((sa4 s2 x.now).evAt 2).toNat ∧
      ((sa4 s2 x.now).evAt 2).toNat ≤ x.now.toNat + 140448 := by
    have h := next_frame_cycle_spec s2 (144 * 456 - 2) x.now s2ly' (by decide) htop s2a s2b
    rw [a2]; unfold Lcd.mode1_irq_schedule; refine ⟨h.1, Nat.le_trans h.2.1 ?_⟩
    rw [s2S]; rcases hss with e | e <;> rw [e] <;> omega
  have h3 : x.now.toNat < ((sa4 s2 x.now).evAt 3).toNat := by rw [a3]; exact hlyc
  have h4 : x.now.toNat < ((sa4 s2 x.now).evAt 4).toNat := by
    rw [a4]; unfold Sprites.schedule; exact next_line_cycle_gt s2 80 x.now (by decide) htop s2a s2b
  have h6 : x.now.toNat ≤ ((sa4 s2 x.now).evAt 6).toNat := by
    rw [a6]; exact Nat.le_of_lt (mode2_gt s2 _ x.now (by omega) s2ly' s2a s2b)
  have h0 : x.now.toNat ≤ ((sa4 s2 x.now).evAt 0).toNat := by
    rw [arest 0 (Or.inl rfl)]; unfold Core.evAt; rw [e2ev]; exact e0
  have h1 : x.now.toNat ≤ ((sa4 s2 x.now).evAt 1).toNat := by
    rw [arest 1 (Or.inr (Or.inl rfl))]; unfold Core.evAt; rw [e2ev]; exact e1
  have h7 : x.now.toNat ≤ ((sa4 s2 x.now).evAt 7).toNat := by
    rw [arest 7 (Or.inr (Or.inr (Or.inr rfl)))]; unfold Core.evAt; rw [e2ev]; exact e7
  have m3 : (sa4 s2 x.now).next_m0_time = s2.next_m0_time := by unfold sa4; dsimp only [Lcd.set_ev]
  have y3 : (sa4 s2 x.now).lyc_time = s2.lyc_time := l3
  have v3 : (sa4 s2 x.now).ev_ly = x.ly_time := same.ev_ly.trans (e2evly.trans s2ly)
  have y3' : (sa4 s2 x.now).evAt 3 = (sa4 s2 x.now).lyc_time := by rw [a3, y3]
  rw [← m3] at hm0
  generalize sa4 s2 x.now = s3 at k3 h0 h1 h2 h3 h4 h6 h7 hm0 v3 y3' eq0
  -- the mode 0 slot
  obtain ⟨s4, es4, k4, m4, v4, y4, o4, g4⟩ : ∃ s4, s4 = m0step (m0on s3 f) s3 ∧ Kp x s4 ∧
      s4.next_m0_time = s3.next_m0_time ∧ s4.ev_ly = s3.ev_ly ∧ s4.lyc_time = s3.lyc_time ∧
      (∀ j, j ≠ 7 → s4.evAt j = s3.evAt j) ∧ x.now.toNat ≤ (s4.evAt 7).toNat := by
    refine ⟨_, rfl, ?_⟩
    generalize m0on s3 f = c
    unfold m0step
    cases c
    · exact ⟨k3, rfl, rfl, rfl, fun _ _ => rfl, h7⟩
    · simp only [if_true]
      have v := predict_view s3 166
      have pa : x.now.toNat < (Predict.predicted_next_xpos_time s3 166).2.toNat :=
        pred_after A k3.rel 166 (Or.inl rfl)
      have m : (Predict.predicted_next_xpos_time s3 166).1.next_m0_time = s3.next_m0_time :=
        Ratboy.Ppu.Predict.predicted_next_xpos_time_nm0 _ _
      have kp := k3.pred r717 166
      generalize Predict.predicted_next_xpos_time s3 166 = r at v pa m kp ⊢
      refine ⟨kp.set _ _, m, (congrArg View.ev_ly v : _), (congrArg View.lyc_time v : _), fun j hj => ?_, ?_⟩
      · rw [evAt_set, if_neg (fun h => hj (by have := h.1; exact this.symm)), evAt_of_view v]
      · rw [show (7 : Nat) = EV_M0IRQ from rfl, evAt_set_ev_self r.1 EV_M0IRQ r.2 (by rw [kp.size, sz]; decide)]; exact Nat.le_of_lt pa
  rw [← es4] at eq0
  clear es4
  -- the HDMA slot
  have o5 : ∀ j, j ≠ 5 → q.evAt j = s4.evAt j := by
    intro j hj
    rw [eq0]; unfold saH; split
    · rw [evAt_set, if_neg (fun h => hj (by have := h.1; exact this.symm))]
    · rfl
  have g5 : x.now.toNat ≤ (q.evAt 5).toNat := by
    rw [eq0]; unfold saH; split
    · rw [show (EV_HDMA : Nat) = 5 from rfl, evAt_set_ev_self s4 5 _ (by rw [k4.size, sz]; decide), m4]
      exact Nat.le_of_lt hm0
    · rename_i h
      have : s4.evAt 5 = DISABLED := by simpa using h
      rw [this, dis_toNat]; omega
  have k5 : Kp x q := by
    rw [eq0]; unfold saH; split
    · exact k4.set _ _
    · exact k4
  have v5 : q.ev_ly = x.ly_time := by
    have : q.ev_ly = s4.ev_ly := by rw [eq0]; unfold saH; split <;> rfl
    rw [this, v4, v3]
  have y5 : q.lyc_time = s3.lyc_time := by
    have : q.lyc_time = s4.lyc_time := by rw [eq0]; unfold saH; split <;> rfl
    rw [this, y4]
  clear eq0
  generalize q = z at o5 g5 k5 v5 y5 ⊢
  have zs : stepN z = stepN x := by unfold stepN; rw [k5.rel.ds]
  have z3 : z.evAt 3 = s3.evAt 3 := (o5 3 (by decide)).trans (o4 3 (by decide))
  have z2 : z.evAt 2 = s3.evAt 2 := (o5 2 (by decide)).trans (o4 2 (by decide))
  have evs : ∀ i < NUM_EVENTS, x.now.toNat ≤ (z.evAt i).toNat := by
    intro i hi
    have : NUM_EVENTS = 8 := rfl
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with e | e | e | e | e | e | e | e <;> subst e
    · rw [o5 0 (by decide), o4 0 (by decide)]; exact h0
    · rw [o5 1 (by decide), o4 1 (by decide)]; exact h1
    · rw [z2]; exact Nat.le_of_lt h2.1
    · rw [z3]; exact Nat.le_of_lt h3
    · rw [o5 4 (by decide), o4 4 (by decide)]; exact Nat.le_of_lt h4
    · exact g5
    · rw [o5 6 (by decide), o4 6 (by decide)]; exact h6
    · rw [o5 7 (by decide)]; exact g4
  have T : Tm z := by
    refine ⟨by rw [k5.cycles]; exact neg, ?_, by rw [k5.now, k5.cc]; exact lag,
      by rw [k5.now, k5.cc]; exact lead, by rw [k5.cc, k5.rel.ly_time]; exact ahead,
      by rw [k5.now, k5.rel.ly_time]; exact nowly, by rw [k5.rel.ly_time, k5.cc, zs]; exact soon,
      by rw [zs, k5.rel.ly_time]; exact big,
      fun hd => by rw [k5.now, k5.rel.ly_time]; exact par (by rw [← k5.rel.ds]; exact hd),
      fun i hi => by rw [k5.now]; exact evs i hi,
      fun _ => by rw [k5.now, k5.cc]; exact lag, by rw [z3, y5]; exact y3', by rw [k5.size]; exact sz, ?_,
      fun hd => by rw [k5.rel.ly_time, k5.cc]; exact soon1 (by rw [← k5.rel.ds]; exact hd),
      by rw [k5.now, k5.cycles, k5.cc, zs]; exact cyc,
      fun hd => by rw [k5.cc, k5.rel.ly_time]; exact cpar (by rw [← k5.rel.ds]; exact hd)⟩
    · rw [k5.now, k5.cycles, k5.cc, zs]
      rcases hss with e | e <;> rw [e] at cyc ⊢ <;> omega
    · rw [k5.rel.ly_time, z3, zs]; omega
  refine ⟨⟨by rw [k5.lcdc]; exact lcd, k5.rel.r717.trans r717, GoodKeeps.Bnd.pres bnd k5.rel.pres,
    by rw [k5.rel.ly]; exact ly, v5.trans k5.rel.ly_time.symm, T, ?_⟩, k5.cc, k5.rel.ds, k5.lcdc, k5.pend⟩
  show (z.evAt 2).toNat ≤ z.cc.toNat + M1_AHEAD
  have : M1_AHEAD = 210672 := rfl
  rw [z2, k5.cc]; have := h2.2; omega

end Ratboy.Ppu.GoodSched
