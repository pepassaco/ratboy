/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.QuickLaws
import RatboyModel.Ppu.HaltGb
import RatboyModel.Ppu.LcdTheorems
import RatboyModel.Quick.Behind
/-! `Quick.Behind.QuietPpu` for the concrete PPU: before the dot `next_ppu_dot` names, no dot sets an
IF bit that `ie` enables and no frame ends. -/

namespace Ratboy.Ppu
open Ratboy.Ppu.LcdTheorems

/-! ## One event -/

attribute [local irreducible] Predict.predicted_next_xpos_time Sprites.do_event
  Irqs.lyc_do_event

/-- `q` differs from `p` in nothing a quiet dot watches, except `ev` at `i`, `EV_HDMA` and
`EV_M0IRQ`; the last two stay disabled. -/
structure QKept (i : Nat) (p q : Core) : Prop where
  cc : q.cc = p.cc
  lcdc : q.lcdc = p.lcdc
  ds : q.ds = p.ds
  vb : q.vblank_edge = p.vblank_edge
  ev : ∀ j, j ≠ i → j ≠ 5 → j ≠ 7 → q.evAt j = p.evAt j
  hdma : i ≠ 5 → p.evAt 5 = DISABLED → q.evAt 5 = DISABLED
  m0 : i ≠ 7 → p.evAt 7 = DISABLED → q.evAt 7 = DISABLED

theorem QKept.of_view {i : Nat} {p q : Core} (h : q.lcdView = p.lcdView) : QKept i p q := by
  have e : ∀ j, q.evAt j = p.evAt j := fun j => by
    have := congrArg LcdView.ev h
    change q.ev = p.ev at this
    unfold Core.evAt; rw [this]
  exact ⟨congrArg LcdView.cc h, congrArg LcdView.lcdc h, congrArg LcdView.ds h,
    congrArg LcdView.vblank_edge h, fun j _ _ _ => e j, fun _ x => by rw [e]; exact x,
    fun _ x => by rw [e]; exact x⟩

theorem QKept.refl (i : Nat) (p : Core) : QKept i p p := QKept.of_view rfl

theorem QKept.trans {i : Nat} {p q r : Core} (a : QKept i p q) (b : QKept i q r) : QKept i p r :=
  ⟨b.cc.trans a.cc, b.lcdc.trans a.lcdc, b.ds.trans a.ds, b.vb.trans a.vb,
   fun j h1 h2 h3 => (b.ev j h1 h2 h3).trans (a.ev j h1 h2 h3),
   fun h x => b.hdma h (a.hdma h x), fun h x => b.m0 h (a.m0 h x)⟩

theorem QKept.set_ev (i : Nat) (p : Core) (v : UInt64) : QKept i p (Lcd.set_ev p i v) := by
  refine ⟨rfl, rfl, rfl, rfl, fun j h _ _ => evAt_set_ev p i j v (Ne.symm h),
    fun h x => ?_, fun h x => ?_⟩
  · rw [evAt_set_ev p i 5 v h]; exact x
  · rw [evAt_set_ev p i 7 v h]; exact x

/-- `mode3_cycles_change` only moves the scheduled HDMA and mode 0 events. -/
theorem QKept.mode3 (i : Nat) (p : Core) : QKept i p (Lcd.mode3_cycles_change p) := by
  have h0 : QKept i p { p with next_m0_time := 0 } := ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl,
    fun _ x => x, fun _ x => x⟩
  have step : ∀ (k t : Nat) (q : Core), (k = 5 ∨ k = 7) → q.evAt k ≠ DISABLED →
      ∀ (x : UInt32) (nm : Bool) (v : UInt64), True := fun _ _ _ _ _ _ _ _ => trivial
  have put : ∀ (q r : Core) (k : Nat) (v : UInt64), (k = 5 ∨ k = 7) → q.evAt k ≠ DISABLED →
      r.lcdView = q.lcdView → QKept i q (Lcd.set_ev r k v) := by
    intro q r k v hk hne hv
    have a : QKept i q r := QKept.of_view hv
    have ev : ∀ j, j ≠ k → (Lcd.set_ev r k v).evAt j = q.evAt j := by
      intro j hj
      rw [evAt_set_ev r k j v (Ne.symm hj)]
      have := congrArg LcdView.ev hv
      change r.ev = q.ev at this
      unfold Core.evAt; rw [this]
    refine ⟨a.cc, a.lcdc, a.ds, a.vb, fun j _ h5 h7 => ev j ?_, fun _ x => ?_, fun _ x => ?_⟩
    · rcases hk with rfl | rfl
      · exact h5
      · exact h7
    · by_cases e : (5 : Nat) = k
      · subst e; exact absurd x hne
      · rw [ev 5 e]; exact x
    · by_cases e : (7 : Nat) = k
      · subst e; exact absurd x hne
      · rw [ev 7 e]; exact x
  have m0 : ∀ q : Core, QKept i q
      (if (q.evAt EV_M0IRQ != DISABLED && q.evAt EV_M0IRQ > q.now) = true then
        Lcd.set_ev (Predict.predicted_next_xpos_time q 166).1 EV_M0IRQ
          (Predict.predicted_next_xpos_time q 166).2
      else q) := by
    intro q
    split
    · rename_i c
      simp only [Bool.and_eq_true, bne_iff_ne] at c
      exact put q _ EV_M0IRQ _ (Or.inr rfl) c.1 (Predict.predicted_next_xpos_time_lcdView q 166)
    · exact QKept.refl i q
  have hd : ∀ q : Core, QKept i q
      (if (q.evAt EV_HDMA != DISABLED && q.evAt EV_HDMA > q.last_m0_time) = true then
        Lcd.set_ev { (Predict.predicted_next_xpos_time q 167).1 with
          next_m0_time := (Predict.predicted_next_xpos_time q 167).2 } EV_HDMA
          (Predict.predicted_next_xpos_time q 167).2
      else q) := by
    intro q
    split
    · rename_i c
      simp only [Bool.and_eq_true, bne_iff_ne] at c
      exact put q _ EV_HDMA _ (Or.inl rfl) c.1 (Predict.predicted_next_xpos_time_lcdView q 167)
    · exact QKept.refl i q
  exact h0.trans ((m0 _).trans (hd _))

/-- An event other than mode 1 raises at most IF bit 1, at its own time. -/
structure Raises (t : UInt64) (p q : Core) : Prop where
  irq : (q.irq = p.irq ∧ q.irq_time = p.irq_time) ∨
    (q.irq = p.irq ||| 2 ∧ (q.irq_time = 0 ∨ q.irq_time = if t < p.irq_time then t else p.irq_time))

theorem mem_event_quiet (p : Core) (i : Nat) (t : UInt64) (hi : i < 8) (h2 : i ≠ 2) :
    QKept i p (Lcd.mem_event p i t) ∧ Raises t p (Lcd.mem_event p i t) := by
  have cases : i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨?_, ⟨Or.inr ⟨(oneshot_event p t).1, Or.inl (oneshot_event p t).2⟩⟩⟩
    show QKept 0 p (Lcd.mem_event p EV_ONESHOT_STATIRQ t)
    rw [mem_event_oneshot]
    have a : QKept 0 p (Lcd.flag_irq p 2 0) := ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl,
      fun _ x => x, fun _ x => x⟩
    exact a.trans (QKept.set_ev _ _ _)
  · have s := silent_event p EV_ONESHOT_UPDATEWY2 t (Or.inr (Or.inr rfl))
    refine ⟨?_, ⟨Or.inl s⟩⟩
    show QKept 1 p (Lcd.mem_event p EV_ONESHOT_UPDATEWY2 t)
    rw [mem_event_wy2]
    have a : QKept 1 p { p with wy2 := p.wy } := ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl,
      fun _ x => x, fun _ x => x⟩
    exact (a.trans (QKept.mode3 _ _)).trans (QKept.set_ev _ _ _)
  · refine ⟨?_, ⟨?_⟩⟩
    · show QKept 3 p (Lcd.mem_event p EV_LYCIRQ t)
      rw [mem_event_lyc]
      have a : QKept 3 p (Irqs.lyc_do_event p).1 := by
        unfold Irqs.lyc_do_event
        exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ x => x, fun _ x => x⟩
      have b : ∀ q : Core, QKept 3 q (Lcd.flag_irq q 2 t) := fun _ =>
        ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ x => x, fun _ x => x⟩
      refine QKept.trans ?_ (QKept.set_ev _ _ _)
      split
      · exact a.trans (b _)
      · exact a
    · have l := lyc_event p t
      dsimp only at l
      show ((Lcd.mem_event p EV_LYCIRQ t).irq = _ ∧ (Lcd.mem_event p EV_LYCIRQ t).irq_time = _) ∨
        ((Lcd.mem_event p EV_LYCIRQ t).irq = _ ∧ _)
      rw [l.1]
      cases h : (Irqs.lyc_do_event p).2
      · rw [h] at l; exact Or.inl ⟨rfl, l.2⟩
      · rw [h] at l; exact Or.inr ⟨rfl, Or.inr l.2⟩
  · have s := silent_event p EV_SPRITEMAP t (Or.inl rfl)
    refine ⟨?_, ⟨Or.inl s⟩⟩
    show QKept 4 p (Lcd.mem_event p EV_SPRITEMAP t)
    rw [mem_event_sprite]
    have a : QKept 4 p (Sprites.do_event p t).1 := QKept.of_view (Sprites.do_event_lcdView p t)
    exact (a.trans (QKept.set_ev _ _ _)).trans (QKept.mode3 _ _)
  · have s := silent_event p EV_HDMA t (Or.inr (Or.inl rfl))
    refine ⟨?_, ⟨Or.inl s⟩⟩
    show QKept 5 p (Lcd.mem_event p EV_HDMA t)
    rw [mem_event_hdma]
    have a : QKept 5 p (Lcd.flag_hdma_video p) := by
      unfold Lcd.flag_hdma_video
      split <;> exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ x => x, fun _ x => x⟩
    have b : QKept 5 (Lcd.flag_hdma_video p)
        { (Predict.predicted_next_xpos_time (Lcd.flag_hdma_video p) 167).1 with
          next_m0_time := (Predict.predicted_next_xpos_time (Lcd.flag_hdma_video p) 167).2 } := by
      have c : QKept 5 (Lcd.flag_hdma_video p)
          (Predict.predicted_next_xpos_time (Lcd.flag_hdma_video p) 167).1 :=
        QKept.of_view (Predict.predicted_next_xpos_time_lcdView _ _)
      exact ⟨c.cc, c.lcdc, c.ds, c.vb, c.ev, c.hdma, c.m0⟩
    exact (a.trans b).trans (QKept.set_ev _ _ _)
  · refine ⟨?_, ⟨?_⟩⟩
    · show QKept 6 p (Lcd.mem_event p EV_M2IRQ t)
      rw [mem_event_m2]
      unfold Lcd.mode2_irq_event
      dsimp only
      generalize (_root_.ite (p.ev_ly - t < 16) (Lcd.inc_ly p.ly) p.ly) = ly'
      have a : ∀ l s y, QKept 6 p (Irqs.ms_do_m2 p l s y).1 := fun _ _ _ => by
        unfold Irqs.ms_do_m2
        exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ x => x, fun _ x => x⟩
      have b : ∀ q : Core, QKept 6 q (Lcd.flag_irq q 2 t) := fun _ =>
        ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ x => x, fun _ x => x⟩
      refine QKept.trans ?_ (QKept.set_ev _ _ _)
      split
      · exact (a _ _ _).trans (b _)
      · exact a _ _ _
    · have l := m2_event p t
      dsimp only at l
      show ((Lcd.mem_event p EV_M2IRQ t).irq = _ ∧ (Lcd.mem_event p EV_M2IRQ t).irq_time = _) ∨
        ((Lcd.mem_event p EV_M2IRQ t).irq = _ ∧ _)
      rw [l.1]
      cases h : (Irqs.ms_do_m2 p (m2Line p t) p.stat_reg p.lyc_src).2
      · rw [h] at l; exact Or.inl ⟨rfl, l.2⟩
      · rw [h] at l; exact Or.inr ⟨rfl, Or.inr l.2⟩
  · refine ⟨?_, ⟨?_⟩⟩
    · show QKept 7 p (Lcd.mem_event p EV_M0IRQ t)
      rw [mem_event_m0]
      dsimp only
      have a : ∀ l s y, QKept 7 p (Irqs.ms_do_m0 p l s y).1 := fun _ _ _ => by
        unfold Irqs.ms_do_m0
        exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ x => x, fun _ x => x⟩
      have b : ∀ q : Core, QKept 7 q (Lcd.flag_irq q 2 t) := fun _ =>
        ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ x => x, fun _ x => x⟩
      have c : ∀ q : Core, QKept 7 p q → QKept 7 p
          (if (q.stat_reg &&& 0x08 != 0) = true then
            Lcd.set_ev (Predict.predicted_next_xpos_time q 166).1 EV_M0IRQ
              (Predict.predicted_next_xpos_time q 166).2
          else Lcd.set_ev q EV_M0IRQ DISABLED) := by
        intro q h
        split
        · exact (h.trans (QKept.of_view (Predict.predicted_next_xpos_time_lcdView q 166))).trans
            (QKept.set_ev _ _ _)
        · exact h.trans (QKept.set_ev _ _ _)
      apply c
      split
      · exact (a _ _ _).trans (b _)
      · exact a _ _ _
    · have l := m0_event p t
      dsimp only at l
      show ((Lcd.mem_event p EV_M0IRQ t).irq = _ ∧ (Lcd.mem_event p EV_M0IRQ t).irq_time = _) ∨
        ((Lcd.mem_event p EV_M0IRQ t).irq = _ ∧ _)
      rw [l.1]
      cases h : (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2
      · rw [h] at l; exact Or.inl ⟨rfl, l.2⟩
      · rw [h] at l; exact Or.inr ⟨rfl, Or.inr l.2⟩

/-! ## One dot -/

/-- What the watched part of a dot is: the schedule condition `S` survives every event that can run
up to `c`, and `allow` says whether such an event may raise IF bit 1. -/
structure Watch (S : Core → Prop) (allow : Prop) (c : UInt64) : Prop where
  ev : ∀ p q : Core, q.ev = p.ev → S p → S q
  run : ∀ (p : Core) (i : Nat) (t : UInt64), S p → i < 8 → p.evAt i ≤ c →
    i ≠ 2 ∧ (QKept i p (Lcd.mem_event p i t) → S (Lcd.mem_event p i t)) ∧
      (allow ∨ (Lcd.mem_event p i t).irq = p.irq)

structure Inv (S : Core → Prop) (allow : Prop) (c : UInt64) (l : UInt8) (d : Bool) (p : Core) : Prop where
  cc : p.cc = c
  lcdc : p.lcdc = l
  ds : p.ds = d
  vb : p.vblank_edge = false
  irq : p.irq = 0 ∨ (allow ∧ p.irq = 2 ∧ p.irq_time ≤ c)
  sched : S p

theorem Inv.of_view {S : Core → Prop} {allow : Prop} {c : UInt64} {l : UInt8} {d : Bool} {p q : Core}
    (ev : ∀ p q : Core, q.ev = p.ev → S p → S q) (h : Inv S allow c l d p) (hv : q.lcdView = p.lcdView) :
    Inv S allow c l d q := by
  have e1 : q.irq = p.irq := congrArg LcdView.irq hv
  have e2 : q.irq_time = p.irq_time := congrArg LcdView.irq_time hv
  refine ⟨(congrArg LcdView.cc hv).trans h.cc, (congrArg LcdView.lcdc hv).trans h.lcdc,
    (congrArg LcdView.ds hv).trans h.ds, (congrArg LcdView.vblank_edge hv).trans h.vb, ?_,
    ev p q (congrArg LcdView.ev hv) h.sched⟩
  rw [e1, e2]; exact h.irq

attribute [local irreducible] Render.update Lcd.mem_event

theorem update_loop_inv {S : Core → Prop} {allow : Prop} {c : UInt64} {l : UInt8} {d : Bool}
    (W : Watch S allow c) (cD : c < DISABLED) (fuel : Nat) (p : Core) (h : Inv S allow c l d p) :
    Inv S allow c l d (Lcd.update_loop fuel p c) := by
  induction fuel generalizing p with
  | zero => simp only [Lcd.update_loop]; exact h
  | succ fuel ih =>
    unfold Lcd.update_loop
    have hv := next_mem_event_val p
    generalize Lcd.next_mem_event p = me at hv ⊢
    by_cases h1 : p.ev_ly ≤ me.1
    · simp only [h1, if_true, decide_true]
      split
      · exact h
      · apply ih
        have a := h.of_view W.ev (Render.update_lcdView p p.ev_ly)
        have b : Inv S allow c l d (Lycnt.ly_event (Render.update p p.ev_ly)) :=
          ⟨a.cc, a.lcdc, a.ds, a.vb, a.irq, W.ev (Render.update p p.ev_ly) _ rfl a.sched⟩
        exact ⟨b.cc, b.lcdc, b.ds, b.vb, b.irq, W.ev (Lycnt.ly_event (Render.update p p.ev_ly)) _ rfl b.sched⟩
    · simp only [h1, if_false, decide_false, Bool.false_eq_true]
      split
      · exact h
      · rename_i due
        have due' : me.1 ≤ c := by
          rw [UInt64.le_iff_toNat_le]; rw [UInt64.lt_iff_toNat_lt] at due; omega
        have val : me.1 = p.evAt me.2 ∧ me.2 < 8 := by
          rcases hv with ⟨a, _⟩ | b
          · exfalso
            rw [a, UInt64.le_iff_toNat_le] at due'
            rw [UInt64.lt_iff_toNat_lt] at cD
            omega
          · exact b
        apply ih
        have a := h.of_view W.ev (Render.update_lcdView p me.1)
        have e : (Render.update p me.1).evAt me.2 = p.evAt me.2 := by
          have := congrArg LcdView.ev (Render.update_lcdView p me.1)
          change (Render.update p me.1).ev = p.ev at this
          unfold Core.evAt; rw [this]
        have r := W.run (Render.update p me.1) me.2 me.1 a.sched val.2 (by rw [e, ← val.1]; exact due')
        have m := mem_event_quiet (Render.update p me.1) me.2 me.1 val.2 r.1
        generalize Render.update p me.1 = q at a r m ⊢
        refine ⟨m.1.cc.trans a.cc, m.1.lcdc.trans a.lcdc, m.1.ds.trans a.ds, m.1.vb.trans a.vb, ?_,
          r.2.1 m.1⟩
        rcases r.2.2 with al | same
        · rcases m.2.irq with ⟨x, y⟩ | ⟨x, y⟩
          · rw [x, y]; exact a.irq
          · refine Or.inr ⟨al, ?_, ?_⟩
            · rcases a.irq with z | ⟨_, z, _⟩ <;> rw [x, z] <;> decide
            · rcases y with y | y
              · rw [y, UInt64.le_iff_toNat_le]; exact Nat.zero_le _
              · rw [y]
                split
                · exact due'
                · rename_i n
                  rw [UInt64.lt_iff_toNat_lt] at n
                  rw [UInt64.le_iff_toNat_le] at due' ⊢; omega
        · rcases a.irq with z | ⟨al, z, t⟩
          · exact Or.inl (same.trans z)
          · rcases m.2.irq with ⟨x, y⟩ | ⟨x, _⟩
            · rw [x, y]; exact Or.inr ⟨al, z, t⟩
            · rw [same, z] at x
              refine Or.inr ⟨al, same.trans z, ?_⟩
              rcases m.2.irq with ⟨_, y⟩ | ⟨_, y | y⟩
              · rw [y]; exact t
              · rw [y, UInt64.le_iff_toNat_le]; exact Nat.zero_le _
              · rw [y]
                split
                · exact due'
                · exact t

attribute [local irreducible] Lcd.update Ppu.flush

/-- A dot with the LCD on: whatever runs keeps the invariant. -/
theorem dot_core_inv {S : Core → Prop} {allow : Prop} {c : UInt64} (W : Watch S allow c)
    (cD : c < DISABLED) (p : Core) (v : Video) (on : (p.lcdc &&& 0x80 == 0) = false)
    (hc : p.cc + (if p.ds then 2 else 1) = c) (irq0 : p.irq = 0) (hs : S p) :
    Inv S allow c p.lcdc p.ds (Ppu.dot_core p v).1 := by
  have key : ∀ r : Core, Inv S allow c p.lcdc p.ds r →
      Inv S allow c p.lcdc p.ds (Ppu.flush (if c < r.ev_next then Render.update r c
        else Ppu.refresh_ev_next (Lcd.update r c)) v).1 := by
    intro r hr
    refine Inv.of_view W.ev ?_ (flush_view _ v)
    split
    · exact hr.of_view W.ev (Render.update_lcdView r c)
    · have u : Inv S allow c p.lcdc p.ds (Lcd.update r c) := by
        unfold Lcd.update
        split
        · exact hr
        · exact (update_loop_inv W cD _ r hr).of_view W.ev (Render.update_lcdView _ c)
      unfold Ppu.refresh_ev_next
      exact ⟨u.cc, u.lcdc, u.ds, u.vb, u.irq, W.ev (Lcd.update r c) _ rfl u.sched⟩
  have e : (Ppu.dot_core p v).1 = (Ppu.flush (if c <
        ({ p with hblank_edge := false, vblank_edge := false, cc := c } : Core).ev_next
      then Render.update { p with hblank_edge := false, vblank_edge := false, cc := c } c
      else Ppu.refresh_ev_next (Lcd.update
        { p with hblank_edge := false, vblank_edge := false, cc := c } c)) v).1 := by
    unfold Ppu.dot_core
    simp only [on, Bool.false_eq_true, if_false, hc]
  rw [e]
  exact key { p with hblank_edge := false, vblank_edge := false, cc := c }
    ⟨rfl, rfl, rfl, rfl, Or.inl irq0, W.ev p _ rfl hs⟩

/-! ## The console -/

open Ratboy.Gb Ratboy.Gb.Clock

instance : Quick.Behind.QuickPpu Unit where
  lcdc u := u.ppu.lcdc
  ds u := u.ppu.ds
  irq u := u.ppu.irq
  off_cycles u := u.ppu.off_cycles
  ev u i := u.ppu.evAt i
  ev_ly u := u.ppu.ev_ly
  skip u s := u.map fun p =>
    { p with toCore :=
        { p.toCore with cc := p.cc + s,
                        off_cycles := if p.lcdc &&& 0x80 == 0 then p.off_cycles + s else p.off_cycles } }

variable {A : Type} [Quick.Behind.QuickApu A]

/-- The console invariant `QuietPpu` needs: the clock is far from wrapping, and while the LCD is on
the mode 1 (VBlank) event is scheduled. -/
structure QuietGood (gb : Gb Unit A) : Prop where
  cc : gb.ppu.ppu.cc.toNat < 2 ^ 63
  m1 : (gb.ppu.ppu.lcdc &&& 0x80 == 0) = false → gb.ppu.ppu.evAt EV_M1IRQ ≠ DISABLED

/-- What the dots keep, `n` dots after `gb0`. -/
structure Still (gb0 : Gb Unit A) (ie : UInt8) (S : Core → Prop) (n : Nat) (gb : Gb Unit A) : Prop where
  irq : gb.ppu.ppu.irq = 0
  lcdc : gb.ppu.ppu.lcdc = gb0.ppu.ppu.lcdc
  ds : gb.ppu.ppu.ds = gb0.ppu.ppu.ds
  cc : gb.ppu.ppu.cc.toNat = gb0.ppu.ppu.cc.toNat + (if gb0.ppu.ppu.ds then 2 else 1) * n
  off : (gb0.ppu.ppu.lcdc &&& 0x80 == 0) = true →
    gb.ppu.ppu.off_cycles.toNat = gb0.ppu.ppu.off_cycles.toNat + (if gb0.ppu.ppu.ds then 2 else 1) * n
  sched : S gb.ppu.ppu.toCore
  hold : gb.ppu_irq_hold = gb0.ppu_irq_hold
  due : gb.ppu_irq_due = gb0.ppu_irq_due
  frames : gb.counters.frames = gb0.counters.frames
  iflag : gb.iflag &&& ie = gb0.iflag &&& ie

theorem or_two_and (a ie : UInt8) (h : ie &&& 2 = 0) : (a ||| 2) &&& ie = a &&& ie := by
  have h' : (2 : UInt8).toNat &&& ie.toNat = 0 := by
    have := congrArg UInt8.toNat h
    rw [UInt8.toNat_and, Nat.and_comm] at this
    exact this
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_and, UInt8.toNat_or, Nat.and_distrib_right, h', Nat.or_zero, UInt8.toNat_and]

/-- `after_dot` of a dot that ended no frame, raised at most IF bit 1 (due by now) while `ie`
lacks it, and with no held request due. -/
theorem after_dot_still (gb : Gb Unit A) (ie : UInt8)
    (vb : gb.ppu.ppu.vblank_edge = false)
    (irq : gb.ppu.ppu.irq = 0 ∨ (ie &&& 2 = 0 ∧ gb.ppu.ppu.irq = 2 ∧ gb.ppu.ppu.irq_time ≤ gb.ppu.ppu.cc))
    (held : gb.ppu_irq_hold ≠ 0 → gb.ppu.ppu.cc < gb.ppu_irq_due) :
    let q := Quick.Behind.after_dot gb
    q.ppu.ppu = { gb.ppu.ppu with irq := 0, irq_time := DISABLED } ∧ q.ppu_irq_hold = gb.ppu_irq_hold ∧
      q.ppu_irq_due = gb.ppu_irq_due ∧ q.counters.frames = gb.counters.frames ∧
      q.iflag &&& ie = gb.iflag &&& ie := by
  intro q
  have noHold : ¬ ((gb.ppu_irq_hold != 0 && decide (gb.ppu.ppu.cc ≥ gb.ppu_irq_due)) = true) := by
    intro c
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, ge_iff_le] at c
    have := held c.1
    rw [UInt64.lt_iff_toNat_lt] at this
    have c2 := c.2
    rw [UInt64.le_iff_toNat_le] at c2
    omega
  have key : ∃ f t, take_ppu_irqs gb =
      { gb with ppu := { gb.ppu with ppu := { gb.ppu.ppu with irq := 0, irq_time := DISABLED } },
                iflag := f, irq_time := t } ∧ f &&& ie = gb.iflag &&& ie := by
    have e1 : DmaPpu.irq_lines gb.ppu =
        ({ gb.ppu with ppu := { gb.ppu.ppu with irq := 0, irq_time := DISABLED } }, gb.ppu.ppu.irq) := rfl
    have e2 : DmaPpu.irq_cc gb.ppu = gb.ppu.ppu.irq_time := rfl
    have e3 : DmaPpu.cc ({ gb.ppu with ppu := { gb.ppu.ppu with irq := 0, irq_time := DISABLED } } : Unit)
        = gb.ppu.ppu.cc := rfl
    unfold take_ppu_irqs
    simp only [e1, e2, Ppu.irq_lines]
    rcases irq with z | ⟨al, two, due⟩
    · refine ⟨gb.iflag, gb.irq_time, ?_, rfl⟩
      have b : ((gb.ppu.ppu.irq &&& 0x03 != 0) = true) = False := by rw [z]; decide
      simp only [b, e3, noHold, Bool.false_eq_true, if_false]
    · have b : ((gb.ppu.ppu.irq &&& 0x03 != 0) = true) = True := by rw [two]; decide
      have b2 : gb.ppu.ppu.irq &&& 0x03 = 2 := by rw [two]; decide
      have late : ¬ ((gb.ppu.ppu.irq_time != 0 && gb.ppu.ppu.irq_time != 0xFFFFFFFFFFFFFFFF &&
          decide (gb.ppu.ppu.irq_time > gb.ppu.ppu.cc)) = true) := by
        intro c
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt] at c
        have c2 := c.2
        rw [UInt64.lt_iff_toNat_lt] at c2
        rw [UInt64.le_iff_toNat_le] at due
        omega
      refine ⟨gb.iflag ||| 2,
        if gb.ppu.ppu.irq_time != 0 && gb.ppu.ppu.irq_time != 0xFFFFFFFFFFFFFFFF
        then gb.ppu.ppu.irq_time else gb.ppu.ppu.cc, ?_, or_two_and _ _ al⟩
      have two' : ((2 : UInt8) != 0) = true := by decide
      simp only [b, b2, two', e3, late, noHold, Bool.false_eq_true, if_false, if_true]
  obtain ⟨f, t, e, hf⟩ := key
  have ev : DmaPpu.vblank_started (take_ppu_irqs gb).ppu = false := by rw [e]; exact vb
  have eq : q = take_ppu_irqs gb := by
    show Quick.Behind.after_dot gb = _
    unfold Quick.Behind.after_dot
    simp only [ev, Bool.false_eq_true, if_false]
  rw [eq, e]
  exact ⟨rfl, rfl, rfl, rfl, hf⟩

theorem iter_still (gb0 : Gb Unit A) (ie : UInt8) (S : Core → Prop) (d : Nat)
    (step : ∀ n gb, n < d → Still gb0 ie S n gb → Still gb0 ie S (n + 1) (Quick.Behind.ppu_dot gb))
    (m n : Nat) (gb : Gb Unit A) (h : m + n = d) (s : Still gb0 ie S n gb) :
    Still gb0 ie S d (Quick.Behind.iter Quick.Behind.ppu_dot m gb) := by
  induction m generalizing n gb with
  | zero =>
    have : n = d := by omega
    subst this; exact s
  | succ m ih =>
    exact ih (n + 1) (Quick.Behind.ppu_dot gb) (by omega) (step n gb (by omega) s)

/-- One dot keeps `Still`, given what the core of the dot does. -/
theorem still_step (gb0 gb : Gb Unit A) (ie : UInt8) (S : Core → Prop) (n : Nat)
    (s : Still gb0 ie S n gb)
    (ev : ∀ p q : Core, q.ev = p.ev → S p → S q)
    (held : gb0.ppu_irq_hold ≠ 0 →
      gb0.ppu.ppu.cc.toNat + (if gb0.ppu.ppu.ds then 2 else 1) * (n + 1) < gb0.ppu_irq_due.toNat)
    (r : Core) (er : (Ppu.dot_core gb.ppu.ppu.toCore gb.ppu.video).1 = r)
    (rcc : r.cc.toNat = gb0.ppu.ppu.cc.toNat + (if gb0.ppu.ppu.ds then 2 else 1) * (n + 1))
    (rl : r.lcdc = gb0.ppu.ppu.lcdc) (rd : r.ds = gb0.ppu.ppu.ds) (rvb : r.vblank_edge = false)
    (rirq : r.irq = 0 ∨ (ie &&& 2 = 0 ∧ r.irq = 2 ∧ r.irq_time ≤ r.cc))
    (rsched : S r)
    (roff : (gb0.ppu.ppu.lcdc &&& 0x80 == 0) = true →
      r.off_cycles.toNat = gb0.ppu.ppu.off_cycles.toNat + (if gb0.ppu.ppu.ds then 2 else 1) * (n + 1)) :
    Still gb0 ie S (n + 1) (Quick.Behind.ppu_dot gb) := by
  have core : (DmaPpu.dot gb.ppu).ppu.toCore = r := by
    have : (DmaPpu.dot gb.ppu).ppu = (Ppu.dot gb.ppu.ppu gb.ppu.video).1 := rfl
    rw [this, Ppu.dot_toCore]; exact er
  have a := after_dot_still { gb with ppu := DmaPpu.dot gb.ppu } ie
    (by show (DmaPpu.dot gb.ppu).ppu.toCore.vblank_edge = false; rw [core]; exact rvb)
    (by
      show (DmaPpu.dot gb.ppu).ppu.toCore.irq = 0 ∨ (ie &&& 2 = 0 ∧ (DmaPpu.dot gb.ppu).ppu.toCore.irq = 2 ∧
        (DmaPpu.dot gb.ppu).ppu.toCore.irq_time ≤ (DmaPpu.dot gb.ppu).ppu.toCore.cc)
      rw [core]; exact rirq)
    (by
      intro h
      show (DmaPpu.dot gb.ppu).ppu.toCore.cc < gb.ppu_irq_due
      have h0 : gb0.ppu_irq_hold ≠ 0 := by rw [← s.hold]; exact h
      rw [core, s.due, UInt64.lt_iff_toNat_lt, rcc]; exact held h0)
  obtain ⟨p, hold, due, frames, iflag⟩ := a
  have pc : (Quick.Behind.ppu_dot gb).ppu.ppu.toCore = { r with irq := 0, irq_time := DISABLED } := by
    have := congrArg Ppu.toCore p
    rw [show (Quick.Behind.ppu_dot gb).ppu.ppu.toCore =
      (Quick.Behind.after_dot { gb with ppu := DmaPpu.dot gb.ppu }).ppu.ppu.toCore from rfl, this]
    show ({ (DmaPpu.dot gb.ppu).ppu.toCore with irq := 0, irq_time := DISABLED } : Core) = _
    rw [core]
  refine ⟨congrArg Core.irq pc, (congrArg Core.lcdc pc).trans rl, (congrArg Core.ds pc).trans rd,
    (congrArg (fun c : Core => c.cc.toNat) pc).trans rcc,
    fun h => (congrArg (fun c : Core => c.off_cycles.toNat) pc).trans (roff h),
    ev r (Quick.Behind.ppu_dot gb).ppu.ppu.toCore (by rw [pc]) rsched, hold.trans s.hold, due.trans s.due, frames.trans s.frames,
    iflag.trans s.iflag⟩

/-- LCD on: `n < d` more dots, the schedule condition holding up to `cc + step * d`. -/
theorem quiet_on (gb : Gb Unit A) (ie : UInt8) (d : Nat) (S : Core → Prop) (allow : Prop)
    (al : allow → ie &&& 2 = 0) (on : (gb.ppu.ppu.lcdc &&& 0x80 == 0) = false)
    (irq0 : gb.ppu.ppu.irq = 0) (s0 : S gb.ppu.ppu.toCore)
    (ev : ∀ p q : Core, q.ev = p.ev → S p → S q)
    (bound : gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d < 2 ^ 64 - 1)
    (W : ∀ c : UInt64, c.toNat ≤ gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d →
      Watch S allow c)
    (held : gb.ppu_irq_hold ≠ 0 →
      gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d < gb.ppu_irq_due.toNat) :
    Still gb ie S d (Quick.Behind.iter Quick.Behind.ppu_dot d gb) := by
  refine iter_still gb ie S d (fun n g hn s => ?_) d 0 gb (by omega)
    ⟨irq0, rfl, rfl, by simp, fun _ => by simp, s0, rfl, rfl, rfl, rfl⟩
  have le : (if gb.ppu.ppu.ds then 2 else 1) * (n + 1) ≤ (if gb.ppu.ppu.ds then 2 else 1) * d :=
    Nat.mul_le_mul_left _ hn
  have stepN : (if g.ppu.ppu.ds then (2 : UInt64) else 1).toNat = (if gb.ppu.ppu.ds then 2 else 1) := by
    rw [s.ds]; cases gb.ppu.ppu.ds <;> rfl
  have cN : (g.ppu.ppu.cc + (if g.ppu.ppu.ds then 2 else 1)).toNat =
      gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * (n + 1) := by
    rw [UInt64.toNat_add, stepN, s.cc, Nat.mul_succ]
    rw [Nat.mul_succ] at le
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have cD : g.ppu.ppu.cc + (if g.ppu.ppu.ds then 2 else 1) < DISABLED := by
    have e : DISABLED.toNat = 2 ^ 64 - 1 := by unfold DISABLED; rfl
    rw [UInt64.lt_iff_toNat_lt, cN, e]; omega
  have on' : (g.ppu.ppu.toCore.lcdc &&& 0x80 == 0) = false := by
    show (g.ppu.ppu.lcdc &&& 0x80 == 0) = false
    rw [s.lcdc]; exact on
  have i := dot_core_inv (W _ (by rw [cN]; omega)) cD g.ppu.ppu.toCore g.ppu.video on' rfl s.irq s.sched
  refine still_step gb g ie S n s ev (fun h => by have := held h; omega) _ rfl
    (by rw [i.cc]; exact cN) (i.lcdc.trans s.lcdc) (i.ds.trans s.ds) i.vb ?_ i.sched
    (fun h => by rw [on] at h; exact absurd h (by decide))
  rcases i.irq with z | ⟨a, two, t⟩
  · exact Or.inl z
  · exact Or.inr ⟨al a, two, by rw [i.cc]; exact t⟩

/-- LCD off: `d` dots before the frame's end. -/
theorem quiet_off (gb : Gb Unit A) (ie : UInt8) (d : Nat)
    (off : (gb.ppu.ppu.lcdc &&& 0x80 == 0) = true) (irq0 : gb.ppu.ppu.irq = 0)
    (bound : gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d < 2 ^ 64)
    (frame : gb.ppu.ppu.off_cycles.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d <
      (if gb.ppu.ppu.ds then 140448 else 70224))
    (held : gb.ppu_irq_hold ≠ 0 →
      gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d < gb.ppu_irq_due.toNat) :
    Still gb ie (fun _ => True) d (Quick.Behind.iter Quick.Behind.ppu_dot d gb) := by
  refine iter_still gb ie _ d (fun n g hn s => ?_) d 0 gb (by omega)
    ⟨irq0, rfl, rfl, by simp, fun _ => by simp, trivial, rfl, rfl, rfl, rfl⟩
  have le : (if gb.ppu.ppu.ds then 2 else 1) * (n + 1) ≤ (if gb.ppu.ppu.ds then 2 else 1) * d :=
    Nat.mul_le_mul_left _ hn
  have stepN : (if g.ppu.ppu.ds then (2 : UInt64) else 1).toNat = (if gb.ppu.ppu.ds then 2 else 1) := by
    rw [s.ds]; cases gb.ppu.ppu.ds <;> rfl
  have small : (if gb.ppu.ppu.ds then 140448 else 70224) ≤ 140448 := by split <;> omega
  have cN : (g.ppu.ppu.cc + (if g.ppu.ppu.ds then 2 else 1)).toNat =
      gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * (n + 1) := by
    rw [UInt64.toNat_add, stepN, s.cc, Nat.mul_succ]
    rw [Nat.mul_succ] at le
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have oN : (g.ppu.ppu.off_cycles + (if g.ppu.ppu.ds then 2 else 1)).toNat =
      gb.ppu.ppu.off_cycles.toNat + (if gb.ppu.ppu.ds then 2 else 1) * (n + 1) := by
    rw [UInt64.toNat_add, stepN, s.off off, Nat.mul_succ]
    rw [Nat.mul_succ] at le
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have off' : (g.ppu.ppu.toCore.lcdc &&& 0x80 == 0) = true := by
    show (g.ppu.ppu.lcdc &&& 0x80 == 0) = true
    rw [s.lcdc]; exact off
  have nf : ¬ g.ppu.ppu.toCore.off_cycles + (if g.ppu.ppu.toCore.ds then 2 else 1) ≥
      (if g.ppu.ppu.toCore.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) := by
    show ¬ g.ppu.ppu.off_cycles + (if g.ppu.ppu.ds then 2 else 1) ≥
      (if g.ppu.ppu.ds then FRAME_CYCLES * 2 else FRAME_CYCLES)
    have fN : (if g.ppu.ppu.ds then FRAME_CYCLES * 2 else FRAME_CYCLES).toNat =
        (if gb.ppu.ppu.ds then 140448 else 70224) := by
      rw [s.ds]; cases gb.ppu.ppu.ds <;> rfl
    rw [ge_iff_le, UInt64.le_iff_toNat_le, fN, oN]
    omega
  have e := dot_core_off g.ppu.ppu.toCore g.ppu.video off' nf
  refine still_step gb g ie _ n s (fun _ _ _ h => h) (fun h => by have := held h; omega) _ e
    cN s.lcdc s.ds rfl (Or.inl s.irq) trivial (fun _ => oN)

theorem take_ev_le (u : Unit) (e : UInt64) (i : Nat) :
    (Quick.Behind.take_ev u e i).toNat ≤ e.toNat ∧ (Quick.Behind.take_ev u e i).toNat ≤ (u.ppu.evAt i).toNat := by
  show (_root_.ite (u.ppu.evAt i < e) (u.ppu.evAt i) e).toNat ≤ e.toNat ∧
    (_root_.ite (u.ppu.evAt i < e) (u.ppu.evAt i) e).toNat ≤ (u.ppu.evAt i).toNat
  split <;> rename_i h <;> rw [UInt64.lt_iff_toNat_lt] at h
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

attribute [local irreducible] Quick.Behind.take_ev in
theorem stat_event_le (u : Unit) (start : UInt64) :
    (Quick.Behind.stat_event u start).toNat ≤ start.toNat ∧
    (Quick.Behind.stat_event u start).toNat ≤ (u.ppu.evAt 0).toNat ∧
    (Quick.Behind.stat_event u start).toNat ≤ (u.ppu.evAt 2).toNat ∧
    (Quick.Behind.stat_event u start).toNat ≤ (u.ppu.evAt 3).toNat ∧
    (Quick.Behind.stat_event u start).toNat ≤ (u.ppu.evAt 6).toNat ∧
    (Quick.Behind.stat_event u start).toNat ≤ (u.ppu.evAt 7).toNat ∧
    (Quick.Behind.stat_event u start).toNat ≤ (u.ppu.evAt 5).toNat ∧
      (u.ppu.evAt 7 ≠ DISABLED ∨ u.ppu.evAt 5 ≠ DISABLED →
        (Quick.Behind.stat_event u start).toNat ≤ (u.ppu.evAt 1).toNat ∧
        (Quick.Behind.stat_event u start).toNat ≤ (u.ppu.evAt 4).toNat) := by
  have a1 := take_ev_le u start 0
  have a2 := take_ev_le u (Quick.Behind.take_ev u start 0) 2
  have a3 := take_ev_le u (Quick.Behind.take_ev u (Quick.Behind.take_ev u start 0) 2) 3
  have a4 := take_ev_le u (Quick.Behind.take_ev u (Quick.Behind.take_ev u (Quick.Behind.take_ev u start 0) 2) 3) 6
  have a5 := take_ev_le u (Quick.Behind.take_ev u (Quick.Behind.take_ev u
    (Quick.Behind.take_ev u (Quick.Behind.take_ev u start 0) 2) 3) 6) 7
  have a6 := take_ev_le u (Quick.Behind.take_ev u (Quick.Behind.take_ev u (Quick.Behind.take_ev u
    (Quick.Behind.take_ev u (Quick.Behind.take_ev u start 0) 2) 3) 6) 7) 5
  generalize hx : Quick.Behind.take_ev u (Quick.Behind.take_ev u (Quick.Behind.take_ev u (Quick.Behind.take_ev u
    (Quick.Behind.take_ev u (Quick.Behind.take_ev u start 0) 2) 3) 6) 7) 5 = x at a6
  have b1 := take_ev_le u x 4
  have b2 := take_ev_le u (Quick.Behind.take_ev u x 4) 1
  have e : Quick.Behind.stat_event u start =
      (_root_.ite ((u.ppu.evAt 7 != Quick.Behind.DISABLED || u.ppu.evAt 5 != Quick.Behind.DISABLED) = true)
        (Quick.Behind.take_ev u (Quick.Behind.take_ev u x 4) 1) x) := by
    rw [← hx]; rfl
  rw [e]
  split
  · refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun _ => ⟨by omega, by omega⟩⟩
  · rename_i h
    refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, fun c => ?_⟩
    simp only [Bool.or_eq_true, bne_iff_ne] at h
    exact absurd c h

/-- From `d < k`, `k` the dot `next_ppu_dot` names: the clock stays before the event. -/
theorem before_event (ev cc step : UInt64) (d : Nat) (hd : 0 < d) (hs : step = 1 ∨ step = 2)
    (hne : ev ≠ DISABLED)
    (h : d < (_root_.ite (ev ≤ cc) (1 : UInt64) ((ev - cc + step - 1) / step)).toNat) :
    cc.toNat + step.toNat * d < ev.toNat := by
  have e : DISABLED.toNat = 2 ^ 64 - 1 := by unfold DISABLED; rfl
  have h1 : ev.toNat ≠ 2 ^ 64 - 1 := fun x => hne (UInt64.toNat_inj.mp (by rw [x, e]))
  have hev := ev.toNat_lt
  split at h
  · have : (1 : UInt64).toNat = 1 := rfl
    omega
  · rename_i c
    rw [UInt64.le_iff_toNat_le] at c
    have sN : step.toNat = 1 ∨ step.toNat = 2 := by
      rcases hs with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have num : (ev - cc + step - 1).toNat = ev.toNat - cc.toNat + step.toNat - 1 := by
      have s1 : (ev - cc).toNat = ev.toNat - cc.toNat :=
        UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
      have one : (1 : UInt64).toNat = 1 := rfl
      rw [UInt64.toNat_sub, UInt64.toNat_add, s1, one]
      omega
    rw [UInt64.toNat_div, num] at h
    rcases sN with s | s <;> rw [s] at h ⊢ <;> omega

/-- Before the dot `next_ppu_dot` names, no dot sets a bit of IF that `ie` enables, no frame ends,
and the held PPU request does not change. -/
theorem quiet_dots (gb : Gb Unit A) (ie : UInt8) (d : Nat) (good : QuietGood gb)
    (hk : ∀ k, Quick.Behind.next_ppu_dot gb ie = some k → d < k.toNat) :
    (Quick.Behind.iter Quick.Behind.ppu_dot d gb).iflag &&& ie = gb.iflag &&& ie ∧
      (Quick.Behind.iter Quick.Behind.ppu_dot d gb).counters.frames = gb.counters.frames ∧
      (Quick.Behind.iter Quick.Behind.ppu_dot d gb).ppu_irq_hold = gb.ppu_irq_hold := by
  cases Nat.eq_zero_or_pos d with
  | inl h => subst h; exact ⟨rfl, rfl, rfl⟩
  | inr hd =>
  have D : Quick.Behind.DISABLED = DISABLED := rfl
  have Dn : DISABLED.toNat = 2 ^ 64 - 1 := by unfold DISABLED; rfl
  have irq0 : gb.ppu.ppu.irq = 0 := by
    apply Decidable.byContradiction
    intro c
    have c' : (Quick.Behind.QuickPpu.irq gb.ppu != 0) = true := by
      show (gb.ppu.ppu.irq != 0) = true
      exact bne_iff_ne.mpr c
    have := hk 1 (by unfold Quick.Behind.next_ppu_dot; rw [if_pos c'])
    have : (1 : UInt64).toNat = 1 := rfl
    omega
  have finish : ∀ S, Still gb ie S d (Quick.Behind.iter Quick.Behind.ppu_dot d gb) →
      (Quick.Behind.iter Quick.Behind.ppu_dot d gb).iflag &&& ie = gb.iflag &&& ie ∧
        (Quick.Behind.iter Quick.Behind.ppu_dot d gb).counters.frames = gb.counters.frames ∧
        (Quick.Behind.iter Quick.Behind.ppu_dot d gb).ppu_irq_hold = gb.ppu_irq_hold :=
    fun _ s => ⟨s.iflag, s.frames, s.hold⟩
  -- the event waited for, without the held request
  generalize he0 : (_root_.ite ((gb.ppu.ppu.lcdc &&& 0x80 == 0) = true)
      (gb.ppu.ppu.cc + (_root_.ite ((if gb.ppu.ppu.ds then Quick.Behind.FRAME_CYCLES * 2
          else Quick.Behind.FRAME_CYCLES) ≤ gb.ppu.ppu.off_cycles) (0 : UInt64)
        ((if gb.ppu.ppu.ds then Quick.Behind.FRAME_CYCLES * 2 else Quick.Behind.FRAME_CYCLES)
          - gb.ppu.ppu.off_cycles)))
      (_root_.ite ((ie &&& 0x02 != 0) = true) (Quick.Behind.stat_event gb.ppu (gb.ppu.ppu.evAt 2))
        (gb.ppu.ppu.evAt 2))) = e0
  have he : Quick.Behind.next_ppu_ev gb ie =
      _root_.ite ((gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < e0)) = true) gb.ppu_irq_due e0 := by
    rw [← he0]; rfl
  generalize hE : Quick.Behind.next_ppu_ev gb ie = E at he
  have E0 : E.toNat ≤ e0.toNat ∧ (gb.ppu_irq_hold ≠ 0 → E.toNat ≤ gb.ppu_irq_due.toNat) := by
    rw [he]
    split
    · rename_i c
      simp only [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at c
      exact ⟨by omega, fun _ => by omega⟩
    · rename_i c
      refine ⟨Nat.le_refl _, fun h => ?_⟩
      simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at c
      have : ¬ gb.ppu_irq_due.toNat < e0.toNat := fun x => c ⟨h, x⟩
      omega
  have e0D : e0.toNat < 2 ^ 64 - 1 := by
    have ccs := good.cc
    rw [← he0]
    split
    · have small : ∀ ds : Bool, (if ds then Quick.Behind.FRAME_CYCLES * 2
          else Quick.Behind.FRAME_CYCLES).toNat ≤ 140448 := by
        intro ds; cases ds <;> decide
      have key : ∀ F : UInt64, F.toNat ≤ 140448 →
          (gb.ppu.ppu.cc + (if F ≤ gb.ppu.ppu.off_cycles then 0 else F - gb.ppu.ppu.off_cycles)).toNat
            < 2 ^ 64 - 1 := by
        intro F sm
        rw [UInt64.toNat_add]
        by_cases c : F ≤ gb.ppu.ppu.off_cycles
        · rw [if_pos c]
          have : (0 : UInt64).toNat = 0 := rfl
          omega
        · rw [if_neg c]
          rw [UInt64.le_iff_toNat_le] at c
          rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)]
          omega
      exact key _ (small gb.ppu.ppu.ds)
    · rename_i on
      have m1 : gb.ppu.ppu.evAt 2 ≠ DISABLED := good.m1 (by simpa using on)
      have : (gb.ppu.ppu.evAt 2).toNat < 2 ^ 64 - 1 := by
        have := (gb.ppu.ppu.evAt 2).toNat_lt
        have : (gb.ppu.ppu.evAt 2).toNat ≠ 2 ^ 64 - 1 := fun x => m1 (UInt64.toNat_inj.mp (by rw [x, Dn]))
        omega
      split
      · have := (stat_event_le gb.ppu (gb.ppu.ppu.evAt 2)).1
        omega
      · exact this
  have ED : E ≠ DISABLED := by
    intro x
    have := E0.1
    rw [x, Dn] at this
    omega
  -- the clock stays before the event for `d` dots
  have early : gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d < E.toNat := by
    have stepN : (if gb.ppu.ppu.ds then (2 : UInt64) else 1).toNat = (if gb.ppu.ppu.ds then 2 else 1) := by
      cases gb.ppu.ppu.ds <;> rfl
    have k : Quick.Behind.next_ppu_dot gb ie = some (_root_.ite (E ≤ gb.ppu.ppu.cc) 1
        ((E - gb.ppu.ppu.cc + (if gb.ppu.ppu.ds then 2 else 1) - 1) / (if gb.ppu.ppu.ds then 2 else 1))) := by
      have c' : ¬ (Quick.Behind.QuickPpu.irq gb.ppu != 0) = true := by
        show ¬ (gb.ppu.ppu.irq != 0) = true
        rw [irq0]; decide
      have ne : (E != Quick.Behind.DISABLED) = true := by rw [D]; exact bne_iff_ne.mpr ED
      unfold Quick.Behind.next_ppu_dot
      rw [if_neg c', hE]
      simp only [ne, if_true]
      rfl
    have := before_event E gb.ppu.ppu.cc (if gb.ppu.ppu.ds then 2 else 1) d hd
      (by cases gb.ppu.ppu.ds <;> simp) ED (hk _ k)
    rwa [stepN] at this
  have held : gb.ppu_irq_hold ≠ 0 →
      gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d < gb.ppu_irq_due.toNat :=
    fun h => Nat.lt_of_lt_of_le early (E0.2 h)
  have early0 : gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d < e0.toNat :=
    Nat.lt_of_lt_of_le early E0.1
  cases lcd : (gb.ppu.ppu.lcdc &&& 0x80 == 0)
  case true =>
    rw [if_pos lcd] at he0
    have pos : 0 < (if gb.ppu.ppu.ds then 2 else 1) * d := Nat.mul_pos (by split <;> omega) hd
    have ccs := good.cc
    have key : ∀ F : UInt64, F.toNat ≤ 140448 →
        gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d <
          (gb.ppu.ppu.cc + (if F ≤ gb.ppu.ppu.off_cycles then 0 else F - gb.ppu.ppu.off_cycles)).toNat →
        gb.ppu.ppu.off_cycles.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d < F.toNat := by
      intro F sm h
      rw [UInt64.toNat_add] at h
      by_cases c : F ≤ gb.ppu.ppu.off_cycles
      · rw [if_pos c] at h
        have : (0 : UInt64).toNat = 0 := rfl
        omega
      · rw [if_neg c] at h
        rw [UInt64.le_iff_toNat_le] at c
        rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)] at h
        omega
    have fr : (if gb.ppu.ppu.ds then Quick.Behind.FRAME_CYCLES * 2 else Quick.Behind.FRAME_CYCLES).toNat =
        (if gb.ppu.ppu.ds then 140448 else 70224) := by
      cases gb.ppu.ppu.ds <;> rfl
    have frame : gb.ppu.ppu.off_cycles.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d <
        (if gb.ppu.ppu.ds then 140448 else 70224) := by
      rw [← fr]
      refine key _ ?_ (by rw [he0]; exact early0)
      rw [fr]; split <;> omega
    exact finish _ (quiet_off gb ie d lcd irq0 (by omega) frame held)
  case false =>
    rw [if_neg (by rw [lcd]; decide)] at he0
    have bound : gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d < 2 ^ 64 - 1 := by omega
    have evc : ∀ (p q : Core), q.ev = p.ev → ∀ j, q.evAt j = p.evAt j := fun p q h j => by
      unfold Core.evAt; rw [h]
    have silent : ∀ (p : Core) (i : Nat) (t : UInt64), i = 1 ∨ i = 4 → (Lcd.mem_event p i t).irq = p.irq := by
      intro p i t h
      rcases h with rfl | rfl
      · exact (silent_event p EV_ONESHOT_UPDATEWY2 t (Or.inr (Or.inr rfl))).1
      · exact (silent_event p EV_SPRITEMAP t (Or.inl rfl)).1
    by_cases st : (ie &&& 0x02 != 0) = true
    · rw [if_pos st] at he0
      have le := stat_event_le gb.ppu (gb.ppu.ppu.evAt 2)
      rw [he0] at le
      obtain ⟨_, l0, l2, l3, l6, l7, l5, l14⟩ := le
      by_cases sch : gb.ppu.ppu.evAt 7 ≠ DISABLED ∨ gb.ppu.ppu.evAt 5 ≠ DISABLED
      · -- every event is waited for
        obtain ⟨l1, l4⟩ := l14 sch
        refine finish _ (quiet_on gb ie d
          (fun r => ∀ j, j < 8 → gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d < (r.evAt j).toNat)
          False (fun f => f.elim) lcd irq0 ?_ (fun p q h s j hj => by rw [evc p q h]; exact s j hj)
          bound (fun c hc => ?_) held)
        · intro j hj
          show _ < (gb.ppu.ppu.evAt j).toNat
          have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
        · refine ⟨fun p q h s j hj => by rw [evc p q h]; exact s j hj, fun p i t s hi le => ?_⟩
          have := s i hi
          rw [UInt64.le_iff_toNat_le] at le
          exact absurd le (by omega)
      · -- the sprite map and WY2 events may run; they are silent
        have d7 : gb.ppu.ppu.evAt 7 = DISABLED :=
          Decidable.byContradiction fun x => sch (Or.inl x)
        have d5 : gb.ppu.ppu.evAt 5 = DISABLED :=
          Decidable.byContradiction fun x => sch (Or.inr x)
        refine finish _ (quiet_on gb ie d
          (fun r => (∀ j, j = 0 ∨ j = 2 ∨ j = 3 ∨ j = 6 →
              gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d < (r.evAt j).toNat) ∧
            r.evAt 5 = DISABLED ∧ r.evAt 7 = DISABLED)
          False (fun f => f.elim) lcd irq0 ?_
          (fun p q h s => ⟨fun j hj => by rw [evc p q h]; exact s.1 j hj, by rw [evc p q h]; exact s.2.1,
            by rw [evc p q h]; exact s.2.2⟩)
          bound (fun c hc => ?_) held)
        · refine ⟨fun j hj => ?_, d5, d7⟩
          show _ < (gb.ppu.ppu.evAt j).toNat
          rcases hj with rfl | rfl | rfl | rfl <;> omega
        · refine ⟨fun p q h s => ⟨fun j hj => by rw [evc p q h]; exact s.1 j hj,
            by rw [evc p q h]; exact s.2.1, by rw [evc p q h]; exact s.2.2⟩, fun p i t s hi le => ?_⟩
          rw [UInt64.le_iff_toNat_le] at le
          have i14 : i = 1 ∨ i = 4 := by
            have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
            rcases this with rfl | h | rfl | rfl | h | rfl | rfl | rfl
            · have := s.1 0 (Or.inl rfl); omega
            · exact Or.inl h
            · have := s.1 2 (Or.inr (Or.inl rfl)); omega
            · have := s.1 3 (Or.inr (Or.inr (Or.inl rfl))); omega
            · exact Or.inr h
            · rw [s.2.1, Dn] at le; omega
            · have := s.1 6 (Or.inr (Or.inr (Or.inr rfl))); omega
            · rw [s.2.2, Dn] at le; omega
          refine ⟨by omega, fun k => ⟨fun j hj => ?_, k.hdma (by omega) s.2.1, k.m0 (by omega) s.2.2⟩,
            Or.inr (silent p i t i14)⟩
          rw [k.ev j (by omega) (by omega) (by omega)]
          exact s.1 j hj
    · rw [if_neg st] at he0
      have no : ie &&& 2 = 0 := by simpa using st
      refine finish _ (quiet_on gb ie d
        (fun r => gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * d < (r.evAt 2).toNat)
        True (fun _ => no) lcd irq0
        (by show _ < (gb.ppu.ppu.evAt 2).toNat; rw [he0]; exact early0)
        (fun p q h s => by show _ < (q.evAt 2).toNat; rw [evc p q h]; exact s) bound (fun c hc => ?_) held)
      refine ⟨fun p q h s => by show _ < (q.evAt 2).toNat; rw [evc p q h]; exact s, fun p i t s hi le => ?_⟩
      rw [UInt64.le_iff_toNat_le] at le
      have i2 : i ≠ 2 := fun x => by subst x; omega
      refine ⟨i2, fun k => ?_, Or.inl trivial⟩
      rw [k.ev 2 (Ne.symm i2) (by decide) (by decide)]
      exact s

/-- The part of `QuietGood` that dots keep: with the LCD on, the mode 1 event is scheduled. -/
def QuietM1 (gb : Gb Unit A) : Prop :=
  (gb.ppu.ppu.lcdc &&& 0x80 == 0) = false → gb.ppu.ppu.evAt EV_M1IRQ ≠ DISABLED

/-- **`QuietPpu`** for the concrete PPU (the clock room gives `QuietGood.cc`). -/
theorem quiet_ppu : Quick.Behind.QuietPpu (P := Unit) (A := A) QuietM1 :=
  fun gb ie d m1 room hk =>
    have r' : gb.ppu.ppu.cc.toNat + 2 * d < 2 ^ 63 := Nat.lt_of_lt_of_le room (show 2 ^ 60 ≤ 2 ^ 63 from Nat.pow_le_pow_right (by decide) (by decide))
    let r := quiet_dots gb ie d { cc := by omega, m1 := m1 } hk
    ⟨r.1, r.2.1⟩

/-- The held-request form: before the dot `next_ppu_dot` names, no dot changes `ppu_irq_hold`. -/
theorem quiet_hold (gb : Gb Unit A) (ie : UInt8) (d : Nat) (good : QuietGood gb)
    (hk : ∀ k, Quick.Behind.next_ppu_dot gb ie = some k → d < k.toNat) :
    (Quick.Behind.iter Quick.Behind.ppu_dot d gb).ppu_irq_hold = gb.ppu_irq_hold :=
  (quiet_dots gb ie d good hk).2.2

end Ratboy.Ppu
