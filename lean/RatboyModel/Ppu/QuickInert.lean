/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.QuickBulk
/-! # Dots before the next PPU event are inert for the console

Before the dot at which quick takes the next PPU event, a dot runs no timed event (only LY
increments): it raises no interrupt and starts no frame, so the console's part of the dot
(`after_dot`) does nothing and `iter ppu_dot j` is `j` dots of the PPU alone. -/

namespace Ratboy.Ppu

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick Ratboy.Quick.Behind Ratboy.Quick.Lib

/-- No interrupt pending, no frame edge, and every timed event after `c`. -/
structure Calm (c : UInt64) (p : Core) : Prop where
  irq : p.irq = 0
  irqt : p.irq_time = DISABLED
  vb : p.vblank_edge = false
  ev : ∀ i, i < NUM_EVENTS → c < p.evAt i

theorem Calm.of_view {c : UInt64} {p q : Core} (h : Calm c p) (hv : q.lcdView = p.lcdView) : Calm c q := by
  have e : q.ev = p.ev := congrArg LcdView.ev hv
  refine ⟨(congrArg LcdView.irq hv).trans h.irq, (congrArg LcdView.irq_time hv).trans h.irqt,
    (congrArg LcdView.vblank_edge hv).trans h.vb, fun i hi => ?_⟩
  unfold Core.evAt; rw [e]; exact h.ev i hi

section Loop
attribute [local irreducible] Render.update Lcd.mem_event Predict.predicted_next_xpos_time Sprites.do_event

/-- The event loop up to `c` with every timed event after `C ≥ c` runs only LY increments. -/
theorem update_loop_calm (c C : UInt64) (hcC : c ≤ C) : ∀ (fuel : Nat) (p : Core), Calm C p →
    Calm C (Lcd.update_loop fuel p c) := by
  intro fuel
  induction fuel with
  | zero => intro p h; exact h
  | succ fuel ih =>
    intro p h
    unfold Lcd.update_loop
    have hv := next_mem_event_val p
    have hgt : C < (Lcd.next_mem_event p).1 := by
      rcases hv with ⟨h1, _⟩ | ⟨h1, h2⟩
      · rw [h1]
        have := h.ev 0 (by decide)
        exact UInt64.lt_of_lt_of_le this (le_disabled _)
      · rw [h1]; exact h.ev _ h2
    generalize Lcd.next_mem_event p = me at hgt ⊢
    dsimp only
    by_cases hly : p.ev_ly ≤ me.1
    · simp only [hly, if_true, decide_true]
      split
      · exact h
      · apply ih
        have hr := h.of_view (Render.update_lcdView p p.ev_ly)
        exact ⟨hr.irq, hr.irqt, hr.vb, hr.ev⟩
    · simp only [hly, if_false, decide_false, Bool.false_eq_true]
      rw [if_pos (UInt64.lt_of_le_of_lt hcC hgt)]
      exact h

theorem update_calm (p : Core) (c C : UInt64) (hcC : c ≤ C) (h : Calm C p) : Calm C (Lcd.update p c) := by
  unfold Lcd.update
  split
  · exact h
  · exact (update_loop_calm c C hcC 10000 p h).of_view (Render.update_lcdView _ c)

end Loop

attribute [local irreducible] Ppu.refresh_ev_next_go in
theorem Calm.refresh {c : UInt64} {x : Core} (h : Calm c x) : Calm c (Ppu.refresh_ev_next x) := by
  have e1 : (Ppu.refresh_ev_next x).ev = x.ev := refresh_ev x
  have e2 : (Ppu.refresh_ev_next x).irq = x.irq := by unfold Ppu.refresh_ev_next; rfl
  have e3 : (Ppu.refresh_ev_next x).irq_time = x.irq_time := by unfold Ppu.refresh_ev_next; rfl
  have e4 : (Ppu.refresh_ev_next x).vblank_edge = x.vblank_edge := by unfold Ppu.refresh_ev_next; rfl
  refine ⟨e2.trans h.irq, e3.trans h.irqt, e4.trans h.vb, fun i hi => ?_⟩
  unfold Core.evAt; rw [e1]; exact h.ev i hi

attribute [local irreducible] Lcd.update Ppu.flush Ppu.refresh_ev_next in
/-- **A dot with the LCD on and no timed event due by its end is calm.** -/
theorem dot_core_calm (p : Core) (v : Video) (lcd : (p.lcdc &&& 0x80 == 0) = false) (C : UInt64)
    (hC : p.cc + (if p.ds then 2 else 1) ≤ C) (h : Calm C { p with vblank_edge := false }) :
    Calm C (Ppu.dot_core p v).1 := by
  unfold Ppu.dot_core
  dsimp only
  generalize hst : (if p.ds then (2 : UInt64) else 1) = st at hC ⊢
  rw [if_neg (by simpa only [Bool.not_eq_true] using lcd)]
  generalize hc : p.cc + st = c at hC ⊢
  have hq : Calm C ({ p with hblank_edge := false, vblank_edge := false, cc := c } : Core) :=
    ⟨h.irq, h.irqt, rfl, h.ev⟩
  refine Calm.of_view ?_ (flush_view _ v)
  split
  · exact hq.of_view (Render.update_lcdView _ c)
  · have u := update_calm _ c C hC hq
    exact u.refresh

/-! ## The console's part of a calm dot -/

theorem irq_lines_calm (w : Ppu) (h : w.irq = 0) (ht : w.irq_time = DISABLED) :
    Ppu.irq_lines w = (w, 0) := by
  obtain ⟨c, r, f⟩ := w
  change c.irq = 0 at h
  change c.irq_time = DISABLED at ht
  show ((⟨{ c with irq := 0, irq_time := DISABLED }, r, f⟩ : Ppu), c.irq) = (⟨c, r, f⟩, 0)
  rw [← h, ← ht]

variable {A : Type} [QuickApu A]

/-- A dot that raises nothing, starts no frame and is before the held request's due time does
nothing outside the PPU. -/
theorem ppu_dot_calm (g : Gb Unit A) (hirq : (DmaPpu.dot g.ppu).ppu.irq = 0)
    (ht : (DmaPpu.dot g.ppu).ppu.irq_time = DISABLED) (hvb : (DmaPpu.dot g.ppu).ppu.vblank_edge = false)
    (hold : g.ppu_irq_hold = 0 ∨ (DmaPpu.dot g.ppu).ppu.cc < g.ppu_irq_due) :
    ppu_dot g = { g with ppu := DmaPpu.dot g.ppu } := by
  unfold ppu_dot after_dot take_ppu_irqs
  dsimp only
  rw [irq_lines_calm _ hirq ht]
  have z : ((0 : UInt8) &&& 0x03 != 0) = false := rfl
  rw [z]
  simp only [Bool.false_eq_true, if_false]
  have hh : (g.ppu_irq_hold != 0 && decide (DmaPpu.cc (DmaPpu.dot g.ppu) ≥ g.ppu_irq_due)) = false := by
    rcases hold with h0 | h1
    · rw [h0]; rfl
    · have : ¬ (DmaPpu.cc (DmaPpu.dot g.ppu) ≥ g.ppu_irq_due) := by
        intro c
        exact absurd h1 (UInt64.not_lt.mpr c)
      simp only [this, decide_false, Bool.and_false]
  rw [hh]
  simp only [Bool.false_eq_true, if_false]
  have hv : DmaPpu.vblank_started (DmaPpu.dot g.ppu) = false := hvb
  rw [hv]
  simp only [Bool.false_eq_true, if_false]

/-- The step of a dot, as a number. -/
theorem step_toNat (p : Core) : (if p.ds then (2 : UInt64) else 1).toNat = (if p.ds then 2 else 1) := by
  split <;> rfl

/-- **Inert dots, LCD on.** With no interrupt pending, every timed event after `C`, and the held
request (if any) due after the `j`-th dot, `j` console dots are `j` dots of the PPU. -/
theorem inert_on : ∀ (j : Nat) (gb : Gb Unit A) (C : UInt64),
    (gb.ppu.ppu.lcdc &&& 0x80 == 0) = false →
    gb.ppu.ppu.irq = 0 → gb.ppu.ppu.irq_time = DISABLED →
    (∀ i, i < NUM_EVENTS → C < gb.ppu.ppu.evAt i) →
    gb.ppu.ppu.cc.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) ≤ C.toNat →
    (gb.ppu_irq_hold = 0 ∨ gb.ppu.ppu.cc.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) < gb.ppu_irq_due.toNat) →
    iter ppu_dot j gb = withDots j gb := by
  intro j
  induction j with
  | zero => intro gb C _ _ _ _ _ _; rfl
  | succ k ih =>
    intro gb C lcd hi ht hev hC hold
    have hst := step_toNat gb.ppu.ppu.toCore
    have hs2 : (if gb.ppu.ppu.ds then 2 else 1) ≤ 2 := by split <;> omega
    have hs1 : 1 ≤ (if gb.ppu.ppu.ds then 2 else 1) := by split <;> omega
    have hCn := C.toNat_lt
    -- the first dot is calm
    have hle : gb.ppu.ppu.cc + (if gb.ppu.ppu.ds then 2 else 1) ≤ C := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, hst]
      rw [Nat.succ_mul] at hC
      omega
    have calm := dot_core_calm gb.ppu.ppu.toCore gb.ppu.video lcd C hle ⟨hi, ht, rfl, hev⟩
    obtain ⟨ecc, elcdc, eds0⟩ := dot_core_cc gb.ppu.ppu.toCore gb.ppu.video
    have hcc1 : (gb.ppu.ppu.cc + (if gb.ppu.ppu.ds then 2 else 1)).toNat =
        gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) := by
      rw [UInt64.toNat_add, hst]
      rw [Nat.succ_mul] at hC
      omega
    have ed : (DmaPpu.dot gb.ppu).ppu.toCore = (Ppu.dot_core gb.ppu.ppu.toCore gb.ppu.video).1 :=
      Ppu.dot_toCore gb.ppu.ppu gb.ppu.video
    have e1 : ppu_dot gb = { gb with ppu := DmaPpu.dot gb.ppu } := by
      apply ppu_dot_calm
      · show (DmaPpu.dot gb.ppu).ppu.toCore.irq = 0
        rw [ed]; exact calm.irq
      · show (DmaPpu.dot gb.ppu).ppu.toCore.irq_time = DISABLED
        rw [ed]; exact calm.irqt
      · show (DmaPpu.dot gb.ppu).ppu.toCore.vblank_edge = false
        rw [ed]; exact calm.vb
      · rcases hold with h0 | h1
        · exact Or.inl h0
        · right
          show (DmaPpu.dot gb.ppu).ppu.toCore.cc < gb.ppu_irq_due
          rw [ed, ecc, UInt64.lt_iff_toNat_lt, hcc1]
          rw [Nat.succ_mul] at h1
          omega
    show iter ppu_dot k (ppu_dot gb) = _
    rw [e1]
    have eds : (DmaPpu.dot gb.ppu).ppu.ds = gb.ppu.ppu.ds := by
      show (DmaPpu.dot gb.ppu).ppu.toCore.ds = _
      rw [ed]; exact eds0
    have ecc' : (DmaPpu.dot gb.ppu).ppu.cc.toNat = gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) := by
      show (DmaPpu.dot gb.ppu).ppu.toCore.cc.toNat = _
      rw [ed, ecc, hcc1]
    have elc : (DmaPpu.dot gb.ppu).ppu.lcdc = gb.ppu.ppu.lcdc := by
      show (DmaPpu.dot gb.ppu).ppu.toCore.lcdc = _
      rw [ed]; exact elcdc
    have r := ih { gb with ppu := DmaPpu.dot gb.ppu } C
      (by show ((DmaPpu.dot gb.ppu).ppu.lcdc &&& 0x80 == 0) = false; rw [elc]; exact lcd)
      (by show (DmaPpu.dot gb.ppu).ppu.toCore.irq = 0; rw [ed]; exact calm.irq)
      (by show (DmaPpu.dot gb.ppu).ppu.toCore.irq_time = DISABLED; rw [ed]; exact calm.irqt)
      (by intro i hi; show C < (DmaPpu.dot gb.ppu).ppu.toCore.evAt i; rw [ed]; exact calm.ev i hi)
      (by show (DmaPpu.dot gb.ppu).ppu.cc.toNat + k * (if (DmaPpu.dot gb.ppu).ppu.ds then 2 else 1) ≤ C.toNat
          rw [ecc', eds]; rw [Nat.succ_mul] at hC; omega)
      (by rcases hold with h0 | h1
          · exact Or.inl h0
          · right
            show (DmaPpu.dot gb.ppu).ppu.cc.toNat + k * (if (DmaPpu.dot gb.ppu).ppu.ds then 2 else 1) < gb.ppu_irq_due.toNat
            rw [ecc', eds]; rw [Nat.succ_mul] at h1; omega)
    rw [r]
    rfl

/-! ## What `dots_to_event` gives -/

theorem min_ev_le (u : Unit) : ∀ (n : Nat) (b : UInt64),
    (min_ev u n b).toNat ≤ b.toNat ∧ ∀ i, i < n → (min_ev u n b).toNat ≤ (u.ppu.evAt i).toNat := by
  intro n
  induction n with
  | zero => intro b; exact ⟨Nat.le_refl _, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro b
    obtain ⟨h1, h2⟩ := ih b
    show (if QuickPpu.ev u n < min_ev u n b then QuickPpu.ev u n else min_ev u n b).toNat ≤ b.toNat ∧
      ∀ i, i < n + 1 → (if QuickPpu.ev u n < min_ev u n b then QuickPpu.ev u n else min_ev u n b).toNat ≤
        (u.ppu.evAt i).toNat
    have e : QuickPpu.ev u n = u.ppu.evAt n := rfl
    rw [e]
    split
    · rename_i hlt
      rw [UInt64.lt_iff_toNat_lt] at hlt
      refine ⟨by omega, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · have := h2 i h; omega
      · subst h; exact Nat.le_refl _
    · rename_i hge
      rw [UInt64.lt_iff_toNat_lt] at hge
      refine ⟨h1, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h2 i h
      · rw [h]; omega

/-- **The window.** `j + 1 ≤ dots_to_event` with the LCD on: every timed event, and the held
request, is after the clock of the `j`-th dot. -/
theorem window_on (gb : Gb Unit A) (j : Nat) (lcd : (gb.ppu.ppu.lcdc &&& 0x80 == 0) = false)
    (hj : j + 1 ≤ dots_to_event gb) (hroom : gb.ppu.ppu.cc.toNat + 2 * (j + 1) < 2 ^ 63) (hj1 : 0 < j) :
    gb.ppu.ppu.irq = 0 ∧
    (∀ i, i < NUM_EVENTS → gb.ppu.ppu.cc.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) < (gb.ppu.ppu.evAt i).toNat) ∧
    (gb.ppu_irq_hold = 0 ∨
      gb.ppu.ppu.cc.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) < gb.ppu_irq_due.toNat) := by
  unfold dots_to_event at hj
  have hs2 : (if gb.ppu.ppu.ds then 2 else 1) ≤ 2 := by split <;> omega
  have hs1 : 1 ≤ (if gb.ppu.ppu.ds then 2 else 1) := by split <;> omega
  have hjs : j * (if gb.ppu.ppu.ds then 2 else 1) ≤ 2 * j := by split <;> omega
  by_cases hirq : QuickPpu.irq gb.ppu != 0
  · rw [if_pos hirq] at hj; omega
  rw [if_neg hirq] at hj
  have irq0 : gb.ppu.ppu.irq = 0 := by simpa only [bne_iff_ne, ne_eq, Decidable.not_not] using hirq
  refine ⟨irq0, ?_⟩
  dsimp only at hj
  have lcd' : (QuickPpu.lcdc gb.ppu &&& 0x80 == 0) = false := lcd
  rw [lcd'] at hj
  simp only [Bool.false_eq_true, if_false] at hj
  have hm := min_ev_le gb.ppu Quick.Behind.NUM_EVENTS Quick.Behind.DISABLED
  generalize min_ev gb.ppu Quick.Behind.NUM_EVENTS Quick.Behind.DISABLED = m at hm hj ⊢
  have hdn := dis_toNat
  have cc_eq : DmaPpu.cc gb.ppu = gb.ppu.ppu.cc := rfl
  have st : (if QuickPpu.ds gb.ppu = true then (2 : UInt64) else 1).toNat = (if gb.ppu.ppu.ds then 2 else 1) :=
    step_toNat gb.ppu.ppu.toCore
  generalize (if QuickPpu.ds gb.ppu = true then (2 : UInt64) else 1) = stp at st hj
  rw [cc_eq] at hj
  -- `best`: the held request if earlier, else `m`
  have key : ∀ best : UInt64, best.toNat ≤ m.toNat →
      (gb.ppu_irq_hold = 0 ∨ best.toNat ≤ gb.ppu_irq_due.toNat) →
      j + 1 ≤ (if best == DISABLED then DISABLED.toNat else if best ≤ gb.ppu.ppu.cc then 1
        else (best - gb.ppu.ppu.cc + stp - 1).toNat / stp.toNat) →
      (∀ i, i < NUM_EVENTS → gb.ppu.ppu.cc.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) < (gb.ppu.ppu.evAt i).toNat) ∧
      (gb.ppu_irq_hold = 0 ∨
        gb.ppu.ppu.cc.toNat + j * (if gb.ppu.ppu.ds then 2 else 1) < gb.ppu_irq_due.toNat) := by
    intro best hbm hbd hk
    have lt : gb.ppu.ppu.cc.toNat + j * stp.toNat < best.toNat ∨ best = DISABLED := by
      by_cases hb : best == DISABLED
      · right; exact beq_iff_eq.mp hb
      · rw [if_neg hb] at hk
        by_cases hle : best ≤ gb.ppu.ppu.cc
        · rw [if_pos hle] at hk; omega
        · rw [if_neg hle] at hk
          rw [UInt64.le_iff_toNat_le] at hle
          by_cases big : 2 ^ 63 ≤ best.toNat
          · left; rw [st]; omega
          have one : (1 : UInt64).toNat = 1 := rfl
          have hbl := best.toNat_lt
          have hsub : (best - gb.ppu.ppu.cc).toNat = best.toNat - gb.ppu.ppu.cc.toNat :=
            UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
          have hle1 : (1 : UInt64) ≤ best - gb.ppu.ppu.cc + stp := by
            rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, hsub, one]; omega
          have hadd : (best - gb.ppu.ppu.cc + stp - 1).toNat = best.toNat - gb.ppu.ppu.cc.toNat + stp.toNat - 1 := by
            rw [UInt64.toNat_sub_of_le _ _ hle1, UInt64.toNat_add, hsub, one]; omega
          rw [hadd] at hk
          have hd := (Nat.le_div_iff_mul_le (by omega)).mp hk
          rw [Nat.succ_mul] at hd
          left
          rw [st] at hd ⊢
          omega
    rw [st] at lt
    rcases lt with lt | lt
    · exact ⟨fun i hi => by have := hm.2 i hi; omega,
        by rcases hbd with h0 | h1
           · exact Or.inl h0
           · right; omega⟩
    · rw [lt, hdn] at hbm hbd
      refine ⟨fun i hi => by have := hm.2 i hi; have := hm.1; omega, ?_⟩
      rcases hbd with h0 | h1
      · exact Or.inl h0
      · right; omega
  refine key _ ?_ ?_ hj
  · by_cases hd : (gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < m)) = true
    · rw [if_pos hd]
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      have := UInt64.lt_iff_toNat_lt.mp hd.2
      omega
    · rw [if_neg hd]
      exact Nat.le_refl _
  · by_cases hd : (gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < m)) = true
    · rw [if_pos hd]; right; exact Nat.le_refl _
    · rw [if_neg hd]
      by_cases h0 : gb.ppu_irq_hold = 0
      · exact Or.inl h0
      · right
        have : (gb.ppu_irq_hold != 0) = true := bne_iff_ne.mpr h0
        simp only [this, Bool.true_and, decide_eq_true_eq] at hd
        have := UInt64.not_lt.mp hd
        rw [UInt64.le_iff_toNat_le] at this
        omega

end Ratboy.Ppu
