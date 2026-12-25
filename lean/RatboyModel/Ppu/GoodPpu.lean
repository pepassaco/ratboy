/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodDot
import RatboyModel.Ppu.GoodKeeps
import RatboyModel.Ppu.BulkKeeps
import RatboyModel.Ppu.FifoSplit
import RatboyModel.Ppu.GoodPush
/-! **`Good`**: the reachable-state invariant of the display unit that quick's laws assume. One part
holds unconditionally; the timing part is asserted only below the clock room `ROOM` (no invariant
kept by every dot can bound the clock). -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot Ratboy.Quick.Behind

/-- The part that holds at every clock. -/
structure GoodU (p : Ppu) : Prop where
  r717 : p.r717_pixels = false
  pend : p.pend_n = 0
  ly : p.ly.toNat < 154
  evly : (p.lcdc &&& 0x80 == 0) = false → EvLy p.toCore
  refreshed : Refreshed p.toCore
  bnd : RunBounds.Bnd p.toCore
  /-- with no interrupt line raised, no interrupt time is pending -/
  irq : p.irq = 0 → p.irq_time = DISABLED

/-- The part asserted below the clock room. -/
structure GoodC (p : Ppu) : Prop where
  tm : (p.lcdc &&& 0x80 == 0) = false → Tm p.toCore
  m1 : M1Near p.toCore
  pipe : ∀ n, p.cc.toNat + n * (FifoSplit.stepOf p).toNat < 2 ^ 62 → FifoSplit.PipeOk p n
  /-- at double speed with the LCD on the clock is at least 2 (the renderer's rewind to the clock) -/
  dsc : p.ds = true → (p.lcdc &&& 0x80 == 0) = false → 2 ≤ p.cc.toNat
  /-- at double speed the pipeline is on the dot grid of every target -/
  fal : FifoSplit.Fal p

/-- **The display unit's invariant.** -/
def Good (u : Unit) : Prop := GoodU u.ppu ∧ (u.ppu.cc.toNat < ROOM → GoodC u.ppu)

theorem good_ppu {u u' : Unit} (h : u.ppu = u'.ppu) (g : Good u) : Good u' := by
  unfold Good at *; rw [← h]; exact g

theorem _root_.Ratboy.Ppu.GoodDot.Tm.congr {p q : Core} (h : Tm p) (a : q.now = p.now) (b : q.cycles = p.cycles) (c : q.cc = p.cc)
    (d : q.ly_time = p.ly_time) (e : q.ev = p.ev) (f : q.ds = p.ds) (g : q.lyc_time = p.lyc_time) : Tm q := by
  have hs : stepN q = stepN p := by unfold stepN; rw [f]
  have he : ∀ i, q.evAt i = p.evAt i := evAt_of_ev e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [a, b, c, d, hs, he, e, f, g] <;>
    assumption

theorem M1Near.congr {p q : Core} (h : M1Near p) (a : q.lcdc = p.lcdc) (b : q.cc = p.cc) (e : q.ev = p.ev) :
    M1Near q := by
  unfold M1Near at *; rw [a, b, evAt_of_ev e]; exact h

theorem PipeOk.congr {p q : Ppu}
    (h : ∀ n, p.cc.toNat + n * (FifoSplit.stepOf p).toNat < 2 ^ 62 → FifoSplit.PipeOk p n)
    (a : q.render = p.render) (b : q.fifo = p.fifo) (c : q.cc = p.cc) (d : q.ds = p.ds) :
    ∀ n, q.cc.toNat + n * (FifoSplit.stepOf q).toNat < 2 ^ 62 → FifoSplit.PipeOk q n := by
  intro n hn
  have e1 : FifoSplit.stepOf q = FifoSplit.stepOf p := by unfold FifoSplit.stepOf; rw [d]
  have e2 : FifoSplit.target q n = FifoSplit.target p n := by unfold FifoSplit.target; rw [c, e1]
  rw [c, e1] at hn
  unfold FifoSplit.PipeOk; rw [a, b, e1, e2]; exact h n hn

/-! ## The dot grid of the pipeline (`Fal`) through a dot -/

theorem Fal.congr {p q : Ppu} (h : FifoSplit.Fal p) (a : q.render = p.render) (b : q.fifo = p.fifo)
    (c : q.cc = p.cc) (d : q.ds = p.ds) : FifoSplit.Fal q := by
  intro r e n hn
  have e1 : FifoSplit.stepOf q = FifoSplit.stepOf p := by unfold FifoSplit.stepOf; rw [d]
  have e2 : FifoSplit.target q n = FifoSplit.target p n := by unfold FifoSplit.target; rw [c, e1]
  rw [c, e1] at hn; rw [a] at r; rw [d] at e
  rw [e2, b]; exact h r e n hn

/-- `upto` moves the pipeline clock by whole steps, so it keeps `Aligned`. -/
theorem upto_aligned (p : Ppu) {t t2 step : UInt64} (h : FifoSplit.StepOk t step) (h12 : t.toNat ≤ t2.toNat)
    (f : Fifo) (v : Video) (hf : FifoSplit.Fits step f) (ha : FifoSplit.Aligned t2 step f) :
    FifoSplit.Aligned t2 step (FifoSplit.upto p t step f v).1 := by
  have key : ∀ (n : Nat) (g : Fifo) (w : Video), FifoSplit.Fits step g → FifoSplit.Aligned t2 step g →
      FifoSplit.Aligned t2 step (FifoSplit.go p t step n g w).1 := by
    intro n
    induction n with
    | zero => intro g w _ hg; exact hg
    | succ n ih =>
      intro g w hf a
      simp only [FifoSplit.go]
      split
      case isFalse => exact a
      rename_i hle
      refine ih _ _ (FifoSplit.step1_fits hf hle h.room) ?_
      unfold FifoSplit.Aligned at a ⊢
      rw [FifoSplit.step1_cc, FifoSplit.cc_add hf]
      have := (FifoSplit.le_iff hf).mp hle
      have e : t2.toNat - g.cc.toNat = (t2.toNat - (g.cc.toNat + step.toNat)) + step.toNat := by
        omega
      rw [e, Nat.add_mod_right] at a
      exact a
  exact key _ f v hf ha

theorem runTo_aligned (p : Ppu) {t t2 step : UInt64} (h : FifoSplit.StepOk t step) (h12 : t.toNat ≤ t2.toNat)
    (f : Fifo) (v : Video) (hf : FifoSplit.Fits step f) (ha : FifoSplit.Aligned t2 step f)
    (ht : f.cc.toNat < t.toNat → (t2.toNat - t.toNat) % step.toNat = 0) :
    FifoSplit.Aligned t2 step (FifoSplit.runTo p t step f v).1 := by
  unfold FifoSplit.runTo
  split
  · show (t2.toNat - (if f.cc < t then t else f.cc).toNat) % step.toNat = 0
    split
    · rename_i hlt; exact ht (UInt64.lt_iff_toNat_lt.mp hlt)
    · exact ha
  · exact upto_aligned p h h12 f v hf ha

/-- **A dot keeps `Fal`**: at double speed the pipeline runs by whole steps, or (LCD off, nothing
queued) jumps to the first target, which is on the grid of the later ones. -/
theorem fal_dot (p : Ppu) (v : Video) (hp : p.cc.toNat + 2 < 2 ^ 62)
    (h : ∀ n, p.cc.toNat + n * (FifoSplit.stepOf p).toNat < 2 ^ 62 → FifoSplit.PipeOk p n)
    (fal : FifoSplit.Fal p) : FifoSplit.Fal (Ppu.dot p v).1 := by
  intro hr hd n hn
  have hcc := dot_core_cc p.toCore v
  have hT := dot_toCore p v
  have hc1 : (Ppu.dot p v).1.cc = p.cc + (if p.ds then 2 else 1) := by
    show (Ppu.dot p v).1.toCore.cc = _; rw [hT]; exact hcc.1
  have hd1 : (Ppu.dot p v).1.ds = p.ds := by
    show (Ppu.dot p v).1.toCore.ds = _; rw [hT]; exact hcc.2.2
  have hs : FifoSplit.stepOf (Ppu.dot p v).1 = FifoSplit.stepOf p := by
    unfold FifoSplit.stepOf; rw [hd1]
  have hd0 : p.ds = true := by rw [← hd1]; exact hd
  have hs2 : FifoSplit.stepOf p = 2 := by unfold FifoSplit.stepOf; rw [hd0]; rfl
  have hsn : (FifoSplit.stepOf p).toNat = 2 := by rw [hs2]; rfl
  rw [hs, hsn] at hn
  have hcN : (Ppu.dot p v).1.cc.toNat = p.cc.toNat + 2 := by
    rw [hc1, UInt64.toNat_add, show (if p.ds then (2 : UInt64) else 1) = FifoSplit.stepOf p from rfl, hsn]
    exact Nat.mod_eq_of_lt (by omega)
  have hb : p.cc.toNat + (n + 1) * (FifoSplit.stepOf p).toNat < 2 ^ 62 := by
    rw [hsn, Nat.add_mul, Nat.one_mul]; omega
  have hr0 : p.render = true := by rw [← dot_render p v]; exact hr
  have hf0 := (h 0 (by rw [hsn]; omega) hr0).1
  have ok1 := FifoSplit.target_ok p 1 (by rw [hsn]; omega)
  have t1N := FifoSplit.target_toNat p 1 (by rw [hsn]; omega)
  have t2N := FifoSplit.target_toNat p (n + 1) (by rw [hsn]; omega)
  rw [hsn] at t1N t2N
  have htk : FifoSplit.target (Ppu.dot p v).1 n = FifoSplit.target p (n + 1) := by
    apply UInt64.toNat_inj.mp
    rw [FifoSplit.target_toNat _ n (by rw [hs, hsn]; omega), t2N, hs, hsn, hcN, Nat.add_mul, Nat.one_mul]
    omega
  have ha := fal hr0 hd0 (n + 1) hb
  generalize hD : (Ppu.dot_core p.toCore v) = D at hcc hT
  have hfifo : (Ppu.dot p v).1.fifo = (Fifo.run { p with toCore := D.1 } p.fifo D.2).1 := by
    unfold Ppu.dot
    rw [hD]
    simp only []
    rw [if_pos (show ({ p with toCore := D.1 } : Ppu).render = true from hr0)]
  have ht1 : satSub ({ p with toCore := D.1 } : Ppu).cc Fifo.LAG = FifoSplit.target p 1 := by
    unfold FifoSplit.target
    rw [show (1 : Nat).toUInt64 = 1 from rfl, FifoSplit.u64_one_mul]
    show satSub D.1.cc Fifo.LAG = _
    rw [hcc.1]; rfl
  have hst : (if ({ p with toCore := D.1 } : Ppu).ds then (2 : UInt64) else 1) = FifoSplit.stepOf p := by
    show (if D.1.ds then (2 : UInt64) else 1) = _; rw [hcc.2.2]; rfl
  have run1 := FifoSplit.run_eq_runTo { p with toCore := D.1 } p.fifo D.2 hr0 (by rw [ht1, hst]; exact ok1)
    (by rw [hst]; exact hf0)
  rw [ht1, hst] at run1
  rw [htk, hfifo, run1]
  rw [hs2] at ok1 hf0 ⊢
  have h12 : (FifoSplit.target p 1).toNat ≤ (FifoSplit.target p (n + 1)).toNat := by
    rw [t1N, t2N, Nat.add_mul, Nat.one_mul]; omega
  refine runTo_aligned _ ok1 h12 p.fifo D.2 hf0 ha (fun hlt => ?_)
  have hl := hlt
  rw [t1N] at hl
  have e : (FifoSplit.target p (n + 1)).toNat - (FifoSplit.target p 1).toNat = 2 * n := by
    rw [t1N, t2N, Nat.add_mul, Nat.one_mul]; omega
  rw [e]; exact Nat.mul_mod_right 2 n

/-! ## `set_halted` -/

theorem good_set_halted (u : Unit) (b : Bool) (g : Good u) : Good (DmaPpu.set_halted u b) := by
  obtain ⟨U, C⟩ := g
  exact ⟨⟨U.r717, U.pend, U.ly, U.evly, U.refreshed, U.bnd.congr rfl rfl rfl rfl rfl rfl rfl, U.irq⟩,
    fun r => let c := C r; ⟨fun l => (c.tm l).congr rfl rfl rfl rfl rfl rfl rfl, M1Near.congr c.m1 rfl rfl rfl,
      PipeOk.congr c.pipe rfl rfl rfl rfl, c.dsc, Fal.congr c.fal rfl rfl rfl rfl⟩⟩

/-! ## A memory event inside the loop -/

/-- The one part of `MemStep` that needs the event semantics: after the event, no slot is before the
renderer's clock. -/
def EvsStep (c : UInt64) (B : Nat) : Prop :=
  ∀ (q : Core) (idx : Nat) (t : UInt64), LI c B q → idx < NUM_EVENTS → q.evAt idx = t →
    t.toNat ≤ c.toNat → t.toNat < q.ly_time.toNat → (∀ i < NUM_EVENTS, t.toNat ≤ (q.evAt i).toNat) →
    q.now.toNat ≤ t.toNat → t.toNat < q.now.toNat + stepN q →
    (∀ i < NUM_EVENTS, t.toNat < ((Lcd.mem_event q idx t).evAt i).toNat ∨
        (Lcd.mem_event q idx t).evAt i = q.evAt i) ∧
      (Lcd.mem_event q idx t).evAt 3 = (Lcd.mem_event q idx t).lyc_time ∧
      (Lcd.mem_event q idx t).ev.size = 8 ∧
      (idx ≠ 3 → (Lcd.mem_event q idx t).evAt 3 = q.evAt 3)

theorem memStep_of (c : UInt64) (B : Nat) (h : EvsStep c B) : MemStep c B := by
  intro q idx t L hi he htc htl hev hn hn2
  have k := mem_event_ctl q idx t hi
  have e1 : (Lcd.mem_event q idx t).ly_time = q.ly_time := congrArg Ctl.ly_time k
  have e2 : (Lcd.mem_event q idx t).ev_ly = q.ev_ly := congrArg Ctl.ev_ly k
  have e3 : (Lcd.mem_event q idx t).ds = q.ds := congrArg Ctl.ds k
  have e4 := GoodKeeps.mem_event_now q idx t
  have e5 := GoodKeeps.mem_event_cycles q idx t
  have hs : stepN (Lcd.mem_event q idx t) = stepN q := by unfold stepN; rw [e3]
  have H := h q idx t L hi he htc htl hev hn hn2
  refine ⟨by rw [bk_mem_r717]; exact L.r717, GoodKeeps.mem_event_bnd q idx t L.bnd,
    by rw [bk_mem_ly]; exact L.ly, by rw [e1, e2]; exact L.evly, by rw [e5]; exact L.neg,
    by rw [e4, e5, hs]; exact L.lo, by rw [e4]; exact L.lag,
    by rw [e4]; exact L.lead, by rw [e4, e1]; exact L.nowly, by rw [e1]; exact L.soon, by rw [hs, e1]; exact L.big,
    fun hd => by rw [e4, e1]; exact L.par (by rw [← e3]; exact hd),
    fun i hi' => ?_, L.room, H.2.1, by rw [hs]; exact L.b1, L.b2, H.2.2.1, ?_,
    fun hd => by rw [e1]; rw [e3] at hd; exact L.soon1 hd,
    by have ecc : (Lcd.mem_event q idx t).cc = q.cc := congrArg Ctl.cc k
       rw [e4, e5, hs, ecc]; exact L.cyc,
    fun hd => by
      have ecc : (Lcd.mem_event q idx t).cc = q.cc := congrArg Ctl.cc k
      rw [e3] at hd; rw [ecc, e1]; exact L.cpar hd⟩
  · rw [e4]
    rcases H.1 i hi' with x | x
    · omega
    · rw [x]; exact L.evs i hi'
  · rw [e1, hs]
    by_cases h3 : idx = 3
    · subst h3
      have hl := L.lyev
      rw [he] at hl
      rcases H.1 3 (by decide) with x | x
      · omega
      · rw [x]; exact L.lyev
    · rw [H.2.2.2 h3]; exact L.lyev

/-! ## The pixel pipeline through a dot -/

theorem pipe_dot (p : Ppu) (v : Video) (hp : p.cc.toNat + 2 < 2 ^ 62)
    (h : ∀ n, p.cc.toNat + n * (FifoSplit.stepOf p).toNat < 2 ^ 62 → FifoSplit.PipeOk p n) :
    ∀ n, (Ppu.dot p v).1.cc.toNat + n * (FifoSplit.stepOf (Ppu.dot p v).1).toNat < 2 ^ 62 →
      FifoSplit.PipeOk (Ppu.dot p v).1 n := by
  intro n hn
  have hcc := dot_core_cc p.toCore v
  have hT := dot_toCore p v
  have hc1 : (Ppu.dot p v).1.cc = p.cc + (if p.ds then 2 else 1) := by
    show (Ppu.dot p v).1.toCore.cc = _; rw [hT]; exact hcc.1
  have hd1 : (Ppu.dot p v).1.ds = p.ds := by
    show (Ppu.dot p v).1.toCore.ds = _; rw [hT]; exact hcc.2.2
  have hs : FifoSplit.stepOf (Ppu.dot p v).1 = FifoSplit.stepOf p := by
    unfold FifoSplit.stepOf; rw [hd1]
  have hsn := FifoSplit.stepOf_toNat p
  have hsp := FifoSplit.stepOf_pos p
  have hs2 : (FifoSplit.stepOf p).toNat ≤ 2 := by rw [hsn]; split <;> omega
  rw [hs] at hn
  have hcN : (Ppu.dot p v).1.cc.toNat = p.cc.toNat + (FifoSplit.stepOf p).toNat := by
    rw [hc1, UInt64.toNat_add, show (if p.ds then (2 : UInt64) else 1) = FifoSplit.stepOf p from rfl]
    exact Nat.mod_eq_of_lt (by omega)
  have hb : p.cc.toNat + (n + 1) * (FifoSplit.stepOf p).toNat < 2 ^ 62 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  intro hr
  have hr0 : p.render = true := by rw [← dot_render p v]; exact hr
  obtain ⟨hf, hg⟩ := h (n + 1) hb hr0
  have hf0 := (h 0 (by omega) hr0).1
  have ok1 := FifoSplit.target_ok p 1 (by omega)
  have ok2 := FifoSplit.target_ok p (n + 1) (by omega)
  have t1N := FifoSplit.target_toNat p 1 (by omega)
  have t2N := FifoSplit.target_toNat p (n + 1) (by omega)
  have h12 : (FifoSplit.target p 1).toNat ≤ (FifoSplit.target p (n + 1)).toNat := by
    rw [t1N, t2N, Nat.add_mul, Nat.one_mul]; omega
  have htk : FifoSplit.target (Ppu.dot p v).1 n = FifoSplit.target p (n + 1) := by
    apply UInt64.toNat_inj.mp
    rw [FifoSplit.target_toNat _ n (by rw [hs]; omega), t2N, hs, hcN, Nat.add_mul, Nat.one_mul]; omega
  generalize hD : (Ppu.dot_core p.toCore v) = D at hcc hT
  have hfifo : (Ppu.dot p v).1.fifo = (Fifo.run { p with toCore := D.1 } p.fifo D.2).1 := by
    unfold Ppu.dot
    rw [hD]
    simp only []
    rw [if_pos (show ({ p with toCore := D.1 } : Ppu).render = true from hr0)]
  have ht1 : satSub ({ p with toCore := D.1 } : Ppu).cc Fifo.LAG = FifoSplit.target p 1 := by
    unfold FifoSplit.target
    rw [show (1 : Nat).toUInt64 = 1 from rfl, FifoSplit.u64_one_mul]
    show satSub D.1.cc Fifo.LAG = _
    rw [hcc.1]; rfl
  have hst : (if ({ p with toCore := D.1 } : Ppu).ds then (2 : UInt64) else 1) = FifoSplit.stepOf p := by
    show (if D.1.ds then (2 : UInt64) else 1) = _; rw [hcc.2.2]; rfl
  have run1 := FifoSplit.run_eq_runTo { p with toCore := D.1 } p.fifo D.2 hr0 (by rw [ht1, hst]; exact ok1)
    (by rw [hst]; exact hf0)
  rw [ht1, hst] at run1
  have comp := FifoSplit.runTo_runTo { p with toCore := D.1 } ok1 ok2 h12 p.fifo D.2 hf hg
  rw [hfifo, run1, hs, htk]
  exact comp.2

/-! ## One dot -/

theorem settled_congr {p q : Core} (h : Settled p) (a : q.cc = p.cc) (b : q.ev_next = p.ev_next)
    (c : q.cycles = p.cycles) (d : q.now = p.now) (e : q.ds = p.ds) : Settled q := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [a, b]; exact h1, by rw [c]; exact h2, by rw [d, a, e]; exact h3⟩

theorem dot_core_off_ev (p : Core) (v : Video) (lcd : (p.lcdc &&& 0x80 == 0) = true) :
    (Ppu.dot_core p v).1.ev = p.ev ∧ (Ppu.dot_core p v).1.ev_ly = p.ev_ly ∧
      (Ppu.dot_core p v).1.ev_next = p.ev_next := by
  unfold Ppu.dot_core
  simp only []
  rw [if_pos lcd]
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem dot_refreshed (p : Core) (v : Video) (hev : (p.lcdc &&& 0x80 == 0) = false → EvLy p)
    (hr : Refreshed p) : Refreshed (Ppu.dot_core p v).1 := by
  cases hl : (p.lcdc &&& 0x80 == 0)
  · exact (dot_keeps p v (hev hl) hr).refreshed
  · obtain ⟨a, b, c⟩ := dot_core_off_ev p v hl
    exact Refreshed.of_eq hr a b c

/-- **A dot keeps `Good`** and, with the LCD on, leaves the renderer `Settled`. The event-loop facts
(`evs`: no memory event schedules before the clock; `ends`: the loop ends before its fuel) are
hypotheses here. -/
theorem good_afterDot (u : Unit) (g : Good u) (room' : u.ppu.cc.toNat + 2 < ROOM)
    (evs : (u.ppu.lcdc &&& 0x80 == 0) = false → EvsStep (dotIn u.ppu.toCore).cc (u.ppu.cc.toNat + 456 * stepN u.ppu.toCore + 8))
    (ends : (u.ppu.lcdc &&& 0x80 == 0) = false → ¬ (dotIn u.ppu.toCore).cc < u.ppu.ev_next →
      (dotIn u.ppu.toCore).cc.toNat <
        (evmin (Lcd.update_loop 10000 (dotIn u.ppu.toCore) (dotIn u.ppu.toCore).cc)).toNat) :
    Good (afterDot u) ∧ ((u.ppu.lcdc &&& 0x80 == 0) = false → Settled (afterDot u).ppu.toCore) := by
  have hR : ROOM ≤ 2 ^ 60 := Nat.le_refl _
  obtain ⟨U, C⟩ := g
  have Cc := C (by omega)
  have room : u.ppu.cc.toNat + 2 < 2 ^ 60 := by omega
  have hac := afterDot_core u
  have hr717 := afterDot_r717 u
  have hpend := afterDot_pend u U.r717 U.pend
  have hly := afterDot_ly u U.ly
  have hm1 := afterDot_m1 u Cc.m1 (by unfold M1_AHEAD; omega)
  have hrf := dot_refreshed u.ppu.toCore u.video U.evly U.refreshed
  have hb := GoodKeeps.dot_core_bnd u.ppu.toCore u.video U.bnd
  have hcc := dot_core_cc u.ppu.toCore u.video
  have hT : (u.ppu.lcdc &&& 0x80 == 0) = false →
      Tm (Ppu.dot_core u.ppu.toCore u.video).1 ∧ Settled (Ppu.dot_core u.ppu.toCore u.video).1 :=
    fun l => dot_tm u.ppu.toCore u.video l U.r717 U.bnd U.ly (U.evly l) U.refreshed (Cc.tm l) room
      (memStep_of _ _ (evs l)) (ends l)
  have hcc' : (afterDot u).ppu.cc = u.ppu.cc + (if u.ppu.ds then 2 else 1) := by
    show (afterDot u).ppu.toCore.cc = _; rw [hac]; exact hcc.1
  have hl' : (afterDot u).ppu.lcdc = u.ppu.lcdc := by
    show (afterDot u).ppu.toCore.lcdc = _; rw [hac]; exact hcc.2.1
  refine ⟨⟨⟨hr717.trans U.r717, hpend, hly, ?_, ?_, ?_, fun _ => (afterDot_irq u).2⟩, fun _ => ⟨fun l => ?_, hm1, ?_, ?_,
    Fal.congr (fal_dot u.ppu u.video (by omega) Cc.pipe Cc.fal) rfl rfl rfl rfl⟩⟩,
    fun l => ?_⟩
  · intro l'
    rw [hl'] at l'
    have K := dot_keeps u.ppu.toCore u.video (U.evly l') U.refreshed
    show (afterDot u).ppu.toCore.ev_ly = (afterDot u).ppu.toCore.ly_time
    rw [hac]; exact K.evly
  · show Refreshed (afterDot u).ppu.toCore
    rw [hac]; exact Refreshed.of_eq hrf rfl rfl rfl
  · show RunBounds.Bnd (afterDot u).ppu.toCore
    rw [hac]; exact hb.congr rfl rfl rfl rfl rfl rfl rfl
  · rw [hl'] at l
    rw [hac]; exact (hT l).1.congr rfl rfl rfl rfl rfl rfl rfl
  · exact PipeOk.congr (pipe_dot u.ppu u.video (by omega) Cc.pipe) rfl rfl rfl rfl
  · intro hd hl2
    have hd' : (afterDot u).ppu.ds = u.ppu.ds := by
      show (afterDot u).ppu.toCore.ds = _; rw [hac]; exact hcc.2.2
    rw [hd'] at hd
    rw [hl'] at hl2
    have h8 := Cc.dsc hd hl2
    rw [hcc', UInt64.toNat_add]
    have : (if u.ppu.ds then (2 : UInt64) else 1).toNat ≤ 2 := by split <;> decide
    omega
  · rw [hac]; exact settled_congr (hT l).2 rfl rfl rfl rfl rfl


end Ratboy.Ppu.GoodPpu
