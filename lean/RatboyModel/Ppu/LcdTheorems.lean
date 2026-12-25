/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Lcd
import RatboyModel.Ppu.Frame
/-! # The LCD's timing: lines, LY, modes, interrupts, blocking

Theorems about `Ppu/Lcd.lean` and `Ppu/Lycnt.lean` (`crates/ppu/src/lcd.rt`, `lycnt.rt`, r717's
`video.cpp`, `ly_counter.cpp`), stated on natural numbers. They hold whenever the LY counter is
consistent at the clock (`Consistent`): a line number below 154 and the next LY increment at most a
line ahead. -/

namespace Ratboy.Ppu.LcdTheorems

open Ratboy.Ppu

/-- `omega` goal by goal: on a conjunction `omega` itself would use classical logic. -/
local macro "somega" : tactic => `(tactic| ((repeat' apply And.intro) <;> omega))

/-! ## Numbers -/

/-- Cycles per dot: 1, or 2 at double speed. -/
def step (p : Core) : Nat := if p.ds then 2 else 1

/-- The LY counter is consistent at `cc`: a line below 154, and the next LY increment after `cc`
and at most one line (456 dots) ahead. -/
structure Consistent (p : Core) (cc : UInt64) : Prop where
  ly_lt : p.ly.toNat < 154
  lt : cc.toNat < p.ly_time.toNat
  near : p.ly_time.toNat - cc.toNat ≤ 456 * step p

/-- Cycles to the next LY increment. -/
def ahead (p : Core) (cc : UInt64) : Nat := p.ly_time.toNat - cc.toNat

/-- The line cycle (0..455; 456 at double speed one cycle before the increment). -/
def lineCycle (p : Core) (cc : UInt64) : Nat := 456 - ahead p cc / step p

theorem line_time_toNat (p : Core) : (Lycnt.line_time p).toNat = 456 * step p := by
  unfold Lycnt.line_time step; cases p.ds <;> rfl

theorem ahead_pos {p : Core} {cc : UInt64} (h : Consistent p cc) : 0 < ahead p cc := by
  have := h.lt; unfold ahead; somega

theorem sub_toNat {p : Core} {cc : UInt64} (h : Consistent p cc) :
    (p.ly_time - cc).toNat = ahead p cc := by
  rw [UInt64.toNat_sub_of_le]; · rfl
  · rw [UInt64.le_iff_toNat_le]; have := h.lt; somega

theorem step_pos (p : Core) : 1 ≤ step p := by unfold step; split <;> somega

theorem step_le (p : Core) : step p ≤ 2 := by unfold step; split <;> somega

/-- `line_cycles` is `lineCycle`. -/
theorem line_cycles_eq {p : Core} {cc : UInt64} (h : Consistent p cc) :
    (Lycnt.line_cycles p cc).toNat = lineCycle p cc := by
  have hs := sub_toNat h
  have hn := h.near
  have hlt := h.lt
  unfold Lycnt.line_cycles lineCycle step ahead at *
  simp only
  cases hd : p.ds
  · simp only [hd, Bool.false_eq_true, if_false] at hn ⊢
    rw [UInt64.toNat_toUInt32, UInt64.toNat_sub_of_le]
    · rw [hs]; simp only [UInt64.reduceToNat]; somega
    · rw [UInt64.le_iff_toNat_le, hs]; simp only [UInt64.reduceToNat]; somega
  · simp only [hd, if_true] at hn ⊢
    rw [UInt64.toNat_toUInt32, UInt64.toNat_sub_of_le]
    · rw [UInt64.toNat_shiftRight, hs]; simp only [UInt64.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]; somega
    · rw [UInt64.le_iff_toNat_le, UInt64.toNat_shiftRight, hs]; simp only [UInt64.reduceToNat, Nat.shiftRight_eq_div_pow, Nat.reduceMod, Nat.reducePow]; somega

theorem lineCycle_le {p : Core} {cc : UInt64} (_h : Consistent p cc) : lineCycle p cc ≤ 456 :=
  Nat.sub_le _ _

/-- `frame_cycles` is LY × 456 plus the line cycle. -/
theorem frame_cycles_eq {p : Core} {cc : UInt64} (h : Consistent p cc) :
    (Lycnt.frame_cycles p cc).toNat = p.ly.toNat * 456 + lineCycle p cc := by
  have hl := line_cycles_eq h
  have hle := lineCycle_le h
  have hly := h.ly_lt
  unfold Lycnt.frame_cycles
  rw [UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64, hl]
  simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat]
  have h1 : p.ly.toNat * 456 < 2 ^ 64 := by somega
  rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (by somega)]

/-! ## (a) Lines and LY -/

theorem ly_event_ly (p : Core) : (Lycnt.ly_event p).ly = if p.ly = 153 then 0 else p.ly + 1 := by
  have e : (Lycnt.ly_event p).ly =
      if ((p.ly + 1).toUInt64 == LINES_PER_FRAME) = true then 0 else p.ly + 1 := by
    simp only [Lycnt.ly_event]
  rw [e]
  by_cases h : p.ly = 153
  · rw [if_pos h, h]; decide
  · have hn : p.ly.toNat ≠ 153 := fun x => h (UInt8.toNat_inj.mp (by simpa using x))
    have : ¬ ((p.ly + 1).toUInt64 == LINES_PER_FRAME) = true := by
      rw [beq_iff_eq]
      intro e
      have := congrArg UInt64.toNat e
      simp only [UInt8.toNat_toUInt64, UInt8.toNat_add, LINES_PER_FRAME] at this
      have := p.ly.toNat_lt
      simp only [UInt8.reduceToNat, UInt64.reduceToNat] at *
      somega
    rw [if_neg this, if_neg h]

theorem ly_event_ly_time (p : Core) :
    (Lycnt.ly_event p).ly_time = p.ly_time + Lycnt.line_time p := by
  simp only [Lycnt.ly_event, Lycnt.line_time]

theorem ly_event_ds (p : Core) : (Lycnt.ly_event p).ds = p.ds := by
  simp only [Lycnt.ly_event]

/-- LY counts lines modulo 154. -/
theorem ly_event_ly_toNat (p : Core) (h : p.ly.toNat < 154) :
    (Lycnt.ly_event p).ly.toNat = (p.ly.toNat + 1) % 154 := by
  rw [ly_event_ly]
  by_cases e : p.ly = 153
  · simp only [e, if_true]; rfl
  · simp only [e, if_false, UInt8.toNat_add, UInt8.reduceToNat]
    have hn : p.ly.toNat ≠ 153 := fun x => e (UInt8.toNat_inj.mp (by simpa using x))
    somega

theorem add_step_toNat {p : Core} {cc : UInt64} (h : Consistent p cc) (hs : step p ≤ ahead p cc) :
    (cc + UInt64.ofNat (step p)).toNat = cc.toNat + step p := by
  have := h.lt
  have := step_le p
  unfold ahead at hs
  rw [UInt64.toNat_add, UInt64.toNat_ofNat']
  have := p.ly_time.toNat_lt
  rw [Nat.mod_eq_of_lt (a := step p) (by somega), Nat.mod_eq_of_lt (by somega)]

/-- A dot with no LY increment in it moves the line cycle by one. -/
theorem lineCycle_dot {p : Core} {cc : UInt64} (h : Consistent p cc) (hs : step p < ahead p cc) :
    Consistent p (cc + UInt64.ofNat (step p)) ∧
      lineCycle p (cc + UInt64.ofNat (step p)) = lineCycle p cc + 1 := by
  have ht := add_step_toNat h (Nat.le_of_lt hs)
  have hn := h.near
  have hl := h.lt
  have := step_pos p
  refine ⟨⟨h.ly_lt, by rw [ht]; unfold ahead at hs; somega, by rw [ht]; somega⟩, ?_⟩
  unfold lineCycle ahead at *
  rw [ht]
  unfold step at *
  split <;> simp_all <;> somega

/-- The dot that reaches the LY increment: the line cycle was 455, and after `ly_event` the next
line starts at line cycle 0 (`ly_time` moves on by a line). -/
theorem lineCycle_event {p : Core} {cc : UInt64} (h : Consistent p cc) (he : ahead p cc = step p)
    (hov : p.ly_time.toNat + 912 < 2 ^ 64) :
    lineCycle p cc = 455 ∧
      Consistent (Lycnt.ly_event p) (cc + UInt64.ofNat (step p)) ∧
      lineCycle (Lycnt.ly_event p) (cc + UInt64.ofNat (step p)) = 0 ∧
      (Lycnt.ly_event p).ly.toNat = (p.ly.toNat + 1) % 154 := by
  have ht := add_step_toNat h (Nat.le_of_eq he.symm)
  have hly := ly_event_ly_toNat p h.ly_lt
  have hlt : (Lycnt.ly_event p).ly_time.toNat = p.ly_time.toNat + 456 * step p := by
    rw [ly_event_ly_time, UInt64.toNat_add, line_time_toNat]
    have := step_le p
    exact Nat.mod_eq_of_lt (by somega)
  have hst : step (Lycnt.ly_event p) = step p := by unfold step; rw [ly_event_ds]
  have := step_pos p
  have hl := h.lt
  unfold ahead at he
  refine ⟨?_, ⟨by rw [hly]; somega, ?_, ?_⟩, ?_, hly⟩
  · unfold lineCycle ahead; rw [he, Nat.div_self (by somega)]
  · rw [hlt, ht]; somega
  · rw [hlt, ht, hst]; somega
  · unfold lineCycle ahead; rw [hlt, ht, hst]
    have : p.ly_time.toNat + 456 * step p - (cc.toNat + step p) = 456 * step p := by somega
    rw [this, Nat.mul_div_cancel _ (by somega)]

/-- The frame position (`LY × 456 + line cycle`) moves by one per dot, modulo 70224, across the LY
increment too. -/
theorem frame_pos_event {p : Core} {cc : UInt64} (h : Consistent p cc) (he : ahead p cc = step p)
    (hov : p.ly_time.toNat + 912 < 2 ^ 64) :
    (Lycnt.ly_event p).ly.toNat * 456 + lineCycle (Lycnt.ly_event p) (cc + UInt64.ofNat (step p)) =
      (p.ly.toNat * 456 + lineCycle p cc + 1) % 70224 := by
  obtain ⟨h1, _, h3, h4⟩ := lineCycle_event h he hov
  rw [h1, h3, h4]
  have := h.ly_lt
  somega

/-! ### The LY register (`ly_value`, r717 `getLyReg`) -/

theorem ly_value_toNat_ahead {p : Core} {cc : UInt64} (h : Consistent p cc) :
    (p.ly_time - cc).toNat = ahead p cc := sub_toNat h

/-- Line 153 reads 0, except at double speed in its first two cycles. -/
theorem ly_value_153 {p : Core} {cc : UInt64} (h : Consistent p cc) (hl : p.ly = 153) :
    Lcd.ly_value p cc = if ahead p cc ≤ 910 then 0 else 153 := by
  unfold Lcd.ly_value
  have e : (p.ly.toUInt64 == LINES_PER_FRAME - 1) = true := by rw [hl]; rfl
  simp only [e, if_true]
  have ha := sub_toNat h
  have k : (p.ly_time - cc ≤ 2 * 456 - 2) ↔ ahead p cc ≤ 910 := by
    rw [UInt64.le_iff_toNat_le, ha]; simp only [UInt64.reduceMul, UInt64.reduceSub, UInt64.reduceToNat]
  by_cases c : ahead p cc ≤ 910
  · rw [if_pos (k.mpr c), if_pos c]
  · rw [if_neg (fun x => c (k.mp x)), if_neg c, hl]

/-- Lines 0..152: LY reads the line until 6 cycles (10 at double speed) before the increment,
the next line after that; exactly at 6 (10), and at 5 at normal speed, it reads `ly & (ly + 1)`
(r717 `getLyReg`, Gambatte `ly0/*`, `lywrite/*`). -/
theorem ly_value_line {p : Core} {cc : UInt64} (h : Consistent p cc) (hl : p.ly ≠ 153) :
    Lcd.ly_value p cc =
      if ahead p cc > 6 + 4 * (step p - 1) then p.ly
      else if ahead p cc = 6 + 4 * (step p - 1) ∨ (step p = 1 ∧ ahead p cc = 5) then
        p.ly &&& (p.ly + 1)
      else p.ly + 1 := by
  unfold Lcd.ly_value Lcd.dsu
  have hly := h.ly_lt
  have hn : p.ly.toNat ≠ 153 := fun x => hl (UInt8.toNat_inj.mp (by simpa using x))
  have e : (p.ly.toUInt64 == LINES_PER_FRAME - 1) = false := by
    rw [beq_eq_false_iff_ne]; intro x
    have := congrArg UInt64.toNat x
    simp only [UInt8.toNat_toUInt64, LINES_PER_FRAME, UInt64.reduceToNat, UInt64.reduceSub] at this
    somega
  simp only [e, Bool.false_eq_true, if_false]
  have ha := sub_toNat h
  have k1 : ∀ n : UInt64, (p.ly_time - cc ≤ n) ↔ ahead p cc ≤ n.toNat := fun n => by
    rw [UInt64.le_iff_toNat_le, ha]
  have k2 : ∀ n : UInt64, ((p.ly_time - cc == n) = true) ↔ ahead p cc = n.toNat := fun n => by
    rw [beq_iff_eq, ← UInt64.toNat_inj, ha]
  unfold step
  cases hd : p.ds
  · have e1 : (6 + 4 * (if false = true then 1 else 0) : UInt64) = 6 := rfl
    simp only [e1, Bool.false_eq_true, if_false, Bool.not_false, Bool.true_and, Bool.and_eq_true,
      Bool.or_eq_true, decide_eq_true_eq, k1, k2, UInt64.reduceMul, UInt64.reduceAdd, UInt64.reduceToNat]
    by_cases a : ahead p cc > 6
    · rw [if_neg (fun x => by have := x.1; have := x.2; somega), if_pos (by somega)]
    · rw [if_pos (show ahead p cc ≤ 10 ∧ ahead p cc ≤ 6 by somega),
        if_neg (show ¬ ahead p cc > 6 + 4 * (1 - 1) by somega)]
      by_cases b : ahead p cc = 6 ∨ ahead p cc = 5
      · rw [if_pos b, if_pos (b.imp (fun x => (by somega)) (fun x => ⟨trivial, x⟩))]
      · rw [if_neg b, if_neg (fun x => b (x.imp (fun y => (by somega)) (fun y => y.2)))]
  · have e1 : (6 + 4 * (if true = true then 1 else 0) : UInt64) = 10 := rfl
    simp only [e1, if_true, Bool.not_true, Bool.false_and, Bool.or_false, Bool.and_eq_true,
      decide_eq_true_eq, k1, k2, UInt64.reduceMul, UInt64.reduceAdd, UInt64.reduceToNat]
    by_cases a : ahead p cc > 10
    · rw [if_neg (fun x => by have := x.1; have := x.2; somega), if_pos (by somega)]
    · rw [if_pos (show ahead p cc ≤ 10 ∧ ahead p cc ≤ 10 by somega),
        if_neg (show ¬ ahead p cc > 6 + 4 * (2 - 1) by somega)]
      by_cases b : ahead p cc = 10
      · rw [if_pos b, if_pos (Or.inl (show ahead p cc = 6 + 4 * (2 - 1) by somega))]
      · rw [if_neg b, if_neg (fun x => x.elim (fun y => b (by somega)) (fun y => absurd y.1 (by decide)))]

/-! ## (c) Interrupt edges

What `Lcd.mem_event p idx t` (the event `idx` due at time `t`) does to the interrupt flags. -/

theorem flag_irq_irq (p : Core) (b : UInt8) (t : UInt64) : (Lcd.flag_irq p b t).irq = p.irq ||| b := rfl

theorem flag_irq_time (p : Core) (b : UInt8) (t : UInt64) :
    (Lcd.flag_irq p b t).irq_time = if t < p.irq_time then t else p.irq_time := rfl

/-- `flag_irq` keeps the earliest due time. -/
theorem flag_irq_time_toNat (p : Core) (b : UInt8) (t : UInt64) :
    (Lcd.flag_irq p b t).irq_time.toNat = min t.toNat p.irq_time.toNat := by
  rw [flag_irq_time]
  by_cases h : t < p.irq_time
  · rw [if_pos h]; rw [UInt64.lt_iff_toNat_lt] at h; somega
  · rw [if_neg h]; rw [UInt64.lt_iff_toNat_lt] at h; somega

theorem predict_irq (p : Core) (x : UInt32) :
    (Predict.predicted_next_xpos_time p x).1.irq = p.irq ∧
    (Predict.predicted_next_xpos_time p x).1.irq_time = p.irq_time :=
  have h := Predict.predicted_next_xpos_time_lcdView p x
  ⟨congrArg LcdView.irq h, congrArg LcdView.irq_time h⟩

theorem sprites_do_event_irq (p : Core) (t : UInt64) :
    (Sprites.do_event p t).1.irq = p.irq ∧ (Sprites.do_event p t).1.irq_time = p.irq_time := by
  have h := Sprites.do_event_lcdView p t
  have a : ∀ q : Core, q.lcdView.irq = q.irq := fun _ => rfl
  have b : ∀ q : Core, q.lcdView.irq_time = q.irq_time := fun _ => rfl
  generalize (Sprites.do_event p t).1 = q at h ⊢
  rw [← a q, ← b q, h]
  exact ⟨rfl, rfl⟩

theorem mode3_cycles_change_irq (p : Core) :
    (Lcd.mode3_cycles_change p).irq = p.irq ∧
    (Lcd.mode3_cycles_change p).irq_time = p.irq_time := by
  unfold Lcd.mode3_cycles_change
  dsimp only
  repeat' split
  all_goals simp only [Lcd.set_ev, predict_irq, and_self]

/-! Equation lemmas of `mem_event` (by `rfl`: unfolding the whole match is too expensive). -/

attribute [local irreducible] Predict.predicted_next_xpos_time Sprites.do_event
  Lcd.mode3_cycles_change Irqs.lyc_do_event

theorem mem_event_m1 (p : Core) (t : UInt64) : Lcd.mem_event p EV_M1IRQ t =
    (let r := Irqs.ms_do_m1 p p.stat_reg
     let q := Lcd.flag_irq r.1 (if r.2 then 3 else 1) t
     { Lcd.set_ev q EV_M1IRQ (t + Render.shl_ds q FRAME_CYCLES) with vblank_edge := true }) := rfl

theorem mem_event_lyc (p : Core) (t : UInt64) : Lcd.mem_event p EV_LYCIRQ t =
    (let r := Irqs.lyc_do_event p
     let q := if r.2 then Lcd.flag_irq r.1 2 t else r.1
     Lcd.set_ev q EV_LYCIRQ q.lyc_time) := rfl

theorem mem_event_sprite (p : Core) (t : UInt64) : Lcd.mem_event p EV_SPRITEMAP t =
    Lcd.mode3_cycles_change (Lcd.set_ev (Sprites.do_event p t).1 EV_SPRITEMAP
      (Sprites.do_event p t).2) := rfl

theorem mem_event_hdma (p : Core) (t : UInt64) : Lcd.mem_event p EV_HDMA t =
    (let r := Predict.predicted_next_xpos_time (Lcd.flag_hdma_video p) 167
     Lcd.set_ev { r.1 with next_m0_time := r.2 } EV_HDMA r.2) := rfl

theorem mem_event_wy2 (p : Core) (t : UInt64) : Lcd.mem_event p EV_ONESHOT_UPDATEWY2 t =
    Lcd.set_ev (Lcd.mode3_cycles_change { p with wy2 := p.wy }) EV_ONESHOT_UPDATEWY2 DISABLED := rfl

theorem mem_event_oneshot (p : Core) (t : UInt64) : Lcd.mem_event p EV_ONESHOT_STATIRQ t =
    Lcd.set_ev (Lcd.flag_irq p 2 0) EV_ONESHOT_STATIRQ DISABLED := rfl

theorem mem_event_m2 (p : Core) (t : UInt64) :
    Lcd.mem_event p EV_M2IRQ t = Lcd.mode2_irq_event p t := rfl

theorem mem_event_m0 (p : Core) (t : UInt64) : Lcd.mem_event p EV_M0IRQ t =
    (let r := Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src
     let q := if r.2 then Lcd.flag_irq r.1 2 t else r.1
     if q.stat_reg &&& 0x08 != 0 then
       let r := Predict.predicted_next_xpos_time q 166
       Lcd.set_ev r.1 EV_M0IRQ r.2
     else Lcd.set_ev q EV_M0IRQ DISABLED) := rfl

/-- The mode 1 (VBlank) event raises IF bit 0, and bit 1 too iff the STAT mode 1 interrupt is on
and not blocked (`ms_do_m1`). -/
theorem m1_event (p : Core) (t : UInt64) :
    let f := (Irqs.ms_do_m1 p p.stat_reg).2
    (Lcd.mem_event p EV_M1IRQ t).irq = p.irq ||| (if f then 3 else 1) ∧
    (Lcd.mem_event p EV_M1IRQ t).irq_time = (if t < p.irq_time then t else p.irq_time) ∧
    (Lcd.mem_event p EV_M1IRQ t).vblank_edge = true := by
  rw [mem_event_m1]
  simp only [Lcd.set_ev, Lcd.flag_irq, Irqs.ms_do_m1, and_self]

/-- The flag of `ms_do_m1`: STAT bit 4, and neither mode 2 nor mode 0 interrupts were on. -/
theorem ms_do_m1_flag (p : Core) (stat : UInt8) :
    (Irqs.ms_do_m1 p stat).2 = (stat &&& 0x10 != 0 && p.ms_stat &&& (0x20 ||| 0x08) == 0) := rfl

/-- The LYC event raises IF bit 1 iff `lyc_do_event` says so. -/
theorem lyc_event (p : Core) (t : UInt64) :
    let f := (Irqs.lyc_do_event p).2
    (Lcd.mem_event p EV_LYCIRQ t).irq = (if f then p.irq ||| 2 else p.irq) ∧
    (Lcd.mem_event p EV_LYCIRQ t).irq_time =
      (if f then (if t < p.irq_time then t else p.irq_time) else p.irq_time) := by
  have a : (Irqs.lyc_do_event p).1.irq = p.irq := by simp only [Irqs.lyc_do_event]
  have b : (Irqs.lyc_do_event p).1.irq_time = p.irq_time := by simp only [Irqs.lyc_do_event]
  dsimp only
  rw [mem_event_lyc]
  simp only [Lcd.set_ev]
  cases h : (Irqs.lyc_do_event p).2
  · simp only [Bool.false_eq_true, if_false, a, b, and_self]
  · simp only [if_true, Lcd.flag_irq, a, b, and_self]

/-- The flag of `lyc_do_event`: LY=LYC interrupt on, the LYC matches the line that is starting
(0 during line 153), and no mode 1/2 interrupt blocks it. -/
theorem lyc_do_event_flag (p : Core) :
    (Irqs.lyc_do_event p).2 =
      if (p.lyc_stat_cur ||| p.lyc_stat_src) &&& 0x40 != 0 then
        p.lyc_cur == (if p.ly.toUInt64 == LINES_PER_FRAME - 1 then 0 else p.ly + 1) &&
          !Irqs.blocked_by_m2_or_m1 p.lyc_cur p.lyc_stat_cur
      else false := by
  simp only [Irqs.lyc_do_event]

/-- The sprite map and HDMA events raise no interrupt. -/
theorem silent_event (p : Core) (idx : Nat) (t : UInt64)
    (h : idx = EV_SPRITEMAP ∨ idx = EV_HDMA ∨ idx = EV_ONESHOT_UPDATEWY2) :
    (Lcd.mem_event p idx t).irq = p.irq ∧ (Lcd.mem_event p idx t).irq_time = p.irq_time := by
  rcases h with rfl | rfl | rfl
  · rw [mem_event_sprite]
    simp only [mode3_cycles_change_irq, Lcd.set_ev, sprites_do_event_irq, and_self]
  · have a : (Lcd.flag_hdma_video p).irq = p.irq := by unfold Lcd.flag_hdma_video; split <;> rfl
    have b : (Lcd.flag_hdma_video p).irq_time = p.irq_time := by
      unfold Lcd.flag_hdma_video; split <;> rfl
    rw [mem_event_hdma]
    simp only [Lcd.set_ev, predict_irq, a, b, and_self]
  · rw [mem_event_wy2]
    simp only [mode3_cycles_change_irq, Lcd.set_ev, and_self]

/-- The one-shot STAT interrupt is due at once. -/
theorem oneshot_event (p : Core) (t : UInt64) :
    (Lcd.mem_event p EV_ONESHOT_STATIRQ t).irq = p.irq ||| 2 ∧
    (Lcd.mem_event p EV_ONESHOT_STATIRQ t).irq_time = 0 := by
  rw [mem_event_oneshot]
  simp only [Lcd.set_ev, Lcd.flag_irq, true_and]
  by_cases h : (0 : UInt64) < p.irq_time
  · rw [if_pos h]
  · rw [if_neg h]
    apply UInt64.toNat_inj.mp
    rw [UInt64.lt_iff_toNat_lt] at h
    simp only [UInt64.reduceToNat] at *; somega

/-- The line the mode 2 event is for: the next one when the increment is under 16 cycles away. -/
def m2Line (p : Core) (t : UInt64) : UInt8 := if p.ev_ly - t < 16 then Lcd.inc_ly p.ly else p.ly

/-- The mode 2 event raises IF bit 1 iff `ms_do_m2` says so. -/
theorem m2_event (p : Core) (t : UInt64) :
    let f := (Irqs.ms_do_m2 p (m2Line p t) p.stat_reg p.lyc_src).2
    (Lcd.mem_event p EV_M2IRQ t).irq = (if f then p.irq ||| 2 else p.irq) ∧
    (Lcd.mem_event p EV_M2IRQ t).irq_time =
      (if f then (if t < p.irq_time then t else p.irq_time) else p.irq_time) := by
  have a : ∀ l s y, (Irqs.ms_do_m2 p l s y).1.irq = p.irq := fun _ _ _ => by
    simp only [Irqs.ms_do_m2]
  have b : ∀ l s y, (Irqs.ms_do_m2 p l s y).1.irq_time = p.irq_time := fun _ _ _ => by
    simp only [Irqs.ms_do_m2]
  dsimp only
  rw [mem_event_m2]
  simp only [Lcd.mode2_irq_event, Lcd.set_ev, m2Line]
  by_cases h : (Irqs.ms_do_m2 p (if p.ev_ly - t < 16 then Lcd.inc_ly p.ly else p.ly) p.stat_reg
    p.lyc_src).2 = true
  · simp only [if_pos h, Lcd.flag_irq, a, b, and_self]
  · simp only [if_neg h, a, b, and_self]

/-- The mode 0 event raises IF bit 1 iff `ms_do_m0` says so. -/
theorem m0_event (p : Core) (t : UInt64) :
    let f := (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2
    (Lcd.mem_event p EV_M0IRQ t).irq = (if f then p.irq ||| 2 else p.irq) ∧
    (Lcd.mem_event p EV_M0IRQ t).irq_time =
      (if f then (if t < p.irq_time then t else p.irq_time) else p.irq_time) := by
  have a : ∀ l s y, (Irqs.ms_do_m0 p l s y).1.irq = p.irq := fun _ _ _ => by
    simp only [Irqs.ms_do_m0]
  have b : ∀ l s y, (Irqs.ms_do_m0 p l s y).1.irq_time = p.irq_time := fun _ _ _ => by
    simp only [Irqs.ms_do_m0]
  dsimp only
  rw [mem_event_m0]
  dsimp only
  cases h : (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2
  · simp only [Bool.false_eq_true, if_false]
    split <;> simp only [Lcd.set_ev, predict_irq, a, b, and_self]
  · simp only [if_true]
    split <;> simp only [Lcd.set_ev, predict_irq, Lcd.flag_irq, a, b, and_self]

/-! ### When the events are scheduled

A time `u` is at frame position `n` (dots from the start of line 0), for the counter `p`, when
`u` is congruent to `ly_time + n × step` shifted by the lines already counted. -/

/-- `u` is a time at which the frame position is `n`, extrapolating the LY counter. -/
def AtFrame (p : Core) (u n : Nat) : Prop :=
  (u + (p.ly.toNat + 1) * 456 * step p) % (70224 * step p) =
    (p.ly_time.toNat + n * step p) % (70224 * step p)

/-- `u` is a time at which the line cycle is `n`. -/
def AtLine (p : Core) (u n : Nat) : Prop :=
  u % (456 * step p) = (p.ly_time.toNat + n * step p) % (456 * step p)

theorem shl_ds_toNat (p : Core) (x : UInt64) (h : x.toNat < 2 ^ 62) :
    (Render.shl_ds p x).toNat = x.toNat * step p := by
  unfold Render.shl_ds step
  split
  · rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by somega)]; somega
  · somega

/-- `next_frame_cycle fc` is the next time (after `cc`, within a frame) at frame position `fc`. -/
theorem next_frame_cycle_spec {p : Core} {cc : UInt64} (h : Consistent p cc) (fc : UInt64)
    (hfc : fc.toNat < 70224) (hov : p.ly_time.toNat + 2 ^ 20 < 2 ^ 64) :
    cc.toNat < (Lycnt.next_frame_cycle p fc cc).toNat ∧
      (Lycnt.next_frame_cycle p fc cc).toNat ≤ cc.toNat + 70224 * step p ∧
      AtFrame p (Lycnt.next_frame_cycle p fc cc).toNat fc.toNat := by
  have hly := h.ly_lt
  have hlt := h.lt
  have hn := h.near
  have ea : ((153 - p.ly.toUInt64) * 456 + fc).toNat = (153 - p.ly.toNat) * 456 + fc.toNat := by
    have e1 : (153 - p.ly.toUInt64).toNat = 153 - p.ly.toNat := by
      rw [UInt64.toNat_sub_of_le]
      · simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat]
      · rw [UInt64.le_iff_toNat_le]; simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat]; somega
    rw [UInt64.toNat_add, UInt64.toNat_mul, e1]
    simp only [UInt64.reduceToNat]
    rw [Nat.mod_eq_of_lt (a := (153 - p.ly.toNat) * 456) (by somega), Nat.mod_eq_of_lt (by somega)]
  have es : step p ≤ 2 := step_le p
  have es1 : 1 ≤ step p := step_pos p
  have eb := shl_ds_toNat p ((153 - p.ly.toUInt64) * 456 + fc) (by rw [ea]; somega)
  rw [ea] at eb
  have ef : (Render.shl_ds p FRAME_CYCLES).toNat = 70224 * step p :=
    shl_ds_toNat p FRAME_CYCLES (by decide)
  have cases_s : step p = 1 ∨ step p = 2 := by somega
  have et : (p.ly_time + Render.shl_ds p ((153 - p.ly.toUInt64) * 456 + fc)).toNat =
      p.ly_time.toNat + ((153 - p.ly.toNat) * 456 + fc.toNat) * step p := by
    rw [UInt64.toNat_add, eb]
    apply Nat.mod_eq_of_lt
    rcases cases_s with c | c <;> rw [c] <;> somega
  have ed : (p.ly_time + Render.shl_ds p ((153 - p.ly.toUInt64) * 456 + fc) - cc).toNat =
      p.ly_time.toNat + ((153 - p.ly.toNat) * 456 + fc.toNat) * step p - cc.toNat := by
    rw [UInt64.toNat_sub_of_le, et]
    rw [UInt64.le_iff_toNat_le, et]; somega
  unfold Lycnt.next_frame_cycle AtFrame
  dsimp only
  by_cases c : p.ly_time + Render.shl_ds p ((153 - p.ly.toUInt64) * 456 + fc) - cc >
      Render.shl_ds p FRAME_CYCLES
  · rw [if_pos c]
    have c' := c
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, ed, ef] at c'
    have er : (p.ly_time + Render.shl_ds p ((153 - p.ly.toUInt64) * 456 + fc) -
        Render.shl_ds p FRAME_CYCLES).toNat =
        p.ly_time.toNat + ((153 - p.ly.toNat) * 456 + fc.toNat) * step p - 70224 * step p := by
      rw [UInt64.toNat_sub_of_le, et, ef]
      rw [UInt64.le_iff_toNat_le, et, ef]; somega
    rw [er]
    rcases cases_s with s | s <;> simp only [s, and_true] at c' hn ⊢ <;> somega
  · rw [if_neg c]
    have c' := c
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, ed, ef] at c'
    rw [et]
    rcases cases_s with s | s <;> simp only [s, and_true] at c' hn ⊢ <;> somega

/-- `next_line_cycle lc` is the next time (after `cc`, within a line) at line cycle `lc`. -/
theorem next_line_cycle_spec {p : Core} {cc : UInt64} (h : Consistent p cc) (lc : UInt64)
    (hlc : 0 < lc.toNat) (hlc' : lc.toNat < 456) (hov : p.ly_time.toNat + 2 ^ 20 < 2 ^ 64) :
    cc.toNat < (Lycnt.next_line_cycle p lc cc).toNat ∧
      (Lycnt.next_line_cycle p lc cc).toNat ≤ cc.toNat + 456 * step p ∧
      AtLine p (Lycnt.next_line_cycle p lc cc).toNat lc.toNat := by
  have hlt := h.lt
  have hn := h.near
  have es : step p ≤ 2 := step_le p
  have es1 : 1 ≤ step p := step_pos p
  have eb := shl_ds_toNat p lc (by somega)
  have ef := line_time_toNat p
  have cases_s : step p = 1 ∨ step p = 2 := by somega
  have et : (p.ly_time + Render.shl_ds p lc).toNat = p.ly_time.toNat + lc.toNat * step p := by
    rw [UInt64.toNat_add, eb]
    apply Nat.mod_eq_of_lt
    rcases cases_s with c | c <;> rw [c] <;> somega
  have ed : (p.ly_time + Render.shl_ds p lc - cc).toNat =
      p.ly_time.toNat + lc.toNat * step p - cc.toNat := by
    rw [UInt64.toNat_sub_of_le, et]
    rw [UInt64.le_iff_toNat_le, et]; somega
  unfold Lycnt.next_line_cycle AtLine
  dsimp only
  by_cases c : p.ly_time + Render.shl_ds p lc - cc > Lycnt.line_time p
  · rw [if_pos c]
    have c' := c
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, ed, ef] at c'
    have er : (p.ly_time + Render.shl_ds p lc - Lycnt.line_time p).toNat =
        p.ly_time.toNat + lc.toNat * step p - 456 * step p := by
      rw [UInt64.toNat_sub_of_le, et, ef]
      rw [UInt64.le_iff_toNat_le, et, ef]; somega
    rw [er]
    rcases cases_s with s | s <;> simp only [s] at c' hn ⊢ <;> somega
  · rw [if_neg c]
    have c' := c
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, ed, ef] at c'
    rw [et]
    rcases cases_s with s | s <;> simp only [s, and_true] at c' hn ⊢ <;> somega

/-- The mode 1 (VBlank) interrupt is scheduled for frame position `144 × 456 − 2`. -/
theorem mode1_schedule_spec {p : Core} {cc : UInt64} (h : Consistent p cc)
    (hov : p.ly_time.toNat + 2 ^ 20 < 2 ^ 64) :
    cc.toNat < (Lcd.mode1_irq_schedule p cc).toNat ∧
      (Lcd.mode1_irq_schedule p cc).toNat ≤ cc.toNat + 70224 * step p ∧
      AtFrame p (Lcd.mode1_irq_schedule p cc).toNat (144 * 456 - 2) :=
  next_frame_cycle_spec h (144 * 456 - 2) (by decide) hov

/-- The LY=LYC interrupt: frame position `LYC × 456 − 2` (LYC 0: `153 × 456 + 6`), if STAT bit 6
is set and LYC < 154. -/
theorem lyc_schedule_spec {p : Core} {cc : UInt64} (h : Consistent p cc) (stat lyc : UInt8)
    (hs : stat &&& 0x40 ≠ 0) (hl : lyc.toNat < 154) (hov : p.ly_time.toNat + 2 ^ 20 < 2 ^ 64) :
    cc.toNat < (Irqs.schedule p stat lyc cc).toNat ∧
      (Irqs.schedule p stat lyc cc).toNat ≤ cc.toNat + 70224 * step p ∧
      AtFrame p (Irqs.schedule p stat lyc cc).toNat
        (if lyc = 0 then 153 * 456 + 6 else lyc.toNat * 456 - 2) := by
  have c : (stat &&& 0x40 != 0 && lyc.toUInt64 < LINES_PER_FRAME) = true := by
    rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
    refine ⟨hs, ?_⟩
    rw [UInt64.lt_iff_toNat_lt]
    simpa only [UInt8.toNat_toUInt64, LINES_PER_FRAME, UInt64.reduceToNat] using hl
  unfold Irqs.schedule
  rw [if_pos c]
  dsimp only
  by_cases z : lyc = 0
  · subst z
    exact next_frame_cycle_spec h (153 * 456 + 6) (by decide) hov
  · have z' : (lyc != 0) = true := by rw [bne_iff_ne]; exact z
    have zn : lyc.toNat ≠ 0 := fun x => z (UInt8.toNat_inj.mp (by simpa using x))
    have e : (lyc.toUInt64 * 456 - 2).toNat = lyc.toNat * 456 - 2 := by
      have m : (lyc.toUInt64 * 456).toNat = lyc.toNat * 456 := by
        rw [UInt64.toNat_mul]; simp only [UInt8.toNat_toUInt64, UInt64.reduceToNat]; somega
      rw [UInt64.toNat_sub_of_le, m]
      · rfl
      · rw [UInt64.le_iff_toNat_le, m]; simp only [UInt64.reduceToNat]; somega
    rw [if_pos z', if_neg z, ← e]
    exact next_frame_cycle_spec h _ (by rw [e]; somega) hov

theorem lyc_schedule_disabled (p : Core) (cc : UInt64) (stat lyc : UInt8)
    (h : stat &&& 0x40 = 0 ∨ 154 ≤ lyc.toNat) : Irqs.schedule p stat lyc cc = DISABLED := by
  have c : ¬ (stat &&& 0x40 != 0 && lyc.toUInt64 < LINES_PER_FRAME) = true := by
    rw [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
    simp only [UInt8.toNat_toUInt64, LINES_PER_FRAME, UInt64.reduceToNat]
    rcases h with h | h
    · exact fun x => x.1 h
    · somega
  unfold Irqs.schedule
  rw [if_neg c]

theorem mode2_schedule_disabled (p : Core) (cc : UInt64) (stat : UInt8) (h : stat &&& 0x20 = 0) :
    Lcd.mode2_irq_schedule p stat cc = DISABLED := by
  unfold Lcd.mode2_irq_schedule
  rw [if_pos (by rw [h]; rfl)]

/-- The mode 2 interrupt: from frame position `143 × 456 + 452` on (and always when the mode 0
interrupt is on too) it is next due for line 0, at `153 × 456 + 454`; otherwise at line cycle 452
of the current line. -/
theorem mode2_schedule_spec {p : Core} {cc : UInt64} (h : Consistent p cc) (stat : UInt8)
    (hs : stat &&& 0x20 ≠ 0) (hov : p.ly_time.toNat + 2 ^ 20 < 2 ^ 64) :
    let F := p.ly.toNat * 456 + lineCycle p cc
    let t := (Lcd.mode2_irq_schedule p stat cc).toNat
    if (143 * 456 + 452 ≤ F ∧ F < 153 * 456 + 454) ∨ stat &&& 0x08 ≠ 0 then
      cc.toNat < t ∧ t ≤ cc.toNat + 70224 * step p ∧ AtFrame p t (153 * 456 + 454)
    else
      cc.toNat < t ∧ t ≤ cc.toNat + 456 * step p ∧ AtLine p t 452 := by
  intro F t
  have hF := frame_cycles_eq h
  have hle := lineCycle_le h
  have hly := h.ly_lt
  have cond : ((Lycnt.frame_cycles p cc - (143 * 456 + 452) <
      (153 * 456 + 454) - (143 * 456 + 452) || stat &&& 0x08 != 0) = true) ↔
      ((143 * 456 + 452 ≤ F ∧ F < 153 * 456 + 454) ∨ stat &&& 0x08 ≠ 0) := by
    rw [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
    apply or_congr_left
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, hF]
    simp only [UInt64.reduceMul, UInt64.reduceAdd, UInt64.reduceSub, UInt64.reduceToNat]
    show _ ↔ (65660 ≤ F ∧ F < 70222)
    have : F = p.ly.toNat * 456 + lineCycle p cc := rfl
    constructor
    · intro x; somega
    · intro x; have := x.1; have := x.2; somega
  have et : t = (Lcd.mode2_irq_schedule p stat cc).toNat := rfl
  unfold Lcd.mode2_irq_schedule at et
  rw [if_neg (by rw [beq_iff_eq]; exact hs)] at et
  dsimp only at et
  by_cases c : (143 * 456 + 452 ≤ F ∧ F < 153 * 456 + 454) ∨ stat &&& 0x08 ≠ 0
  · rw [if_pos c]
    rw [if_pos (cond.mpr c)] at et
    rw [et]
    exact next_frame_cycle_spec h (153 * 456 + 454) (by decide) hov
  · rw [if_neg c]
    rw [if_neg (fun x => c (cond.mp x))] at et
    rw [et]
    exact next_line_cycle_spec h 452 (by decide) (by decide) hov

/-! ## (b) The mode STAT reads -/

theorem i64_toInt (n : Nat) (h : n < 2 ^ 62) : (Int64.ofNat n).toInt = n := by
  apply Int64.toInt_ofNat_of_lt; somega

theorem i64_le {a b : Nat} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
    Int64.ofNat a ≤ Int64.ofNat b ↔ a ≤ b := by
  rw [Int64.le_iff_toInt_le, i64_toInt a ha, i64_toInt b hb]; exact Int.ofNat_le

theorem i64_lt {a b : Nat} (ha : a < 2 ^ 62) (hb : b < 2 ^ 62) :
    Int64.ofNat a < Int64.ofNat b ↔ a < b := by
  rw [Int64.lt_iff_toInt_lt, i64_toInt a ha, i64_toInt b hb]; exact Int.ofNat_lt

theorem i32_cast (x : UInt64) (h : x.toNat < 2 ^ 20) :
    x.toUInt32.toInt32.toInt64 = Int64.ofNat x.toNat := by
  have e1 : x.toUInt32.toBitVec.toNat = x.toNat := by
    show x.toUInt32.toNat = x.toNat
    rw [UInt64.toNat_toUInt32]; somega
  have e2 : x.toUInt32.toBitVec.toInt = (x.toNat : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, e1, if_pos (by somega)]
  show Int64.ofBitVec (BitVec.ofInt 64 x.toUInt32.toBitVec.toInt) = _
  rw [e2]
  rfl

theorem i64_shr (a : Nat) (h : a < 2 ^ 62) : (Int64.ofNat a) >>> (1 : Int64) = Int64.ofNat (a / 2) := by
  have e : ((1 : Int64).toBitVec.smod 64).toNat = 1 := by decide
  have v : (Int64.ofNat a).toBitVec.toInt = a := i64_toInt a h
  show Int64.ofBitVec (BitVec.ofInt 64 ((Int64.ofNat a).toBitVec.toInt >>>
    ((1 : Int64).toBitVec.smod 64).toNat)) = _
  rw [e, v]
  have : ((a : Int) >>> 1) = ((a / 2 : Nat) : Int) := by
    rw [Int.shiftRight_eq_div_pow]; somega
  rw [this]
  rfl

/-- The frame position: `LY × 456 + line cycle`. -/
def framePos (p : Core) (cc : UInt64) : Nat := p.ly.toNat * 456 + lineCycle p cc

/-- The closed form of the mode bits, on a state `q` already updated to `cc`. The mode 0 time of
the current line is `m0_time_of_current_line q cc`. -/
def modeAt (q : Core) (cc : UInt64) : UInt8 :=
  if 144 * 456 - 3 ≤ framePos q cc ∧ framePos q cc < 70224 - 3 then
    if 144 * 456 - 2 ≤ framePos q cc ∧ framePos q cc < 70224 - 4 + (step q - 1) then 1 else 0
  else if lineCycle q cc < 77 ∨ 453 ≤ lineCycle q cc then
    if Sprites.inactive_after_enable q (cc + 1) then 0 else 2
  else
    let r := Lcd.m0_time_of_current_line q cc
    if cc + 2 < r.2 ∧ Sprites.inactive_after_enable r.1 (cc + 1) = false then 3 else 0

/-- **STAT's mode bits** as `get_stat` reads them, with the LCD on. -/
theorem get_stat_mode (p : Core) (lyc : UInt8) (cc : UInt64)
    (hon : (p.lcdc &&& 0x80 == 0) = false) (h : Consistent (Lcd.update p cc) cc) :
    (Lcd.get_stat p lyc cc).2 &&& 3 = modeAt (Lcd.update p cc) cc := by
  unfold Lcd.get_stat
  rw [if_neg (by rw [hon]; decide)]
  dsimp only
  unfold modeAt framePos
  generalize Lcd.update p cc = q at h ⊢
  have hly := h.ly_lt
  have hle := lineCycle_le h
  have hn := h.near
  have es := step_le q
  have ha : ahead q cc ≤ 912 := by unfold ahead; somega
  have hsub := sub_toNat h
  have et : Lcd.time_to_next_ly q cc = Int64.ofNat (ahead q cc) := by
    unfold Lcd.time_to_next_ly
    rw [i32_cast _ (by rw [hsub]; somega), hsub]
  have eline : (456 : Int64) - (if q.ds then Lcd.time_to_next_ly q cc >>> (1 : Int64)
      else Lcd.time_to_next_ly q cc) = Int64.ofNat (lineCycle q cc) := by
    have e456 : (456 : Int64) = Int64.ofNat 456 := rfl
    have : (if q.ds then Lcd.time_to_next_ly q cc >>> (1 : Int64) else Lcd.time_to_next_ly q cc) =
        Int64.ofNat (ahead q cc / step q) := by
      rw [et]; unfold step
      cases q.ds
      · simp only [Bool.false_eq_true, if_false, Nat.div_one]
      · simp only [if_true]; exact i64_shr _ (by somega)
    have le : ahead q cc / step q ≤ 456 :=
      Nat.div_le_of_le_mul (by unfold ahead; rw [Nat.mul_comm]; exact hn)
    rw [this, e456, ← Int64.ofNat_sub _ _ le]
    rfl
  rw [eline]
  have elyn : q.ly.toUInt64.toInt64 = Int64.ofNat q.ly.toNat := by
    apply Int64.toBitVec_inj.mp
    rw [Int64.toBitVec_ofNat']
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat]
    show q.ly.toNat = q.ly.toNat % 2 ^ 64
    somega
  have eframe : q.ly.toUInt64.toInt64 * 456 + Int64.ofNat (lineCycle q cc) =
      Int64.ofNat (q.ly.toNat * 456 + lineCycle q cc) := by
    have e456 : (456 : Int64) = Int64.ofNat 456 := rfl
    rw [elyn, e456, ← Int64.ofNat_mul, ← Int64.ofNat_add]
  rw [eframe]
  have eds : (Lcd.dsu q).toInt64 = Int64.ofNat (step q - 1) := by
    unfold Lcd.dsu step; cases q.ds <;> rfl
  have v1 : (VRES * 456).toInt64 - 3 = Int64.ofNat 65661 := by decide
  have v2 : FRAME_CYCLES.toInt64 - 3 = Int64.ofNat 70221 := by decide
  have v3 : (VRES * 456).toInt64 - 2 = Int64.ofNat 65662 := by decide
  have v4 : FRAME_CYCLES.toInt64 - 4 + (Lcd.dsu q).toInt64 = Int64.ofNat (70220 + (step q - 1)) := by
    have : FRAME_CYCLES.toInt64 - 4 = Int64.ofNat 70220 := by decide
    rw [this, eds, ← Int64.ofNat_add]
  have v5 : (77 : Int64) = Int64.ofNat 77 := rfl
  have v6 : (456 : Int64) - 3 = Int64.ofNat 453 := by decide
  rw [v1, v2, v3, v5, v6]
  have hF : q.ly.toNat * 456 + lineCycle q cc < 2 ^ 62 := by somega
  have hL : lineCycle q cc < 2 ^ 62 := by somega
  simp only [ge_iff_le, i64_le (by somega : 65661 < 2 ^ 62) hF, i64_lt hF (by somega : 70221 < 2 ^ 62),
    i64_le (by somega : 65662 < 2 ^ 62) hF,
    i64_lt hL (by somega : 77 < 2 ^ 62), i64_le (by somega : 453 < 2 ^ 62) hL]
  have t1 : (144 * 456 - 3 : Nat) = 65661 := rfl
  have t2 : (70224 - 3 : Nat) = 70221 := rfl
  have t3 : (144 * 456 - 2 : Nat) = 65662 := rfl
  have t4 : (70224 - 4 : Nat) = 70220 := rfl
  rw [t1, t2, t3, t4]
  by_cases vb : 65661 ≤ q.ly.toNat * 456 + lineCycle q cc ∧ q.ly.toNat * 456 + lineCycle q cc < 70221
  · have vb' : (decide (65661 ≤ q.ly.toNat * 456 + lineCycle q cc) &&
        decide (q.ly.toNat * 456 + lineCycle q cc < 70221)) = true := by
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact vb
    rw [if_pos vb]
    simp only [vb', if_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false]
    rw [v4]
    simp only [i64_lt hF (by somega : 70220 + (step q - 1) < 2 ^ 62), Bool.and_eq_true,
      decide_eq_true_eq]
    by_cases m1 : 65662 ≤ q.ly.toNat * 456 + lineCycle q cc ∧
        q.ly.toNat * 456 + lineCycle q cc < 70220 + (step q - 1)
    · rw [if_pos m1]; split <;> decide
    · rw [if_neg m1]; split <;> decide
  · have vb' : (decide (65661 ≤ q.ly.toNat * 456 + lineCycle q cc) &&
        decide (q.ly.toNat * 456 + lineCycle q cc < 70221)) = false := by
      rw [Bool.eq_false_iff, Ne, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact vb
    rw [if_neg vb]
    by_cases m2 : lineCycle q cc < 77 ∨ 453 ≤ lineCycle q cc
    · have m2' : (decide (lineCycle q cc < 77) || decide (453 ≤ lineCycle q cc)) = true := by
        rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact m2
      rw [if_pos m2]
      simp only [vb', m2', Bool.false_eq_true, if_false, if_true, Bool.not_true, Bool.not_false,
        Bool.and_false, Bool.and_true]
      cases Sprites.inactive_after_enable q (cc + 1) <;>
        simp only [Bool.false_eq_true, if_false, if_true, Bool.not_true, Bool.not_false] <;>
        split <;> decide
    · have m2' : (decide (lineCycle q cc < 77) || decide (453 ≤ lineCycle q cc)) = false := by
        rw [Bool.eq_false_iff, Ne, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact m2
      rw [if_neg m2]
      simp only [vb', m2', Bool.false_eq_true, if_false, if_true, Bool.not_false,
        Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      by_cases m3 : cc + 2 < (Lcd.m0_time_of_current_line q cc).2 ∧
          Sprites.inactive_after_enable (Lcd.m0_time_of_current_line q cc).1 (cc + 1) = false
      · simp only [if_pos m3]; split <;> decide
      · simp only [if_neg m3]; split <;> decide

/-! ### The mode sequence of a frame (not just after the display was enabled) -/

theorem mode_oam_scan (q : Core) (cc : UInt64) (hi : Sprites.inactive_after_enable q (cc + 1) = false)
    (hl : q.ly.toNat < 144) (hc : lineCycle q cc < 77 ∨ (453 ≤ lineCycle q cc ∧ q.ly.toNat < 143))
    (hle : lineCycle q cc ≤ 456) : modeAt q cc = 2 := by
  unfold modeAt framePos
  rw [if_neg (by somega), if_pos (by somega), hi]; rfl

theorem mode_draw_hblank (q : Core) (cc : UInt64) (hl : q.ly.toNat < 144)
    (h1 : 77 ≤ lineCycle q cc) (h2 : lineCycle q cc < 453) :
    modeAt q cc =
      let r := Lcd.m0_time_of_current_line q cc
      if cc + 2 < r.2 ∧ Sprites.inactive_after_enable r.1 (cc + 1) = false then 3 else 0 := by
  unfold modeAt framePos
  rw [if_neg (by somega), if_neg (by somega)]

/-- Lines 144..153: mode 1 from frame cycle `144 × 456 − 2` (line 143, cycle 454) to
`70224 − 4` (`+1` at double speed). -/
theorem mode_vblank (q : Core) (cc : UInt64) (h1 : 144 * 456 - 2 ≤ framePos q cc)
    (h2 : framePos q cc < 70224 - 4 + (step q - 1)) : modeAt q cc = 1 := by
  have := step_le q
  unfold modeAt
  rw [if_pos (by somega), if_pos ⟨h1, h2⟩]

/-- The two dots around mode 1 read mode 0. -/
theorem mode_vblank_edges (q : Core) (cc : UInt64)
    (h : framePos q cc = 144 * 456 - 3 ∨
      (70224 - 4 + (step q - 1) ≤ framePos q cc ∧ framePos q cc < 70224 - 3)) :
    modeAt q cc = 0 := by
  have := step_le q
  unfold modeAt
  rw [if_pos (by somega), if_neg (by somega)]

/-- The last three dots of line 153 read mode 2 (line 0's OAM scan). -/
theorem mode_line153_end (q : Core) (cc : UInt64) (hi : Sprites.inactive_after_enable q (cc + 1) = false)
    (hl : q.ly.toNat = 153) (hc : 453 ≤ lineCycle q cc) : modeAt q cc = 2 := by
  unfold modeAt framePos
  rw [if_neg (by somega), if_pos (by somega), hi]; rfl

/-! ## (d) VRAM, palette and OAM blocking

All on the state `q = update p cc`, which is where each of these functions looks. -/

/-- The current line's mode 0 time. -/
def m0Time (q : Core) (cc : UInt64) : UInt64 := (Lcd.m0_time_of_current_line q cc).2

theorem lc_plus_ds {q : Core} {cc : UInt64} (h : Consistent q cc) :
    ((Lycnt.line_cycles q cc).toUInt64 + Lcd.dsu q).toNat = lineCycle q cc + (step q - 1) := by
  have hle := lineCycle_le h
  have e : (Lcd.dsu q).toNat = step q - 1 := by unfold Lcd.dsu step; cases q.ds <;> rfl
  have := step_le q
  rw [UInt64.toNat_add, UInt32.toNat_toUInt64, line_cycles_eq h, e, Nat.mod_eq_of_lt (by somega)]

theorem ge_vres (q : Core) : (q.ly.toUInt64 ≥ VRES) ↔ 144 ≤ q.ly.toNat := by
  rw [ge_iff_le, UInt64.le_iff_toNat_le]
  simp only [VRES, UInt8.toNat_toUInt64, UInt64.reduceToNat]

theorem vram_readable_blocked (p : Core) (cc : UInt64)
    (hon : ((Lcd.update p cc).lcdc &&& 0x80 == 0) = false) (h : Consistent (Lcd.update p cc) cc) :
    let q := Lcd.update p cc
    (Lcd.vram_readable p cc).2 = false ↔
      q.ly.toNat < 144 ∧
      Sprites.inactive_after_enable q (cc + 1 - Lcd.cgbu q + Lcd.dsu q) = false ∧
      76 + (if q.cgb then 3 else 0) ≤ lineCycle q cc + (step q - 1) ∧
      cc + 2 < m0Time q cc := by
  unfold Lcd.vram_readable m0Time Lcd.inactive
  dsimp only
  generalize Lcd.update p cc = q at h hon ⊢
  have e3 : (76 + 3 * Lcd.cgbu q).toNat = 76 + (if q.cgb then 3 else 0) := by
    unfold Lcd.cgbu; cases q.cgb <;> rfl
  have c3 : ((Lycnt.line_cycles q cc).toUInt64 + Lcd.dsu q < 76 + 3 * Lcd.cgbu q) ↔
      lineCycle q cc + (step q - 1) < 76 + (if q.cgb then 3 else 0) := by
    rw [UInt64.lt_iff_toNat_lt, lc_plus_ds h, e3]
  simp only [hon, Bool.false_or, decide_eq_true_eq, ge_vres]
  by_cases a : 144 ≤ q.ly.toNat
  · rw [if_pos a]; exact ⟨fun x => by simp at x, fun x => by somega⟩
  · rw [if_neg a]
    cases b : Sprites.inactive_after_enable q (cc + 1 - Lcd.cgbu q + Lcd.dsu q)
    · simp only [Bool.false_eq_true, if_false, true_and]
      by_cases c : (Lycnt.line_cycles q cc).toUInt64 + Lcd.dsu q < 76 + 3 * Lcd.cgbu q
      · rw [if_pos c]
        rw [c3] at c
        exact ⟨fun x => by simp at x, fun x => by somega⟩
      · rw [if_neg c]
        rw [c3] at c
        rw [decide_eq_false_iff_not, ge_iff_le, UInt64.not_le]
        exact ⟨fun x => ⟨by somega, by somega, x⟩, fun x => x.2.2⟩
    · simp

theorem vram_writable_blocked (p : Core) (cc : UInt64)
    (hon : ((Lcd.update p cc).lcdc &&& 0x80 == 0) = false) (h : Consistent (Lcd.update p cc) cc) :
    let q := Lcd.update p cc
    (Lcd.vram_writable p cc).2 = false ↔
      q.ly.toNat < 144 ∧
      Sprites.inactive_after_enable q (cc + 1 - Lcd.cgbu q + Lcd.dsu q) = false ∧
      79 ≤ lineCycle q cc + (step q - 1) ∧
      cc + 2 < m0Time q cc := by
  unfold Lcd.vram_writable m0Time Lcd.inactive
  dsimp only
  generalize Lcd.update p cc = q at h hon ⊢
  have c3 : ((Lycnt.line_cycles q cc).toUInt64 + Lcd.dsu q < 79) ↔
      lineCycle q cc + (step q - 1) < 79 := by
    rw [UInt64.lt_iff_toNat_lt, lc_plus_ds h]; rfl
  simp only [hon, Bool.false_or, decide_eq_true_eq, ge_vres]
  by_cases a : 144 ≤ q.ly.toNat
  · rw [if_pos a]; exact ⟨fun x => by simp at x, fun x => by somega⟩
  · rw [if_neg a]
    cases b : Sprites.inactive_after_enable q (cc + 1 - Lcd.cgbu q + Lcd.dsu q)
    · simp only [Bool.false_eq_true, if_false, true_and]
      by_cases c : (Lycnt.line_cycles q cc).toUInt64 + Lcd.dsu q < 79
      · rw [if_pos c]
        rw [c3] at c
        exact ⟨fun x => by simp at x, fun x => by somega⟩
      · rw [if_neg c]
        rw [c3] at c
        rw [decide_eq_false_iff_not, ge_iff_le, UInt64.not_le]
        exact ⟨fun x => ⟨by somega, by somega, x⟩, fun x => x.2.2⟩
    · simp

/-- CGB palettes: blocked from line cycle 80 until two cycles *after* mode 0's time. -/
theorem cgbp_blocked (p : Core) (cc : UInt64)
    (hon : ((Lcd.update p cc).lcdc &&& 0x80 == 0) = false) (h : Consistent (Lcd.update p cc) cc) :
    let q := Lcd.update p cc
    (Lcd.cgbp_accessible p cc).2 = false ↔
      q.ly.toNat < 144 ∧
      Sprites.inactive_after_enable q cc = false ∧
      80 ≤ lineCycle q cc + (step q - 1) ∧
      cc < m0Time q cc + 2 := by
  unfold Lcd.cgbp_accessible m0Time Lcd.inactive
  dsimp only
  generalize Lcd.update p cc = q at h hon ⊢
  have c3 : ((Lycnt.line_cycles q cc).toUInt64 + Lcd.dsu q < 80) ↔
      lineCycle q cc + (step q - 1) < 80 := by
    rw [UInt64.lt_iff_toNat_lt, lc_plus_ds h]; rfl
  simp only [hon, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq, ge_vres]
  by_cases a : 144 ≤ q.ly.toNat
  · rw [if_pos (Or.inl a)]; exact ⟨fun x => by simp at x, fun x => by somega⟩
  · cases b : Sprites.inactive_after_enable q cc
    · rw [if_neg (by simp [a])]
      by_cases c : (Lycnt.line_cycles q cc).toUInt64 + Lcd.dsu q < 80
      · rw [if_pos c]
        rw [c3] at c
        exact ⟨fun x => by simp at x, fun x => by somega⟩
      · rw [if_neg c]
        rw [c3] at c
        rw [decide_eq_false_iff_not, ge_iff_le, UInt64.not_le]
        exact ⟨fun x => ⟨by somega, rfl, by somega, x⟩, fun x => x.2.2.2⟩
    · rw [if_pos (Or.inr rfl)]; simp

theorem lc_u64 {q : Core} {cc : UInt64} (h : Consistent q cc) :
    ((Lycnt.line_cycles q cc).toUInt64).toNat = lineCycle q cc := by
  rw [UInt32.toNat_toUInt64, line_cycles_eq h]

theorem vblank_lines (q : Core) :
    (decide (q.ly.toUInt64 ≥ VRES - 1) && decide (q.ly.toUInt64 < LINES_PER_FRAME - 1)) = false ↔
      q.ly.toNat < 143 ∨ 153 ≤ q.ly.toNat := by
  rw [Bool.eq_false_iff, Ne, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ge_iff_le,
    UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt]
  simp only [VRES, LINES_PER_FRAME, UInt64.reduceSub, UInt64.reduceToNat, UInt8.toNat_toUInt64]
  by_cases h : q.ly.toNat < 143
  · exact ⟨fun _ => Or.inl h, fun _ x => by somega⟩
  · exact ⟨fun x => Or.inr (Nat.le_of_not_lt fun y => x ⟨by somega, y⟩), fun x y => by somega⟩

/-- OAM reads. The "just enabled" test looks at the state before the update, 4 cycles ahead; the
last `4 − ds` cycles of a line belong to the next line. -/
theorem oam_readable_blocked (p : Core) (cc : UInt64) (hon : (p.lcdc &&& 0x80 == 0) = false)
    (h : Consistent (Lcd.update p cc) cc) :
    let q := Lcd.update p cc
    (Lcd.oam_readable p cc).2 = false ↔
      Sprites.inactive_after_enable p (cc + 4) = false ∧
      if 456 ≤ lineCycle q cc + 4 - (step q - 1) then q.ly.toNat < 143 ∨ 153 ≤ q.ly.toNat
      else q.ly.toNat < 144 ∧ cc + 2 < m0Time q cc := by
  unfold Lcd.oam_readable m0Time Lcd.inactive
  dsimp only
  cases b : Sprites.inactive_after_enable p (cc + 4)
  case true => simp
  case false =>
    simp only [hon, Bool.or_false, Bool.false_eq_true, if_false, true_and]
    generalize Lcd.update p cc = q at h ⊢
    have es := step_le q
    have hle := lineCycle_le h
    have ed : (Lcd.dsu q).toNat = step q - 1 := by unfold Lcd.dsu step; cases q.ds <;> rfl
    have c1 : ((Lycnt.line_cycles q cc).toUInt64 + 4 - Lcd.dsu q ≥ 456) ↔
        456 ≤ lineCycle q cc + 4 - (step q - 1) := by
      have e4 : ((Lycnt.line_cycles q cc).toUInt64 + 4).toNat = lineCycle q cc + 4 := by
        rw [UInt64.toNat_add, lc_u64 h]; simp only [UInt64.reduceToNat]; somega
      rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le, e4, ed]
      · rfl
      · rw [UInt64.le_iff_toNat_le, e4, ed]; somega
    by_cases c : 456 ≤ lineCycle q cc + 4 - (step q - 1)
    · rw [if_pos (c1.mpr c), if_pos c]; exact vblank_lines q
    · rw [if_neg (fun x => c (c1.mp x)), if_neg c]
      simp only [ge_vres]
      by_cases a : 144 ≤ q.ly.toNat
      · rw [if_pos a]; exact ⟨fun x => by simp at x, fun x => by somega⟩
      · rw [if_neg a, decide_eq_false_iff_not, ge_iff_le, UInt64.not_le]
        exact ⟨fun x => ⟨by somega, x⟩, fun x => x.2⟩

/-- OAM writes: the last `3 + cgb` cycles of a line belong to the next line; on DMG line cycle 76
is writable. -/
theorem oam_writable_blocked (p : Core) (cc : UInt64) (hon : (p.lcdc &&& 0x80 == 0) = false)
    (h : Consistent (Lcd.update p cc) cc) :
    let q := Lcd.update p cc
    (Lcd.oam_writable p cc).2 = false ↔
      Sprites.inactive_after_enable p (cc + 4 + Lcd.dsu p) = false ∧
      if 456 ≤ lineCycle q cc + 3 + (if q.cgb then 1 else 0) then
        q.ly.toNat < 143 ∨ 153 ≤ q.ly.toNat
      else q.ly.toNat < 144 ∧ cc + 2 < m0Time q cc ∧ ¬(lineCycle q cc = 76 ∧ q.cgb = false) := by
  unfold Lcd.oam_writable m0Time Lcd.inactive
  dsimp only
  cases b : Sprites.inactive_after_enable p (cc + 4 + Lcd.dsu p)
  case true => simp
  case false =>
    simp only [hon, Bool.or_false, Bool.false_eq_true, if_false, true_and]
    generalize Lcd.update p cc = q at h ⊢
    have hle := lineCycle_le h
    have c1 : ((Lycnt.line_cycles q cc).toUInt64 + 3 + Lcd.cgbu q ≥ 456) ↔
        456 ≤ lineCycle q cc + 3 + (if q.cgb then 1 else 0) := by
      have ed : (Lcd.cgbu q).toNat = (if q.cgb then 1 else 0) := by
        unfold Lcd.cgbu; cases q.cgb <;> rfl
      have : (if q.cgb then 1 else 0 : Nat) ≤ 1 := by split <;> somega
      have e4 : ((Lycnt.line_cycles q cc).toUInt64 + 3 + Lcd.cgbu q).toNat =
          lineCycle q cc + 3 + (if q.cgb then 1 else 0) := by
        rw [UInt64.toNat_add, UInt64.toNat_add, lc_u64 h, ed]; simp only [UInt64.reduceToNat]; somega
      rw [ge_iff_le, UInt64.le_iff_toNat_le, e4]; rfl
    have c76 : ((Lycnt.line_cycles q cc).toUInt64 == 76 && !q.cgb) = true ↔
        (lineCycle q cc = 76 ∧ q.cgb = false) := by
      rw [Bool.and_eq_true, beq_iff_eq, ← UInt64.toNat_inj, lc_u64 h, Bool.not_eq_true']
      simp only [UInt64.reduceToNat]
    by_cases c : 456 ≤ lineCycle q cc + 3 + (if q.cgb then 1 else 0)
    · rw [if_pos (c1.mpr c), if_pos c]; exact vblank_lines q
    · rw [if_neg (fun x => c (c1.mp x)), if_neg c]
      simp only [ge_vres]
      by_cases a : 144 ≤ q.ly.toNat
      · rw [if_pos a]; exact ⟨fun x => by simp at x, fun x => by somega⟩
      · rw [if_neg a]
        show (decide (cc + 2 ≥ (Lcd.m0_time_of_current_line q cc).2) ||
          ((Lycnt.line_cycles q cc).toUInt64 == 76 && !q.cgb)) = false ↔ _
        rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, ge_iff_le, UInt64.not_le,
          ← Bool.not_eq_true, c76]
        exact ⟨fun x => ⟨by somega, x⟩, fun x => x.2⟩

/-! ### Blocking and the STAT mode

`get_stat_mode` reads `modeAt q cc` at the same `cc` on the same `q`. -/

/-- A state in which the display is not just enabled stays so for the comparisons at `cc + k`. -/
theorem not_inactive {q : Core} {a : UInt64} (h : q.oam_lu.toNat ≤ a.toNat) :
    Sprites.inactive_after_enable q a = false := by
  unfold Sprites.inactive_after_enable
  rw [decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt]; somega

theorem modeAt_three {q : Core} {cc : UInt64} (hy : q.ly.toNat < 154) (h : modeAt q cc = 3) :
    q.ly.toNat < 144 ∧ 77 ≤ lineCycle q cc ∧ lineCycle q cc < 453 ∧ cc + 2 < m0Time q cc := by
  unfold modeAt framePos at h
  unfold m0Time
  dsimp only at h
  by_cases a : 144 * 456 - 3 ≤ q.ly.toNat * 456 + lineCycle q cc ∧
      q.ly.toNat * 456 + lineCycle q cc < 70224 - 3
  · rw [if_pos a] at h; split at h <;> exact absurd h (by decide)
  · rw [if_neg a] at h
    replace a := Decidable.not_and_iff_or_not.mp a
    by_cases b : lineCycle q cc < 77 ∨ 453 ≤ lineCycle q cc
    · rw [if_pos b] at h; split at h <;> exact absurd h (by decide)
    · rw [if_neg b] at h
      by_cases c : cc + 2 < (Lcd.m0_time_of_current_line q cc).2 ∧
          Sprites.inactive_after_enable (Lcd.m0_time_of_current_line q cc).1 (cc + 1) = false
      · exact ⟨by somega, by somega, by somega, c.1⟩
      · rw [if_neg c] at h; exact absurd h (by decide)

theorem toNat_add_small {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by rw [UInt64.toNat_add, Nat.mod_eq_of_lt h]

/-- DMG: while STAT reads mode 3, VRAM is blocked for reads (not just after the display was
enabled). On CGB only from line cycle `79 − ds` on. -/
theorem mode3_vram_blocked (p : Core) (cc : UInt64)
    (hon : ((Lcd.update p cc).lcdc &&& 0x80 == 0) = false) (h : Consistent (Lcd.update p cc) cc)
    (hcc : cc.toNat + 2 < 2 ^ 64) (hlu : (Lcd.update p cc).oam_lu.toNat ≤ cc.toNat)
    (hm : modeAt (Lcd.update p cc) cc = 3)
    (hcgb : (Lcd.update p cc).cgb = true → 79 ≤ lineCycle (Lcd.update p cc) cc +
      (step (Lcd.update p cc) - 1)) :
    (Lcd.vram_readable p cc).2 = false := by
  obtain ⟨h1, h2, _, h4⟩ := modeAt_three h.ly_lt hm
  refine (vram_readable_blocked p cc hon h).mpr ⟨h1, not_inactive ?_, ?_, h4⟩
  · generalize Lcd.update p cc = q at hlu ⊢
    have one : (cc + 1).toNat = cc.toNat + 1 := toNat_add_small (by simp; somega)
    have key : cc.toNat ≤ (cc + 1 - Lcd.cgbu q + Lcd.dsu q).toNat := by
      have a : (cc + 1 - Lcd.cgbu q).toNat = cc.toNat + 1 - (if q.cgb then 1 else 0) := by
        have e : (Lcd.cgbu q).toNat = (if q.cgb then 1 else 0) := by
          unfold Lcd.cgbu; cases q.cgb <;> rfl
        have : (if q.cgb then 1 else 0 : Nat) ≤ 1 := by split <;> somega
        rw [UInt64.toNat_sub_of_le, one, e]
        rw [UInt64.le_iff_toNat_le, one, e]; somega
      have b : (Lcd.dsu q).toNat ≤ 1 := by unfold Lcd.dsu; cases q.ds <;> decide
      have : (if q.cgb then 1 else 0 : Nat) ≤ 1 := by split <;> somega
      rw [toNat_add_small (by rw [a]; somega), a]; somega
    somega
  · cases c : (Lcd.update p cc).cgb
    · simp only [Bool.false_eq_true, if_false]; somega
    · simp only [if_true]; exact hcgb c

/-- While STAT reads mode 3, CGB palettes are blocked from line cycle `80 − ds` on. -/
theorem mode3_cgbp_blocked (p : Core) (cc : UInt64)
    (hon : ((Lcd.update p cc).lcdc &&& 0x80 == 0) = false) (h : Consistent (Lcd.update p cc) cc)
    (hcc : cc.toNat + 2 < 2 ^ 64) (hm0 : (m0Time (Lcd.update p cc) cc).toNat + 2 < 2 ^ 64)
    (hlu : (Lcd.update p cc).oam_lu.toNat ≤ cc.toNat) (hm : modeAt (Lcd.update p cc) cc = 3)
    (h80 : 80 ≤ lineCycle (Lcd.update p cc) cc + (step (Lcd.update p cc) - 1)) :
    (Lcd.cgbp_accessible p cc).2 = false := by
  obtain ⟨h1, _, _, h4⟩ := modeAt_three h.ly_lt hm
  refine (cgbp_blocked p cc hon h).mpr ⟨h1, not_inactive hlu, h80, ?_⟩
  have two : (cc + 2).toNat = cc.toNat + 2 := toNat_add_small (by simp; somega)
  rw [UInt64.lt_iff_toNat_lt] at h4 ⊢
  rw [toNat_add_small (by simpa using hm0)]
  simp only [UInt64.reduceToNat]
  somega

/-- Mode 0 on a visible line, between the OAM scan and the line's end: VRAM is accessible. -/
theorem mode0_vram_accessible (p : Core) (cc : UInt64)
    (hon : ((Lcd.update p cc).lcdc &&& 0x80 == 0) = false) (h : Consistent (Lcd.update p cc) cc)
    (hl : (Lcd.update p cc).ly.toNat < 144) (h1 : 77 ≤ lineCycle (Lcd.update p cc) cc)
    (h2 : lineCycle (Lcd.update p cc) cc < 453)
    (hi : Sprites.inactive_after_enable (Lcd.m0_time_of_current_line (Lcd.update p cc) cc).1
      (cc + 1) = false)
    (hm : modeAt (Lcd.update p cc) cc = 0) :
    (Lcd.vram_readable p cc).2 = true ∧ (Lcd.vram_writable p cc).2 = true := by
  rw [mode_draw_hblank _ _ hl h1 h2] at hm
  dsimp only at hm
  have nm : ¬ cc + 2 < m0Time (Lcd.update p cc) cc := by
    intro x
    rw [if_pos ⟨x, hi⟩] at hm
    exact absurd hm (by decide)
  constructor
  · rw [← Bool.not_eq_false]
    intro x
    exact nm ((vram_readable_blocked p cc hon h).mp x).2.2.2
  · rw [← Bool.not_eq_false]
    intro x
    exact nm ((vram_writable_blocked p cc hon h).mp x).2.2.2

/-- On lines 144..153 VRAM and the palettes are accessible. -/
theorem vblank_vram_accessible (p : Core) (cc : UInt64)
    (hon : ((Lcd.update p cc).lcdc &&& 0x80 == 0) = false) (h : Consistent (Lcd.update p cc) cc)
    (hl : 144 ≤ (Lcd.update p cc).ly.toNat) :
    (Lcd.vram_readable p cc).2 = true ∧ (Lcd.vram_writable p cc).2 = true ∧
      (Lcd.cgbp_accessible p cc).2 = true := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Bool.not_eq_false] <;> intro x
  · have := ((vram_readable_blocked p cc hon h).mp x).1; somega
  · have := ((vram_writable_blocked p cc hon h).mp x).1; somega
  · have := ((cgbp_blocked p cc hon h).mp x).1; somega

/-- Mode 2 in the last dots of a line (the next line's OAM scan): OAM is blocked. -/
theorem mode2_end_oam_blocked (p : Core) (cc : UInt64) (hon : (p.lcdc &&& 0x80 == 0) = false)
    (h : Consistent (Lcd.update p cc) cc) (hcc : cc.toNat + 8 < 2 ^ 64)
    (hlu : p.oam_lu.toNat ≤ cc.toNat) (h1 : 453 ≤ lineCycle (Lcd.update p cc) cc)
    (hl : (Lcd.update p cc).ly.toNat < 143 ∨ (Lcd.update p cc).ly.toNat = 153) :
    (Lcd.oam_readable p cc).2 = false ∧ (Lcd.oam_writable p cc).2 = false := by
  have four : (cc + 4).toNat = cc.toNat + 4 := toNat_add_small (by simp; somega)
  have es := step_le (Lcd.update p cc)
  have d : (Lcd.dsu p).toNat ≤ 1 := by unfold Lcd.dsu; cases p.ds <;> decide
  constructor
  · refine (oam_readable_blocked p cc hon h).mpr ⟨not_inactive (by somega), ?_⟩
    rw [if_pos (by somega)]; somega
  · refine (oam_writable_blocked p cc hon h).mpr ⟨not_inactive ?_, ?_⟩
    · rw [toNat_add_small (by somega), four]; somega
    · rw [if_pos (by somega)]; somega

/-- Mode 2 at the start of a line, while mode 0 is still ahead: OAM reads are blocked, and writes
except on DMG at line cycle 76. -/
theorem mode2_start_oam_blocked (p : Core) (cc : UInt64) (hon : (p.lcdc &&& 0x80 == 0) = false)
    (h : Consistent (Lcd.update p cc) cc) (hcc : cc.toNat + 8 < 2 ^ 64)
    (hlu : p.oam_lu.toNat ≤ cc.toNat) (h1 : lineCycle (Lcd.update p cc) cc < 77)
    (hl : (Lcd.update p cc).ly.toNat < 144) (hm0 : cc + 2 < m0Time (Lcd.update p cc) cc) :
    (Lcd.oam_readable p cc).2 = false ∧
      (¬(lineCycle (Lcd.update p cc) cc = 76 ∧ (Lcd.update p cc).cgb = false) →
        (Lcd.oam_writable p cc).2 = false) := by
  have four : (cc + 4).toNat = cc.toNat + 4 := toNat_add_small (by simp; somega)
  have d : (Lcd.dsu p).toNat ≤ 1 := by unfold Lcd.dsu; cases p.ds <;> decide
  constructor
  · refine (oam_readable_blocked p cc hon h).mpr ⟨not_inactive (by somega), ?_⟩
    rw [if_neg (by somega)]; exact ⟨hl, hm0⟩
  · intro x
    refine (oam_writable_blocked p cc hon h).mpr ⟨not_inactive ?_, ?_⟩
    · rw [toNat_add_small (by somega), four]; somega
    · have : (if (Lcd.update p cc).cgb then 1 else 0 : Nat) ≤ 1 := by split <;> somega
      rw [if_neg (by somega)]; exact ⟨hl, hm0, x⟩

end Ratboy.Ppu.LcdTheorems
