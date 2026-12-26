/-
The memory events of lcd.rt that need the mode-0 prediction: the model (`Ppu/Lcd.lean`) computes
the functions of `Spec/PpuLcd.lean` (the contracts of `mem_event`, `mode3_cycles_change` and
`schedule_all`). SPDX-License-Identifier: GPL-2.0-only.
-/
import RatboyModel.LinkLemmas
import RatboyModel.Ppu.Lcd
import RatboyModel.Ppu.LinkPredict
import RatboyModel.Spec.PpuLcd

namespace Ratboy.Ppu.LinkLcdEvents

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Lcd
open RatboyModel.Spec RatboyModel.Spec.PpuLcd
open RatboyModel.Prelude
open Ratboy.Ppu.LinkLcd (ev_abs flag_irq_link flag_hdma_video_link mode2_irq_event_link mode1_irq_schedule_link mode2_irq_schedule_link)
open Ratboy.Ppu.LinkCore (w64_add shl_ds_link lyc_do_event_state_link lyc_do_event_flag_link
  lyc_reschedule_link ms_do_m0_flag_link ms_do_m1_flag_link)
open Ratboy.Ppu.LinkSprites (do_event_link do_event_result_link schedule_link)
open Ratboy.Ppu.LinkPredict (predicted_next_xpos_time_link)

attribute [local irreducible] Ratboy.Ppu.Predict.predicted_next_xpos_time Ratboy.Ppu.Sprites.schedule
  Ratboy.Ppu.Irqs.lyc_reschedule Ratboy.Ppu.Lcd.mode1_irq_schedule Ratboy.Ppu.Lcd.mode2_irq_schedule

theorem set_ev_link (p : Core) (i : Nat) (v : UInt64) :
    absCore (set_ev p i v) = PpuLcd.set_ev (absCore p) i v.toNat := by
  have e : (p.ev.set! i v).toList.map UInt64.toNat =
      (p.ev.toList.map UInt64.toNat).set i v.toNat := by
    rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]
  show { absCore p with ev := (p.ev.set! i v).toList.map UInt64.toNat } =
    { absCore p with ev := (p.ev.toList.map UInt64.toNat).set i v.toNat }
  rw [e]

theorem disabled_link : DISABLED.toNat = PpuIrqs.disabled := rfl

theorem bne_disabled (x : UInt64) :
    (x != DISABLED) = !(Nat.beq x.toNat PpuIrqs.disabled) := by
  unfold bne
  rw [Ratboy.Ppu.LinkCore.u64_beq, disabled_link, Ratboy.beq_dec]

theorem gt_link (a b : UInt64) : decide (a > b) = Nat.blt b.toNat a.toNat := by
  rw [Ratboy.blt_dec]
  exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt

theorem predict_ly (p : Core) (x : UInt32) :
    (Predict.predicted_next_xpos_time p x).1.ly = p.ly :=
  congrArg LcdView.ly (Ratboy.Ppu.Predict.predicted_next_xpos_time_lcdView p x)

theorem predict_ev_link (p : Core) (i : Nat) (x : UInt32) (hl : p.ly.toNat ≤ 153)
    (hx : x.toNat ≤ 200) :
    absCore (set_ev (Predict.predicted_next_xpos_time p x).1 i
        (Predict.predicted_next_xpos_time p x).2) =
      PpuLcd.predict_ev (absCore p) i x.toNat := by
  have h := predicted_next_xpos_time_link p x hl hx
  unfold PpuLcd.predict_ev
  dsimp only
  rw [set_ev_link, ← h]

theorem predict_m0_link (p : Core) (hl : p.ly.toNat ≤ 153) :
    absCore { (Predict.predicted_next_xpos_time p 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time p 167).2 } =
      PpuLcd.predict_m0 (absCore p) := by
  have h := predicted_next_xpos_time_link p 167 hl (by decide)
  have k : (167 : UInt32).toNat = 167 := rfl
  rw [k] at h
  unfold PpuLcd.predict_m0
  dsimp only
  rw [← h]
  rfl

theorem predict_hdma_link (p : Core) (hl : p.ly.toNat ≤ 153) :
    absCore (set_ev { (Predict.predicted_next_xpos_time p 167).1 with
          next_m0_time := (Predict.predicted_next_xpos_time p 167).2 } EV_HDMA
        (Predict.predicted_next_xpos_time p 167).2) =
      PpuLcd.predict_hdma (absCore p) := by
  unfold PpuLcd.predict_hdma
  dsimp only
  rw [set_ev_link, ← predict_m0_link p hl]
  rfl

theorem mode3_m0_link (q : Core) (hl : q.ly.toNat ≤ 153) :
    absCore (if (q.evAt EV_M0IRQ != DISABLED && decide (q.evAt EV_M0IRQ > q.now)) = true
        then set_ev (Predict.predicted_next_xpos_time q 166).1 EV_M0IRQ
          (Predict.predicted_next_xpos_time q 166).2 else q) =
      PpuLcd.mode3_m0 (absCore q) := by
  have n : (absCore q).now = q.now.toNat := rfl
  have c : (q.evAt EV_M0IRQ != DISABLED && decide (q.evAt EV_M0IRQ > q.now)) =
      ((!(Nat.beq (PpuIrqs.ev_at (absCore q) 7) PpuIrqs.disabled)) &&
        Nat.blt (absCore q).now (PpuIrqs.ev_at (absCore q) 7)) := by
    rw [bne_disabled, gt_link, n, ev_abs]; rfl
  unfold PpuLcd.mode3_m0
  dsimp only
  rw [← c]
  cases (q.evAt EV_M0IRQ != DISABLED && decide (q.evAt EV_M0IRQ > q.now))
  · rfl
  · exact predict_ev_link q 7 166 hl (by decide)

theorem mode3_m0_ly (q : Core) (c : Bool) :
    (if c = true then set_ev (Predict.predicted_next_xpos_time q 166).1 EV_M0IRQ
        (Predict.predicted_next_xpos_time q 166).2 else q).ly = q.ly := by
  cases c
  · rfl
  · exact predict_ly q 166

theorem mode3_hdma_link (s : Core) (hl : s.ly.toNat ≤ 153) :
    absCore (if (s.evAt EV_HDMA != DISABLED && decide (s.evAt EV_HDMA > s.last_m0_time)) = true
        then set_ev { (Predict.predicted_next_xpos_time s 167).1 with
            next_m0_time := (Predict.predicted_next_xpos_time s 167).2 } EV_HDMA
          (Predict.predicted_next_xpos_time s 167).2 else s) =
      PpuLcd.mode3_hdma (absCore s) := by
  have n : (absCore s).last_m0_time = s.last_m0_time.toNat := rfl
  have c : (s.evAt EV_HDMA != DISABLED && decide (s.evAt EV_HDMA > s.last_m0_time)) =
      ((!(Nat.beq (PpuIrqs.ev_at (absCore s) 5) PpuIrqs.disabled)) &&
        Nat.blt (absCore s).last_m0_time (PpuIrqs.ev_at (absCore s) 5)) := by
    rw [bne_disabled, gt_link, n, ev_abs]; rfl
  unfold PpuLcd.mode3_hdma
  dsimp only
  rw [← c]
  cases (s.evAt EV_HDMA != DISABLED && decide (s.evAt EV_HDMA > s.last_m0_time))
  · rfl
  · exact predict_hdma_link s hl

theorem mode3_cycles_change_link (p : Core) (hl : p.ly.toNat ≤ 153) :
    absCore (mode3_cycles_change p) = PpuLcd.mode3_cycles_change (absCore p) := by
  have z : absCore { p with next_m0_time := 0 } = { absCore p with next_m0_time := 0 } := rfl
  have hl0 : ({ p with next_m0_time := 0 } : Core).ly.toNat ≤ 153 := hl
  show _ = PpuLcd.mode3_hdma (PpuLcd.mode3_m0 (absCore { p with next_m0_time := 0 }))
  rw [← mode3_m0_link _ hl0]
  refine mode3_hdma_link _ ?_
  rw [mode3_m0_ly]; exact hl0

theorem mem_m1_link (p : Core) (t : UInt64) :
    absCore (mem_event p 2 t) = PpuLcd.mem_m1 (absCore p) t.toNat := by
  have f := ms_do_m1_flag_link p p.stat_reg
  have a : (absCore p).stat_reg = p.stat_reg.toNat := rfl
  have s : absCore (Irqs.ms_do_m1 p p.stat_reg).1 =
      PpuIrqs.ms_set (absCore p) (absCore p).ms_lyc p.stat_reg.toNat := rfl
  have step : ∀ bits : UInt8, ∀ n : Nat, bits.toNat = n →
      absCore { set_ev (flag_irq (Irqs.ms_do_m1 p p.stat_reg).1 bits t) EV_M1IRQ
          (t + Render.shl_ds (flag_irq (Irqs.ms_do_m1 p p.stat_reg).1 bits t) FRAME_CYCLES)
        with vblank_edge := true } =
      { PpuLcd.set_ev (PpuLcd.flag_irq (PpuIrqs.ms_set (absCore p) (absCore p).ms_lyc p.stat_reg.toNat)
            n t.toNat) 2
          (PpuLycnt.w64 (t.toNat + PpuLycnt.shl_ds (PpuLcd.flag_irq
            (PpuIrqs.ms_set (absCore p) (absCore p).ms_lyc p.stat_reg.toNat) n t.toNat) 70224))
        with vblank_edge := true } := by
    intro bits n hn
    rw [← hn, ← s, ← flag_irq_link]
    generalize flag_irq (Irqs.ms_do_m1 p p.stat_reg).1 bits t = q
    have v : (t + Render.shl_ds q FRAME_CYCLES).toNat =
        PpuLycnt.w64 (t.toNat + PpuLycnt.shl_ds (absCore q) 70224) := by
      have k : FRAME_CYCLES.toNat = 70224 := rfl
      rw [w64_add, shl_ds_link, k]
    rw [← v, ← set_ev_link]
    rfl
  unfold PpuLcd.mem_m1
  dsimp only
  rw [a, ← f]
  show absCore { set_ev (flag_irq (Irqs.ms_do_m1 p p.stat_reg).1
        (if (Irqs.ms_do_m1 p p.stat_reg).2 then 3 else 1) t) EV_M1IRQ
        (t + Render.shl_ds (flag_irq (Irqs.ms_do_m1 p p.stat_reg).1
          (if (Irqs.ms_do_m1 p p.stat_reg).2 then 3 else 1) t) FRAME_CYCLES)
      with vblank_edge := true } = _
  cases (Irqs.ms_do_m1 p p.stat_reg).2
  · exact step 1 1 rfl
  · exact step 3 3 rfl

theorem mem_lyc_link (p : Core) (t : UInt64) (hl : p.ly.toNat ≤ 153) :
    absCore (mem_event p 3 t) = PpuLcd.mem_lyc (absCore p) t.toNat := by
  unfold PpuLcd.mem_lyc
  dsimp only
  rw [← lyc_do_event_state_link p hl, ← lyc_do_event_flag_link]
  show absCore (set_ev (if (Irqs.lyc_do_event p).2 then flag_irq (Irqs.lyc_do_event p).1 2 t
      else (Irqs.lyc_do_event p).1) EV_LYCIRQ
      (if (Irqs.lyc_do_event p).2 then flag_irq (Irqs.lyc_do_event p).1 2 t
      else (Irqs.lyc_do_event p).1).lyc_time) = _
  have k : (2 : UInt8).toNat = 2 := rfl
  cases (Irqs.lyc_do_event p).2
  · simp only [Bool.false_eq_true, if_false]
    rw [set_ev_link]; rfl
  · simp only [if_true]
    rw [set_ev_link, flag_irq_link, k]; rfl

theorem do_event_ly (p : Core) (t : UInt64) : (Sprites.do_event p t).1.ly = p.ly := by
  have h := congrArg LcdView.ly (Ratboy.Ppu.Sprites.do_event_lcdView p t)
  simpa only [Core.lcdView] using h

attribute [local irreducible] Sprites.do_event Ratboy.Ppu.Lcd.mode3_cycles_change

theorem mem_spritemap_link (p : Core) (t : UInt64) (hl : p.ly.toNat ≤ 153) :
    absCore (mem_event p 4 t) = PpuLcd.mem_spritemap (absCore p) t.toNat := by
  have e : mem_event p 4 t = mode3_cycles_change
      (set_ev (Sprites.do_event p t).1 EV_SPRITEMAP (Sprites.do_event p t).2) := by
    unfold Lcd.mem_event
    rfl
  have l := do_event_ly p t
  have a := do_event_link p t
  have b := do_event_result_link p t
  rw [e]
  generalize Sprites.do_event p t = r at l a b ⊢
  have h : (set_ev r.1 EV_SPRITEMAP r.2).ly.toNat ≤ 153 := by
    show r.1.ly.toNat ≤ 153
    rw [l]; exact hl
  unfold PpuLcd.mem_spritemap
  dsimp only
  rw [← a, ← b, mode3_cycles_change_link _ h, set_ev_link]
  rfl

theorem mem_hdma_link (p : Core) (t : UInt64) (hl : p.ly.toNat ≤ 153) :
    absCore (mem_event p 5 t) = PpuLcd.predict_hdma (PpuLcd.flag_hdma_video (absCore p)) := by
  have h : (flag_hdma_video p).ly.toNat ≤ 153 := by
    unfold Lcd.flag_hdma_video
    cases p.cpu_halted <;> exact hl
  rw [← flag_hdma_video_link]
  exact predict_hdma_link _ h

theorem mem_m0_link (p : Core) (t : UInt64) (hl : p.ly.toNat ≤ 153) :
    absCore (mem_event p 7 t) = PpuLcd.mem_m0 (absCore p) t.toNat := by
  have f := ms_do_m0_flag_link p p.ly p.stat_reg p.lyc_src
  have q : absCore (if (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2
        then flag_irq (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 2 t
        else (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1) =
      PpuLcd.mem_m0_flagged (absCore p) t.toNat ∧
      (if (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2
        then flag_irq (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 2 t
        else (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1).ly = p.ly := by
    have a : (absCore p).lyc_src = p.lyc_src.toNat := rfl
    have b : (absCore p).stat_reg = p.stat_reg.toNat := rfl
    have c : (absCore p).ly = p.ly.toNat := rfl
    have s : absCore (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 =
        PpuIrqs.ms_set (absCore p) p.lyc_src.toNat p.stat_reg.toNat := rfl
    have k : (2 : UInt8).toNat = 2 := rfl
    unfold PpuLcd.mem_m0_flagged
    dsimp only
    rw [a, b, c, ← f, ← s]
    cases (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2
    · exact ⟨rfl, rfl⟩
    · simp only [if_true]
      exact ⟨by rw [flag_irq_link, k], rfl⟩
  unfold PpuLcd.mem_m0
  dsimp only
  rw [← q.1]
  show absCore (if (if (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2
        then flag_irq (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 2 t
        else (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1).stat_reg &&& 0x08 != 0 then _ else _) = _
  have hq := q.2
  generalize (if (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2
    then flag_irq (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 2 t
    else (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1) = s at hq ⊢
  have c : (s.stat_reg &&& 0x08 != 0) = !(Nat.beq (Nat.land (absCore s).stat_reg 8) 0) := by
    have e : (absCore s).stat_reg = s.stat_reg.toNat := rfl
    unfold bne
    rw [Ratboy.beq8, UInt8.toNat_and, e]
    rfl
  rw [← c]
  cases (s.stat_reg &&& 0x08 != 0)
  · simp only [Bool.false_eq_true, if_false]
    rw [set_ev_link]; rfl
  · simp only [if_true]
    exact predict_ev_link s 7 166 (by rw [hq]; exact hl) (by decide)

theorem mem_oneshot_link (p : Core) (t : UInt64) :
    absCore (mem_event p 0 t) = PpuLcd.set_ev (PpuLcd.flag_irq (absCore p) 2 0) 0 PpuIrqs.disabled := by
  have k : (2 : UInt8).toNat = 2 := rfl
  have z : (0 : UInt64).toNat = 0 := rfl
  rw [← disabled_link, ← k, ← z, ← flag_irq_link, ← set_ev_link]
  rfl

theorem mem_wy2_link (p : Core) (hl : p.ly.toNat ≤ 153) :
    absCore (set_ev (mode3_cycles_change { p with wy2 := p.wy }) EV_ONESHOT_UPDATEWY2 DISABLED) =
      PpuLcd.mem_wy2 (absCore p) := by
  have z : absCore { p with wy2 := p.wy } = { absCore p with wy2 := (absCore p).wy } := rfl
  unfold PpuLcd.mem_wy2
  dsimp only
  show _ = PpuLcd.set_ev (PpuLcd.mode3_cycles_change (absCore { p with wy2 := p.wy })) 1
    PpuIrqs.disabled
  rw [← mode3_cycles_change_link { p with wy2 := p.wy } hl, set_ev_link]
  rfl

theorem mem_event_link (p : Core) (idx : Nat) (t : UInt64) (hl : p.ly.toNat ≤ 153) :
    absCore (mem_event p idx t) = PpuLcd.mem_event (absCore p) idx t.toNat := by
  match idx with
  | 0 => exact mem_oneshot_link p t
  | 1 => exact mem_wy2_link p hl
  | 2 => exact mem_m1_link p t
  | 3 => exact mem_lyc_link p t hl
  | 4 => exact mem_spritemap_link p t hl
  | 5 => exact mem_hdma_link p t hl
  | 6 => exact mode2_irq_event_link p t
  | 7 => exact mem_m0_link p t hl
  | n + 8 => exact mem_wy2_link p hl

theorem schedule_events_link (p : Core) (cc : UInt64) (hl : p.ly.toNat ≤ 153) :
    absCore (let p := set_ev p EV_SPRITEMAP (Sprites.schedule p cc)
      let p := set_ev p EV_LYCIRQ p.lyc_time
      let p := set_ev p EV_M1IRQ (mode1_irq_schedule p cc)
      set_ev p EV_M2IRQ (mode2_irq_schedule p p.stat_reg cc)) =
      PpuLcd.schedule_events (absCore p) cc.toNat := by
  unfold PpuLcd.schedule_events
  dsimp only
  rw [← schedule_link, ← set_ev_link]
  generalize h1 : set_ev p 4 (Sprites.schedule p cc) = a
  have ha : a.ly.toNat ≤ 153 := by rw [← h1]; exact hl
  have e1 : (absCore a).lyc_time = a.lyc_time.toNat := rfl
  rw [e1, ← set_ev_link]
  generalize h2 : set_ev a 3 a.lyc_time = b
  have hb : b.ly.toNat ≤ 153 := by rw [← h2]; exact ha
  rw [← mode1_irq_schedule_link b cc hb, ← set_ev_link]
  generalize h3 : set_ev b 2 (mode1_irq_schedule b cc) = c
  have hc : c.ly.toNat ≤ 153 := by rw [← h3]; exact hb
  have e2 : (absCore c).stat_reg = c.stat_reg.toNat := rfl
  rw [e2, ← mode2_irq_schedule_link c c.stat_reg cc hc, ← set_ev_link]
  simp only [EV_SPRITEMAP, EV_LYCIRQ, EV_M1IRQ, EV_M2IRQ, h1, h2, h3]

theorem schedule_m0_link (p : Core) (from_m0 : Bool) (hl : p.ly.toNat ≤ 153) :
    absCore (if (if from_m0 then p.evAt EV_M0IRQ != DISABLED else p.stat_reg &&& 0x08 != 0) = true
        then set_ev (Predict.predicted_next_xpos_time p 166).1 EV_M0IRQ
          (Predict.predicted_next_xpos_time p 166).2 else p) =
      PpuLcd.schedule_m0 (absCore p) from_m0 := by
  have go : ∀ c : Bool, absCore (if c = true
        then set_ev (Predict.predicted_next_xpos_time p 166).1 EV_M0IRQ
          (Predict.predicted_next_xpos_time p 166).2 else p) =
      (match c with | true => PpuLcd.predict_ev (absCore p) 7 166 | false => absCore p) := by
    intro c
    cases c
    · rfl
    · exact predict_ev_link p 7 166 hl (by decide)
  cases from_m0
  · have c : (p.stat_reg &&& 0x08 != 0) = !(Nat.beq (Nat.land (absCore p).stat_reg 8) 0) := by
      have e : (absCore p).stat_reg = p.stat_reg.toNat := rfl
      unfold bne
      rw [Ratboy.beq8, UInt8.toNat_and, e]
      rfl
    unfold PpuLcd.schedule_m0
    dsimp only
    simp only [Bool.false_eq_true, if_false]
    rw [c]
    cases h : (!(Nat.beq (Nat.land (absCore p).stat_reg 8) 0))
    · rfl
    · exact predict_ev_link p 7 166 hl (by decide)
  · have c : (p.evAt EV_M0IRQ != DISABLED) =
        !(Nat.beq (PpuIrqs.ev_at (absCore p) 7) PpuIrqs.disabled) := by
      rw [bne_disabled, ev_abs]; rfl
    unfold PpuLcd.schedule_m0
    dsimp only
    simp only [if_true]
    rw [c]
    cases h : (!(Nat.beq (PpuIrqs.ev_at (absCore p) 7) PpuIrqs.disabled))
    · rfl
    · exact predict_ev_link p 7 166 hl (by decide)

theorem schedule_hdma_link (p : Core) :
    absCore (if (p.evAt EV_HDMA != DISABLED) = true then set_ev p EV_HDMA p.next_m0_time else p) =
      PpuLcd.schedule_hdma (absCore p) := by
  have c : (p.evAt EV_HDMA != DISABLED) =
      !(Nat.beq (PpuIrqs.ev_at (absCore p) 5) PpuIrqs.disabled) := by
    rw [bne_disabled, ev_abs]; rfl
  have e : (absCore p).next_m0_time = p.next_m0_time.toNat := rfl
  unfold PpuLcd.schedule_hdma
  dsimp only
  rw [← c, e]
  cases (p.evAt EV_HDMA != DISABLED)
  · rfl
  · exact set_ev_link p 5 p.next_m0_time

-- The steps of the model's `schedule_all`, named so that each is linked on its own.
def all_predicted (p : Core) : Core :=
  { (Predict.predicted_next_xpos_time p 167).1 with
    next_m0_time := (Predict.predicted_next_xpos_time p 167).2 }

def all_lyc (p : Core) (cc : UInt64) : Core :=
  { Irqs.lyc_reschedule p cc with ev_ly := (Irqs.lyc_reschedule p cc).ly_time }

def all_events (p : Core) (cc : UInt64) : Core :=
  let p := set_ev p EV_SPRITEMAP (Sprites.schedule p cc)
  let p := set_ev p EV_LYCIRQ p.lyc_time
  let p := set_ev p EV_M1IRQ (mode1_irq_schedule p cc)
  set_ev p EV_M2IRQ (mode2_irq_schedule p p.stat_reg cc)

def all_m0 (p : Core) (from_m0 : Bool) : Core :=
  if (if from_m0 then p.evAt EV_M0IRQ != DISABLED else p.stat_reg &&& 0x08 != 0) = true
  then set_ev (Predict.predicted_next_xpos_time p 166).1 EV_M0IRQ
    (Predict.predicted_next_xpos_time p 166).2 else p

def all_hdma (p : Core) : Core :=
  if (p.evAt EV_HDMA != DISABLED) = true then set_ev p EV_HDMA p.next_m0_time else p

theorem schedule_all_eq (p : Core) (cc : UInt64) (from_m0 : Bool) :
    schedule_all p cc from_m0 =
      all_hdma (all_m0 (all_events (all_lyc (all_predicted p) cc) cc) from_m0) := by
  unfold Lcd.schedule_all all_hdma all_m0 all_events all_lyc all_predicted
  rfl

theorem all_predicted_ly (p : Core) : (all_predicted p).ly = p.ly :=
  predict_ly p 167

theorem all_lyc_ly (p : Core) (cc : UInt64) : (all_lyc p cc).ly = p.ly := by
  unfold all_lyc
  show (Irqs.lyc_reschedule p cc).ly = p.ly
  unfold Irqs.lyc_reschedule
  rfl

theorem all_events_ly (p : Core) (cc : UInt64) : (all_events p cc).ly = p.ly := by
  dsimp only [all_events, Lcd.set_ev]

theorem all_lyc_link (p : Core) (cc : UInt64) (hl : p.ly.toNat ≤ 153) :
    absCore (all_lyc p cc) =
      { PpuIrqs.lyc_reschedule (absCore p) cc.toNat with
        ev_ly := (PpuIrqs.lyc_reschedule (absCore p) cc.toNat).ly_time } := by
  rw [← lyc_reschedule_link p cc hl]
  unfold all_lyc
  generalize Irqs.lyc_reschedule p cc = q
  rfl

theorem all_events_link (p : Core) (cc : UInt64) (hl : p.ly.toNat ≤ 153) :
    absCore (all_events p cc) = PpuLcd.schedule_events (absCore p) cc.toNat :=
  schedule_events_link p cc hl

attribute [local irreducible] PpuLcd.predict_m0 PpuIrqs.lyc_reschedule PpuLcd.schedule_events
  PpuLcd.schedule_m0 PpuLcd.schedule_hdma

theorem spec_all_eq (q : PpuState.PpuCore) (t : Nat) (f : Bool) :
    PpuLcd.schedule_hdma (PpuLcd.schedule_m0 (PpuLcd.schedule_events
      { PpuIrqs.lyc_reschedule (PpuLcd.predict_m0 q) t with
        ev_ly := (PpuIrqs.lyc_reschedule (PpuLcd.predict_m0 q) t).ly_time } t) f) =
      PpuLcd.schedule_all q t f := by
  unfold PpuLcd.schedule_all
  rfl

theorem schedule_all_link (p : Core) (cc : UInt64) (from_m0 : Bool) (hl : p.ly.toNat ≤ 153) :
    absCore (schedule_all p cc from_m0) = PpuLcd.schedule_all (absCore p) cc.toNat from_m0 := by
  have ha : (all_predicted p).ly.toNat ≤ 153 := by rw [all_predicted_ly]; exact hl
  have hb : (all_lyc (all_predicted p) cc).ly.toNat ≤ 153 := by rw [all_lyc_ly]; exact ha
  have hc : (all_events (all_lyc (all_predicted p) cc) cc).ly.toNat ≤ 153 := by
    rw [all_events_ly]; exact hb
  have m0 : ∀ q : Core, q.ly.toNat ≤ 153 →
      absCore (all_m0 q from_m0) = PpuLcd.schedule_m0 (absCore q) from_m0 :=
    fun q h => schedule_m0_link q from_m0 h
  have hd : ∀ q : Core, absCore (all_hdma q) = PpuLcd.schedule_hdma (absCore q) :=
    fun q => schedule_hdma_link q
  have pr : absCore (all_predicted p) = PpuLcd.predict_m0 (absCore p) := predict_m0_link p hl
  rw [schedule_all_eq, hd, m0 _ hc, all_events_link _ cc hb, all_lyc_link _ cc ha, pr]
  exact spec_all_eq _ _ _

end Ratboy.Ppu.LinkLcdEvents
