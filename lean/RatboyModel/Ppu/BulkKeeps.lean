/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.QuickBulk
/-! # What one dot keeps

Simple facts that one dot of the timing core (`Ppu.dot_core`, and `afterDot` of the console)
keeps: the pixel-pipeline flag `r717_pixels`, the IRQ lines, LY below 154 and an empty pending
pixel count. -/

namespace Ratboy.Ppu

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick Ratboy.Quick.Behind Ratboy.Quick.Lib

/-! ## Helpers: the renderer, `flush` and `refresh_ev_next` keep `r717_pixels` and LY -/

theorem bk_flush_r717 (p : Core) (v : Video) : (Ppu.flush p v).1.r717_pixels = p.r717_pixels :=
  congrArg LcdView.r717_pixels (flush_view p v)

theorem bk_flush_ly (p : Core) (v : Video) : (Ppu.flush p v).1.ly = p.ly :=
  congrArg LcdView.ly (flush_view p v)

theorem bk_flush_pend (p : Core) (v : Video) : (Ppu.flush p v).1.pend_n = 0 := by
  unfold Ppu.flush; rfl

theorem bk_refresh_ly (p : Core) : (Ppu.refresh_ev_next p).ly = p.ly := by
  unfold Ppu.refresh_ev_next; rfl

theorem bk_refresh_r717 (p : Core) : (Ppu.refresh_ev_next p).r717_pixels = p.r717_pixels := by
  unfold Ppu.refresh_ev_next; rfl

theorem bk_render_r717 (p : Core) (cc : UInt64) : (Render.update p cc).r717_pixels = p.r717_pixels :=
  congrArg LcdView.r717_pixels (Render.update_lcdView p cc)

theorem bk_render_ly (p : Core) (cc : UInt64) : (Render.update p cc).ly = p.ly :=
  congrArg LcdView.ly (Render.update_lcdView p cc)

theorem bk_ly_event_r717 (p : Core) : (Lycnt.ly_event p).r717_pixels = p.r717_pixels := by
  unfold Lycnt.ly_event; rfl

/-! ## The event `mem_event` keeps `r717_pixels` and LY

`BkLV a b p`: `p` has `r717_pixels = a` and LY `= b`. The port of `M1At.mem_event`. -/

structure BkLV (a : Bool) (b : UInt8) (p : Core) : Prop where
  r : p.r717_pixels = a
  y : p.ly = b

section LV
variable {a : Bool} {b : UInt8}

theorem BkLV.of_view {p q : Core} (h : BkLV a b p) (hv : q.lcdView = p.lcdView) : BkLV a b q :=
  ⟨(congrArg LcdView.r717_pixels hv).trans h.r, (congrArg LcdView.ly hv).trans h.y⟩

theorem BkLV.set_ev {p : Core} (h : BkLV a b p) (i : Nat) (w : UInt64) : BkLV a b (Lcd.set_ev p i w) :=
  ⟨h.r, h.y⟩

theorem BkLV.flag_irq {p : Core} (h : BkLV a b p) (c : UInt8) (t : UInt64) : BkLV a b (Lcd.flag_irq p c t) :=
  ⟨h.r, h.y⟩

theorem BkLV.ite {c : Prop} [Decidable c] {x y : Core} (hx : BkLV a b x) (hy : BkLV a b y) :
    BkLV a b (if c then x else y) := by split <;> assumption

theorem BkLV.predict {p : Core} (h : BkLV a b p) (x : UInt32) : BkLV a b (Predict.predicted_next_xpos_time p x).1 :=
  h.of_view (Predict.predicted_next_xpos_time_lcdView p x)

theorem BkLV.mode3 {p : Core} (h : BkLV a b p) : BkLV a b (Lcd.mode3_cycles_change p) := by
  unfold Lcd.mode3_cycles_change
  dsimp only
  have h0 : BkLV a b { p with next_m0_time := 0 } := ⟨h.r, h.y⟩
  have key : ∀ q : Core, BkLV a b q → BkLV a b (if (q.evAt EV_HDMA != DISABLED && q.evAt EV_HDMA > q.last_m0_time) = true then
      Lcd.set_ev { (Predict.predicted_next_xpos_time q 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time q 167).2 } EV_HDMA
        (Predict.predicted_next_xpos_time q 167).2
    else q) := by
    intro q h1
    refine BkLV.ite (BkLV.set_ev ?_ EV_HDMA _) h1
    exact ⟨(h1.predict 167).r, (h1.predict 167).y⟩
  exact key _ (BkLV.ite ((h0.predict 166).set_ev EV_M0IRQ _) h0)

theorem BkLV.mem_event {p : Core} (h : BkLV a b p) (idx : Nat) (t : UInt64) :
    BkLV a b (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split
  · exact ⟨h.r, h.y⟩
  · have h1 : BkLV a b (Irqs.lyc_do_event p).1 := ⟨h.r, h.y⟩
    exact (BkLV.ite (h1.flag_irq 2 t) h1).set_ev _ _
  · have h1 : BkLV a b (Sprites.do_event p t).1 := h.of_view (Sprites.do_event_lcdView p t)
    exact (h1.set_ev _ _).mode3
  · have h1 : BkLV a b (Lcd.flag_hdma_video p) := by
      unfold Lcd.flag_hdma_video; split
      · exact ⟨h.r, h.y⟩
      · exact h
    have h2 := h1.predict 167
    dsimp only
    refine BkLV.set_ev ?_ EV_HDMA _
    exact ⟨h2.r, h2.y⟩
  · unfold Lcd.mode2_irq_event
    dsimp only
    refine BkLV.set_ev ?_ _ _
    refine BkLV.ite (BkLV.flag_irq ?_ _ _) ?_ <;> exact ⟨h.r, h.y⟩
  · dsimp only
    have h1 : BkLV a b (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 := ⟨h.r, h.y⟩
    have h2 : BkLV a b (if (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2 = true then
        Lcd.flag_irq (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 2 t
      else (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1) := BkLV.ite (h1.flag_irq 2 t) h1
    exact BkLV.ite ((h2.predict 166).set_ev _ _) (h2.set_ev _ _)
  · exact (h.flag_irq 2 0).set_ev _ _
  · dsimp only
    refine BkLV.set_ev (BkLV.mode3 ?_) _ _
    exact ⟨h.r, h.y⟩

end LV

theorem bk_mem_r717 (p : Core) (idx : Nat) (t : UInt64) :
    (Lcd.mem_event p idx t).r717_pixels = p.r717_pixels :=
  (BkLV.mem_event (show BkLV p.r717_pixels p.ly p from ⟨rfl, rfl⟩) idx t).r

theorem bk_mem_ly (p : Core) (idx : Nat) (t : UInt64) : (Lcd.mem_event p idx t).ly = p.ly :=
  (BkLV.mem_event (show BkLV p.r717_pixels p.ly p from ⟨rfl, rfl⟩) idx t).y

/-! ## The event loop and `Lcd.update` -/

section Loop
attribute [local irreducible] Render.update Lcd.mem_event Predict.predicted_next_xpos_time Sprites.do_event

theorem bk_update_loop_r717 (cc : UInt64) (fuel : Nat) (p : Core) :
    (Lcd.update_loop fuel p cc).r717_pixels = p.r717_pixels := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    unfold Lcd.update_loop
    generalize Lcd.next_mem_event p = me
    by_cases h1 : p.ev_ly ≤ me.1
    · simp only [h1, if_true]
      split
      · rfl
      · refine (ih _).trans ?_
        exact (bk_ly_event_r717 _).trans (bk_render_r717 p p.ev_ly)
    · simp only [h1, if_false]
      split
      · rfl
      · refine (ih _).trans ?_
        exact (bk_mem_r717 _ _ _).trans (bk_render_r717 p me.1)

theorem bk_update_loop_ly (cc : UInt64) (fuel : Nat) :
    ∀ (p : Core), p.ly.toNat < 154 → (Lcd.update_loop fuel p cc).ly.toNat < 154 := by
  induction fuel with
  | zero => intro p h; simpa only [Lcd.update_loop] using h
  | succ fuel ih =>
    intro p h
    unfold Lcd.update_loop
    generalize Lcd.next_mem_event p = me
    by_cases h1 : p.ev_ly ≤ me.1
    · simp only [h1, if_true]
      split
      · exact h
      · refine ih _ ?_
        have hR : (Render.update p p.ev_ly).ly.toNat < 154 := by rw [bk_render_ly]; exact h
        show (Lycnt.ly_event (Render.update p p.ev_ly)).ly.toNat < 154
        rw [LcdTheorems.ly_event_ly_toNat _ hR]
        exact Nat.mod_lt _ (by decide)
    · simp only [h1, if_false]
      split
      · exact h
      · refine ih _ ?_
        show (Lcd.mem_event (Render.update p me.1) me.2 me.1).ly.toNat < 154
        rw [bk_mem_ly, bk_render_ly]
        exact h

theorem bk_update_r717 (p : Core) (cc : UInt64) : (Lcd.update p cc).r717_pixels = p.r717_pixels := by
  unfold Lcd.update
  split
  · rfl
  · exact (bk_render_r717 _ _).trans (bk_update_loop_r717 cc _ p)

theorem bk_update_ly (p : Core) (cc : UInt64) (h : p.ly.toNat < 154) : (Lcd.update p cc).ly.toNat < 154 := by
  unfold Lcd.update
  split
  · exact h
  · rw [bk_render_ly]
    exact bk_update_loop_ly cc 10000 p h

end Loop

/-! ## One dot -/

attribute [local irreducible] Lcd.update Ppu.flush Ppu.refresh_ev_next in
/-- A dot keeps `r717_pixels`. -/
theorem dot_core_r717 (p : Core) (v : Video) : (Ppu.dot_core p v).1.r717_pixels = p.r717_pixels := by
  have key : ∀ (c : UInt64) (q : Core), (Ppu.flush (if c < q.ev_next then Render.update q c
      else Ppu.refresh_ev_next (Lcd.update q c)) v).1.r717_pixels = q.r717_pixels := by
    intro c q
    rw [bk_flush_r717]
    split
    · exact bk_render_r717 _ _
    · rw [bk_refresh_r717]; exact bk_update_r717 _ _
  unfold Ppu.dot_core
  dsimp only
  generalize (if p.ds then (2 : UInt64) else 1) = step
  split
  · generalize (if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) = frame
    by_cases c : p.off_cycles + step ≥ frame
    · rw [if_pos c]
    · rw [if_neg c]
  · exact key (p.cc + step) { p with hblank_edge := false, vblank_edge := false, cc := p.cc + step }

attribute [local irreducible] Lcd.update Ppu.flush Ppu.refresh_ev_next in
/-- A dot keeps LY below 154. -/
theorem dot_core_ly (p : Core) (v : Video) (h : p.ly.toNat < 154) : (Ppu.dot_core p v).1.ly.toNat < 154 := by
  have key : ∀ (c : UInt64) (q : Core), q.ly.toNat < 154 → (Ppu.flush (if c < q.ev_next then Render.update q c
      else Ppu.refresh_ev_next (Lcd.update q c)) v).1.ly.toNat < 154 := by
    intro c q hq
    rw [bk_flush_ly]
    split
    · rw [bk_render_ly]; exact hq
    · rw [bk_refresh_ly]; exact bk_update_ly q c hq
  unfold Ppu.dot_core
  dsimp only
  generalize (if p.ds then (2 : UInt64) else 1) = step
  split
  · generalize (if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) = frame
    by_cases c : p.off_cycles + step ≥ frame
    · rw [if_pos c]; exact h
    · rw [if_neg c]; exact h
  · exact key (p.cc + step) { p with hblank_edge := false, vblank_edge := false, cc := p.cc + step } h

attribute [local irreducible] Lcd.update Ppu.flush Ppu.refresh_ev_next in
/-- A dot leaves the pending pixel count at zero (`hr` is not needed: the flush clears it). -/
theorem dot_core_pend (p : Core) (v : Video) (hr : p.r717_pixels = false) (h : p.pend_n = 0) :
    (Ppu.dot_core p v).1.pend_n = 0 := by
  unfold Ppu.dot_core
  dsimp only
  generalize (if p.ds then (2 : UInt64) else 1) = step
  split
  · generalize (if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) = frame
    by_cases c : p.off_cycles + step ≥ frame
    · rw [if_pos c]; exact h
    · rw [if_neg c]; exact h
  · exact bk_flush_pend _ v

/-! ## One console dot (`afterDot`) -/

theorem afterDot_r717 (u : Unit) : (afterDot u).ppu.r717_pixels = u.ppu.r717_pixels := by
  show (afterDot u).ppu.toCore.r717_pixels = _
  rw [afterDot_core]
  exact dot_core_r717 _ _

theorem afterDot_irq (u : Unit) : (afterDot u).ppu.irq = 0 ∧ (afterDot u).ppu.irq_time = DISABLED := by
  have e := afterDot_core u
  exact ⟨congrArg (fun c : Core => c.irq) e, congrArg (fun c : Core => c.irq_time) e⟩

theorem afterDot_ly (u : Unit) (h : u.ppu.ly.toNat < 154) : (afterDot u).ppu.ly.toNat < 154 := by
  show (afterDot u).ppu.toCore.ly.toNat < 154
  rw [afterDot_core]
  exact dot_core_ly _ _ h

theorem afterDot_pend (u : Unit) (hr : u.ppu.r717_pixels = false) (h : u.ppu.pend_n = 0) :
    (afterDot u).ppu.pend_n = 0 := by
  show (afterDot u).ppu.toCore.pend_n = 0
  rw [afterDot_core]
  exact dot_core_pend _ _ hr h

end Ratboy.Ppu
