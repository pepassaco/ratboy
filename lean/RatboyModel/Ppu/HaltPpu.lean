/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.HaltLcd
import RatboyModel.Ppu.Frame
import RatboyModel.Ppu.RenderTheorems
/-! **The halt flag.** With no OAM DMA and HBlank DMA off, `Ppu.dot` does not read
`cpu_halted`: `Ppu.dot_set_halted`. -/

namespace Ratboy.Ppu
attribute [local irreducible] Render.update Lcd.mem_event Lcd.update_loop Lcd.update Ppu.flush
set_option maxHeartbeats 400000

/-- The OAM DMA flag is `ob`, HBlank DMA off. -/
structure NoDmaB (ob : Bool) (p : Core) : Prop where
  oam_dma : p.oam_dma = ob
  hdma : p.evAt EV_HDMA = DISABLED

/-- No OAM DMA, HBlank DMA off. -/
abbrev NoDma := NoDmaB false

variable {ob : Bool}

theorem le_disabled (x : UInt64) : x ≤ DISABLED := by
  have h : DISABLED.toNat = 2 ^ 64 - 1 := by unfold DISABLED; rfl
  rw [UInt64.le_iff_toNat_le, h]
  exact Nat.le_sub_one_of_lt x.toNat_lt

theorem next_mem_event_go_idx (p : Core) (n i : Nat) (best : UInt64) (x : Nat) :
    (Lcd.next_mem_event_go p n i best x).2 = x ∨
      (i ≤ (Lcd.next_mem_event_go p n i best x).2 ∧ (Lcd.next_mem_event_go p n i best x).2 < i + n) := by
  induction n generalizing i best x with
  | zero => exact Or.inl rfl
  | succ n ih =>
    unfold Lcd.next_mem_event_go
    split
    · rcases ih (i + 1) (p.evAt i) i with h | ⟨h1, h2⟩
      · rw [h]; exact Or.inr ⟨Nat.le_refl i, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · rcases ih (i + 1) best x with h | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, by omega⟩

theorem next_mem_event_go_add (p : Core) (m n i : Nat) (best : UInt64) (x : Nat) :
    Lcd.next_mem_event_go p (m + n) i best x =
      Lcd.next_mem_event_go p n (i + m) (Lcd.next_mem_event_go p m i best x).1
        (Lcd.next_mem_event_go p m i best x).2 := by
  induction m generalizing i best x with
  | zero => simp only [Nat.zero_add, Nat.add_zero, Lcd.next_mem_event_go]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, show i + (m + 1) = (i + 1) + m by omega]
    simp only [Lcd.next_mem_event_go]
    split <;> exact ih _ _ _

theorem next_mem_event_ne_hdma (p : Core) (h : p.evAt EV_HDMA = DISABLED) :
    (Lcd.next_mem_event p).2 ≠ 5 := by
  have split8 : Lcd.next_mem_event p =
      Lcd.next_mem_event_go p 3 5 (Lcd.next_mem_event_go p 5 0 DISABLED 0).1
        (Lcd.next_mem_event_go p 5 0 DISABLED 0).2 := next_mem_event_go_add p 5 3 0 DISABLED 0
  rw [split8]
  have h5 := next_mem_event_go_idx p 5 0 DISABLED 0
  generalize Lcd.next_mem_event_go p 5 0 DISABLED 0 = r at h5 ⊢
  have hx : r.2 < 5 := by
    rcases h5 with h5 | ⟨_, h5⟩
    · rw [h5]; decide
    · omega
  have h' : p.evAt 5 = DISABLED := h
  simp only [Lcd.next_mem_event_go, h', le_disabled, if_true, Nat.reduceAdd]
  repeat' split
  all_goals (try dsimp only)
  all_goals omega

theorem evAt_set_ev (p : Core) (i j : Nat) (v : UInt64) (h : i ≠ j) :
    (Lcd.set_ev p i v).evAt j = p.evAt j := by
  unfold Lcd.set_ev Core.evAt
  simp only [Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne h]

/-- `NoDmaB ob` only reads `oam_dma` and `ev`. -/
theorem NoDmaB.of_view {p q : Core} (h : NoDmaB ob p) (hv : q.lcdView = p.lcdView) : NoDmaB ob q := by
  have h1 : q.oam_dma = p.oam_dma := congrArg LcdView.oam_dma hv
  have h2 : q.ev = p.ev := congrArg LcdView.ev hv
  exact ⟨h1.trans h.oam_dma, by unfold Core.evAt; rw [h2]; exact h.hdma⟩

theorem NoDmaB.set_ev {p : Core} (h : NoDmaB ob p) (i : Nat) (v : UInt64) (hi : i ≠ 5) : NoDmaB ob (Lcd.set_ev p i v) :=
  ⟨h.oam_dma, (evAt_set_ev p i 5 v hi).trans h.hdma⟩

theorem NoDmaB.flag_irq {p : Core} (h : NoDmaB ob p) (b : UInt8) (t : UInt64) : NoDmaB ob (Lcd.flag_irq p b t) :=
  ⟨h.oam_dma, h.hdma⟩

theorem NoDmaB.ite {c : Prop} [Decidable c] {a b : Core} (ha : NoDmaB ob a) (hb : NoDmaB ob b) :
    NoDmaB ob (if c then a else b) := by split <;> assumption

theorem NoDmaB.predict {p : Core} (h : NoDmaB ob p) (x : UInt32) :
    NoDmaB ob (Predict.predicted_next_xpos_time p x).1 :=
  h.of_view (Predict.predicted_next_xpos_time_lcdView p x)

theorem NoDmaB.mode3 {p : Core} (h : NoDmaB ob p) : NoDmaB ob (Lcd.mode3_cycles_change p) := by
  unfold Lcd.mode3_cycles_change
  dsimp only
  have h0 : NoDmaB ob { p with next_m0_time := 0 } := ⟨h.oam_dma, h.hdma⟩
  have key : ∀ q : Core, NoDmaB ob q → NoDmaB ob (if (q.evAt EV_HDMA != DISABLED && q.evAt EV_HDMA > q.last_m0_time) = true then
      Lcd.set_ev { (Predict.predicted_next_xpos_time q 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time q 167).2 } EV_HDMA
        (Predict.predicted_next_xpos_time q 167).2
    else q) := by
    intro q h1
    have e : (q.evAt EV_HDMA != DISABLED && q.evAt EV_HDMA > q.last_m0_time) = false := by
      rw [h1.hdma]; simp
    simp only [e, Bool.false_eq_true, if_false]
    exact h1
  exact key _ (NoDmaB.ite ((h0.predict 166).set_ev _ _ (by decide)) h0)

theorem NoDmaB.mem_event {p : Core} (h : NoDmaB ob p) (idx : Nat) (t : UInt64) (hi : idx ≠ 5) :
    NoDmaB ob (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split
  · have h1 : NoDmaB ob (Irqs.ms_do_m1 p p.stat_reg).1 := ⟨h.oam_dma, h.hdma⟩
    have h2 := ((h1.flag_irq (if (Irqs.ms_do_m1 p p.stat_reg).2 then 3 else 1) t).set_ev EV_M1IRQ
      (t + Render.shl_ds (Lcd.flag_irq (Irqs.ms_do_m1 p p.stat_reg).1
        (if (Irqs.ms_do_m1 p p.stat_reg).2 then 3 else 1) t) FRAME_CYCLES) (by decide))
    exact ⟨h2.oam_dma, h2.hdma⟩
  · have h1 : NoDmaB ob (Irqs.lyc_do_event p).1 := ⟨h.oam_dma, h.hdma⟩
    exact (NoDmaB.ite (h1.flag_irq 2 t) h1).set_ev _ _ (by decide)
  · have h1 : NoDmaB ob (Sprites.do_event p t).1 := h.of_view (Sprites.do_event_lcdView p t)
    exact (h1.set_ev _ _ (by decide)).mode3
  · exact absurd rfl hi
  · unfold Lcd.mode2_irq_event
    dsimp only
    refine NoDmaB.set_ev ?_ _ _ (by decide)
    refine NoDmaB.ite (NoDmaB.flag_irq ?_ _ _) ?_ <;> exact ⟨h.oam_dma, h.hdma⟩
  · dsimp only
    have h1 : NoDmaB ob (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 := ⟨h.oam_dma, h.hdma⟩
    have h2 : NoDmaB ob (if (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2 = true then
        Lcd.flag_irq (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 2 t
      else (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1) := NoDmaB.ite (h1.flag_irq 2 t) h1
    exact NoDmaB.ite ((h2.predict 166).set_ev _ _ (by decide)) (h2.set_ev _ _ (by decide))
  · exact (h.flag_irq 2 0).set_ev _ _ (by decide)
  · dsimp only
    refine NoDmaB.set_ev (NoDmaB.mode3 ?_) _ _ (by decide)
    exact ⟨h.oam_dma, h.hdma⟩

theorem update_loop_halt (hb : Bool) (cc : UInt64) (fuel : Nat) (p : Core) (h : NoDmaB ob p) :
    Lcd.update_loop fuel (setH hb p) cc = setH hb (Lcd.update_loop fuel p cc) ∧
      NoDmaB ob (Lcd.update_loop fuel p cc) := by
  induction fuel generalizing p with
  | zero => simp only [Lcd.update_loop]; exact ⟨trivial, h⟩
  | succ fuel ih =>
    unfold Lcd.update_loop
    simp only [Lcd.next_mem_event_halt, setH.ev_ly]
    have hi := next_mem_event_ne_hdma p h.hdma
    generalize Lcd.next_mem_event p = me at hi ⊢
    have hr : ∀ t, NoDmaB ob (Render.update p t) := fun t => h.of_view (Render.update_lcdView p t)
    by_cases h1 : p.ev_ly ≤ me.1
    · simp only [h1, if_true, decide_true]
      split
      · exact ⟨rfl, h⟩
      · simp only [Render.update_halt, Lycnt.ly_event_halt, setH.ly_time]
        have hq : NoDmaB ob { Lycnt.ly_event (Render.update p p.ev_ly) with
            ev_ly := (Lycnt.ly_event (Render.update p p.ev_ly)).ly_time } :=
          ⟨(hr p.ev_ly).oam_dma, (hr p.ev_ly).hdma⟩
        exact ih _ hq
    · simp only [h1, if_false, decide_false, Bool.false_eq_true]
      split
      · exact ⟨rfl, h⟩
      · rw [Render.update_halt, Lcd.mem_event_halt _ _ _ _ hi]
        exact ih _ ((hr me.1).mem_event me.2 me.1 hi)

theorem update_halt (hb : Bool) (cc : UInt64) (p : Core) (h : NoDmaB ob p) :
    Lcd.update (setH hb p) cc = setH hb (Lcd.update p cc) ∧ NoDmaB ob (Lcd.update p cc) := by
  obtain ⟨e, n⟩ := update_loop_halt hb cc 10000 p h
  unfold Lcd.update
  simp only [setH.lcdc]
  split
  · exact ⟨rfl, h⟩
  · rw [e, Render.update_halt]
    exact ⟨rfl, n.of_view (Render.update_lcdView _ cc)⟩

theorem NoDmaB.refresh {p : Core} (h : NoDmaB ob p) : NoDmaB ob (Ppu.refresh_ev_next p) := by
  have key : ∀ x, NoDmaB ob { p with ev_next := x } := by
    intro x
    refine ⟨h.oam_dma, ?_⟩
    show Core.evAt p EV_HDMA = DISABLED
    exact h.hdma
  unfold Ppu.refresh_ev_next
  exact key _

theorem flush_go_view (n i : Nat) (p : Core) (v : Video) :
    (Ppu.flush_go n i p v).1.lcdView = p.lcdView := by
  induction n generalizing i p v with
  | zero => rfl
  | succ n ih =>
    unfold Ppu.flush_go
    split
    · dsimp only; rw [ih]; rfl
    · rfl

theorem flush_view (p : Core) (v : Video) : (Ppu.flush p v).1.lcdView = p.lcdView := by
  have h := flush_go_view 256 0 p v
  unfold Ppu.flush
  exact h

theorem flush_setH (hb : Bool) (p : Core) (v : Video) :
    Ppu.flush (setH hb p) v = (setH hb (Ppu.flush p v).1, (Ppu.flush p v).2) := by
  have h := Ppu.flush_halt p v hb
  exact h

theorem dot_core_tail (hb : Bool) (q : Core) (v : Video) (hq : NoDmaB ob q) :
    Ppu.flush (if (setH hb q).cc < (setH hb q).ev_next then Render.update (setH hb q) (setH hb q).cc
          else Ppu.refresh_ev_next (Lcd.update (setH hb q) (setH hb q).cc)) v =
        (setH hb (Ppu.flush (if q.cc < q.ev_next then Render.update q q.cc
          else Ppu.refresh_ev_next (Lcd.update q q.cc)) v).1,
         (Ppu.flush (if q.cc < q.ev_next then Render.update q q.cc
          else Ppu.refresh_ev_next (Lcd.update q q.cc)) v).2) ∧
      NoDmaB ob (Ppu.flush (if q.cc < q.ev_next then Render.update q q.cc
          else Ppu.refresh_ev_next (Lcd.update q q.cc)) v).1 := by
    simp only [setH.cc, setH.ev_next]
    have key : (if q.cc < q.ev_next then Render.update (setH hb q) q.cc
          else Ppu.refresh_ev_next (Lcd.update (setH hb q) q.cc)) =
        setH hb (if q.cc < q.ev_next then Render.update q q.cc
          else Ppu.refresh_ev_next (Lcd.update q q.cc)) ∧
        NoDmaB ob (if q.cc < q.ev_next then Render.update q q.cc
          else Ppu.refresh_ev_next (Lcd.update q q.cc)) := by
      split
      · exact ⟨Render.update_halt _ _ _, hq.of_view (Render.update_lcdView _ _)⟩
      · obtain ⟨e, n⟩ := update_halt hb q.cc q hq
        rw [e]
        exact ⟨Ppu.refresh_ev_next_halt _ _, n.refresh⟩
    rw [key.1, flush_setH]
    exact ⟨rfl, key.2.of_view (flush_view _ v)⟩

theorem dot_core_halt (hb : Bool) (p : Core) (v : Video) (h : NoDmaB ob p) :
    Ppu.dot_core (setH hb p) v = (setH hb (Ppu.dot_core p v).1, (Ppu.dot_core p v).2) ∧
      NoDmaB ob (Ppu.dot_core p v).1 := by
  unfold Ppu.dot_core
  dsimp only
  simp only [setH.ds, setH.cc, setH.lcdc, setH.off_cycles]
  generalize hst : (if p.ds then (2 : UInt64) else 1) = step
  split
  · generalize (if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) = frame
    by_cases hc : p.off_cycles + step ≥ frame <;> simp only [hc, if_true, if_false] <;>
      exact ⟨rfl, h.oam_dma, h.hdma⟩
  · exact dot_core_tail hb { p with hblank_edge := false, vblank_edge := false, cc := p.cc + step } v
      ⟨h.oam_dma, h.hdma⟩

/-- `set_halted`, on the whole PPU. -/
theorem Ppu.set_halted_eq (p : Ppu) (hb : Bool) :
    Ppu.set_halted p hb = { p with toCore := setH hb p.toCore } := rfl

namespace Fifo

/-- The pipeline's only read of `cpu_halted` (`line::add_object`) is under OAM DMA. -/
theorem Line.add_object_halt (p : Ppu) (hb : Bool) (h : p.oam_dma = false) (f : Fifo) (i : Nat) :
    Line.add_object (Ppu.set_halted p hb) f i = Line.add_object p f i := by
  have h' : (Ppu.set_halted p hb).oam_dma = false := h
  have e : Render.oam_at (Ppu.set_halted p hb).toCore = Render.oam_at p.toCore := rfl
  simp only [Line.add_object, h, h', e, Bool.false_and]

theorem Line.scan_dot_halt (p : Ppu) (hb : Bool) (h : p.oam_dma = false) (f : Fifo) (d : UInt16) :
    Line.scan_dot (Ppu.set_halted p hb) f d = Line.scan_dot p f d := by
  have e : (Ppu.set_halted p hb).cgb = p.cgb := rfl
  have e2 : ∀ f l, Line.wy_check (Ppu.set_halted p hb) f l = Line.wy_check p f l := fun _ _ => rfl
  simp only [Line.scan_dot, Line.add_object_halt p hb h, e, e2]

theorem Mode3.tick_halt (p : Ppu) (hb : Bool) : Mode3.tick (Ppu.set_halted p hb) = Mode3.tick p ∧
    Mode3.start (Ppu.set_halted p hb) = Mode3.start p ∧ Mode3.abort_line (Ppu.set_halted p hb) = Mode3.abort_line p := by
  have r_Fetch_vram_read : Fetch.vram_read (Ppu.set_halted p hb) = Fetch.vram_read p := rfl
  have r_Fetch_fetcher_y : Fetch.fetcher_y (Ppu.set_halted p hb) = Fetch.fetcher_y p := rfl
  have r_Fetch_update_wx_glitch : Fetch.update_wx_glitch (Ppu.set_halted p hb) = Fetch.update_wx_glitch p := rfl
  have r_Fetch_get_tile_t1 : Fetch.get_tile_t1 (Ppu.set_halted p hb) = Fetch.get_tile_t1 p := rfl
  have r_Fetch_get_tile_t2 : Fetch.get_tile_t2 (Ppu.set_halted p hb) = Fetch.get_tile_t2 p := rfl
  have r_Fetch_data_t1 : Fetch.data_t1 (Ppu.set_halted p hb) = Fetch.data_t1 p := rfl
  have r_Fetch_tile_sel_glitch_data : Fetch.tile_sel_glitch_data (Ppu.set_halted p hb) = Fetch.tile_sel_glitch_data p := rfl
  have r_Fetch_low_t2 : Fetch.low_t2 (Ppu.set_halted p hb) = Fetch.low_t2 p := rfl
  have r_Fetch_push : Fetch.push (Ppu.set_halted p hb) = Fetch.push p := rfl
  have r_Fetch_high_t2 : Fetch.high_t2 (Ppu.set_halted p hb) = Fetch.high_t2 p := rfl
  have r_Fetch_advance : Fetch.advance (Ppu.set_halted p hb) = Fetch.advance p := rfl
  have r_Fetch_object_line_address : Fetch.object_line_address (Ppu.set_halted p hb) = Fetch.object_line_address p := rfl
  have r_Fetch_vram_byte : Fetch.vram_byte (Ppu.set_halted p hb) = Fetch.vram_byte p := rfl
  have r_Pixel_bg_clear : Pixel.bg_clear (Ppu.set_halted p hb) = Pixel.bg_clear p := rfl
  have r_Pixel_ob_clear : Pixel.ob_clear (Ppu.set_halted p hb) = Pixel.ob_clear p := rfl
  have r_Pixel_push_bg_row : Pixel.push_bg_row (Ppu.set_halted p hb) = Pixel.push_bg_row p := rfl
  have r_Pixel_insert_blank_bg : Pixel.insert_blank_bg (Ppu.set_halted p hb) = Pixel.insert_blank_bg p := rfl
  have r_Pixel_overlay_object_row : Pixel.overlay_object_row (Ppu.set_halted p hb) = Pixel.overlay_object_row p := rfl
  have r_Pixel_bg_color : Pixel.bg_color (Ppu.set_halted p hb) = Pixel.bg_color p := rfl
  have r_Pixel_obj_color : Pixel.obj_color (Ppu.set_halted p hb) = Pixel.obj_color p := rfl
  have r_Pixel_bg_color0 : Pixel.bg_color0 (Ppu.set_halted p hb) = Pixel.bg_color0 p := rfl
  have r_Pixel_fine_scroll : Pixel.fine_scroll (Ppu.set_halted p hb) = Pixel.fine_scroll p := rfl
  have r_Pixel_render : Pixel.render (Ppu.set_halted p hb) = Pixel.render p := rfl
  have r_Mode3_sleep : Mode3.sleep (Ppu.set_halted p hb) = Mode3.sleep p := rfl
  have r_Mode3_stop : Mode3.stop (Ppu.set_halted p hb) = Mode3.stop p := rfl
  have r_Mode3_window_should_start : Mode3.window_should_start (Ppu.set_halted p hb) = Mode3.window_should_start p := rfl
  have r_Mode3_window_tail : Mode3.window_tail (Ppu.set_halted p hb) = Mode3.window_tail p := rfl
  have r_Mode3_x_match : Mode3.x_match (Ppu.set_halted p hb) = Mode3.x_match p := rfl
  have r_Mode3_object_due : Mode3.object_due (Ppu.set_halted p hb) = Mode3.object_due p := rfl
  have r_Mode3_obj_oam : Mode3.obj_oam (Ppu.set_halted p hb) = Mode3.obj_oam p := rfl
  have r_Mode3_priority_by_x : Mode3.priority_by_x (Ppu.set_halted p hb) = Mode3.priority_by_x p := rfl
  have r_end_fill : Mode3.end_fill (Ppu.set_halted p hb) = Mode3.end_fill p := by
    funext l n
    induction n with
    | zero => funext f v; simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.end_fill]
    | succ n ih => funext f v; simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.end_fill, ih, r_Pixel_bg_color0]
  have r_abort : Mode3.abort_line (Ppu.set_halted p hb) = Mode3.abort_line p := by
    funext f l v
    have e : (Ppu.set_halted p hb).cgb = p.cgb := rfl
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.abort_line, e, r_Mode3_stop]
  have e_cgb : (Ppu.set_halted p hb).cgb = p.cgb := rfl
  have e_cgbd : (Ppu.set_halted p hb).cgb_dmg = p.cgb_dmg := rfl
  have e_io : (Ppu.set_halted p hb).io_opri = p.io_opri := rfl
  have e_ds : (Ppu.set_halted p hb).ds = p.ds := rfl
  have c_end : Mode3.«end» (Ppu.set_halted p hb) = Mode3.«end» p := by
    funext f v
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.«end», r_Fetch_vram_read, r_Fetch_fetcher_y, r_Fetch_update_wx_glitch, r_Fetch_get_tile_t1, r_Fetch_get_tile_t2, r_Fetch_data_t1, r_Fetch_tile_sel_glitch_data, r_Fetch_low_t2, r_Fetch_push, r_Fetch_high_t2, r_Fetch_advance, r_Fetch_object_line_address, r_Fetch_vram_byte, r_Pixel_bg_clear, r_Pixel_ob_clear, r_Pixel_push_bg_row, r_Pixel_insert_blank_bg, r_Pixel_overlay_object_row, r_Pixel_bg_color, r_Pixel_obj_color, r_Pixel_bg_color0, r_Pixel_fine_scroll, r_Pixel_render, r_Mode3_sleep, r_Mode3_stop, r_Mode3_window_should_start, r_Mode3_window_tail, r_Mode3_x_match, r_Mode3_object_due, r_Mode3_obj_oam, r_Mode3_priority_by_x, r_end_fill, e_cgb, e_cgbd, e_io, e_ds]
  have c_finish : Mode3.finish (Ppu.set_halted p hb) = Mode3.finish p := by
    funext f v
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.finish, r_Fetch_vram_read, r_Fetch_fetcher_y, r_Fetch_update_wx_glitch, r_Fetch_get_tile_t1, r_Fetch_get_tile_t2, r_Fetch_data_t1, r_Fetch_tile_sel_glitch_data, r_Fetch_low_t2, r_Fetch_push, r_Fetch_high_t2, r_Fetch_advance, r_Fetch_object_line_address, r_Fetch_vram_byte, r_Pixel_bg_clear, r_Pixel_ob_clear, r_Pixel_push_bg_row, r_Pixel_insert_blank_bg, r_Pixel_overlay_object_row, r_Pixel_bg_color, r_Pixel_obj_color, r_Pixel_bg_color0, r_Pixel_fine_scroll, r_Pixel_render, r_Mode3_sleep, r_Mode3_stop, r_Mode3_window_should_start, r_Mode3_window_tail, r_Mode3_x_match, r_Mode3_object_due, r_Mode3_obj_oam, r_Mode3_priority_by_x, r_end_fill, e_cgb, e_cgbd, e_io, e_ds, c_end]
  have c_obj_wait : Mode3.obj_wait (Ppu.set_halted p hb) = Mode3.obj_wait p := by
    funext f
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.obj_wait, r_Fetch_vram_read, r_Fetch_fetcher_y, r_Fetch_update_wx_glitch, r_Fetch_get_tile_t1, r_Fetch_get_tile_t2, r_Fetch_data_t1, r_Fetch_tile_sel_glitch_data, r_Fetch_low_t2, r_Fetch_push, r_Fetch_high_t2, r_Fetch_advance, r_Fetch_object_line_address, r_Fetch_vram_byte, r_Pixel_bg_clear, r_Pixel_ob_clear, r_Pixel_push_bg_row, r_Pixel_insert_blank_bg, r_Pixel_overlay_object_row, r_Pixel_bg_color, r_Pixel_obj_color, r_Pixel_bg_color0, r_Pixel_fine_scroll, r_Pixel_render, r_Mode3_sleep, r_Mode3_stop, r_Mode3_window_should_start, r_Mode3_window_tail, r_Mode3_x_match, r_Mode3_object_due, r_Mode3_obj_oam, r_Mode3_priority_by_x, r_end_fill, e_cgb, e_cgbd, e_io, e_ds, c_end, c_finish]
  have c_obj_check : Mode3.obj_check (Ppu.set_halted p hb) = Mode3.obj_check p := by
    funext f v
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.obj_check, r_Fetch_vram_read, r_Fetch_fetcher_y, r_Fetch_update_wx_glitch, r_Fetch_get_tile_t1, r_Fetch_get_tile_t2, r_Fetch_data_t1, r_Fetch_tile_sel_glitch_data, r_Fetch_low_t2, r_Fetch_push, r_Fetch_high_t2, r_Fetch_advance, r_Fetch_object_line_address, r_Fetch_vram_byte, r_Pixel_bg_clear, r_Pixel_ob_clear, r_Pixel_push_bg_row, r_Pixel_insert_blank_bg, r_Pixel_overlay_object_row, r_Pixel_bg_color, r_Pixel_obj_color, r_Pixel_bg_color0, r_Pixel_fine_scroll, r_Pixel_render, r_Mode3_sleep, r_Mode3_stop, r_Mode3_window_should_start, r_Mode3_window_tail, r_Mode3_x_match, r_Mode3_object_due, r_Mode3_obj_oam, r_Mode3_priority_by_x, r_end_fill, e_cgb, e_cgbd, e_io, e_ds, c_end, c_finish, c_obj_wait]
  have c_after_window : Mode3.after_window (Ppu.set_halted p hb) = Mode3.after_window p := by
    funext f v
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.after_window, r_Fetch_vram_read, r_Fetch_fetcher_y, r_Fetch_update_wx_glitch, r_Fetch_get_tile_t1, r_Fetch_get_tile_t2, r_Fetch_data_t1, r_Fetch_tile_sel_glitch_data, r_Fetch_low_t2, r_Fetch_push, r_Fetch_high_t2, r_Fetch_advance, r_Fetch_object_line_address, r_Fetch_vram_byte, r_Pixel_bg_clear, r_Pixel_ob_clear, r_Pixel_push_bg_row, r_Pixel_insert_blank_bg, r_Pixel_overlay_object_row, r_Pixel_bg_color, r_Pixel_obj_color, r_Pixel_bg_color0, r_Pixel_fine_scroll, r_Pixel_render, r_Mode3_sleep, r_Mode3_stop, r_Mode3_window_should_start, r_Mode3_window_tail, r_Mode3_x_match, r_Mode3_object_due, r_Mode3_obj_oam, r_Mode3_priority_by_x, r_end_fill, e_cgb, e_cgbd, e_io, e_ds, c_end, c_finish, c_obj_wait, c_obj_check]
  have c_top : Mode3.top (Ppu.set_halted p hb) = Mode3.top p := by
    funext f v
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.top, r_Fetch_vram_read, r_Fetch_fetcher_y, r_Fetch_update_wx_glitch, r_Fetch_get_tile_t1, r_Fetch_get_tile_t2, r_Fetch_data_t1, r_Fetch_tile_sel_glitch_data, r_Fetch_low_t2, r_Fetch_push, r_Fetch_high_t2, r_Fetch_advance, r_Fetch_object_line_address, r_Fetch_vram_byte, r_Pixel_bg_clear, r_Pixel_ob_clear, r_Pixel_push_bg_row, r_Pixel_insert_blank_bg, r_Pixel_overlay_object_row, r_Pixel_bg_color, r_Pixel_obj_color, r_Pixel_bg_color0, r_Pixel_fine_scroll, r_Pixel_render, r_Mode3_sleep, r_Mode3_stop, r_Mode3_window_should_start, r_Mode3_window_tail, r_Mode3_x_match, r_Mode3_object_due, r_Mode3_obj_oam, r_Mode3_priority_by_x, r_end_fill, e_cgb, e_cgbd, e_io, e_ds, c_end, c_finish, c_obj_wait, c_obj_check, c_after_window]
  have c_start : Mode3.start (Ppu.set_halted p hb) = Mode3.start p := by
    funext f v
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.start, r_Fetch_vram_read, r_Fetch_fetcher_y, r_Fetch_update_wx_glitch, r_Fetch_get_tile_t1, r_Fetch_get_tile_t2, r_Fetch_data_t1, r_Fetch_tile_sel_glitch_data, r_Fetch_low_t2, r_Fetch_push, r_Fetch_high_t2, r_Fetch_advance, r_Fetch_object_line_address, r_Fetch_vram_byte, r_Pixel_bg_clear, r_Pixel_ob_clear, r_Pixel_push_bg_row, r_Pixel_insert_blank_bg, r_Pixel_overlay_object_row, r_Pixel_bg_color, r_Pixel_obj_color, r_Pixel_bg_color0, r_Pixel_fine_scroll, r_Pixel_render, r_Mode3_sleep, r_Mode3_stop, r_Mode3_window_should_start, r_Mode3_window_tail, r_Mode3_x_match, r_Mode3_object_due, r_Mode3_obj_oam, r_Mode3_priority_by_x, r_end_fill, e_cgb, e_cgbd, e_io, e_ds, c_end, c_finish, c_obj_wait, c_obj_check, c_after_window, c_top]
  have c_obj_a : Mode3.obj_a (Ppu.set_halted p hb) = Mode3.obj_a p := by
    funext f v
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.obj_a, r_Fetch_vram_read, r_Fetch_fetcher_y, r_Fetch_update_wx_glitch, r_Fetch_get_tile_t1, r_Fetch_get_tile_t2, r_Fetch_data_t1, r_Fetch_tile_sel_glitch_data, r_Fetch_low_t2, r_Fetch_push, r_Fetch_high_t2, r_Fetch_advance, r_Fetch_object_line_address, r_Fetch_vram_byte, r_Pixel_bg_clear, r_Pixel_ob_clear, r_Pixel_push_bg_row, r_Pixel_insert_blank_bg, r_Pixel_overlay_object_row, r_Pixel_bg_color, r_Pixel_obj_color, r_Pixel_bg_color0, r_Pixel_fine_scroll, r_Pixel_render, r_Mode3_sleep, r_Mode3_stop, r_Mode3_window_should_start, r_Mode3_window_tail, r_Mode3_x_match, r_Mode3_object_due, r_Mode3_obj_oam, r_Mode3_priority_by_x, r_end_fill, e_cgb, e_cgbd, e_io, e_ds, c_end, c_finish, c_obj_wait, c_obj_check, c_after_window, c_top, c_start]
  have c_obj_b : Mode3.obj_b (Ppu.set_halted p hb) = Mode3.obj_b p := by
    funext f v
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.obj_b, r_Fetch_vram_read, r_Fetch_fetcher_y, r_Fetch_update_wx_glitch, r_Fetch_get_tile_t1, r_Fetch_get_tile_t2, r_Fetch_data_t1, r_Fetch_tile_sel_glitch_data, r_Fetch_low_t2, r_Fetch_push, r_Fetch_high_t2, r_Fetch_advance, r_Fetch_object_line_address, r_Fetch_vram_byte, r_Pixel_bg_clear, r_Pixel_ob_clear, r_Pixel_push_bg_row, r_Pixel_insert_blank_bg, r_Pixel_overlay_object_row, r_Pixel_bg_color, r_Pixel_obj_color, r_Pixel_bg_color0, r_Pixel_fine_scroll, r_Pixel_render, r_Mode3_sleep, r_Mode3_stop, r_Mode3_window_should_start, r_Mode3_window_tail, r_Mode3_x_match, r_Mode3_object_due, r_Mode3_obj_oam, r_Mode3_priority_by_x, r_end_fill, e_cgb, e_cgbd, e_io, e_ds, c_end, c_finish, c_obj_wait, c_obj_check, c_after_window, c_top, c_start, c_obj_a]
  have c_obj_c : Mode3.obj_c (Ppu.set_halted p hb) = Mode3.obj_c p := by
    funext f v
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.obj_c, r_Fetch_vram_read, r_Fetch_fetcher_y, r_Fetch_update_wx_glitch, r_Fetch_get_tile_t1, r_Fetch_get_tile_t2, r_Fetch_data_t1, r_Fetch_tile_sel_glitch_data, r_Fetch_low_t2, r_Fetch_push, r_Fetch_high_t2, r_Fetch_advance, r_Fetch_object_line_address, r_Fetch_vram_byte, r_Pixel_bg_clear, r_Pixel_ob_clear, r_Pixel_push_bg_row, r_Pixel_insert_blank_bg, r_Pixel_overlay_object_row, r_Pixel_bg_color, r_Pixel_obj_color, r_Pixel_bg_color0, r_Pixel_fine_scroll, r_Pixel_render, r_Mode3_sleep, r_Mode3_stop, r_Mode3_window_should_start, r_Mode3_window_tail, r_Mode3_x_match, r_Mode3_object_due, r_Mode3_obj_oam, r_Mode3_priority_by_x, r_end_fill, e_cgb, e_cgbd, e_io, e_ds, c_end, c_finish, c_obj_wait, c_obj_check, c_after_window, c_top, c_start, c_obj_a, c_obj_b]
  have c_obj_d : Mode3.obj_d (Ppu.set_halted p hb) = Mode3.obj_d p := by
    funext f v
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.obj_d, r_Fetch_vram_read, r_Fetch_fetcher_y, r_Fetch_update_wx_glitch, r_Fetch_get_tile_t1, r_Fetch_get_tile_t2, r_Fetch_data_t1, r_Fetch_tile_sel_glitch_data, r_Fetch_low_t2, r_Fetch_push, r_Fetch_high_t2, r_Fetch_advance, r_Fetch_object_line_address, r_Fetch_vram_byte, r_Pixel_bg_clear, r_Pixel_ob_clear, r_Pixel_push_bg_row, r_Pixel_insert_blank_bg, r_Pixel_overlay_object_row, r_Pixel_bg_color, r_Pixel_obj_color, r_Pixel_bg_color0, r_Pixel_fine_scroll, r_Pixel_render, r_Mode3_sleep, r_Mode3_stop, r_Mode3_window_should_start, r_Mode3_window_tail, r_Mode3_x_match, r_Mode3_object_due, r_Mode3_obj_oam, r_Mode3_priority_by_x, r_end_fill, e_cgb, e_cgbd, e_io, e_ds, c_end, c_finish, c_obj_wait, c_obj_check, c_after_window, c_top, c_start, c_obj_a, c_obj_b, c_obj_c]
  have c_tick : Mode3.tick (Ppu.set_halted p hb) = Mode3.tick p := by
    funext f v
    simp (config := { zeta := false, failIfUnchanged := false }) only [Mode3.tick, r_Fetch_vram_read, r_Fetch_fetcher_y, r_Fetch_update_wx_glitch, r_Fetch_get_tile_t1, r_Fetch_get_tile_t2, r_Fetch_data_t1, r_Fetch_tile_sel_glitch_data, r_Fetch_low_t2, r_Fetch_push, r_Fetch_high_t2, r_Fetch_advance, r_Fetch_object_line_address, r_Fetch_vram_byte, r_Pixel_bg_clear, r_Pixel_ob_clear, r_Pixel_push_bg_row, r_Pixel_insert_blank_bg, r_Pixel_overlay_object_row, r_Pixel_bg_color, r_Pixel_obj_color, r_Pixel_bg_color0, r_Pixel_fine_scroll, r_Pixel_render, r_Mode3_sleep, r_Mode3_stop, r_Mode3_window_should_start, r_Mode3_window_tail, r_Mode3_x_match, r_Mode3_object_due, r_Mode3_obj_oam, r_Mode3_priority_by_x, r_end_fill, e_cgb, e_cgbd, e_io, e_ds, c_end, c_finish, c_obj_wait, c_obj_check, c_after_window, c_top, c_start, c_obj_a, c_obj_b, c_obj_c, c_obj_d]
  exact ⟨c_tick, c_start, r_abort⟩

theorem Line.dot_halt (p : Ppu) (hb : Bool) (h : p.oam_dma = false) (f : Fifo) (t : UInt64) (v : Video) :
    Line.dot (Ppu.set_halted p hb) f t v = Line.dot p f t v := by
  have e1 : Line.position (Ppu.set_halted p hb) = Line.position p := rfl
  have e2 : Line.resync (Ppu.set_halted p hb) = Line.resync p := rfl
  have e3 : Line.line_start (Ppu.set_halted p hb) = Line.line_start p := by
    funext f v
    have ew : ∀ f l, Line.wy_check (Ppu.set_halted p hb) f l = Line.wy_check p f l := fun _ _ => rfl
    have ec : Line.wy_compare_line (Ppu.set_halted p hb) = Line.wy_compare_line p := rfl
    simp only [Line.line_start, (Mode3.tick_halt p hb).2.2, ew, ec]
  have e4 : Line.scheduled_wy_check (Ppu.set_halted p hb) = Line.scheduled_wy_check p := rfl
  have e5 := (Mode3.tick_halt p hb).1
  have e6 : Line.mode3_start_dot (Ppu.set_halted p hb) = Line.mode3_start_dot p := rfl
  have e7 := (Mode3.tick_halt p hb).2.1
  simp only [Line.dot, Line.scan_dot_halt p hb h, e1, e2, e3, e4, e5, e6, e7]

theorem run_loop_halt (p : Ppu) (hb : Bool) (h : p.oam_dma = false) (target step : UInt64) (n : Nat)
    (f : Fifo) (v : Video) :
    run_loop (Ppu.set_halted p hb) target step n f v = run_loop p target step n f v := by
  have e1 : Line.idle_dots (Ppu.set_halted p hb) = Line.idle_dots p := rfl
  have e2 : Line.skip (Ppu.set_halted p hb) = Line.skip p := rfl
  have e3 : Queue.apply_due (Ppu.set_halted p hb) = Queue.apply_due p := by
    have hl : ∀ t n f, Queue.apply_due_loop (Ppu.set_halted p hb) t n f = Queue.apply_due_loop p t n f := by
      intro t n
      induction n with
      | zero => intro f; simp only [Queue.apply_due_loop]
      | succ n ih =>
        intro f
        have e : Queue.pop_front (Ppu.set_halted p hb) f = Queue.pop_front p f := rfl
        simp only [Queue.apply_due_loop, e, ih]
    funext f t
    simp only [Queue.apply_due, hl]
  induction n generalizing f v with
  | zero => rfl
  | succ n ih =>
    simp only [run_loop, e1, e2, e3, Line.dot_halt p hb h, ih]

theorem run_halt (p : Ppu) (hb : Bool) (h : p.oam_dma = false) (f : Fifo) (v : Video) :
    run (Ppu.set_halted p hb) f v = run p f v := by
  have e1 : follow (Ppu.set_halted p hb) f = follow p f := by
    have hl : ∀ n f, Queue.apply_all_loop (Ppu.set_halted p hb) n f = Queue.apply_all_loop p n f := by
      intro n
      induction n with
      | zero => intro f; simp only [Queue.apply_all_loop]
      | succ n ih =>
        intro f
        have e : Queue.pop_front (Ppu.set_halted p hb) f = Queue.pop_front p f := rfl
        simp only [Queue.apply_all_loop, e, ih]
    have e' : (Ppu.set_halted p hb).cc = p.cc := rfl
    simp only [follow, Queue.apply_all, hl, e']
  have e2 : (Ppu.set_halted p hb).cc = p.cc := rfl
  have e3 : (Ppu.set_halted p hb).render = p.render := rfl
  have e4 : (Ppu.set_halted p hb).ds = p.ds := rfl
  simp only [run, run_loop_halt p hb h, e1, e2, e3, e4]

end Fifo

/-- **The halt flag law.** With no OAM DMA and HBlank DMA off, `dot` does not read `cpu_halted`;
and both conditions are kept. -/
theorem Ppu.dot_set_halted (p : Ppu) (hb : Bool) (v : Video) (h : NoDma p.toCore) :
    Ppu.dot (Ppu.set_halted p hb) v = (Ppu.set_halted (Ppu.dot p v).1 hb, (Ppu.dot p v).2) ∧
      NoDma (Ppu.dot p v).1.toCore := by
  obtain ⟨e, n⟩ := dot_core_halt hb p.toCore v h
  have hn : NoDma (Ppu.dot p v).1.toCore := by rw [Ppu.dot_toCore]; exact n
  refine ⟨?_, hn⟩
  have hq : ({ p with toCore := (Ppu.dot_core p.toCore v).1 } : Ppu).oam_dma = false := n.oam_dma
  have hrun := Fifo.run_halt { p with toCore := (Ppu.dot_core p.toCore v).1 } hb hq p.fifo
    (Ppu.dot_core p.toCore v).2
  have e1 : (Ppu.dot (Ppu.set_halted p hb) v) =
      (let r := Ppu.dot_core (setH hb p.toCore) v
       let q : Ppu := { toCore := r.1, render := p.render, fifo := p.fifo }
       if p.render then
         ({ q with fifo := (Fifo.run q p.fifo r.2).1 }, (Fifo.run q p.fifo r.2).2)
       else (q, r.2)) := rfl
  have e2 : (Ppu.dot p v) =
      (let r := Ppu.dot_core p.toCore v
       let q : Ppu := { toCore := r.1, render := p.render, fifo := p.fifo }
       if p.render then
         ({ q with fifo := (Fifo.run q p.fifo r.2).1 }, (Fifo.run q p.fifo r.2).2)
       else (q, r.2)) := rfl
  have e3 : Fifo.run { toCore := setH hb (Ppu.dot_core p.toCore v).1, render := p.render, fifo := p.fifo }
        p.fifo (Ppu.dot_core p.toCore v).2 =
      Fifo.run { toCore := (Ppu.dot_core p.toCore v).1, render := p.render, fifo := p.fifo }
        p.fifo (Ppu.dot_core p.toCore v).2 := hrun
  rw [e1, e2, e]
  dsimp only
  rw [e3]
  split <;> rfl

end Ratboy.Ppu
