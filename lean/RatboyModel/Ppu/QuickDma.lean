/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.QuickPorts
import RatboyModel.Ppu.OamLcd
import RatboyModel.Ppu.HaltGb
import RatboyModel.Quick.Laws
import RatboyModel.Ppu.FlagLcd
/-! # quick's DMA laws for the concrete PPU

`CaseStallDma.DmaLaws` (an OAM DMA M-cycle quick runs by itself), `Laws.BackLaws` (the DMA flags
read back) and the HBlank DMA facts of `Laws.HdmaLaws`, for `Ppu.Unit`.

* An OAM DMA write commutes with the T-cycles while the PPU draws no picture and OAM DMA runs:
  the timing core reads OAM only through `oam_at`, which gives $FF then (`OamLcd.lean`).
* The halt flag commutes with the T-cycles under the same condition with HBlank DMA off: the
  halt-flag law of `HaltPpu.lean`, whose core part holds for either OAM DMA flag, and with
  `render = false` the pixel pipeline does not run. -/

namespace Ratboy.Ppu

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick Ratboy.Quick.Behind Ratboy.Quick.Lib

/-! ## The PPU of a dot -/

theorem dot_render (p : Ppu) (v : Video) : (Ppu.dot p v).1.render = p.render := by
  simp only [Ppu.dot]
  split <;> rfl

/-- With `render = false` a dot is the timing core's dot. -/
theorem dot_off (p : Ppu) (v : Video) (h : p.render = false) :
    Ppu.dot p v = ({ p with toCore := (Ppu.dot_core p.toCore v).1 }, (Ppu.dot_core p.toCore v).2) := by
  simp only [Ppu.dot, h]
  rfl

theorem setO_of_dma (o : ByteArray) (c : Core) (h : c.oam_dma = true) :
    setO o c = { c with oam := o } := by
  unfold setO
  rw [h]
  rfl

/-- `dma_write` as a change of OAM. -/
theorem dma_write_eq (p : Ppu) (i v : UInt8) :
    Ppu.dma_write p i v = { p with oam := if i.toNat < 160 then p.oam.set! i.toNat v else p.oam } := by
  unfold Ppu.dma_write
  split <;> rfl

/-! ## `write_run_t`: the OAM DMA write and the T-cycles -/

/-- The PPU draws no picture and OAM DMA runs. -/
def OwnedU (u : Unit) : Prop := u.ppu.render = false ∧ u.ppu.oam_dma = true

theorem afterDot_render (u : Unit) : (afterDot u).ppu.render = u.ppu.render := dot_render u.ppu u.video

theorem afterDot_oam_dma (u : Unit) : (afterDot u).ppu.oam_dma = u.ppu.oam_dma := by
  show (afterDot u).ppu.toCore.oam_dma = _
  rw [afterDot_core]
  exact dot_oam u.ppu.toCore u.video

/-- The timing core's dot with OAM replaced, under OAM DMA. -/
theorem core_write (c : Core) (v : Video) (o : ByteArray) (hd : c.oam_dma = true) :
    Ppu.dot_core { c with oam := o } v = ({ (Ppu.dot_core c v).1 with oam := o }, (Ppu.dot_core c v).2) := by
  have hd' : (Ppu.dot_core c v).1.oam_dma = true := (dot_oam _ _).trans hd
  have e := Ppu.dot_core_setO c v o
  rw [setO_of_dma o c hd] at e
  rw [e]
  show (setO o (Ppu.dot_core c v).1, (Ppu.dot_core c v).2) = _
  rw [setO_of_dma o _ hd']

/-- Under OAM DMA no dot writes OAM. -/
theorem core_oam (c : Core) (v : Video) (hd : c.oam_dma = true) : (Ppu.dot_core c v).1.oam = c.oam :=
  congrArg (fun r : Core × Video => r.1.oam) (core_write c v c.oam hd)

theorem ppu_dot_write (c : Core) (r : Bool) (f : Fifo) (v : Video) (o : ByteArray) (hr : r = false)
    (hd : c.oam_dma = true) :
    Ppu.dot ⟨{ c with oam := o }, r, f⟩ v =
      ((⟨{ (Ppu.dot_core c v).1 with oam := o }, r, f⟩ : Ppu), (Ppu.dot_core c v).2) := by
  subst hr
  rw [dot_off ⟨{ c with oam := o }, false, f⟩ v rfl]
  show ((⟨(Ppu.dot_core { c with oam := o } v).1, false, f⟩ : Ppu), (Ppu.dot_core { c with oam := o } v).2) = _
  rw [core_write c v o hd]

theorem unit_dot_write (u : Unit) (i v : UInt8) (h : OwnedU u) :
    DmaPpu.dot (DmaPpu.dma_write u i v) = DmaPpu.dma_write (DmaPpu.dot u) i v := by
  obtain ⟨⟨c, r, f⟩, vid⟩ := u
  obtain ⟨hr, hd⟩ := h
  change r = false at hr
  change c.oam_dma = true at hd
  show Unit.mk (Ppu.dot (Ppu.dma_write ⟨c, r, f⟩ i v) vid).1 (Ppu.dot (Ppu.dma_write ⟨c, r, f⟩ i v) vid).2 =
    Unit.mk (Ppu.dma_write (Ppu.dot ⟨c, r, f⟩ vid).1 i v) (Ppu.dot ⟨c, r, f⟩ vid).2
  have d0 := dot_off ⟨c, r, f⟩ vid hr
  by_cases hi : i.toNat < 160
  · have e1 : Ppu.dma_write ⟨c, r, f⟩ i v = ⟨{ c with oam := c.oam.set! i.toNat v }, r, f⟩ := by
      unfold Ppu.dma_write; rw [if_pos hi]
    have e2 : Ppu.dma_write (Ppu.dot ⟨c, r, f⟩ vid).1 i v =
        ⟨{ (Ppu.dot_core c vid).1 with oam := c.oam.set! i.toNat v }, r, f⟩ := by
      rw [d0]
      unfold Ppu.dma_write
      rw [if_pos hi]
      show (⟨{ (Ppu.dot_core c vid).1 with oam := (Ppu.dot_core c vid).1.oam.set! i.toNat v }, r, f⟩ : Ppu) = _
      rw [core_oam c vid hd]
    rw [e1, e2, ppu_dot_write c r f vid _ hr hd, d0]
  · have e1 : Ppu.dma_write ⟨c, r, f⟩ i v = ⟨c, r, f⟩ := by
      unfold Ppu.dma_write; rw [if_neg hi]
    have e2 : ∀ q : Ppu, Ppu.dma_write q i v = q := by
      intro q; unfold Ppu.dma_write; rw [if_neg hi]
    rw [e1, e2]

theorem unit_write_equiv (i v : UInt8) :
    Clock.Equivar.EquivPpu (P := Unit) (fun u => DmaPpu.dma_write u i v) OwnedU where
  dot u h := unit_dot_write u i v h
  dot_q u h := ⟨(dot_render u.ppu u.video).trans h.1,
    ((congrArg Core.oam_dma (Ppu.dot_toCore u.ppu u.video)).trans (dot_oam _ _)).trans h.2⟩
  irq_cc u := by
    show Ppu.irq_cc (Ppu.dma_write u.ppu i v) = Ppu.irq_cc u.ppu
    rw [dma_write_eq]; rfl
  irq_lines u := by
    show ({ u with ppu := (Ppu.irq_lines (Ppu.dma_write u.ppu i v)).1 }, (Ppu.irq_lines (Ppu.dma_write u.ppu i v)).2) =
      ({ { u with ppu := (Ppu.irq_lines u.ppu).1 } with ppu := Ppu.dma_write (Ppu.irq_lines u.ppu).1 i v },
        (Ppu.irq_lines u.ppu).2)
    rw [dma_write_eq, dma_write_eq]; rfl
  irq_lines_q u h := h
  cc u := by
    show (Ppu.dma_write u.ppu i v).cc = u.ppu.cc
    rw [dma_write_eq]
  vblank u := by
    show Ppu.vblank_started (Ppu.dma_write u.ppu i v) = Ppu.vblank_started u.ppu
    rw [dma_write_eq]; rfl
  lcd_on u := by
    show Ppu.lcd_on (Ppu.dma_write u.ppu i v) = Ppu.lcd_on u.ppu
    rw [dma_write_eq]; rfl
  paint _ _ := rfl
  paint_q _ _ h := h

/-! ## `halted_run_t`: the halt flag and the T-cycles under OAM DMA -/

/-- No picture, OAM DMA on, HBlank DMA off. -/
def OwnedQ (u : Unit) : Prop := u.ppu.render = false ∧ NoDmaB true u.ppu.toCore

theorem unit_halt_owned : HaltPpu (P := Unit) OwnedQ where
  dot u b h := by
    obtain ⟨⟨c, r, f⟩, vid⟩ := u
    obtain ⟨hr, hn⟩ := h
    change r = false at hr
    have e := (dot_core_halt b c vid hn).1
    show Unit.mk (Ppu.dot ⟨setH b c, r, f⟩ vid).1 (Ppu.dot ⟨setH b c, r, f⟩ vid).2 =
      Unit.mk (Ppu.set_halted (Ppu.dot ⟨c, r, f⟩ vid).1 b) (Ppu.dot ⟨c, r, f⟩ vid).2
    rw [dot_off ⟨setH b c, r, f⟩ vid hr, dot_off ⟨c, r, f⟩ vid hr]
    show Unit.mk ⟨(Ppu.dot_core (setH b c) vid).1, r, f⟩ (Ppu.dot_core (setH b c) vid).2 =
      Unit.mk ⟨setH b (Ppu.dot_core c vid).1, r, f⟩ (Ppu.dot_core c vid).2
    rw [e]
  dot_q u h := by
    obtain ⟨hr, hn⟩ := h
    refine ⟨(dot_render u.ppu u.video).trans hr, ?_⟩
    show NoDmaB true (Ppu.dot u.ppu u.video).1.toCore
    rw [Ppu.dot_toCore]
    exact (dot_core_halt false u.ppu.toCore u.video hn).2
  irq_cc _ _ := rfl
  irq_lines _ _ := rfl
  irq_lines_q _ h := ⟨h.1, h.2.oam_dma, h.2.hdma⟩
  cc _ _ := rfl
  vblank _ _ := rfl
  lcd_on _ _ := rfl
  paint _ _ _ := rfl
  paint_q _ _ h := h

theorem hdma_off_ev (u : Unit) (h : DmaPpu.hdma_enabled u = false) : u.ppu.evAt EV_HDMA = DISABLED := by
  have : (u.ppu.evAt EV_HDMA != DISABLED) = false := h
  simpa only [bne_eq_false_iff_eq] using this

/-! ## No dot writes VRAM -/

attribute [local irreducible] Predict.predicted_next_xpos_time Sprites.do_event Render.update
  Lcd.mem_event Ppu.refresh_ev_next_go

/-- VRAM and its bank. -/
def vv (c : Ctl) : ByteArray × UInt8 := (c.vram, c.vram_bank)

theorem ly_event_vram (p : Core) : (Lycnt.ly_event p).vram = p.vram := by
  unfold Lycnt.ly_event; repeat' split
  all_goals rfl
theorem ly_event_vram_bank (p : Core) : (Lycnt.ly_event p).vram_bank = p.vram_bank := by
  unfold Lycnt.ly_event; repeat' split
  all_goals rfl

theorem update_loop_vram (cc : UInt64) (fuel : Nat) (p : Core) :
    (Lcd.update_loop fuel p cc).ctl.vram = p.ctl.vram := by
  induction fuel generalizing p with
  | zero => simp only [Lcd.update_loop]
  | succ fuel ih =>
    unfold Lcd.update_loop
    have hv := next_mem_event_val p
    generalize Lcd.next_mem_event p = me at hv ⊢
    have i8 : me.2 < 8 := by
      rcases hv with ⟨_, b⟩ | ⟨_, b⟩
      · rw [b]; decide
      · exact b
    by_cases h1 : p.ev_ly ≤ me.1
    · simp only [h1, if_true, decide_true]
      split
      · rfl
      · have e1 : (Render.update p p.ev_ly).ctl = p.ctl := ctl_of_view (Render.update_lcdView p p.ev_ly)
        refine (ih _).trans ?_
        show (Lycnt.ly_event (Render.update p p.ev_ly)).vram = p.vram
        exact (ly_event_vram _).trans (congrArg Ctl.vram e1)
    · simp only [h1, if_false, decide_false, Bool.false_eq_true]
      split
      · rfl
      · exact (ih _).trans (congrArg Ctl.vram
          ((mem_event_ctl (Render.update p me.1) me.2 me.1 i8).trans
            (ctl_of_view (Render.update_lcdView p me.1))))

theorem update_vram (p : Core) (cc : UInt64) : (Lcd.update p cc).ctl.vram = p.ctl.vram := by
  unfold Lcd.update
  split
  · rfl
  · exact (congrArg Ctl.vram (ctl_of_view (Render.update_lcdView _ cc))).trans (update_loop_vram cc _ p)

theorem update_loop_vram_bank (cc : UInt64) (fuel : Nat) (p : Core) :
    (Lcd.update_loop fuel p cc).ctl.vram_bank = p.ctl.vram_bank := by
  induction fuel generalizing p with
  | zero => simp only [Lcd.update_loop]
  | succ fuel ih =>
    unfold Lcd.update_loop
    have hv := next_mem_event_val p
    generalize Lcd.next_mem_event p = me at hv ⊢
    have i8 : me.2 < 8 := by
      rcases hv with ⟨_, b⟩ | ⟨_, b⟩
      · rw [b]; decide
      · exact b
    by_cases h1 : p.ev_ly ≤ me.1
    · simp only [h1, if_true, decide_true]
      split
      · rfl
      · have e1 : (Render.update p p.ev_ly).ctl = p.ctl := ctl_of_view (Render.update_lcdView p p.ev_ly)
        refine (ih _).trans ?_
        show (Lycnt.ly_event (Render.update p p.ev_ly)).vram_bank = p.vram_bank
        exact (ly_event_vram_bank _).trans (congrArg Ctl.vram_bank e1)
    · simp only [h1, if_false, decide_false, Bool.false_eq_true]
      split
      · rfl
      · exact (ih _).trans (congrArg Ctl.vram_bank
          ((mem_event_ctl (Render.update p me.1) me.2 me.1 i8).trans
            (ctl_of_view (Render.update_lcdView p me.1))))

theorem update_vram_bank (p : Core) (cc : UInt64) : (Lcd.update p cc).ctl.vram_bank = p.ctl.vram_bank := by
  unfold Lcd.update
  split
  · rfl
  · exact (congrArg Ctl.vram_bank (ctl_of_view (Render.update_lcdView _ cc))).trans (update_loop_vram_bank cc _ p)

attribute [local irreducible] Lcd.update Ppu.flush Ppu.refresh_ev_next in
theorem dot_keeps_vram (p : Core) (v : Video) :
    (Ppu.dot_core p v).1.vram = p.vram ∧ (Ppu.dot_core p v).1.vram_bank = p.vram_bank := by
  have key : ∀ (c : UInt64) (q : Core), vv (Ppu.flush (if c < q.ev_next then Render.update q c
      else Ppu.refresh_ev_next (Lcd.update q c)) v).1.ctl = vv q.ctl := by
    intro c q
    refine (congrArg vv (ctl_of_view (flush_view _ v))).trans ?_
    split
    · exact congrArg vv (ctl_of_view (Render.update_lcdView q c))
    · refine (congrArg vv (refresh_ctl _)).trans ?_
      show ((Lcd.update q c).ctl.vram, (Lcd.update q c).ctl.vram_bank) = (q.ctl.vram, q.ctl.vram_bank)
      rw [update_vram, update_vram_bank]
  suffices h : vv (Ppu.dot_core p v).1.ctl = vv p.ctl from
    ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  unfold Ppu.dot_core
  dsimp only
  generalize (if p.ds then (2 : UInt64) else 1) = step
  split
  · generalize (if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) = frame
    by_cases c : p.off_cycles + step ≥ frame
    · simp only [c, if_true]; rfl
    · simp only [c, if_false]; rfl
  · exact key (p.cc + step) { p with hblank_edge := false, vblank_edge := false, cc := p.cc + step }

/-! ## No dot raises the HBlank request while HBlank DMA is off -/

section Req
attribute [local irreducible] Lcd.update_loop Lcd.update Ppu.flush
set_option maxHeartbeats 400000
variable {ob : Bool}

theorem update_loop_hf (hb : HF) (cc : UInt64) (fuel : Nat) (p : Core) (h : NoDmaB ob p) :
    Lcd.update_loop fuel (setF hb p) cc = setF hb (Lcd.update_loop fuel p cc) := by
  induction fuel generalizing p with
  | zero => simp only [Lcd.update_loop]
  | succ fuel ih =>
    unfold Lcd.update_loop
    simp only [Lcd.next_mem_event_hf, setF.ev_ly]
    have hi := next_mem_event_ne_hdma p h.hdma
    generalize Lcd.next_mem_event p = me at hi ⊢
    have hr : ∀ t, NoDmaB ob (Render.update p t) := fun t => h.of_view (Render.update_lcdView p t)
    by_cases h1 : p.ev_ly ≤ me.1
    · simp only [h1, if_true]
      split
      · rfl
      · simp only [Render.update_hf, Lycnt.ly_event_hf, setF.ly_time]
        have hq : NoDmaB ob { Lycnt.ly_event (Render.update p p.ev_ly) with
            ev_ly := (Lycnt.ly_event (Render.update p p.ev_ly)).ly_time } :=
          ⟨(hr p.ev_ly).oam_dma, (hr p.ev_ly).hdma⟩
        exact ih _ hq
    · simp only [h1, if_false, decide_false, Bool.false_eq_true]
      split
      · rfl
      · rw [Render.update_hf, Lcd.mem_event_hf _ _ _ _ hi]
        exact ih _ ((hr me.1).mem_event me.2 me.1 hi)

theorem update_hf (hb : HF) (cc : UInt64) (p : Core) (h : NoDmaB ob p) :
    Lcd.update (setF hb p) cc = setF hb (Lcd.update p cc) := by
  have e := update_loop_hf hb cc 10000 p h
  unfold Lcd.update
  simp only [setF.lcdc]
  split
  · rfl
  · rw [e, Render.update_hf]

/-- A map that commutes with setting the two HBlank flags keeps them. -/
theorem keeps_req {f : Core → Core} (p : Core) (nat : f (setF ⟨p.hdma_request, p.hblank_edge⟩ p) =
    setF ⟨p.hdma_request, p.hblank_edge⟩ (f p)) : (f p).hdma_request = p.hdma_request :=
  have e : f p = setF ⟨p.hdma_request, p.hblank_edge⟩ (f p) := nat
  (congrArg Core.hdma_request e).trans rfl

theorem dot_core_req (p : Core) (v : Video) (h : NoDmaB ob p) :
    (Ppu.dot_core p v).1.hdma_request = p.hdma_request := by
  unfold Ppu.dot_core
  dsimp only
  generalize (if p.ds then (2 : UInt64) else 1) = step
  split
  · generalize (if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) = frame
    by_cases c : p.off_cycles + step ≥ frame
    · simp only [c, if_true]
    · simp only [c, if_false]
  · generalize hq : ({ p with hblank_edge := false, vblank_edge := false, cc := p.cc + step } : Core) = q
    have hn : NoDmaB ob q := by rw [← hq]; exact ⟨h.oam_dma, h.hdma⟩
    have hrq : q.hdma_request = p.hdma_request := by rw [← hq]
    rw [← hrq]
    have e1 : ∀ x : Core, (Ppu.flush x v).1.hdma_request = x.hdma_request := fun x =>
      keeps_req (f := fun y => (Ppu.flush y v).1) x (by
        show (Ppu.flush (setF _ x) v).1 = _
        rw [Ppu.flush_hf]; rfl)
    rw [e1]
    split
    · exact keeps_req (f := fun y => Render.update y (p.cc + step)) q (Render.update_hf _ _ _)
    · refine (keeps_req (f := Ppu.refresh_ev_next) _ (Ppu.refresh_ev_next_hf _ _)).trans ?_
      exact keeps_req (f := fun y => Lcd.update y (p.cc + step)) q (update_hf _ _ q hn)

end Req

theorem afterDot_req (u : Unit) (he : u.ppu.evAt EV_HDMA = DISABLED) :
    (afterDot u).ppu.hdma_request = u.ppu.hdma_request := by
  show (afterDot u).ppu.toCore.hdma_request = _
  rw [afterDot_core]
  exact dot_core_req _ _ (ob := u.ppu.oam_dma) ⟨rfl, he⟩

/-- No HBlank request while HBlank DMA is off. -/
def NoReq (p : Ppu) : Prop := p.evAt EV_HDMA = DISABLED → p.hdma_request = false

/-! ## What the T-cycles keep -/

variable {A : Type} [QuickApu A]

/-- A property of the PPU that every dot keeps is kept by the T-cycles. -/
theorem run_keeps (S : Ppu → Prop) (step : ∀ u : Unit, S u.ppu → S (afterDot u).ppu)
    (n : Nat) (gb : Gb Unit A) (h : S gb.ppu.ppu) : S (run_t n gb).ppu.ppu := by
  have := run_ppu (A := A) (fun _ p => S p)
    (0 + dotsIn gb.tick_phase.toNat (n * ticks_per_t gb))
    (fun _ u _ h => step u h) n 0 gb h (Nat.le_refl _)
  exact this

theorem run_oam_dma (n : Nat) (gb : Gb Unit A) : (run_t n gb).ppu.ppu.oam_dma = gb.ppu.ppu.oam_dma :=
  run_keeps (fun p => p.oam_dma = gb.ppu.ppu.oam_dma) (fun u h => (afterDot_oam_dma u).trans h) n gb rfl

theorem run_render (n : Nat) (gb : Gb Unit A) : (run_t n gb).ppu.ppu.render = gb.ppu.ppu.render :=
  run_keeps (fun p => p.render = gb.ppu.ppu.render) (fun u h => (afterDot_render u).trans h) n gb rfl

theorem afterDot_hdma (u : Unit) (h : u.ppu.evAt EV_HDMA = DISABLED) :
    (afterDot u).ppu.evAt EV_HDMA = DISABLED := by
  show (afterDot u).ppu.toCore.evAt EV_HDMA = DISABLED
  rw [afterDot_core]
  exact (dot_core_halt false u.ppu.toCore u.video (ob := u.ppu.oam_dma) ⟨rfl, h⟩).2.hdma

theorem run_hdma (n : Nat) (gb : Gb Unit A) (h : gb.ppu.ppu.evAt EV_HDMA = DISABLED) :
    (run_t n gb).ppu.ppu.evAt EV_HDMA = DISABLED :=
  run_keeps (fun p => p.evAt EV_HDMA = DISABLED) afterDot_hdma n gb h

/-- HBlank DMA off and no request: kept by the T-cycles. -/
theorem run_req (n : Nat) (gb : Gb Unit A) (he : gb.ppu.ppu.evAt EV_HDMA = DISABLED)
    (hr : gb.ppu.ppu.hdma_request = false) : (run_t n gb).ppu.ppu.hdma_request = false :=
  (run_keeps (fun p => p.evAt EV_HDMA = DISABLED ∧ p.hdma_request = false)
    (fun u h => ⟨afterDot_hdma u h.1, (afterDot_req u h.1).trans h.2⟩) n gb ⟨he, hr⟩).2

theorem afterDot_vram (u : Unit) :
    (afterDot u).ppu.vram = u.ppu.vram ∧ (afterDot u).ppu.vram_bank = u.ppu.vram_bank := by
  have e : (afterDot u).ppu.toCore = _ := afterDot_core u
  have k := dot_keeps_vram u.ppu.toCore u.video
  exact ⟨(congrArg Core.vram e).trans k.1, (congrArg Core.vram_bank e).trans k.2⟩

theorem run_vram (n : Nat) (gb : Gb Unit A) :
    (run_t n gb).ppu.ppu.vram = gb.ppu.ppu.vram ∧ (run_t n gb).ppu.ppu.vram_bank = gb.ppu.ppu.vram_bank :=
  run_keeps (fun p => p.vram = gb.ppu.ppu.vram ∧ p.vram_bank = gb.ppu.ppu.vram_bank)
    (fun u h => ⟨(afterDot_vram u).1.trans h.1, (afterDot_vram u).2.trans h.2⟩) n gb ⟨rfl, rfl⟩

/-! ## The laws -/

/-- OAM DMA owns OAM and no picture is drawn. -/
def Owned (g : Gb Unit A) : Prop := OwnedU g.ppu

/-- **`DmaLaws`** for the concrete PPU, for any `Good` that does not read OAM. -/
theorem dma_laws (Good : Gb Unit A → Prop) (good_write : ∀ (gb : Gb Unit A) i v,
      Good gb → Good (CaseStallDma.wr i v gb)) :
    CaseStallDma.DmaLaws (P := Unit) (A := A) Good Owned where
  good_write := good_write
  own_run_t n gb h := ⟨(run_render n gb).trans h.1, (run_oam_dma n gb).trans h.2⟩
  own_rest gb gb' e h := by
    show OwnedU gb'.ppu
    rw [e]; exact h
  own_write gb i v h := by
    show (Ppu.dma_write gb.ppu.ppu i v).render = false ∧ (Ppu.dma_write gb.ppu.ppu i v).oam_dma = true
    rw [dma_write_eq]; exact h
  write_run_t n gb i v h := (Clock.Equivar.run_t_mapped (A := A) (unit_write_equiv i v) n gb h).1
  halted_run_t n gb b h hen :=
    (run_t_halted (A := A) unit_halt_owned b n gb ⟨h.1, h.2, hdma_off_ev gb.ppu hen⟩).1
  halted_write p b i v := by
    show Unit.map (Unit.map p (Ppu.dma_write · i v)) (Ppu.set_halted · b) =
      Unit.map (Unit.map p (Ppu.set_halted · b)) (Ppu.dma_write · i v)
    simp only [Unit.map, dma_write_eq]
    rfl
  en_write p i v := by
    show Ppu.hdma_enabled (Ppu.dma_write p.ppu i v) = Ppu.hdma_enabled p.ppu
    rw [dma_write_eq]; rfl
  en_halted _ _ := rfl
  vram_run_t n gb := run_vram n gb
  vram_halted _ _ := ⟨rfl, rfl⟩

/-- **`BackLaws`** for the concrete PPU. -/
theorem back_laws : Quick.Laws.BackLaws (P := Unit) (A := A) Idle Owned where
  idle_ppu g g' e h := by
    show g'.ppu.ppu.oam_dma = false
    rw [e]; exact h
  idle_back n g h := (run_oam_dma n g).symm.trans h
  idle_halted_back _ _ h := h
  own_back n g h := ⟨(run_render n g).symm.trans h.1, (run_oam_dma n g).symm.trans h.2⟩
  own_halted_back _ _ h := h
  render_run_t n g := run_render n g
  render_halted _ _ := rfl

/-- HBlank DMA stays off over the T-cycles. -/
theorem en_run_t (n : Nat) (gb : Gb Unit A) (h : DmaPpu.hdma_enabled gb.ppu = false) :
    DmaPpu.hdma_enabled (run_t n gb).ppu = false := by
  have e := run_hdma n gb (hdma_off_ev gb.ppu h)
  show ((run_t n gb).ppu.ppu.evAt EV_HDMA != DISABLED) = false
  rw [e]
  exact bne_self_eq_false DISABLED

theorem en_halted (u : Unit) (b : Bool) : DmaPpu.hdma_enabled (DmaPpu.set_halted u b) = DmaPpu.hdma_enabled u :=
  rfl

/-- With no request pending, taking the HBlank request changes nothing. -/
theorem rq_none (u : Unit) (h : u.ppu.hdma_request = false) : DmaPpu.take_hdma_request u = (u, false) := by
  show ({ u with ppu := { u.ppu with hdma_request := false } }, u.ppu.hdma_request) = (u, false)
  have e : ({ u.ppu with hdma_request := false } : Ppu) = u.ppu := by
    rw [← h]
  rw [e, h]

theorem req_of_take (u : Unit) (h : DmaPpu.take_hdma_request u = (u, false)) : u.ppu.hdma_request = false :=
  congrArg Prod.snd h

omit [QuickApu A] in
/-- **`rq_off`** (the restated form), for a `Good` that excludes a stale request. -/
theorem rq_off (Good : Gb Unit A → Prop) (noreq : ∀ gb, Good gb → NoReq gb.ppu.ppu) :
    ∀ gb : Gb Unit A, Good gb → DmaPpu.hdma_enabled gb.ppu = false →
      DmaPpu.take_hdma_request gb.ppu = (gb.ppu, false) :=
  fun gb g hen => rq_none gb.ppu (noreq gb g (hdma_off_ev gb.ppu hen))

/-- Companion of `en_run_t`: with HBlank DMA off, the T-cycles raise no request. -/
theorem rq_run_t (n : Nat) (gb : Gb Unit A) (hen : DmaPpu.hdma_enabled gb.ppu = false)
    (h : DmaPpu.take_hdma_request gb.ppu = (gb.ppu, false)) :
    DmaPpu.take_hdma_request (run_t n gb).ppu = ((run_t n gb).ppu, false) :=
  rq_none _ (run_req n gb (hdma_off_ev gb.ppu hen) (req_of_take _ h))

/-- Companion of `en_halted`: the halt flag raises no request. -/
theorem rq_halted (u : Unit) (b : Bool) (h : DmaPpu.take_hdma_request u = (u, false)) :
    DmaPpu.take_hdma_request (DmaPpu.set_halted u b) = (DmaPpu.set_halted u b, false) :=
  rq_none _ (req_of_take u h)

end Ratboy.Ppu
