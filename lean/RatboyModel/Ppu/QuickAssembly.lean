/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.CaseIo
import RatboyModel.Ppu.QuietGb
import RatboyModel.Ppu.RunEquiv
import RatboyModel.Ppu.Wake
/-! # The concrete PPU in quick's assembly

`LibPpu`, `Assembly.Laws` and `CaseIo.IoLaws` for `Ppu.Unit`. What is not proven is named as a
hypothesis: `BulkPpu` (catch_up), `Settles` (the renderer is at rest after a dot) and `RunPutVblank`
(a VRAM store during VBlank does not disturb the dots). -/

namespace Ratboy.Ppu

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Ppu.LcdTheorems
open Ratboy.Quick Ratboy.Quick.Behind

instance : Lib.LibPpu Unit where
  toQuickPpu := inferInstanceAs (QuickPpu Unit)
  render u := u.ppu.render
  ly u := u.ppu.ly
  ly_time u := u.ppu.ly_time
  hdma_request u := u.ppu.hdma_request
  halted u := u.ppu.cpu_halted
  ly_value u cc := Lcd.ly_value u.ppu.toCore cc
  vram_index u a := Lcd.vram_index u.ppu.toCore a
  wake u := Ppu.wake u.ppu.toCore

/-! ## What no event touches -/

structure Ctl where
  cc : UInt64
  lcdc : UInt8
  ds : Bool
  oam_dma : Bool
  ly : UInt8
  ly_time : UInt64
  ev_ly : UInt64
  vram_bank : UInt8
  vram : ByteArray

def _root_.Ratboy.Ppu.Core.ctl (p : Core) : Ctl :=
  ⟨p.cc, p.lcdc, p.ds, p.oam_dma, p.ly, p.ly_time, p.ev_ly, p.vram_bank, p.vram⟩

theorem ctl_of_view {p q : Core} (h : q.lcdView = p.lcdView) : q.ctl = p.ctl := by
  have h1 := congrArg LcdView.cc h
  have h2 := congrArg LcdView.lcdc h
  have h3 := congrArg LcdView.ds h
  have h4 := congrArg LcdView.oam_dma h
  have h5 := congrArg LcdView.ly h
  have h6 := congrArg LcdView.ly_time h
  have h7 := congrArg LcdView.ev_ly h
  have h8 := congrArg LcdView.vram_bank h
  have h9 := congrArg LcdView.vram h
  simp only [Core.lcdView] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [Core.ctl, h1, h2, h3, h4, h5, h6, h7, h8, h9]

section
attribute [local irreducible] Predict.predicted_next_xpos_time Sprites.do_event
  Irqs.lyc_do_event

theorem mode3_ctl (p : Core) : (Lcd.mode3_cycles_change p).ctl = p.ctl := by
  have m0 : ∀ q : Core,
      (if (q.evAt EV_M0IRQ != DISABLED && q.evAt EV_M0IRQ > q.now) = true then
        Lcd.set_ev (Predict.predicted_next_xpos_time q 166).1 EV_M0IRQ
          (Predict.predicted_next_xpos_time q 166).2
      else q).ctl = q.ctl := by
    intro q
    split
    · exact ctl_of_view (p := q) (q := (Predict.predicted_next_xpos_time q 166).1)
        (Predict.predicted_next_xpos_time_lcdView q 166)
    · rfl
  have hd : ∀ q : Core,
      (if (q.evAt EV_HDMA != DISABLED && q.evAt EV_HDMA > q.last_m0_time) = true then
        Lcd.set_ev { (Predict.predicted_next_xpos_time q 167).1 with
          next_m0_time := (Predict.predicted_next_xpos_time q 167).2 } EV_HDMA
          (Predict.predicted_next_xpos_time q 167).2
      else q).ctl = q.ctl := by
    intro q
    split
    · exact ctl_of_view (p := q) (q := (Predict.predicted_next_xpos_time q 167).1)
        (Predict.predicted_next_xpos_time_lcdView q 167)
    · rfl
  exact (hd _).trans (m0 _)

attribute [local irreducible] Lcd.mode3_cycles_change in
theorem mem_event_ctl (p : Core) (i : Nat) (t : UInt64) (hi : i < 8) : (Lcd.mem_event p i t).ctl = p.ctl := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · show (Lcd.mem_event p EV_ONESHOT_STATIRQ t).ctl = p.ctl
    rw [mem_event_oneshot]; rfl
  · show (Lcd.mem_event p EV_ONESHOT_UPDATEWY2 t).ctl = p.ctl
    rw [mem_event_wy2]
    show (Lcd.mode3_cycles_change { p with wy2 := p.wy }).ctl = p.ctl
    rw [mode3_ctl]; rfl
  · show (Lcd.mem_event p EV_M1IRQ t).ctl = p.ctl
    rw [mem_event_m1]
    dsimp only
    unfold Irqs.ms_do_m1
    rfl
  · show (Lcd.mem_event p EV_LYCIRQ t).ctl = p.ctl
    rw [mem_event_lyc]
    have a : (Irqs.lyc_do_event p).1.ctl = p.ctl := by unfold Irqs.lyc_do_event; rfl
    have b : ∀ q : Core, (Lcd.flag_irq q 2 t).ctl = q.ctl := fun _ => rfl
    show (_root_.ite ((Irqs.lyc_do_event p).2 = true) (Lcd.flag_irq (Irqs.lyc_do_event p).1 2 t)
      (Irqs.lyc_do_event p).1).ctl = p.ctl
    split
    · exact (b _).trans a
    · exact a
  · show (Lcd.mem_event p EV_SPRITEMAP t).ctl = p.ctl
    rw [mem_event_sprite, mode3_ctl]
    exact ctl_of_view (p := p) (q := (Sprites.do_event p t).1) (Sprites.do_event_lcdView p t)
  · show (Lcd.mem_event p EV_HDMA t).ctl = p.ctl
    rw [mem_event_hdma]
    have a : (Lcd.flag_hdma_video p).ctl = p.ctl := by unfold Lcd.flag_hdma_video; split <;> rfl
    exact (ctl_of_view (p := Lcd.flag_hdma_video p)
      (q := (Predict.predicted_next_xpos_time (Lcd.flag_hdma_video p) 167).1)
      (Predict.predicted_next_xpos_time_lcdView _ _)).trans a
  · show (Lcd.mem_event p EV_M2IRQ t).ctl = p.ctl
    rw [mem_event_m2]
    unfold Lcd.mode2_irq_event
    dsimp only
    generalize (_root_.ite (p.ev_ly - t < 16) (Lcd.inc_ly p.ly) p.ly) = ly'
    have a : ∀ l s y, (Irqs.ms_do_m2 p l s y).1.ctl = p.ctl := fun _ _ _ => by unfold Irqs.ms_do_m2; rfl
    have b : ∀ q : Core, (Lcd.flag_irq q 2 t).ctl = q.ctl := fun _ => rfl
    show (_root_.ite ((Irqs.ms_do_m2 p ly' p.stat_reg p.lyc_src).2 = true)
      (Lcd.flag_irq (Irqs.ms_do_m2 p ly' p.stat_reg p.lyc_src).1 2 t)
      (Irqs.ms_do_m2 p ly' p.stat_reg p.lyc_src).1).ctl = p.ctl
    split
    · exact (b _).trans (a _ _ _)
    · exact a _ _ _
  · show (Lcd.mem_event p EV_M0IRQ t).ctl = p.ctl
    rw [mem_event_m0]
    dsimp only
    have a : ∀ l s y, (Irqs.ms_do_m0 p l s y).1.ctl = p.ctl := fun _ _ _ => by unfold Irqs.ms_do_m0; rfl
    have b : ∀ q : Core, (Lcd.flag_irq q 2 t).ctl = q.ctl := fun _ => rfl
    have c : ∀ q : Core, q.ctl = p.ctl →
        (if (q.stat_reg &&& 0x08 != 0) = true then
          Lcd.set_ev (Predict.predicted_next_xpos_time q 166).1 EV_M0IRQ
            (Predict.predicted_next_xpos_time q 166).2
        else Lcd.set_ev q EV_M0IRQ DISABLED).ctl = p.ctl := by
      intro q h
      split
      · exact (ctl_of_view (p := q) (q := (Predict.predicted_next_xpos_time q 166).1)
          (Predict.predicted_next_xpos_time_lcdView q 166)).trans h
      · exact h
    apply c
    split
    · exact (b _).trans (a _ _ _)
    · exact a _ _ _

end

/-! ## What every dot keeps -/

/-- `ev_next` is exact. -/
def Refreshed (p : Core) : Prop := Ppu.refresh_ev_next_go p NUM_EVENTS 0 p.ev_ly = p.ev_next

theorem Refreshed.eq {p : Core} (h : Refreshed p) : Ppu.refresh_ev_next p = p := by
  unfold Ppu.refresh_ev_next; rw [h]

/-- The LY counter's event is `ly_time`. -/
def EvLy (p : Core) : Prop := p.ev_ly = p.ly_time

attribute [local irreducible] Render.update Lcd.mem_event

theorem update_loop_keeps (cc : UInt64) (fuel : Nat) (p : Core) (h : EvLy p) :
    let q := Lcd.update_loop fuel p cc
    EvLy q ∧ q.cc = p.cc ∧ q.lcdc = p.lcdc ∧ q.ds = p.ds ∧ q.oam_dma = p.oam_dma ∧
      q.vram_bank = p.vram_bank ∧ q.vram = p.vram := by
  induction fuel generalizing p with
  | zero => intro q; simp only [q, Lcd.update_loop]; exact ⟨h, trivial, trivial, trivial, trivial, trivial, trivial⟩
  | succ fuel ih =>
    intro q
    simp only [q]
    unfold Lcd.update_loop
    have hv := next_mem_event_val p
    generalize Lcd.next_mem_event p = me at hv ⊢
    have i8 : me.2 < 8 := by
      rcases hv with ⟨_, b⟩ | ⟨_, b⟩
      · rw [b]; decide
      · exact b
    have viaRender : ∀ t, (Render.update p t).ctl = p.ctl := fun t => ctl_of_view (Render.update_lcdView p t)
    have step : ∀ r : Core, EvLy r → r.cc = p.cc → r.lcdc = p.lcdc → r.ds = p.ds → r.oam_dma = p.oam_dma →
        r.vram_bank = p.vram_bank → r.vram = p.vram →
        EvLy (Lcd.update_loop fuel r cc) ∧ (Lcd.update_loop fuel r cc).cc = p.cc ∧
          (Lcd.update_loop fuel r cc).lcdc = p.lcdc ∧ (Lcd.update_loop fuel r cc).ds = p.ds ∧
          (Lcd.update_loop fuel r cc).oam_dma = p.oam_dma ∧
          (Lcd.update_loop fuel r cc).vram_bank = p.vram_bank ∧ (Lcd.update_loop fuel r cc).vram = p.vram := by
      intro r hr a b c d e f
      obtain ⟨x0, x1, x2, x3, x4, x5, x6⟩ := ih r hr
      exact ⟨x0, x1.trans a, x2.trans b, x3.trans c, x4.trans d, x5.trans e, x6.trans f⟩
    by_cases h1 : p.ev_ly ≤ me.1
    · simp only [h1, if_true, decide_true]
      split
      · exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have v := viaRender p.ev_ly
        exact step _ rfl (congrArg Ctl.cc v) (congrArg Ctl.lcdc v) (congrArg Ctl.ds v)
          (congrArg Ctl.oam_dma v) (congrArg Ctl.vram_bank v) (congrArg Ctl.vram v)
    · simp only [h1, if_false, decide_false, Bool.false_eq_true]
      split
      · exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · have v := (mem_event_ctl (Render.update p me.1) me.2 me.1 i8).trans (viaRender me.1)
        refine step _ ?_ (congrArg Ctl.cc v) (congrArg Ctl.lcdc v) (congrArg Ctl.ds v)
          (congrArg Ctl.oam_dma v) (congrArg Ctl.vram_bank v) (congrArg Ctl.vram v)
        exact (congrArg Ctl.ev_ly v).trans (h.trans (congrArg Ctl.ly_time v).symm)

/-- Nor do `ly` and `ly_time` move before `ly_time`. -/
theorem update_loop_line (cc : UInt64) (fuel : Nat) (p : Core) (h : EvLy p) (lt : cc < p.ly_time) :
    (Lcd.update_loop fuel p cc).ly = p.ly ∧ (Lcd.update_loop fuel p cc).ly_time = p.ly_time := by
  induction fuel generalizing p with
  | zero => simp only [Lcd.update_loop, and_self]
  | succ fuel ih =>
    unfold Lcd.update_loop
    have hv := next_mem_event_val p
    generalize Lcd.next_mem_event p = me at hv ⊢
    have i8 : me.2 < 8 := by
      rcases hv with ⟨_, b⟩ | ⟨_, b⟩
      · rw [b]; decide
      · exact b
    by_cases h1 : p.ev_ly ≤ me.1
    · have c : cc < p.ev_ly := by rw [h]; exact lt
      simp only [h1, if_true, decide_true, c, and_self]
    · simp only [h1, if_false, decide_false, Bool.false_eq_true]
      split
      · exact ⟨rfl, rfl⟩
      · have v := (mem_event_ctl (Render.update p me.1) me.2 me.1 i8).trans
          (ctl_of_view (Render.update_lcdView p me.1))
        have a := ih (Lcd.mem_event (Render.update p me.1) me.2 me.1)
          ((congrArg Ctl.ev_ly v).trans (h.trans (congrArg Ctl.ly_time v).symm))
          (by rw [show (Lcd.mem_event (Render.update p me.1) me.2 me.1).ly_time = p.ly_time from
            congrArg Ctl.ly_time v]; exact lt)
        exact ⟨a.1.trans (congrArg Ctl.ly v), a.2.trans (congrArg Ctl.ly_time v)⟩

theorem refresh_go_congr (p q : Core) (h : q.ev = p.ev) (n i : Nat) (m : UInt64) :
    Ppu.refresh_ev_next_go q n i m = Ppu.refresh_ev_next_go p n i m := by
  induction n generalizing i m with
  | zero => rfl
  | succ n ih =>
    have e : q.evAt i = p.evAt i := by unfold Core.evAt; rw [h]
    simp only [Ppu.refresh_ev_next_go, e, ih]

attribute [local irreducible] Ppu.refresh_ev_next_go

theorem Refreshed.of_eq {p q : Core} (h : Refreshed p) (a : q.ev = p.ev) (b : q.ev_ly = p.ev_ly)
    (c : q.ev_next = p.ev_next) : Refreshed q := by
  unfold Refreshed at h ⊢
  rw [refresh_go_congr p q a, b, c]; exact h

theorem Refreshed.of_view {p q : Core} (h : Refreshed p) (v : q.lcdView = p.lcdView) : Refreshed q :=
  h.of_eq (congrArg LcdView.ev v) (congrArg LcdView.ev_ly v) (congrArg LcdView.ev_next v)

theorem refresh_ctl (p : Core) : (Ppu.refresh_ev_next p).ctl = p.ctl := by
  unfold Ppu.refresh_ev_next; rfl

theorem refresh_refreshed (p : Core) : Refreshed (Ppu.refresh_ev_next p) := by
  have e : ∀ m : UInt64, Ppu.refresh_ev_next_go { p with ev_next := m } NUM_EVENTS 0 p.ev_ly =
      Ppu.refresh_ev_next_go p NUM_EVENTS 0 p.ev_ly := fun m => refresh_go_congr p { p with ev_next := m } rfl _ _ _
  exact e _

/-! ## One dot -/

attribute [local irreducible] Lcd.update Ppu.flush Ppu.refresh_ev_next

/-- What a dot keeps, whatever runs in it. -/
structure DotKeeps (p q : Core) : Prop where
  evly : EvLy q
  refreshed : Refreshed q
  lcdc : q.lcdc = p.lcdc
  ds : q.ds = p.ds
  oam_dma : q.oam_dma = p.oam_dma
  vram_bank : q.vram_bank = p.vram_bank
  vram : q.vram = p.vram
  cc : q.cc = p.cc + (if p.ds then 2 else 1)
  line : p.cc + (if p.ds then 2 else 1) < p.ly_time → q.ly = p.ly ∧ q.ly_time = p.ly_time

theorem update_keeps (p : Core) (cc : UInt64) (h : EvLy p) :
    let q := Lcd.update p cc
    EvLy q ∧ q.cc = p.cc ∧ q.lcdc = p.lcdc ∧ q.ds = p.ds ∧ q.oam_dma = p.oam_dma ∧
      q.vram_bank = p.vram_bank ∧ q.vram = p.vram ∧
      (cc < p.ly_time → q.ly = p.ly ∧ q.ly_time = p.ly_time) := by
  intro q
  simp only [q]
  unfold Lcd.update
  split
  · exact ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
  · have a := update_loop_keeps cc 10000 p h
    dsimp only at a
    have v := ctl_of_view (Render.update_lcdView (Lcd.update_loop 10000 p cc) cc)
    refine ⟨(congrArg Ctl.ev_ly v).trans (a.1.trans (congrArg Ctl.ly_time v).symm),
      (congrArg Ctl.cc v).trans a.2.1, (congrArg Ctl.lcdc v).trans a.2.2.1,
      (congrArg Ctl.ds v).trans a.2.2.2.1, (congrArg Ctl.oam_dma v).trans a.2.2.2.2.1,
      (congrArg Ctl.vram_bank v).trans a.2.2.2.2.2.1, (congrArg Ctl.vram v).trans a.2.2.2.2.2.2,
      fun lt => ?_⟩
    have b := update_loop_line cc 10000 p h lt
    exact ⟨(congrArg Ctl.ly v).trans b.1, (congrArg Ctl.ly_time v).trans b.2⟩

theorem flush_refreshed (p : Core) (v : Video) (h : Refreshed p) : Refreshed (Ppu.flush p v).1 :=
  h.of_view (flush_view p v)

theorem dot_keeps (p : Core) (v : Video) (h : EvLy p) (r : Refreshed p) :
    DotKeeps p (Ppu.dot_core p v).1 := by
  cases off : (p.lcdc &&& 0x80 == 0)
  case true =>
    have keep : ∀ (e : Bool) (oc : UInt64), DotKeeps p
        { p with hblank_edge := false, vblank_edge := e, cc := p.cc + (if p.ds then 2 else 1),
                 off_cycles := oc } := fun e oc =>
      ⟨h, r.of_eq rfl rfl rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩
    unfold Ppu.dot_core
    simp only [off, if_true]
    generalize (if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) = frame
    by_cases c : p.off_cycles + (if p.ds then 2 else 1) ≥ frame
    · simp only [c, if_true]
      exact keep true 0
    · simp only [c, if_false]
      exact keep false _
  case false =>
    have key : ∀ (c : UInt64) (q : Core), EvLy q → Refreshed q →
        let s := (Ppu.flush (if c < q.ev_next then Render.update q c
          else Ppu.refresh_ev_next (Lcd.update q c)) v).1
        EvLy s ∧ Refreshed s ∧ s.cc = q.cc ∧ s.lcdc = q.lcdc ∧ s.ds = q.ds ∧ s.oam_dma = q.oam_dma ∧
          s.vram_bank = q.vram_bank ∧ s.vram = q.vram ∧
          (c < q.ly_time → s.ly = q.ly ∧ s.ly_time = q.ly_time) := by
      intro c q hq rq s
      have f : ∀ x : Core, (Ppu.flush x v).1.ctl = x.ctl := fun x => ctl_of_view (flush_view x v)
      have mid : ∀ x : Core, EvLy x → Refreshed x → x.cc = q.cc → x.lcdc = q.lcdc → x.ds = q.ds →
          x.oam_dma = q.oam_dma → x.vram_bank = q.vram_bank → x.vram = q.vram →
          (c < q.ly_time → x.ly = q.ly ∧ x.ly_time = q.ly_time) →
          EvLy (Ppu.flush x v).1 ∧ Refreshed (Ppu.flush x v).1 ∧ (Ppu.flush x v).1.cc = q.cc ∧
            (Ppu.flush x v).1.lcdc = q.lcdc ∧ (Ppu.flush x v).1.ds = q.ds ∧
            (Ppu.flush x v).1.oam_dma = q.oam_dma ∧ (Ppu.flush x v).1.vram_bank = q.vram_bank ∧
            (Ppu.flush x v).1.vram = q.vram ∧
            (c < q.ly_time → (Ppu.flush x v).1.ly = q.ly ∧ (Ppu.flush x v).1.ly_time = q.ly_time) := by
        intro x x0 x1 x2 x3 x4 x5 x6 x7 x8
        have w := f x
        exact ⟨(congrArg Ctl.ev_ly w).trans (x0.trans (congrArg Ctl.ly_time w).symm), flush_refreshed x v x1,
          (congrArg Ctl.cc w).trans x2, (congrArg Ctl.lcdc w).trans x3, (congrArg Ctl.ds w).trans x4,
          (congrArg Ctl.oam_dma w).trans x5, (congrArg Ctl.vram_bank w).trans x6,
          (congrArg Ctl.vram w).trans x7,
          fun lt => ⟨(congrArg Ctl.ly w).trans (x8 lt).1, (congrArg Ctl.ly_time w).trans (x8 lt).2⟩⟩
      simp only [s]
      split
      · have w := ctl_of_view (Render.update_lcdView q c)
        exact mid _ ((congrArg Ctl.ev_ly w).trans (hq.trans (congrArg Ctl.ly_time w).symm))
          (rq.of_view (Render.update_lcdView q c)) (congrArg Ctl.cc w) (congrArg Ctl.lcdc w)
          (congrArg Ctl.ds w) (congrArg Ctl.oam_dma w) (congrArg Ctl.vram_bank w) (congrArg Ctl.vram w)
          (fun _ => ⟨congrArg Ctl.ly w, congrArg Ctl.ly_time w⟩)
      · have u := update_keeps q c hq
        dsimp only at u
        obtain ⟨u0, u1, u2, u3, u4, u5, u6, u7⟩ := u
        have w := refresh_ctl (Lcd.update q c)
        exact mid _ ((congrArg Ctl.ev_ly w).trans (u0.trans (congrArg Ctl.ly_time w).symm)) (refresh_refreshed _)
          ((congrArg Ctl.cc w).trans u1) ((congrArg Ctl.lcdc w).trans u2) ((congrArg Ctl.ds w).trans u3)
          ((congrArg Ctl.oam_dma w).trans u4) ((congrArg Ctl.vram_bank w).trans u5)
          ((congrArg Ctl.vram w).trans u6)
          (fun lt => ⟨(congrArg Ctl.ly w).trans (u7 lt).1, (congrArg Ctl.ly_time w).trans (u7 lt).2⟩)
    have e : (Ppu.dot_core p v).1 = (Ppu.flush (if p.cc + (if p.ds then 2 else 1) <
          ({ p with hblank_edge := false, vblank_edge := false, cc := p.cc + (if p.ds then 2 else 1) } : Core).ev_next
        then Render.update { p with hblank_edge := false, vblank_edge := false, cc := p.cc + (if p.ds then 2 else 1) }
          (p.cc + (if p.ds then 2 else 1))
        else Ppu.refresh_ev_next (Lcd.update
          { p with hblank_edge := false, vblank_edge := false, cc := p.cc + (if p.ds then 2 else 1) }
          (p.cc + (if p.ds then 2 else 1)))) v).1 := by
      unfold Ppu.dot_core
      simp only [off, Bool.false_eq_true, if_false]
    have k := key (p.cc + (if p.ds then 2 else 1))
      { p with hblank_edge := false, vblank_edge := false, cc := p.cc + (if p.ds then 2 else 1) }
      h (r.of_eq rfl rfl rfl)
    dsimp only at k
    rw [e]
    obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, k8⟩ := k
    exact ⟨k0, k1, k3, k4, k5, k6, k7, k2, k8⟩

/-! ## `run_t` over the PPU alone -/

/-- What one dot does to the PPU of a console. -/
def afterDot (u : Unit) : Unit := (DmaPpu.irq_lines (DmaPpu.dot u)).1

theorem take_ppu (gb : Gb Unit A) [ClockApu A] : (take_ppu_irqs gb).ppu = (DmaPpu.irq_lines gb.ppu).1 := by
  unfold take_ppu_irqs
  dsimp only
  repeat' split
  all_goals rfl

theorem blit_ppu [ClockApu A] (gb : Gb Unit A) : (count_frame gb).ppu.ppu = gb.ppu.ppu := by
  have pb : ∀ g : Gb Unit A, (paint_blank g).ppu.ppu = g.ppu.ppu := by
    intro g
    unfold paint_blank
    dsimp only
    split <;> rfl
  have b : (blit gb).ppu.ppu = gb.ppu.ppu := by
    unfold blit
    dsimp only
    split
    · exact pb gb
    · rfl
  unfold count_frame
  dsimp only
  split <;> exact b

theorem dot_ppu [ClockApu A] (gb : Gb Unit A) : (Clock.dot gb).ppu.ppu = (afterDot gb.ppu).ppu := by
  unfold Clock.dot
  dsimp only
  have t : (take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu }).ppu = afterDot gb.ppu := take_ppu _
  generalize take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu } = x at t ⊢
  have c : (if DmaPpu.vblank_started x.ppu = true then count_frame x else x).ppu.ppu = (afterDot gb.ppu).ppu := by
    split
    · rw [blit_ppu, t]
    · rw [t]
  generalize (if DmaPpu.vblank_started x.ppu = true then count_frame x else x) = y at c ⊢
  split <;> exact c

theorem dot_fields [ClockApu A] (gb : Gb Unit A) :
    (Clock.dot gb).tick_phase = gb.tick_phase ∧ (Clock.dot gb).double_speed = gb.double_speed := by
  have take : ∀ g : Gb Unit A, (take_ppu_irqs g).tick_phase = g.tick_phase ∧
      (take_ppu_irqs g).double_speed = g.double_speed := by
    intro g
    unfold take_ppu_irqs
    dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  have count : ∀ g : Gb Unit A, (count_frame g).tick_phase = g.tick_phase ∧
      (count_frame g).double_speed = g.double_speed := by
    intro g
    unfold count_frame blit paint_blank
    dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  unfold Clock.dot
  dsimp only
  have t := take { gb with ppu := DmaPpu.dot gb.ppu }
  generalize take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu } = x at t ⊢
  have c : (if DmaPpu.vblank_started x.ppu = true then count_frame x else x).tick_phase = gb.tick_phase ∧
      (if DmaPpu.vblank_started x.ppu = true then count_frame x else x).double_speed = gb.double_speed := by
    split
    · exact ⟨(count x).1.trans t.1, (count x).2.trans t.2⟩
    · exact t
  generalize (if DmaPpu.vblank_started x.ppu = true then count_frame x else x) = y at c ⊢
  split <;> exact c

/-- `k` dots from a tick phase of parity `a`, after `m` ticks. -/
def dotsIn (a m : Nat) : Nat := (a % 2 + m) / 2

section ClockRun
variable [ClockApu A]

/-- Ticks only run dots on the PPU: a property carried by `k ↦ k + 1` dots holds after them. -/
theorem ticks_ppu (I : Nat → Ppu → Prop) (K : Nat)
    (step : ∀ k u, k < K → I k u.ppu → I (k + 1) (afterDot u).ppu)
    (m k : Nat) (gb : Gb Unit A) (h : I k gb.ppu.ppu) (le : k + dotsIn gb.tick_phase.toNat m ≤ K) :
    I (k + dotsIn gb.tick_phase.toNat m) (ticks_n m gb).ppu.ppu ∧
      (ticks_n m gb).tick_phase.toNat % 2 = (gb.tick_phase.toNat + m) % 2 ∧
      (ticks_n m gb).double_speed = gb.double_speed := by
  induction m generalizing k gb with
  | zero =>
    have z : dotsIn gb.tick_phase.toNat 0 = 0 := by unfold dotsIn; omega
    rw [z]; exact ⟨h, by simp only [ticks_n, Nat.add_zero], rfl⟩
  | succ m ih =>
    have ph : (tick gb).tick_phase = gb.tick_phase + 1 := by
      unfold tick
      dsimp only
      have d : ∀ g : Gb Unit A, (Clock.dot g).tick_phase = g.tick_phase := by
        intro g
        have := (dot_fields g).1
        exact this
      split <;> split <;> simp only [d]
    have ds : (tick gb).double_speed = gb.double_speed := by
      unfold tick
      dsimp only
      have d : ∀ g : Gb Unit A, (Clock.dot g).double_speed = g.double_speed := fun g => (dot_fields g).2
      split <;> split <;> simp only [d]
    have tp : (tick gb).tick_phase.toNat % 2 = (gb.tick_phase.toNat + 1) % 2 := by
      rw [ph, UInt8.toNat_add]
      have : (1 : UInt8).toNat = 1 := rfl
      omega
    have ppu : (tick gb).ppu.ppu =
        if (gb.tick_phase.toNat + 1) % 2 = 0 then (afterDot gb.ppu).ppu else gb.ppu.ppu := by
      have even : ((gb.tick_phase + 1) &&& 1 == 0) = decide ((gb.tick_phase.toNat + 1) % 2 = 0) := by
        have e : ((gb.tick_phase + 1) &&& 1).toNat = (gb.tick_phase.toNat + 1) % 2 := by
          rw [UInt8.toNat_and, UInt8.toNat_add]
          have one : (1 : UInt8).toNat = 1 := rfl
          rw [one, Nat.and_one_is_mod]
          omega
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, decide_eq_true_eq, ← UInt8.toNat_inj, e]
        exact Iff.rfl
      unfold tick
      dsimp only
      rw [even]
      by_cases c : (gb.tick_phase.toNat + 1) % 2 = 0
      · simp only [c, decide_true, if_true]
        split <;> exact dot_ppu _
      · simp only [c, decide_false, Bool.false_eq_true, if_false]
        split <;> rfl
    by_cases c : (gb.tick_phase.toNat + 1) % 2 = 0
    · have n : dotsIn gb.tick_phase.toNat (m + 1) = 1 + dotsIn (tick gb).tick_phase.toNat m := by
        unfold dotsIn; rw [tp]; omega
      have h' : I (k + 1) (tick gb).ppu.ppu := by
        rw [ppu, if_pos c]; exact step k gb.ppu (by omega) h
      have r := ih (k + 1) (tick gb) h' (by omega)
      refine ⟨?_, ?_, r.2.2.trans ds⟩
      · rw [n, ← Nat.add_assoc]; exact r.1
      · show (ticks_n m (tick gb)).tick_phase.toNat % 2 = _
        rw [r.2.1]; omega
    · have n : dotsIn gb.tick_phase.toNat (m + 1) = dotsIn (tick gb).tick_phase.toNat m := by
        unfold dotsIn; rw [tp]; omega
      have h' : I k (tick gb).ppu.ppu := by rw [ppu, if_neg c]; exact h
      have r := ih k (tick gb) h' (by omega)
      refine ⟨?_, ?_, r.2.2.trans ds⟩
      · rw [n]; exact r.1
      · show (ticks_n m (tick gb)).tick_phase.toNat % 2 = _
        rw [r.2.1]; omega

theorem run_ppu (I : Nat → Ppu → Prop) (K : Nat)
    (step : ∀ k u, k < K → I k u.ppu → I (k + 1) (afterDot u).ppu)
    (n k : Nat) (gb : Gb Unit A) (h : I k gb.ppu.ppu)
    (le : k + dotsIn gb.tick_phase.toNat (n * ticks_per_t gb) ≤ K) :
    I (k + dotsIn gb.tick_phase.toNat (n * ticks_per_t gb)) (run_t n gb).ppu.ppu := by
  induction n generalizing k gb with
  | zero =>
    have z : dotsIn gb.tick_phase.toNat (0 * ticks_per_t gb) = 0 := by unfold dotsIn; omega
    rw [z]; exact h
  | succ n ih =>
    have c : (counter_t gb).ppu = gb.ppu ∧ (counter_t gb).tick_phase = gb.tick_phase ∧
        (counter_t gb).double_speed = gb.double_speed := by
      unfold counter_t apply_edges
      dsimp only
      repeat' split
      all_goals exact ⟨rfl, rfl, rfl⟩
    have tc : ticks_per_t (counter_t gb) = ticks_per_t gb := by unfold ticks_per_t; rw [c.2.2]
    have halves : dotsIn gb.tick_phase.toNat ((n + 1) * ticks_per_t gb) =
        dotsIn gb.tick_phase.toNat (ticks_per_t gb) +
          dotsIn (gb.tick_phase.toNat + ticks_per_t gb) (n * ticks_per_t gb) := by
      unfold dotsIn; rw [Nat.succ_mul]; omega
    have t := ticks_ppu I K step (ticks_per_t gb) k (counter_t gb) (by rw [c.1]; exact h)
      (by rw [c.2.1]; omega)
    rw [c.2.1] at t
    have e : t_cycle gb = ticks_n (ticks_per_t gb) (counter_t gb) := by
      unfold t_cycle; dsimp only; rw [tc]
    rw [← e] at t
    have tp : ticks_per_t (t_cycle gb) = ticks_per_t gb := by
      unfold ticks_per_t; rw [t.2.2, c.2.2]
    have par : dotsIn (t_cycle gb).tick_phase.toNat (n * ticks_per_t gb) =
        dotsIn (gb.tick_phase.toNat + ticks_per_t gb) (n * ticks_per_t gb) := by
      unfold dotsIn; rw [t.2.1]
    have r := ih (k + dotsIn gb.tick_phase.toNat (ticks_per_t gb)) (t_cycle gb) t.1
      (by rw [tp, par]; omega)
    rw [tp, par] at r
    show I _ (run_t n (t_cycle gb)).ppu.ppu
    rw [halves, ← Nat.add_assoc]; exact r

end ClockRun

variable [QuickApu A]

/-! ## `Assembly.Laws` -/

/-- The PPU's own OAM DMA flag is off. -/
def Idle (g : Gb Unit A) : Prop := g.ppu.ppu.oam_dma = false

theorem afterDot_core (u : Unit) : (afterDot u).ppu.toCore =
    { (Ppu.dot_core u.ppu.toCore u.video).1 with irq := 0, irq_time := DISABLED } := by
  show ({ (Ppu.dot u.ppu u.video).1.toCore with irq := 0, irq_time := DISABLED } : Core) = _
  rw [Ppu.dot_toCore]

theorem update_loop_oam (cc : UInt64) (fuel : Nat) (p : Core) :
    (Lcd.update_loop fuel p cc).oam_dma = p.oam_dma := by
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
      · exact (ih _).trans (congrArg Ctl.oam_dma (ctl_of_view (Render.update_lcdView p p.ev_ly)))
    · simp only [h1, if_false, decide_false, Bool.false_eq_true]
      split
      · rfl
      · exact (ih _).trans (congrArg Ctl.oam_dma
          ((mem_event_ctl (Render.update p me.1) me.2 me.1 i8).trans
            (ctl_of_view (Render.update_lcdView p me.1))))

theorem update_oam (p : Core) (cc : UInt64) : (Lcd.update p cc).oam_dma = p.oam_dma := by
  unfold Lcd.update
  split
  · rfl
  · exact (congrArg Ctl.oam_dma (ctl_of_view (Render.update_lcdView _ cc))).trans (update_loop_oam cc _ p)

theorem dot_oam (p : Core) (v : Video) : (Ppu.dot_core p v).1.oam_dma = p.oam_dma := by
  have key : ∀ (c : UInt64) (q : Core), (Ppu.flush (if c < q.ev_next then Render.update q c
      else Ppu.refresh_ev_next (Lcd.update q c)) v).1.oam_dma = q.oam_dma := by
    intro c q
    refine (congrArg Ctl.oam_dma (ctl_of_view (flush_view _ v))).trans ?_
    split
    · exact congrArg Ctl.oam_dma (ctl_of_view (Render.update_lcdView q c))
    · exact (congrArg Ctl.oam_dma (refresh_ctl _)).trans (update_oam q c)
  unfold Ppu.dot_core
  dsimp only
  generalize (if p.ds then (2 : UInt64) else 1) = step
  split
  · generalize (if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) = frame
    by_cases c : p.off_cycles + step ≥ frame
    · simp only [c, if_true]
    · simp only [c, if_false]
  · exact key (p.cc + step) { p with hblank_edge := false, vblank_edge := false, cc := p.cc + step }

theorem idle_run (n : Nat) (gb : Gb Unit A) (h : Idle gb) : Idle (run_t n gb) := by
  have := run_ppu (A := A) (fun _ p => p.oam_dma = false)
    (0 + dotsIn gb.tick_phase.toNat (n * ticks_per_t gb))
    (fun _ u _ h => by
      show (afterDot u).ppu.toCore.oam_dma = false
      rw [afterDot_core]
      exact (dot_oam u.ppu.toCore u.video).trans h)
    n 0 gb h (Nat.le_refl _)
  exact this

/-- **`Assembly.Laws`** for the concrete PPU, for any `Good` that reads only the PPU and does not
depend on the halt flag. `bulk` (the `catch_up` theorem) and `apu` are the caller's. -/
theorem laws (G : Unit → Prop) (halted : ∀ u b, G u → G (DmaPpu.set_halted u b))
    (bulk : BulkPpu (P := Unit) (A := A) (fun gb => G gb.ppu)) (apu : BulkApu A) :
    Assembly.Laws (P := Unit) (A := A) (fun gb => G gb.ppu) Idle where
  bulk := bulk
  apu := apu
  good_cpu _ _ _ _ _ _ _ h := h
  good_hc _ _ h := h
  halted_twice _ _ _ := rfl
  halt_flag n gb b idle hen := Unit.halt_flag n gb b idle hen
  idle_run_t n gb h := idle_run n gb h
  idle_gc _ _ _ _ _ _ h := h
  idle_hc _ _ h := h
  good_wr _ _ _ _ _ _ h := h
  idle_wr _ _ _ _ _ _ h := h
  good_halted gb b h := halted gb.ppu b h
  idle_halted _ _ h := h
  cc_halted _ _ := rfl
  cc_write u i v := by
    change (Ppu.dma_write u.ppu i v).cc = u.ppu.cc
    unfold Ppu.dma_write; split <;> rfl
  cc_vram _ _ := rfl

/-! ## `CaseIo.IoLaws` -/

/-- The renderer is at rest at the clock and no event is due: it has run its budget out (up to the
half M-cycle of double speed) and `ev_next` is ahead. -/
structure Settled (p : Core) : Prop where
  ahead : p.cc < p.ev_next
  spent : p.cycles < 0
  now : p.now = p.cc ∨ (p.ds = true ∧ p.now + 1 = p.cc)

/-- What quick's direct accesses need of the PPU between dots. -/
structure Caught (u : Unit) : Prop where
  refreshed : Refreshed u.ppu.toCore
  settled : (u.ppu.lcdc &&& 0x80 == 0) = false → Settled u.ppu.toCore

/-- The PPU part of `Good`. -/
structure Io (u : Unit) : Prop extends Caught u where
  evly : EvLy u.ppu.toCore

/-- **Not proven**: on the states `W` (to be chosen as an invariant of the reachable PPUs), dots
keep `W` and a dot with the LCD on leaves the renderer at rest (its fuel suffices and no event is left
due). Over all `Io` states this would be false: arbitrary renderer states need not come to rest. -/
def Settles (W : Unit → Prop) : Prop :=
  ∀ u : Unit, W u → Io u →
    W (afterDot u) ∧ ((u.ppu.lcdc &&& 0x80 == 0) = false → Settled (afterDot u).ppu.toCore)

/-- **Not proven**: with the pipeline off, dots that stay in VBlank before `ly_time` do not read
VRAM. -/
def RunPutVblank (A : Type) [QuickApu A] (Good : Gb Unit A → Prop) : Prop :=
  ∀ (q : Lag) (gb : Gb Unit A) (cart0 : Cart.Cart) (n i : Nat) (v : UInt8), Good gb →
    gb.ppu.ppu.render = false → (gb.ppu.ppu.lcdc &&& 0x80 == 0) = false →
    144 ≤ gb.ppu.ppu.ly.toNat →
    gb.ppu.ppu.cc.toNat + ds_step gb * CaseIo.lag_dots gb n < gb.ppu.ppu.ly_time.toNat →
    gb.ppu.ppu.cc.toNat + ds_step gb * CaseIo.lag_dots gb n < (Ppu.wake gb.ppu.ppu.toCore).toNat →
    gb.ppu.ppu.cc.toNat + 2 * (n * ticks_per_t gb) < Behind.ROOM →
    run_t n { Assembly.base q gb cart0 with ppu := CaseIo.put (Assembly.base q gb cart0).ppu i v } =
      { run_t n (Assembly.base q gb cart0) with
        ppu := CaseIo.put (run_t n (Assembly.base q gb cart0)).ppu i v }

theorem render_settled (p : Core) (h : Settled p) : Render.update p p.cc = p := by
  have neg : ¬ p.cycles ≥ 0 := by
    have := h.spent
    rw [Int64.lt_iff_toInt_lt] at this
    rw [ge_iff_le, Int64.le_iff_toInt_le]
    omega
  have key : (if p.ds then (p.cc - p.now).toInt64 >>> 1 else (p.cc - p.now).toInt64) = 0 := by
    rcases h.now with e | ⟨d, e⟩
    · have z : p.cc - p.now = 0 := by rw [e]; exact UInt64.sub_self _
      rw [z]; cases p.ds <;> decide
    · have z : p.cc - p.now = 1 := by
        rw [← e, UInt64.add_comm]; exact UInt64.add_sub_cancel _ _
      rw [z, d]; decide
  have z : ∀ q : Core, Render.shl_ds q (Int64.toUInt64 0) = 0 := by
    intro q; unfold Render.shl_ds
    split <;> decide
  unfold Render.update
  simp only [key, z, UInt64.add_zero, Int64.add_zero, neg, if_false]

theorem ev_next_le (p : Core) (n i : Nat) (m : UInt64) :
    (Ppu.refresh_ev_next_go p n i m).toNat ≤ m.toNat ∧
      ∀ j, i ≤ j → j < i + n → (Ppu.refresh_ev_next_go p n i m).toNat ≤ (p.evAt j).toNat := by
  induction n generalizing i m with
  | zero => simp only [Ppu.refresh_ev_next_go]; exact ⟨Nat.le_refl _, fun j a b => by omega⟩
  | succ n ih =>
    simp only [Ppu.refresh_ev_next_go]
    have le : (_root_.ite (p.evAt i < m) (p.evAt i) m).toNat ≤ m.toNat ∧
        (_root_.ite (p.evAt i < m) (p.evAt i) m).toNat ≤ (p.evAt i).toNat := by
      split <;> rename_i c <;> rw [UInt64.lt_iff_toNat_lt] at c
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by omega⟩
    have r := ih (i + 1) (_root_.ite (p.evAt i < m) (p.evAt i) m)
    refine ⟨Nat.le_trans r.1 le.1, fun j a b => ?_⟩
    by_cases e : j = i
    · subst e; exact Nat.le_trans r.1 le.2
    · exact r.2 j (by omega) (by omega)

/-- A caught-up PPU has nothing to do at its own clock. -/
theorem update_settled (p : Core) (r : Refreshed p) (h : Settled p) : Lcd.update p p.cc = p := by
  have least := ev_next_le p NUM_EVENTS 0 p.ev_ly
  rw [r] at least
  have ahead := h.ahead
  rw [UInt64.lt_iff_toNat_lt] at ahead
  have loop : ∀ fuel, Lcd.update_loop fuel p p.cc = p := by
    intro fuel
    cases fuel with
    | zero => simp only [Lcd.update_loop]
    | succ fuel =>
      unfold Lcd.update_loop
      have hv := next_mem_event_val p
      generalize Lcd.next_mem_event p = me at hv ⊢
      have m : p.cc < me.1 := by
        rw [UInt64.lt_iff_toNat_lt]
        rcases hv with ⟨a, _⟩ | ⟨a, b⟩
        · have d : DISABLED.toNat = 2 ^ 64 - 1 := by unfold DISABLED; rfl
          have := p.ev_next.toNat_lt
          have := p.ev_ly.toNat_lt
          rw [a, d]; omega
        · have := least.2 me.2 (Nat.zero_le _) (by simpa only [NUM_EVENTS, Nat.zero_add] using b)
          rw [a]; omega
      have l : p.cc < p.ev_ly := by rw [UInt64.lt_iff_toNat_lt]; have := least.1; omega
      by_cases h1 : p.ev_ly ≤ me.1
      · simp only [h1, if_true, decide_true, l]
      · simp only [h1, if_false, decide_false, Bool.false_eq_true, m, if_true]
  unfold Lcd.update
  split
  · rfl
  · rw [loop, render_settled p h]

/-- `Caught` gives the fixed points: no event is due and the cache is exact. -/
theorem Caught.fixed {u : Unit} (c : Caught u) :
    Lcd.update u.ppu.toCore u.ppu.cc = u.ppu.toCore ∧ Ppu.refresh_ev_next u.ppu.toCore = u.ppu.toCore := by
  refine ⟨?_, c.refreshed.eq⟩
  cases off : (u.ppu.lcdc &&& 0x80 == 0)
  · exact update_settled _ c.refreshed (c.settled off)
  · exact update_off _ _ off

theorem io_halted (u : Unit) (b : Bool) (h : Io u) : Io (DmaPpu.set_halted u b) :=
  ⟨⟨h.refreshed.of_eq rfl rfl rfl, fun on => ⟨(h.settled on).ahead, (h.settled on).spent, (h.settled on).now⟩⟩,
    h.evly⟩

theorem io_put (u : Unit) (i : Nat) (v : UInt8) (h : Io u) : Io (CaseIo.put u i v) :=
  ⟨⟨h.refreshed.of_eq rfl rfl rfl, fun on => ⟨(h.settled on).ahead, (h.settled on).spent, (h.settled on).now⟩⟩,
    h.evly⟩

theorem io_afterDot {W : Unit → Prop} (settles : Settles W) (u : Unit) (w : W u) (h : Io u) :
    W (afterDot u) ∧ Io (afterDot u) ∧ (afterDot u).ppu.lcdc = u.ppu.lcdc ∧ (afterDot u).ppu.vram_bank = u.ppu.vram_bank ∧
      (afterDot u).ppu.vram = u.ppu.vram := by
  have k := dot_keeps u.ppu.toCore u.video h.evly h.refreshed
  have e := afterDot_core u
  have lcdc : (afterDot u).ppu.lcdc = u.ppu.lcdc := (congrArg Core.lcdc e).trans k.lcdc
  have st := settles u w h
  refine ⟨st.1, ⟨⟨?_, fun on => st.2 (by rw [← lcdc]; exact on)⟩, ?_⟩, lcdc,
    (congrArg Core.vram_bank e).trans k.vram_bank, (congrArg Core.vram e).trans k.vram⟩
  · exact k.refreshed.of_eq (by rw [e]) (by rw [e]) (by rw [e])
  · exact (congrArg Core.ev_ly e).trans (k.evly.trans (congrArg Core.ly_time e).symm)

theorem hits_two (p len : Nat) : hits p len 2 = dotsIn p len := by
  unfold hits dotsIn
  dsimp only
  split <;> omega

/-- quick's LCD-off VRAM store commutes with the dots. -/
theorem run_put_off (n i : Nat) (v : UInt8) (gb : Gb Unit A) (off : (gb.ppu.ppu.lcdc &&& 0x80 == 0) = true)
    (nr : gb.ppu.ppu.render = false) :
    run_t n { gb with ppu := CaseIo.put gb.ppu i v } = { run_t n gb with ppu := CaseIo.put (run_t n gb).ppu i v } := by
  let f : Unit → Unit := fun u => CaseIo.put u i v
  let Q : Unit → Prop := fun u => (u.ppu.lcdc &&& 0x80 == 0) = true ∧ u.ppu.render = false
  have core : ∀ (p : Core) (vd : Video) (x : ByteArray), (p.lcdc &&& 0x80 == 0) = true →
      Ppu.dot_core { p with vram := x } vd = ({ (Ppu.dot_core p vd).1 with vram := x }, vd) ∧
        (Ppu.dot_core p vd).2 = vd ∧ (Ppu.dot_core p vd).1.lcdc = p.lcdc ∧
        (Ppu.dot_core p vd).1.vram = p.vram := by
    intro p vd x o
    unfold Ppu.dot_core
    dsimp only
    simp only [o, if_true]
    generalize (if p.ds then (2 : UInt64) else 1) = step
    generalize (if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) = frame
    by_cases c : p.off_cycles + step ≥ frame
    · simp only [c, if_true, and_self]
    · simp only [c, if_false, and_self]
  have dot : ∀ u : Unit, Q u → DmaPpu.dot (f u) = f (DmaPpu.dot u) ∧ Q (DmaPpu.dot u) := by
    intro u h
    have a := core u.ppu.toCore u.video (u.ppu.vram.set! i v) h.1
    have e1 : ∀ p : Ppu, p.render = false → ∀ vd, Ppu.dot p vd =
        ({ p with toCore := (Ppu.dot_core p.toCore vd).1 }, (Ppu.dot_core p.toCore vd).2) := by
      intro p r vd
      unfold Ppu.dot
      simp only [r, Bool.false_eq_true, if_false]
    have d : ∀ w : Unit, DmaPpu.dot w = { ppu := (Ppu.dot w.ppu w.video).1, video := (Ppu.dot w.ppu w.video).2 } :=
      fun _ => rfl
    constructor
    · rw [d, d]
      rw [e1 u.ppu h.2]
      rw [e1 (f u).ppu (show (f u).ppu.render = false from h.2)]
      rw [show (f u).ppu.toCore = { u.ppu.toCore with vram := u.ppu.vram.set! i v } from rfl,
        show (f u).video = u.video from rfl, a.1, a.2.1]
      show ({ ppu := _, video := u.video } : Unit) = { ppu := _, video := u.video }
      congr 1
      show ({ toCore := _, render := u.ppu.render, fifo := u.ppu.fifo } : Ppu) =
        { toCore := { (Ppu.dot_core u.ppu.toCore u.video).1 with
            vram := (Ppu.dot_core u.ppu.toCore u.video).1.vram.set! i v },
          render := u.ppu.render, fifo := u.ppu.fifo }
      rw [a.2.2.2]
    · rw [d, e1 u.ppu h.2]
      exact ⟨by show ((Ppu.dot_core u.ppu.toCore u.video).1.lcdc &&& 0x80 == 0) = true; rw [a.2.2.1]; exact h.1,
        h.2⟩
  have L : Clock.Equivar.EquivPpu f Q :=
    { dot := fun u h => (dot u h).1
      dot_q := fun u h => (dot u h).2
      irq_cc := fun _ => rfl
      irq_lines := fun _ => rfl
      irq_lines_q := fun _ h => h
      cc := fun _ => rfl
      vblank := fun _ => rfl
      lcd_on := fun _ => rfl
      paint := fun _ _ => rfl
      paint_q := fun _ _ h => h }
  exact (Clock.Equivar.run_t_mapped (A := A) L n gb ⟨off, nr⟩).1

/-- The VRAM mapping and LCDC through the T-cycles, from `Settles`: a hypothesis form of
`io_laws`'s old `run_keep`. -/
theorem keep_of_settles (Good : Gb Unit A → Prop) (W : Unit → Prop) (good_io : ∀ gb, Good gb → Io gb.ppu)
    (good_w : ∀ gb, Good gb → W gb.ppu) (settles : Settles W)
    (w_ppu : ∀ u u' : Unit, u.ppu = u'.ppu → W u → W u') (q : Lag) (gb : Gb Unit A) (cart0 : Cart.Cart)
    (n : Nat) (good : Good gb) :
    (run_t n (Assembly.base q gb cart0)).ppu.ppu.lcdc = gb.ppu.ppu.lcdc ∧
      (run_t n (Assembly.base q gb cart0)).ppu.ppu.vram_bank = gb.ppu.ppu.vram_bank ∧
      (run_t n (Assembly.base q gb cart0)).ppu.ppu.vram = gb.ppu.ppu.vram := by
    have r := run_ppu (A := A)
      (fun _ p => ∀ u : Unit, u.ppu = p → W u ∧ Io u ∧ p.lcdc = gb.ppu.ppu.lcdc ∧
        p.vram_bank = gb.ppu.ppu.vram_bank ∧ p.vram = gb.ppu.ppu.vram)
      (0 + dotsIn gb.tick_phase.toNat (n * ticks_per_t gb))
      (fun _ u _ h w e => by
        have h0 := h u rfl
        have s := io_afterDot settles u h0.1 h0.2.1
        have t := s.2.1
        have io : Io w := ⟨⟨e ▸ t.refreshed, fun on => e ▸ t.settled (e ▸ on)⟩, e ▸ t.evly⟩
        exact ⟨w_ppu _ _ e.symm s.1, io, s.2.2.1.trans h0.2.2.1, s.2.2.2.1.trans h0.2.2.2.1,
          s.2.2.2.2.trans h0.2.2.2.2⟩)
      n 0 (Assembly.base q gb cart0)
      (fun u e => by
        have t := good_io gb good
        have e' : u.ppu = gb.ppu.ppu := e
        exact ⟨w_ppu _ _ e'.symm (good_w gb good),
          ⟨⟨e' ▸ t.refreshed, fun on => e' ▸ t.settled (e' ▸ on)⟩, e' ▸ t.evly⟩, rfl, rfl, rfl⟩)
      (Nat.le_refl _)
    have z := r (run_t n (Assembly.base q gb cart0)).ppu rfl
    exact ⟨z.2.2.1, z.2.2.2.1, z.2.2.2.2⟩

/-- **`CaseIo.IoLaws`** for the concrete PPU, from what the T-cycles keep (`keep`, with room) and
from `EvLy` and `Refreshed` with the LCD on (`line`). -/
theorem io_laws_of (Good : Gb Unit A → Prop)
    (keep : ∀ (q : Lag) (gb : Gb Unit A) (cart0 : Cart.Cart) (n : Nat), Good gb →
      gb.ppu.ppu.cc.toNat + 2 * (n * ticks_per_t gb) < ROOM →
      (run_t n (Assembly.base q gb cart0)).ppu.ppu.lcdc = gb.ppu.ppu.lcdc ∧
      (run_t n (Assembly.base q gb cart0)).ppu.ppu.vram_bank = gb.ppu.ppu.vram_bank ∧
      (run_t n (Assembly.base q gb cart0)).ppu.ppu.vram = gb.ppu.ppu.vram)
    (line : ∀ gb, Good gb → (gb.ppu.ppu.lcdc &&& 0x80 == 0) = false →
      EvLy gb.ppu.ppu.toCore ∧ Refreshed gb.ppu.ppu.toCore)
    (good_put : ∀ (gb : Gb Unit A) i v, Good gb → Good { gb with ppu := CaseIo.put gb.ppu i v })
    (vblank : RunPutVblank A Good) :
    CaseIo.IoLaws (P := Unit) (A := A) Good Idle Caught where
  run_keep q gb cart0 n a good room := by
    have z := keep q gb cart0 n good room
    refine ⟨z.1, ?_⟩
    show Lcd.vram_index (run_t n (Assembly.base q gb cart0)).ppu.ppu.toCore a = Lcd.vram_index gb.ppu.ppu.toCore a
    unfold Lcd.vram_index
    rw [show (run_t n (Assembly.base q gb cart0)).ppu.ppu.toCore.vram_bank = gb.ppu.ppu.toCore.vram_bank from z.2.1,
      show (run_t n (Assembly.base q gb cart0)).ppu.ppu.toCore.vram = gb.ppu.ppu.toCore.vram from z.2.2]
  run_line q gb cart0 n good on _ lt := by
    have t := line gb good on
    have lag : CaseIo.lag_dots gb n = dotsIn gb.tick_phase.toNat (n * ticks_per_t gb) := hits_two _ _
    rw [lag] at lt ⊢
    change gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * _ < gb.ppu.ppu.ly_time.toNat at lt
    have bound := gb.ppu.ppu.ly_time.toNat_lt
    have r := run_ppu (A := A)
      (fun k p => EvLy p.toCore ∧ Refreshed p.toCore ∧
        p.cc.toNat = gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * k ∧
        p.ds = gb.ppu.ppu.ds ∧ p.ly = gb.ppu.ppu.ly ∧ p.ly_time = gb.ppu.ppu.ly_time)
      (dotsIn gb.tick_phase.toNat (n * ticks_per_t gb))
      (fun k u hk h => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
        have d := dot_keeps u.ppu.toCore u.video h1 h2
        have e := afterDot_core u
        have le : (if gb.ppu.ppu.ds then 2 else 1) * (k + 1) ≤
            (if gb.ppu.ppu.ds then 2 else 1) * dotsIn gb.tick_phase.toNat (n * ticks_per_t gb) :=
          Nat.mul_le_mul_left _ hk
        rw [Nat.mul_succ] at le
        have sN : (if u.ppu.ds then (2 : UInt64) else 1).toNat = (if gb.ppu.ppu.ds then 2 else 1) := by
          rw [h4]; cases gb.ppu.ppu.ds <;> rfl
        have cN : (u.ppu.cc + (if u.ppu.ds then 2 else 1)).toNat =
            gb.ppu.ppu.cc.toNat + (if gb.ppu.ppu.ds then 2 else 1) * (k + 1) := by
          rw [UInt64.toNat_add, sN, h3, Nat.mul_succ, Nat.mod_eq_of_lt (by omega)]
          omega
        have line := d.line (by
          show u.ppu.cc + (if u.ppu.ds then 2 else 1) < u.ppu.ly_time
          rw [UInt64.lt_iff_toNat_lt, cN, h6, Nat.mul_succ]; omega)
        refine ⟨(congrArg Core.ev_ly e).trans (d.evly.trans (congrArg Core.ly_time e).symm),
          d.refreshed.of_eq (by rw [e]) (by rw [e]) (by rw [e]),
          (congrArg (fun c : Core => c.cc.toNat) e).trans ((congrArg UInt64.toNat d.cc).trans cN),
          (congrArg Core.ds e).trans (d.ds.trans h4), (congrArg Core.ly e).trans (line.1.trans h5),
          (congrArg Core.ly_time e).trans (line.2.trans h6)⟩)
      n 0 (Assembly.base q gb cart0)
      ⟨t.1, t.2, by simp [Assembly.base], rfl, rfl, rfl⟩ (by rw [Nat.zero_add]; exact Nat.le_refl _)
    have z : dotsIn (Assembly.base q gb cart0).tick_phase.toNat (n * ticks_per_t (Assembly.base q gb cart0)) =
        dotsIn gb.tick_phase.toNat (n * ticks_per_t gb) := rfl
    rw [z, Nat.zero_add] at r
    obtain ⟨_, _, h3, h4, h5, h6⟩ := r
    refine ⟨?_, h5, h6, fun cc => ?_⟩
    · show (run_t n (Assembly.base q gb cart0)).ppu.ppu.cc =
        gb.ppu.ppu.cc + (if gb.ppu.ppu.ds then 2 else 1) * UInt64.ofNat (dotsIn gb.tick_phase.toNat (n * ticks_per_t gb))
      apply UInt64.toNat_inj.mp
      have sN : (if gb.ppu.ppu.ds then (2 : UInt64) else 1).toNat = (if gb.ppu.ppu.ds then 2 else 1) := by
        cases gb.ppu.ppu.ds <;> rfl
      have pos : dotsIn gb.tick_phase.toNat (n * ticks_per_t gb) ≤
          (if gb.ppu.ppu.ds then 2 else 1) * dotsIn gb.tick_phase.toNat (n * ticks_per_t gb) :=
        Nat.le_mul_of_pos_left _ (by split <;> omega)
      rw [h3, UInt64.toNat_add, UInt64.toNat_mul, sN, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt (a := dotsIn gb.tick_phase.toNat (n * ticks_per_t gb)) (by omega),
        Nat.mod_eq_of_lt (a := (if gb.ppu.ppu.ds then 2 else 1) * _) (by omega),
        Nat.mod_eq_of_lt (by omega)]
    · show Lcd.ly_value (run_t n (Assembly.base q gb cart0)).ppu.ppu.toCore cc = Lcd.ly_value gb.ppu.ppu.toCore cc
      unfold Lcd.ly_value Lcd.dsu
      rw [show (run_t n (Assembly.base q gb cart0)).ppu.ppu.toCore.ds = gb.ppu.ppu.toCore.ds from h4,
        show (run_t n (Assembly.base q gb cart0)).ppu.ppu.toCore.ly = gb.ppu.ppu.toCore.ly from h5,
        show (run_t n (Assembly.base q gb cart0)).ppu.ppu.toCore.ly_time = gb.ppu.ppu.toCore.ly_time from h6]
  halted_keep p b _ := ⟨rfl, rfl, rfl, rfl, fun _ => rfl, rfl⟩
  ly_read p c on lt := by
    have r : Ppu.read p.ppu 0xFF44 = (p.ppu, Lcd.ly_value p.ppu.toCore p.ppu.cc) := by
      rw [read_ly_before p.ppu on lt, c.refreshed.eq]
    show (({ p with ppu := (Ppu.read p.ppu 0xFF44).1 } : Unit), (Ppu.read p.ppu 0xFF44).2) = _
    rw [r]; rfl
  ly_read_off p c off := by
    have r : Ppu.read p.ppu 0xFF44 = (p.ppu, 0) := by
      rw [read_ly_off p.ppu off, c.refreshed.eq]
    show (({ p with ppu := (Ppu.read p.ppu 0xFF44).1 } : Unit), (Ppu.read p.ppu 0xFF44).2) = _
    rw [r]
  vram_write p a v c lo hi how := by
    have h1 : (0x8000 : UInt16) ≤ a := by
      rw [UInt16.le_iff_toNat_le]; exact lo
    have h2 : a ≤ (0x9FFF : UInt16) := by
      rw [UInt16.le_iff_toNat_le]
      have : (0x9FFF : UInt16).toNat = 40959 := rfl
      omega
    have same : Ppu.write p.ppu a v =
        { p.ppu with toCore := { p.ppu.toCore with
            vram := p.ppu.vram.set! (Lcd.vram_index p.ppu.toCore a) v } } := by
      have fresh : ∀ x : ByteArray, Ppu.refresh_ev_next { p.ppu.toCore with vram := x } =
          { p.ppu.toCore with vram := x } := fun x =>
        (c.refreshed.of_eq (q := { p.ppu.toCore with vram := x }) rfl rfl rfl).eq
      cases off : (p.ppu.lcdc &&& 0x80 == 0)
      · have how' : 144 ≤ p.ppu.ly.toNat ∧ p.ppu.cc < p.ppu.ly_time := by
          rcases how with h | h
          · rw [show (QuickPpu.lcdc p &&& 0x80 == 0) = false from off] at h
            exact absurd h (by decide)
          · exact h
        have u := c.fixed.1
        have vb : (Lcd.update p.ppu.toCore p.ppu.cc).ly.toUInt64 ≥ VRES := by
          rw [u, ge_iff_le, UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]
          exact how'.1
        rw [write_vram_vblank p.ppu a v h1 h2 vb]
        simp only [u]
        rw [fresh]
      · rw [write_vram_off p.ppu a v h1 h2 off, fresh]
    show ({ p with ppu := Ppu.write p.ppu a v } : Unit) = _
    rw [same]; rfl
  run_put q gb cart0 n i v good nr how room := by
    cases off : (gb.ppu.ppu.lcdc &&& 0x80 == 0)
    · have how' : 144 ≤ gb.ppu.ppu.ly.toNat ∧
          gb.ppu.ppu.cc.toNat + ds_step gb * CaseIo.lag_dots gb n < gb.ppu.ppu.ly_time.toNat ∧
          gb.ppu.ppu.cc.toNat + ds_step gb * CaseIo.lag_dots gb n < (Ppu.wake gb.ppu.ppu.toCore).toNat := by
        rcases how with h | h
        · rw [show (QuickPpu.lcdc gb.ppu &&& 0x80 == 0) = false from off] at h
          exact absurd h (by decide)
        · exact h
      exact vblank q gb cart0 n i v good nr off how'.1 how'.2.1 how'.2.2 room
    · exact run_put_off n i v (Assembly.base q gb cart0) off nr
  halted_put _ _ _ _ := rfl
  hdma_put _ _ _ := rfl
  good_put gb i v h := good_put gb i v h
  idle_put _ _ _ h := h

/-- **`CaseIo.IoLaws`** for the concrete PPU from `Io`, `W` and `Settles` (the form `quick_laws` uses). -/
theorem io_laws (Good : Gb Unit A → Prop) (W : Unit → Prop) (good_io : ∀ gb, Good gb → Io gb.ppu)
    (good_w : ∀ gb, Good gb → W gb.ppu)
    (good_put : ∀ (gb : Gb Unit A) i v, Good gb → Good { gb with ppu := CaseIo.put gb.ppu i v })
    (settles : Settles W)
    (w_ppu : ∀ u u' : Unit, u.ppu = u'.ppu → W u → W u') (vblank : RunPutVblank A Good) :
    CaseIo.IoLaws (P := Unit) (A := A) Good Idle Caught :=
  io_laws_of Good (fun q gb cart0 n good _ => keep_of_settles Good W good_io good_w settles w_ppu q gb cart0 n good)
    (fun gb g _ => ⟨(good_io gb g).evly, (good_io gb g).refreshed⟩) good_put vblank

end Ratboy.Ppu
