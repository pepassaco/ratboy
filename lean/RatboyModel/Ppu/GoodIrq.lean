/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodPend
/-! `IrqOk p`: with no interrupt line raised (`irq = 0`), no interrupt time is pending.
The LCD functions keep it: a raised line makes the predicate vacuous (`flag_irq` raises
bits in `{1,2,3}`), and everything else keeps the `irq` fields. -/
namespace Ratboy.Ppu.GoodIrq
open Ratboy.Ppu

/-- With no interrupt line raised, no interrupt time is pending. -/
def IrqOk (p : Core) : Prop := p.irq = 0 → p.irq_time = DISABLED

section I
variable {p : Core}

-- Keep the heavy functions opaque to `exact`/defeq (their bodies are only unfolded by `unfold`).
attribute [local irreducible] Lcd.update Lcd.m0_time_of_current_line Lcd.is_hdma_period
  Lcd.vram_readable Lcd.vram_writable Lcd.cgbp_accessible Lcd.oam_readable Lcd.oam_writable
  Lcd.get_stat Lcd.get_ly_reg Lcd.read_color Lcd.cpu_read Lcd.mem_event Render.update
  Predict.predicted_next_xpos_time Sprites.do_event Sprites.map_sprites Sprites.map_entries
  Sprites.map_lines

/-- Equal `irq` fields transfer `IrqOk`. -/
theorem IrqOk.keep {p q : Core} (h : IrqOk p) (e : q.irq = p.irq) (f : q.irq_time = p.irq_time) :
    IrqOk q :=
  fun h0 => f.trans (h (e.symm.trans h0))

/-- An equal LCD view transfers `IrqOk` (the view holds `irq` and `irq_time`). -/
theorem IrqOk.view {p q : Core} (h : IrqOk p) (hv : q.lcdView = p.lcdView) : IrqOk q :=
  h.keep (congrArg LcdView.irq hv) (congrArg LcdView.irq_time hv)

/-- `flag_irq` with nonzero bits raises a line, so `IrqOk` holds vacuously. -/
theorem irqOk_flag (p : Core) (bits : UInt8) (t : UInt64) (hb : bits ≠ 0) :
    IrqOk (Lcd.flag_irq p bits t) := by
  intro h0
  have h1 : p.irq ||| bits = 0 := h0
  exact absurd (UInt8.or_eq_zero_iff.mp h1).2 hb

theorem ik_ite {c : Prop} [Decidable c] {x y : Core} (hx : IrqOk x) (hy : IrqOk y) :
    IrqOk (if c then x else y) := by split <;> assumption

theorem ik_pair_ite {α : Type} {c : Prop} [Decidable c] {x y : Core × α} (hx : IrqOk x.1)
    (hy : IrqOk y.1) : IrqOk (if c then x else y).1 := by split <;> assumption

theorem ik_set_ev (h : IrqOk p) (i : Nat) (w : UInt64) : IrqOk (Lcd.set_ev p i w) :=
  h.keep rfl rfl

theorem ik_next_m0 (h : IrqOk p) (t : UInt64) : IrqOk { p with next_m0_time := t } :=
  h.keep rfl rfl

theorem ik_predict (h : IrqOk p) (x : UInt32) : IrqOk (Predict.predicted_next_xpos_time p x).1 :=
  h.view (Predict.predicted_next_xpos_time_lcdView p x)

theorem ik_render (h : IrqOk p) (cc : UInt64) : IrqOk (Render.update p cc) :=
  h.view (Render.update_lcdView p cc)

theorem ik_ly_event (h : IrqOk p) : IrqOk (Lycnt.ly_event p) := h.keep rfl rfl

theorem ik_do_event (h : IrqOk p) (t : UInt64) : IrqOk (Sprites.do_event p t).1 :=
  h.view (Sprites.do_event_lcdView p t)

theorem ik_refresh_ev_next (h : IrqOk p) : IrqOk (Ppu.refresh_ev_next p) := by
  unfold Ppu.refresh_ev_next
  exact h.keep rfl rfl

/-! ## `mode3`, the LY event and the event loop -/

theorem ik_mode3 (h : IrqOk p) : IrqOk (Lcd.mode3_cycles_change p) := by
  unfold Lcd.mode3_cycles_change
  dsimp only
  have h0 : IrqOk { p with next_m0_time := 0 } := h.keep rfl rfl
  have key : ∀ q : Core, IrqOk q → IrqOk (if (q.evAt EV_HDMA != DISABLED && q.evAt EV_HDMA > q.last_m0_time) = true then
      Lcd.set_ev { (Predict.predicted_next_xpos_time q 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time q 167).2 } EV_HDMA
        (Predict.predicted_next_xpos_time q 167).2
    else q) := by
    intro q h1
    exact ik_ite (ik_set_ev (ik_next_m0 (ik_predict h1 167) _) _ _) h1
  exact key _ (ik_ite (ik_set_ev (ik_predict h0 166) EV_M0IRQ _) h0)

theorem ik_vb (h : IrqOk p) : IrqOk { p with vblank_edge := true } := h.keep rfl rfl

theorem ik_wy2 (h : IrqOk p) : IrqOk { p with wy2 := p.wy } := h.keep rfl rfl

theorem ik_mem_event (h : IrqOk p) (idx : Nat) (t : UInt64) : IrqOk (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split
  · try dsimp only
    exact ik_vb (ik_set_ev (irqOk_flag _ _ _ (by split <;> decide)) _ _)
  · try dsimp only
    have h1 : IrqOk (Irqs.lyc_do_event p).1 := h.keep rfl rfl
    exact ik_set_ev (ik_ite (irqOk_flag _ 2 t (by decide)) h1) _ _
  · try dsimp only
    have h1 : IrqOk (Sprites.do_event p t).1 := ik_do_event h t
    exact ik_mode3 (ik_set_ev h1 _ _)
  · have h1 : IrqOk (Lcd.flag_hdma_video p) := by
      unfold Lcd.flag_hdma_video
      split
      · exact h.keep rfl rfl
      · exact h
    try dsimp only
    exact ik_set_ev (ik_next_m0 (ik_predict h1 167) _) _ _
  · unfold Lcd.mode2_irq_event
    try dsimp only
    refine ik_set_ev (ik_ite ?_ ?_) _ _
    · exact irqOk_flag _ _ _ (by decide)
    · exact h.keep rfl rfl
  · try dsimp only
    have h1 : IrqOk (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 := h.keep rfl rfl
    have h2 : IrqOk (if (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2 = true then
        Lcd.flag_irq (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 2 t
      else (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1) :=
      ik_ite (irqOk_flag _ 2 t (by decide)) h1
    exact ik_ite (ik_set_ev (ik_predict h2 166) _ _) (ik_set_ev h2 _ _)
  · try dsimp only
    exact ik_set_ev (irqOk_flag _ 2 0 (by decide)) _ _
  · try dsimp only
    exact ik_set_ev (ik_mode3 (ik_wy2 h)) _ _

theorem ik_update_loop (fuel : Nat) (cc : UInt64) : ∀ (q : Core), IrqOk q →
    IrqOk (Lcd.update_loop fuel q cc) := by
  induction fuel with
  | zero => intro q h; exact h
  | succ fuel ih =>
    intro q h
    unfold Lcd.update_loop
    generalize Lcd.next_mem_event q = me
    by_cases h1 : q.ev_ly ≤ me.1
    · simp only [h1, if_true]
      split
      · exact h
      · refine ih _ ?_
        exact ik_ly_event (ik_render h q.ev_ly)
    · simp only [h1, if_false]
      split
      · exact h
      · refine ih _ ?_
        exact ik_mem_event (ik_render h me.1) me.2 me.1

theorem ik_update (h : IrqOk p) (cc : UInt64) : IrqOk (Lcd.update p cc) := by
  unfold Lcd.update
  split
  · exact h
  · exact ik_render (ik_update_loop 10000 cc p h) cc

/-! ## Pair-returning LCD functions (the `.1` is the new LCD state) -/

theorem ik_m0 (h : IrqOk p) (cc : UInt64) : IrqOk (Lcd.m0_time_of_current_line p cc).1 := by
  unfold Lcd.m0_time_of_current_line
  try dsimp only
  split
  · exact ik_next_m0 (ik_predict (ik_update h cc) 167) _
  · exact h

theorem ik_is_hdma (h : IrqOk p) (cc : UInt64) : IrqOk (Lcd.is_hdma_period p cc).1 := by
  unfold Lcd.is_hdma_period
  try dsimp only
  repeat' (first | split | exact h | apply ik_m0 | apply ik_update | dsimp only)

theorem ik_vram_readable (h : IrqOk p) (cc : UInt64) : IrqOk (Lcd.vram_readable p cc).1 := by
  unfold Lcd.vram_readable
  try dsimp only
  repeat' (first | split | exact h | apply ik_m0 | apply ik_update | dsimp only)

theorem ik_vram_writable (h : IrqOk p) (cc : UInt64) : IrqOk (Lcd.vram_writable p cc).1 := by
  unfold Lcd.vram_writable
  try dsimp only
  repeat' (first | split | exact h | apply ik_m0 | apply ik_update | dsimp only)

theorem ik_cgbp_accessible (h : IrqOk p) (cc : UInt64) : IrqOk (Lcd.cgbp_accessible p cc).1 := by
  unfold Lcd.cgbp_accessible
  try dsimp only
  repeat' (first | split | exact h | apply ik_m0 | apply ik_update | dsimp only)

theorem ik_oam_readable (h : IrqOk p) (cc : UInt64) : IrqOk (Lcd.oam_readable p cc).1 := by
  unfold Lcd.oam_readable
  try dsimp only
  repeat' (first | split | exact h | apply ik_m0 | apply ik_update | dsimp only)

theorem ik_oam_writable (h : IrqOk p) (cc : UInt64) : IrqOk (Lcd.oam_writable p cc).1 := by
  unfold Lcd.oam_writable
  try dsimp only
  repeat' (first | split | exact h | apply ik_m0 | apply ik_update | dsimp only)

theorem ik_get_stat (h : IrqOk p) (lyc : UInt8) (cc : UInt64) : IrqOk (Lcd.get_stat p lyc cc).1 := by
  unfold Lcd.get_stat
  try dsimp only
  repeat' (first | split | exact h | apply ik_m0 | apply ik_update | dsimp only)

theorem ik_get_ly_reg (h : IrqOk p) (cc : UInt64) : IrqOk (Lcd.get_ly_reg p cc).1 := by
  unfold Lcd.get_ly_reg
  try dsimp only
  repeat' (first | split | exact h | apply ik_update | dsimp only)

theorem ik_read_color (h : IrqOk p) (bg : Bool) (cc : UInt64) : IrqOk (Lcd.read_color p bg cc).1 := by
  unfold Lcd.read_color
  try dsimp only
  repeat' (first | split | exact h | apply ik_cgbp_accessible | dsimp only)

-- `read_reg`: the 18-way match, one literal at a time (the technique of `GoodPend.lean`).
open Lcd in
theorem ik_read_reg (h : IrqOk p) (addr : UInt16) (cc : UInt64) : IrqOk (Lcd.read_reg p addr cc).1 := by
  by_cases e0 : addr = 0xFF40
  · subst e0
    have hh : Lcd.read_reg p 0xFF40 cc = (p, p.io_lcdc) := rfl
    rw [hh]; exact h
  by_cases e1 : addr = 0xFF41
  · subst e1
    have hh : Lcd.read_reg p 0xFF41 cc =
        ((get_stat p p.io_lyc cc).1, p.io_stat ||| (get_stat p p.io_lyc cc).2) := rfl
    rw [hh]; exact ik_get_stat h p.io_lyc cc
  by_cases e2 : addr = 0xFF42
  · subst e2
    have hh : Lcd.read_reg p 0xFF42 cc = (p, p.io_scy) := rfl
    rw [hh]; exact h
  by_cases e3 : addr = 0xFF43
  · subst e3
    have hh : Lcd.read_reg p 0xFF43 cc = (p, p.io_scx) := rfl
    rw [hh]; exact h
  by_cases e4 : addr = 0xFF44
  · subst e4
    have hh : Lcd.read_reg p 0xFF44 cc = get_ly_reg p cc := rfl
    rw [hh]; exact ik_get_ly_reg h cc
  by_cases e5 : addr = 0xFF45
  · subst e5
    have hh : Lcd.read_reg p 0xFF45 cc = (p, p.io_lyc) := rfl
    rw [hh]; exact h
  by_cases e6 : addr = 0xFF46
  · subst e6
    have hh : Lcd.read_reg p 0xFF46 cc = (p, p.io_dma) := rfl
    rw [hh]; exact h
  by_cases e7 : addr = 0xFF47
  · subst e7
    have hh : Lcd.read_reg p 0xFF47 cc = (p, p.io_bgp) := rfl
    rw [hh]; exact h
  by_cases e8 : addr = 0xFF48
  · subst e8
    have hh : Lcd.read_reg p 0xFF48 cc = (p, p.io_obp0) := rfl
    rw [hh]; exact h
  by_cases e9 : addr = 0xFF49
  · subst e9
    have hh : Lcd.read_reg p 0xFF49 cc = (p, p.io_obp1) := rfl
    rw [hh]; exact h
  by_cases e10 : addr = 0xFF4A
  · subst e10
    have hh : Lcd.read_reg p 0xFF4A cc = (p, p.io_wy) := rfl
    rw [hh]; exact h
  by_cases e11 : addr = 0xFF4B
  · subst e11
    have hh : Lcd.read_reg p 0xFF4B cc = (p, p.io_wx) := rfl
    rw [hh]; exact h
  by_cases e12 : addr = 0xFF4F
  · subst e12
    have hh : Lcd.read_reg p 0xFF4F cc = (p, p.io_vbk) := rfl
    rw [hh]; exact h
  by_cases e13 : addr = 0xFF68
  · subst e13
    have hh : Lcd.read_reg p 0xFF68 cc = (p, p.io_bcps) := rfl
    rw [hh]; exact h
  by_cases e14 : addr = 0xFF6A
  · subst e14
    have hh : Lcd.read_reg p 0xFF6A cc = (p, p.io_ocps) := rfl
    rw [hh]; exact h
  by_cases e15 : addr = 0xFF69
  · subst e15
    have hh : Lcd.read_reg p 0xFF69 cc = read_color p true cc := rfl
    rw [hh]; exact ik_read_color h true cc
  by_cases e16 : addr = 0xFF6B
  · subst e16
    have hh : Lcd.read_reg p 0xFF6B cc = read_color p false cc := rfl
    rw [hh]; exact ik_read_color h false cc
  by_cases e17 : addr = 0xFF6C
  · subst e17
    have hh : Lcd.read_reg p 0xFF6C cc = (p, p.io_opri) := rfl
    rw [hh]; exact h
  unfold Lcd.read_reg Lcd.read_reg.match_1
  rw [dif_neg e0, dif_neg e1, dif_neg e2, dif_neg e3, dif_neg e4, dif_neg e5, dif_neg e6, dif_neg e7,
    dif_neg e8, dif_neg e9, dif_neg e10, dif_neg e11, dif_neg e12, dif_neg e13, dif_neg e14,
    dif_neg e15, dif_neg e16, dif_neg e17]
  exact h

theorem ik_cpu_read (h : IrqOk p) (addr : UInt16) : IrqOk (Lcd.cpu_read p addr).1 := by
  unfold Lcd.cpu_read
  try dsimp only
  repeat' (first | split | apply ik_vram_readable | apply ik_oam_readable | apply ik_read_reg | exact h | dsimp only)

/-! ## OAM bug: the corruption functions only write `oam` and `extra_oam` -/

section Oam

attribute [local irreducible] OamBug.set_byte OamBug.copy_row_go OamBug.secondary OamBug.tertiary
  OamBug.quaternary OamBug.write_corruption OamBug.write_corruption_go OamBug.read_corruption
  OamBug.edge_read OamBug.edge_read_go OamBug.edge_read_last OamBug.trigger

theorem ik_set_byte (h : IrqOk p) (i : Nat) (v : UInt8) : IrqOk (OamBug.set_byte p i v) := by
  unfold OamBug.set_byte
  repeat' (first | split | exact h.keep rfl rfl)

theorem ik_set_word (h : IrqOk p) (i : Nat) (v : UInt16) : IrqOk (OamBug.set_word p i v) := by
  unfold OamBug.set_word
  exact ik_set_byte (ik_set_byte h _ _) _ _

theorem ik_write_corruption_go (row : Nat) : ∀ (fuel i : Nat) (q : Core), IrqOk q →
    IrqOk (OamBug.write_corruption_go row fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; simp only [OamBug.write_corruption_go]; exact h
  | succ fuel ih =>
    intro i q h
    unfold OamBug.write_corruption_go
    exact ih _ _ (ik_set_byte h _ _)

theorem ik_copy_row_go (src dst : Nat) : ∀ (fuel i : Nat) (q : Core), IrqOk q →
    IrqOk (OamBug.copy_row_go src dst fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; simp only [OamBug.copy_row_go]; exact h
  | succ fuel ih =>
    intro i q h
    unfold OamBug.copy_row_go
    exact ih _ _ (ik_set_byte h _ _)

theorem ik_copy_row (h : IrqOk p) (src dst : Nat) : IrqOk (OamBug.copy_row p src dst) := by
  unfold OamBug.copy_row
  exact ik_copy_row_go src dst 8 0 p h

theorem ik_secondary (h : IrqOk p) (row : Nat) : IrqOk (OamBug.secondary p row) := by
  unfold OamBug.secondary
  try dsimp only
  repeat' (first | split | exact h | apply ik_copy_row | apply ik_set_word | split | dsimp only)

theorem ik_tertiary (h : IrqOk p) (row : Nat) (which : UInt8) : IrqOk (OamBug.tertiary p row which) := by
  unfold OamBug.tertiary
  try dsimp only
  repeat' (first | split | exact h | apply ik_copy_row | apply ik_set_word | split | dsimp only)

theorem ik_quaternary (h : IrqOk p) (row : Nat) : IrqOk (OamBug.quaternary p row) := by
  unfold OamBug.quaternary
  try dsimp only
  repeat' (first | split | exact h | apply ik_copy_row | apply ik_set_word | split | dsimp only)

theorem ik_write_corruption (h : IrqOk p) : IrqOk (OamBug.write_corruption p) := by
  unfold OamBug.write_corruption
  try dsimp only
  repeat' (first | split | exact h | apply ik_write_corruption_go | apply ik_set_word | split | dsimp only)

theorem ik_read_corruption (h : IrqOk p) : IrqOk (OamBug.read_corruption p) := by
  unfold OamBug.read_corruption
  try dsimp only
  repeat' (first | split | exact h | apply ik_copy_row | apply ik_set_word | apply ik_secondary | apply ik_tertiary | apply ik_quaternary | split | dsimp only)

theorem ik_edge_read_go (base : Nat) : ∀ (fuel i : Nat) (q : Core), IrqOk q →
    IrqOk (OamBug.edge_read_go base fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; simp only [OamBug.edge_read_go]; exact h
  | succ fuel ih =>
    intro i q h
    unfold OamBug.edge_read_go
    exact ih _ _ (ik_set_byte h _ _)

theorem ik_edge_read_last (h : IrqOk p) (a : Nat) : IrqOk (OamBug.edge_read_last p a) := by
  unfold OamBug.edge_read_last
  try dsimp only
  repeat' (first | split | exact h | apply ik_copy_row | apply ik_set_word | split | dsimp only)

theorem ik_edge_read (h : IrqOk p) (addr : UInt16) : IrqOk (OamBug.edge_read p addr) := by
  unfold OamBug.edge_read
  try dsimp only
  repeat' (first | split | exact h | apply ik_edge_read_go | apply ik_edge_read_last | apply ik_set_word | split | dsimp only)

theorem ik_accessed (h : IrqOk p) (x : UInt8) : IrqOk { p with accessed_oam_row := x } :=
  h.keep rfl rfl

theorem ik_trigger (h : IrqOk p) (addr : UInt16) (kind : UInt8) : IrqOk (OamBug.trigger p addr kind) := by
  have ha : IrqOk { p with accessed_oam_row := OamBug.accessed_row p } := ik_accessed h _
  have hr : IrqOk (Lcd.oam_readable (Lcd.oam_writable { p with accessed_oam_row := OamBug.accessed_row p } p.cc).1 p.cc).1 :=
    ik_oam_readable (ik_oam_writable ha _) _
  unfold OamBug.trigger
  dsimp only
  split
  · exact h
  · split
    · split
      · exact ik_read_corruption hr
      · split
        · exact ik_edge_read hr _
        · exact hr
    · split
      · exact hr
      · exact ik_write_corruption hr

end Oam

/-! ## The flush: it only clears the pending pixel count and the queue -/

theorem ik_flush_go : ∀ (n i : Nat) (q : Core) (v : Video), IrqOk q →
    IrqOk (Ppu.flush_go n i q v).1 := by
  intro n
  induction n with
  | zero => intro i q v h; simp only [Ppu.flush_go]; exact h
  | succ n ih =>
    intro i q v h
    unfold Ppu.flush_go
    split
    · exact ih _ _ _ (h.keep rfl rfl)
    · exact h

theorem ik_flush (h : IrqOk p) (v : Video) : IrqOk (Ppu.flush p v).1 := by
  unfold Ppu.flush
  exact (ik_flush_go 256 0 p v h).keep rfl rfl

/-! ## Writers that only move registers, the window and the HDMA flag -/

theorem ik_flag_hdma (h : IrqOk p) : IrqOk (Lcd.flag_hdma_video p) := by
  unfold Lcd.flag_hdma_video
  split
  · exact h.keep rfl rfl
  · exact h

theorem ik_scy_change (h : IrqOk p) (v : UInt8) (cc : UInt64) : IrqOk (Lcd.scy_change p v cc) := by
  unfold Lcd.scy_change
  exact IrqOk.keep (ik_update h _) rfl rfl

theorem ik_scx_change (h : IrqOk p) (v : UInt8) (cc : UInt64) : IrqOk (Lcd.scx_change p v cc) := by
  unfold Lcd.scx_change
  exact ik_mode3 (IrqOk.keep (ik_update h _) rfl rfl)

theorem ik_wx_change (h : IrqOk p) (v : UInt8) (cc : UInt64) : IrqOk (Lcd.wx_change p v cc) := by
  unfold Lcd.wx_change
  exact ik_mode3 (IrqOk.keep (ik_update h _) rfl rfl)

theorem ik_enable_hdma (h : IrqOk p) : IrqOk (Lcd.enable_hdma p) := by
  unfold Lcd.enable_hdma
  split
  · exact h.keep rfl rfl
  · refine ik_set_ev (ik_ite (ik_flag_hdma ?_) ?_) _ _
    · exact ik_m0 (ik_update h _) _
    · exact ik_m0 (ik_update h _) _


/-- A dot keeps `IrqOk`. -/
theorem ik_dot_core (h : IrqOk p) (v : Video) : IrqOk (Ppu.dot_core p v).1 := by
  unfold Ppu.dot_core
  dsimp only
  repeat' split
  all_goals first
    | exact h.keep rfl rfl
    | (refine ik_flush ?_ v; refine ik_render ?_ _; exact h.keep rfl rfl)
    | (refine ik_flush ?_ v; refine ik_refresh_ev_next (ik_update ?_ _); exact h.keep rfl rfl)

end I

end Ratboy.Ppu.GoodIrq
