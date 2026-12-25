/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.BulkKeeps
/-! `pend_n` (the pending pixel count) is kept by the LCD functions while `r717_pixels = false`. -/
namespace Ratboy.Ppu.GoodPend
open Ratboy.Ppu

/-- `p` has `r717_pixels = false` and pending pixel count `n`. -/
structure BkP (n : UInt8) (p : Core) : Prop where
  r : p.r717_pixels = false
  n : p.pend_n = n

section P
variable {n : UInt8} {p : Core}

-- Keep the heavy functions opaque to `exact`/defeq (their bodies are only unfolded by `unfold`).
attribute [local irreducible] Lcd.update Lcd.m0_time_of_current_line Lcd.is_hdma_period
  Lcd.vram_readable Lcd.vram_writable Lcd.cgbp_accessible Lcd.oam_readable Lcd.oam_writable
  Lcd.get_stat Lcd.get_ly_reg Lcd.read_color Lcd.cpu_read Lcd.mem_event Render.update
  Predict.predicted_next_xpos_time Sprites.do_event Sprites.map_sprites Sprites.map_entries
  Sprites.map_lines

theorem BkP.self (hr : p.r717_pixels = false) : BkP p.pend_n p := ⟨hr, rfl⟩

theorem BkP.of_kept {q : Core} (h : BkP n p) (hk : q.kept = p.kept) : BkP n q := by
  have hv : q.lcdView = p.lcdView := congrArg Kept.view hk
  have hr : q.r717_pixels = false := (congrArg LcdView.r717_pixels hv).trans h.r
  refine ⟨hr, ?_⟩
  have e : (if q.r717_pixels then none else some (q.pend_n, q.pend_px)) =
      (if p.r717_pixels then none else some (p.pend_n, p.pend_px)) := congrArg Kept.pend hk
  have c1 : ¬ (q.r717_pixels = true) := by rw [hr]; decide
  have c2 : ¬ (p.r717_pixels = true) := by rw [h.r]; decide
  rw [if_neg c1, if_neg c2] at e
  exact (congrArg Prod.fst (Option.some.inj e)).trans h.n

theorem BkP.set_ev (h : BkP n p) (i : Nat) (w : UInt64) : BkP n (Lcd.set_ev p i w) :=
  ⟨h.r, h.n⟩

theorem BkP.flag_irq (h : BkP n p) (c : UInt8) (t : UInt64) : BkP n (Lcd.flag_irq p c t) :=
  ⟨h.r, h.n⟩

theorem BkP.ite {c : Prop} [Decidable c] {x y : Core} (hx : BkP n x) (hy : BkP n y) :
    BkP n (if c then x else y) := by split <;> assumption

theorem BkP.pair_ite {α : Type} {c : Prop} [Decidable c] {x y : Core × α} (hx : BkP n x.1)
    (hy : BkP n y.1) : BkP n (if c then x else y).1 := by split <;> assumption

theorem BkP.predict (h : BkP n p) (x : UInt32) : BkP n (Predict.predicted_next_xpos_time p x).1 :=
  h.of_kept (Predict.predicted_next_xpos_time_kept p x)

theorem BkP.mode3 (h : BkP n p) : BkP n (Lcd.mode3_cycles_change p) := by
  unfold Lcd.mode3_cycles_change
  dsimp only
  have h0 : BkP n { p with next_m0_time := 0 } := ⟨h.r, h.n⟩
  have key : ∀ q : Core, BkP n q → BkP n (if (q.evAt EV_HDMA != DISABLED && q.evAt EV_HDMA > q.last_m0_time) = true then
      Lcd.set_ev { (Predict.predicted_next_xpos_time q 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time q 167).2 } EV_HDMA
        (Predict.predicted_next_xpos_time q 167).2
    else q) := by
    intro q h1
    refine BkP.ite (BkP.set_ev ?_ EV_HDMA _) h1
    exact ⟨(h1.predict 167).r, (h1.predict 167).n⟩
  exact key _ (BkP.ite ((h0.predict 166).set_ev EV_M0IRQ _) h0)

/-! ## Renderer, LY event, refresh, sprites -/

theorem bk_render (h : BkP n p) (cc : UInt64) : BkP n (Render.update p cc) :=
  h.of_kept (Render.update_kept p cc)

theorem bk_ly_event (h : BkP n p) : BkP n (Lycnt.ly_event p) := ⟨h.r, h.n⟩

theorem bk_refresh_ev_next (h : BkP n p) : BkP n (Ppu.refresh_ev_next p) := by
  unfold Ppu.refresh_ev_next
  exact ⟨h.r, h.n⟩

theorem bk_reader_update (h : BkP n p) (cc : UInt64) : BkP n (Sprites.reader_update p cc) :=
  h.of_kept (Sprites.reader_update_kept p cc)

theorem bk_next_m0 (h : BkP n p) (t : UInt64) : BkP n { p with next_m0_time := t } := ⟨h.r, h.n⟩

theorem bk_sprite_num (h : BkP n p) (v : ByteArray) : BkP n { p with sprite_num := v } := ⟨h.r, h.n⟩

theorem map_lines_bk : ∀ (fuel i ly end_ : Nat) (q : Core), BkP n q →
    BkP n (Sprites.map_lines fuel i ly end_ q) := by
  intro fuel
  induction fuel with
  | zero => intro i ly end_ q h; simp only [Sprites.map_lines]; exact h
  | succ fuel ih =>
    intro i ly end_ q h
    unfold Sprites.map_lines
    repeat' (first | split | exact ⟨h.r, h.n⟩ | (apply ih; exact ⟨h.r, h.n⟩) | apply ih | dsimp only)

theorem map_entries_bk : ∀ (fuel i : Nat) (q : Core), BkP n q → BkP n (Sprites.map_entries fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; simp only [Sprites.map_entries]; exact h
  | succ fuel ih =>
    intro i q h
    unfold Sprites.map_entries
    repeat' (first | split | (apply ih; exact ⟨h.r, h.n⟩) | apply ih | apply map_lines_bk | exact ⟨h.r, h.n⟩ | dsimp only)

theorem map_sprites_bk (h : BkP n p) : BkP n (Sprites.map_sprites p) := by
  unfold Sprites.map_sprites
  try dsimp only
  apply bk_next_m0
  apply map_entries_bk
  apply bk_sprite_num
  exact h

theorem bk_do_event (h : BkP n p) (t : UInt64) : BkP n (Sprites.do_event p t).1 := by
  unfold Sprites.do_event
  try dsimp only
  apply map_sprites_bk
  exact bk_reader_update h t

/-! ## The event `mem_event` keeps `r717_pixels` and the pending count -/

theorem bk_mem_event (h : BkP n p) (idx : Nat) (t : UInt64) : BkP n (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split
  · exact ⟨h.r, h.n⟩
  · have h1 : BkP n (Irqs.lyc_do_event p).1 := ⟨h.r, h.n⟩
    exact (BkP.ite (h1.flag_irq 2 t) h1).set_ev _ _
  · have h1 : BkP n (Sprites.do_event p t).1 := bk_do_event h t
    exact (h1.set_ev _ _).mode3
  · have h1 : BkP n (Lcd.flag_hdma_video p) := by
      unfold Lcd.flag_hdma_video; split
      · exact ⟨h.r, h.n⟩
      · exact h
    have h2 := h1.predict 167
    dsimp only
    refine BkP.set_ev ?_ EV_HDMA _
    exact ⟨h2.r, h2.n⟩
  · unfold Lcd.mode2_irq_event
    dsimp only
    refine BkP.set_ev ?_ _ _
    refine BkP.ite (BkP.flag_irq ?_ _ _) ?_ <;> exact ⟨h.r, h.n⟩
  · dsimp only
    have h1 : BkP n (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 := ⟨h.r, h.n⟩
    have h2 : BkP n (if (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2 = true then
        Lcd.flag_irq (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 2 t
      else (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1) := BkP.ite (h1.flag_irq 2 t) h1
    exact BkP.ite ((h2.predict 166).set_ev _ _) (h2.set_ev _ _)
  · exact (h.flag_irq 2 0).set_ev _ _
  · dsimp only
    refine BkP.set_ev (BkP.mode3 ?_) _ _
    exact ⟨h.r, h.n⟩

/-! ## The event loop and `Lcd.update` -/

theorem bk_update_loop (fuel : Nat) (cc : UInt64) : ∀ (q : Core), BkP n q →
    BkP n (Lcd.update_loop fuel q cc) := by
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
        exact ⟨(bk_ly_event (bk_render h q.ev_ly)).r, (bk_ly_event (bk_render h q.ev_ly)).n⟩
    · simp only [h1, if_false]
      split
      · exact h
      · refine ih _ ?_
        exact bk_mem_event (bk_render h me.1) me.2 me.1

theorem bk_update (h : BkP n p) (cc : UInt64) : BkP n (Lcd.update p cc) := by
  unfold Lcd.update
  split
  · exact h
  · exact bk_render (bk_update_loop 10000 cc p h) cc

/-! ## Pair-returning LCD functions (the `.1` is the new LCD state) -/

theorem bk_m0 (h : BkP n p) (cc : UInt64) : BkP n (Lcd.m0_time_of_current_line p cc).1 := by
  unfold Lcd.m0_time_of_current_line
  try dsimp only
  split
  · exact bk_next_m0 (BkP.predict (bk_update h cc) 167) _
  · exact h

theorem bk_is_hdma (h : BkP n p) (cc : UInt64) : BkP n (Lcd.is_hdma_period p cc).1 := by
  unfold Lcd.is_hdma_period
  try dsimp only
  repeat' (first | split | exact h | apply bk_m0 | apply bk_update | dsimp only)

theorem bk_vram_readable (h : BkP n p) (cc : UInt64) : BkP n (Lcd.vram_readable p cc).1 := by
  unfold Lcd.vram_readable
  try dsimp only
  repeat' (first | split | exact h | apply bk_m0 | apply bk_update | dsimp only)

theorem bk_vram_writable (h : BkP n p) (cc : UInt64) : BkP n (Lcd.vram_writable p cc).1 := by
  unfold Lcd.vram_writable
  try dsimp only
  repeat' (first | split | exact h | apply bk_m0 | apply bk_update | dsimp only)

theorem bk_cgbp_accessible (h : BkP n p) (cc : UInt64) : BkP n (Lcd.cgbp_accessible p cc).1 := by
  unfold Lcd.cgbp_accessible
  try dsimp only
  repeat' (first | split | exact h | apply bk_m0 | apply bk_update | dsimp only)

theorem bk_oam_readable (h : BkP n p) (cc : UInt64) : BkP n (Lcd.oam_readable p cc).1 := by
  unfold Lcd.oam_readable
  try dsimp only
  repeat' (first | split | exact h | apply bk_m0 | apply bk_update | dsimp only)

theorem bk_oam_writable (h : BkP n p) (cc : UInt64) : BkP n (Lcd.oam_writable p cc).1 := by
  unfold Lcd.oam_writable
  try dsimp only
  repeat' (first | split | exact h | apply bk_m0 | apply bk_update | dsimp only)

theorem bk_get_stat (h : BkP n p) (lyc : UInt8) (cc : UInt64) : BkP n (Lcd.get_stat p lyc cc).1 := by
  unfold Lcd.get_stat
  try dsimp only
  repeat' (first | split | exact h | apply bk_m0 | apply bk_update | dsimp only)

theorem bk_get_ly_reg (h : BkP n p) (cc : UInt64) : BkP n (Lcd.get_ly_reg p cc).1 := by
  unfold Lcd.get_ly_reg
  try dsimp only
  repeat' (first | split | exact h | apply bk_update | dsimp only)

theorem bk_read_color (h : BkP n p) (bg : Bool) (cc : UInt64) : BkP n (Lcd.read_color p bg cc).1 := by
  unfold Lcd.read_color
  try dsimp only
  repeat' (first | split | exact h | apply bk_cgbp_accessible | dsimp only)

-- `read_reg`: the 18-way match, one literal at a time (the technique of `KeepAll.lean`).
open Lcd in
theorem bk_read_reg (h : BkP n p) (addr : UInt16) (cc : UInt64) : BkP n (Lcd.read_reg p addr cc).1 := by
  by_cases e0 : addr = 0xFF40
  · subst e0
    have hh : Lcd.read_reg p 0xFF40 cc = (p, p.io_lcdc) := rfl
    rw [hh]; exact h
  by_cases e1 : addr = 0xFF41
  · subst e1
    have hh : Lcd.read_reg p 0xFF41 cc =
        ((get_stat p p.io_lyc cc).1, p.io_stat ||| (get_stat p p.io_lyc cc).2) := rfl
    rw [hh]; exact bk_get_stat h p.io_lyc cc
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
    rw [hh]; exact bk_get_ly_reg h cc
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
    rw [hh]; exact bk_read_color h true cc
  by_cases e16 : addr = 0xFF6B
  · subst e16
    have hh : Lcd.read_reg p 0xFF6B cc = read_color p false cc := rfl
    rw [hh]; exact bk_read_color h false cc
  by_cases e17 : addr = 0xFF6C
  · subst e17
    have hh : Lcd.read_reg p 0xFF6C cc = (p, p.io_opri) := rfl
    rw [hh]; exact h
  unfold Lcd.read_reg Lcd.read_reg.match_1
  rw [dif_neg e0, dif_neg e1, dif_neg e2, dif_neg e3, dif_neg e4, dif_neg e5, dif_neg e6, dif_neg e7,
    dif_neg e8, dif_neg e9, dif_neg e10, dif_neg e11, dif_neg e12, dif_neg e13, dif_neg e14,
    dif_neg e15, dif_neg e16, dif_neg e17]
  exact h

theorem bk_cpu_read (h : BkP n p) (addr : UInt16) : BkP n (Lcd.cpu_read p addr).1 := by
  unfold Lcd.cpu_read
  try dsimp only
  repeat' (first | split | apply bk_vram_readable | apply bk_oam_readable | apply bk_read_reg | exact h | dsimp only)

/-! ## OAM bug: the corruption functions only write `oam` and `extra_oam` -/

section Oam

-- Opaque to `exact`/defeq: only the `unfold` in each lemma opens these bodies.
attribute [local irreducible] OamBug.set_byte OamBug.copy_row_go OamBug.secondary OamBug.tertiary
  OamBug.quaternary OamBug.write_corruption OamBug.write_corruption_go OamBug.read_corruption
  OamBug.edge_read OamBug.edge_read_go OamBug.edge_read_last OamBug.trigger

theorem bk_set_byte (h : BkP n p) (i : Nat) (v : UInt8) : BkP n (OamBug.set_byte p i v) := by
  unfold OamBug.set_byte
  repeat' (first | split | exact ⟨h.r, h.n⟩)

theorem bk_set_word (h : BkP n p) (i : Nat) (v : UInt16) : BkP n (OamBug.set_word p i v) := by
  unfold OamBug.set_word
  exact bk_set_byte (bk_set_byte h _ _) _ _

theorem bk_write_corruption_go (row : Nat) : ∀ (fuel i : Nat) (q : Core), BkP n q →
    BkP n (OamBug.write_corruption_go row fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; simp only [OamBug.write_corruption_go]; exact h
  | succ fuel ih =>
    intro i q h
    unfold OamBug.write_corruption_go
    exact ih _ _ (bk_set_byte h _ _)

theorem bk_copy_row_go (src dst : Nat) : ∀ (fuel i : Nat) (q : Core), BkP n q →
    BkP n (OamBug.copy_row_go src dst fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; simp only [OamBug.copy_row_go]; exact h
  | succ fuel ih =>
    intro i q h
    unfold OamBug.copy_row_go
    exact ih _ _ (bk_set_byte h _ _)

theorem bk_copy_row (h : BkP n p) (src dst : Nat) : BkP n (OamBug.copy_row p src dst) := by
  unfold OamBug.copy_row
  exact bk_copy_row_go src dst 8 0 p h

theorem bk_secondary (h : BkP n p) (row : Nat) : BkP n (OamBug.secondary p row) := by
  unfold OamBug.secondary
  try dsimp only
  repeat' (first | split | exact h | apply bk_copy_row | apply bk_set_word | split | dsimp only)

theorem bk_tertiary (h : BkP n p) (row : Nat) (which : UInt8) : BkP n (OamBug.tertiary p row which) := by
  unfold OamBug.tertiary
  try dsimp only
  repeat' (first | split | exact h | apply bk_copy_row | apply bk_set_word | split | dsimp only)

theorem bk_quaternary (h : BkP n p) (row : Nat) : BkP n (OamBug.quaternary p row) := by
  unfold OamBug.quaternary
  try dsimp only
  repeat' (first | split | exact h | apply bk_copy_row | apply bk_set_word | split | dsimp only)

theorem bk_write_corruption (h : BkP n p) : BkP n (OamBug.write_corruption p) := by
  unfold OamBug.write_corruption
  try dsimp only
  repeat' (first | split | exact h | apply bk_write_corruption_go | apply bk_set_word | split | dsimp only)

theorem bk_read_corruption (h : BkP n p) : BkP n (OamBug.read_corruption p) := by
  unfold OamBug.read_corruption
  try dsimp only
  repeat' (first | split | exact h | apply bk_copy_row | apply bk_set_word | apply bk_secondary | apply bk_tertiary | apply bk_quaternary | split | dsimp only)

theorem bk_edge_read_go (base : Nat) : ∀ (fuel i : Nat) (q : Core), BkP n q →
    BkP n (OamBug.edge_read_go base fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; simp only [OamBug.edge_read_go]; exact h
  | succ fuel ih =>
    intro i q h
    unfold OamBug.edge_read_go
    exact ih _ _ (bk_set_byte h _ _)

theorem bk_edge_read_last (h : BkP n p) (a : Nat) : BkP n (OamBug.edge_read_last p a) := by
  unfold OamBug.edge_read_last
  try dsimp only
  repeat' (first | split | exact h | apply bk_copy_row | apply bk_set_word | split | dsimp only)

theorem bk_edge_read (h : BkP n p) (addr : UInt16) : BkP n (OamBug.edge_read p addr) := by
  unfold OamBug.edge_read
  try dsimp only
  repeat' (first | split | exact h | apply bk_edge_read_go | apply bk_edge_read_last | apply bk_set_word | split | dsimp only)

theorem bk_accessed (h : BkP n p) (x : UInt8) : BkP n { p with accessed_oam_row := x } := ⟨h.r, h.n⟩

theorem bk_trigger (h : BkP n p) (addr : UInt16) (kind : UInt8) : BkP n (OamBug.trigger p addr kind) := by
  have ha : BkP n { p with accessed_oam_row := OamBug.accessed_row p } := bk_accessed h _
  have hr : BkP n (Lcd.oam_readable (Lcd.oam_writable { p with accessed_oam_row := OamBug.accessed_row p } p.cc).1 p.cc).1 :=
    bk_oam_readable (bk_oam_writable ha _) _
  unfold OamBug.trigger
  dsimp only
  split
  · exact h
  · split
    · split
      · exact bk_read_corruption hr
      · split
        · exact bk_edge_read hr _
        · exact hr
    · split
      · exact hr
      · exact bk_write_corruption hr

end Oam

/-! ## Public statements: the pending count is kept when `r717_pixels = false` -/

theorem pend_mem_event (hr : p.r717_pixels = false) (idx : Nat) (t : UInt64) :
    (Lcd.mem_event p idx t).pend_n = p.pend_n :=
  (bk_mem_event (BkP.self hr) idx t).n

theorem pend_update_loop (fuel : Nat) (cc : UInt64) (hr : p.r717_pixels = false) :
    (Lcd.update_loop fuel p cc).pend_n = p.pend_n :=
  (bk_update_loop fuel cc p (BkP.self hr)).n

theorem pend_update (hr : p.r717_pixels = false) (cc : UInt64) :
    (Lcd.update p cc).pend_n = p.pend_n :=
  (bk_update (BkP.self hr) cc).n

theorem pend_m0 (hr : p.r717_pixels = false) (cc : UInt64) :
    (Lcd.m0_time_of_current_line p cc).1.pend_n = p.pend_n :=
  (bk_m0 (BkP.self hr) cc).n

theorem pend_is_hdma (hr : p.r717_pixels = false) (cc : UInt64) :
    (Lcd.is_hdma_period p cc).1.pend_n = p.pend_n :=
  (bk_is_hdma (BkP.self hr) cc).n

theorem pend_oam_readable (hr : p.r717_pixels = false) (cc : UInt64) :
    (Lcd.oam_readable p cc).1.pend_n = p.pend_n :=
  (bk_oam_readable (BkP.self hr) cc).n

theorem pend_oam_writable (hr : p.r717_pixels = false) (cc : UInt64) :
    (Lcd.oam_writable p cc).1.pend_n = p.pend_n :=
  (bk_oam_writable (BkP.self hr) cc).n

theorem pend_vram_readable (hr : p.r717_pixels = false) (cc : UInt64) :
    (Lcd.vram_readable p cc).1.pend_n = p.pend_n :=
  (bk_vram_readable (BkP.self hr) cc).n

theorem pend_get_stat (hr : p.r717_pixels = false) (lyc : UInt8) (cc : UInt64) :
    (Lcd.get_stat p lyc cc).1.pend_n = p.pend_n :=
  (bk_get_stat (BkP.self hr) lyc cc).n

theorem pend_get_ly_reg (hr : p.r717_pixels = false) (cc : UInt64) :
    (Lcd.get_ly_reg p cc).1.pend_n = p.pend_n :=
  (bk_get_ly_reg (BkP.self hr) cc).n

theorem pend_read_reg (hr : p.r717_pixels = false) (addr : UInt16) (cc : UInt64) :
    (Lcd.read_reg p addr cc).1.pend_n = p.pend_n :=
  (bk_read_reg (BkP.self hr) addr cc).n

theorem pend_cpu_read (hr : p.r717_pixels = false) (addr : UInt16) :
    (Lcd.cpu_read p addr).1.pend_n = p.pend_n :=
  (bk_cpu_read (BkP.self hr) addr).n

theorem pend_trigger (hr : p.r717_pixels = false) (addr : UInt16) (kind : UInt8) :
    (OamBug.trigger p addr kind).pend_n = p.pend_n :=
  (bk_trigger (BkP.self hr) addr kind).n

/-- Unconditional: `set_ev` only writes the event table. -/
theorem pend_set_ev (i : Nat) (w : UInt64) : (Lcd.set_ev p i w).pend_n = p.pend_n := rfl

/-- Unconditional: `refresh_ev_next` only writes the event cache. -/
theorem pend_refresh_ev_next : (Ppu.refresh_ev_next p).pend_n = p.pend_n := by
  unfold Ppu.refresh_ev_next
  rfl

end P

end Ratboy.Ppu.GoodPend
