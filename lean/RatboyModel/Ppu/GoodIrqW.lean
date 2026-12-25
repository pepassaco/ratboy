/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodIrq
/-! `IrqOk` through the LCD writers: register, VRAM, OAM and palette writes, the OAM DMA switch
and the speed switch. -/
namespace Ratboy.Ppu.GoodIrq
open Ratboy.Ppu

section Tac
open Lean Elab Tactic Meta

/-- Moves the first `let` found along the last arguments of `e` to the top. -/
private partial def liftLet? : Expr → Option (Name × Expr × Expr × Expr)
  | .letE n t v b _ => some (n, t, v, b)
  | .mdata _ e => liftLet? e
  | .app f a => (liftLet? a).map fun (n, t, v, b) => (n, t, v, .app f b)
  | .proj s i e => (liftLet? e).map fun (n, t, v, b) => (n, t, v, .proj s i b)
  | _ => none

/-- `ik_intro x y`: names the leading `let`s of the program in an `IrqOk` goal, outermost first. -/
scoped elab "ik_intro" xs:(ppSpace colGt ident)+ : tactic => do
  for x in xs do
    let g ← getMainGoal
    let goal ← instantiateMVars (← g.getType)
    let some (n, t, v, b) := liftLet? goal | throwError "ik_intro: no let in {goal}"
    let g ← g.change (.letE n t v b false)
    let (_, g) ← g.intro x.getId
    replaceMainGoal [g]

end Tac

section W
variable {p : Core}

attribute [local irreducible] Lcd.update Lcd.m0_time_of_current_line Lcd.is_hdma_period
  Lcd.vram_writable Lcd.cgbp_accessible Lcd.oam_writable Lcd.get_stat Lcd.enable_hdma
  Lcd.mode3_cycles_change Lcd.flag_irq Render.update Predict.predicted_next_xpos_time
  Sprites.reader_update Sprites.change Sprites.map_sprites Sprites.schedule

/-! ## Helpers: LYC / mode interrupt state, sprites, LY counter, palettes -/

theorem ik_lyc_reg_change (h : IrqOk p) (stat lyc : UInt8) (cc : UInt64) :
    IrqOk (Irqs.lyc_reg_change p stat lyc cc) := by
  unfold Irqs.lyc_reg_change
  dsimp only
  repeat' split
  all_goals exact h.keep rfl rfl

theorem ik_lyc_stat_change (h : IrqOk p) (stat : UInt8) (cc : UInt64) :
    IrqOk (Irqs.lyc_stat_change p stat cc) := by
  unfold Irqs.lyc_stat_change
  exact ik_lyc_reg_change h _ _ _

theorem ik_lyc_lyc_change (h : IrqOk p) (lyc : UInt8) (cc : UInt64) :
    IrqOk (Irqs.lyc_lyc_change p lyc cc) := by
  unfold Irqs.lyc_lyc_change
  exact ik_lyc_reg_change h _ _ _

theorem ik_lyc_reschedule (h : IrqOk p) (cc : UInt64) : IrqOk (Irqs.lyc_reschedule p cc) :=
  h.keep rfl rfl

theorem ik_lyc_lcd_reset (h : IrqOk p) : IrqOk (Irqs.lyc_lcd_reset p) :=
  h.keep rfl rfl

theorem ik_ms_lyc_change (h : IrqOk p) (lyc : UInt8) (cc : UInt64) :
    IrqOk (Irqs.ms_lyc_change p lyc cc) := by
  unfold Irqs.ms_lyc_change
  dsimp only
  repeat' split
  all_goals exact h.keep rfl rfl

theorem ik_ms_stat_change (h : IrqOk p) (stat : UInt8) (cc : UInt64) :
    IrqOk (Irqs.ms_stat_change p stat cc) := by
  unfold Irqs.ms_stat_change
  dsimp only
  repeat' split
  all_goals exact h.keep rfl rfl

theorem ik_reset (h : IrqOk p) (vc lu : UInt64) : IrqOk (Lycnt.reset p vc lu) :=
  h.keep rfl rfl

theorem ik_reader_update (h : IrqOk p) (cc : UInt64) : IrqOk (Sprites.reader_update p cc) :=
  h.view (Sprites.reader_update_lcdView p cc)

theorem ik_change (h : IrqOk p) (cc : UInt64) : IrqOk (Sprites.change p cc) :=
  h.view (Sprites.change_lcdView p cc)

theorem ik_map_sprites (h : IrqOk p) : IrqOk (Sprites.map_sprites p) :=
  h.view (Sprites.map_sprites_lcdView p)

theorem ik_oam_change_source (h : IrqOk p) (dma : Bool) (cc : UInt64) :
    IrqOk (Sprites.oam_change_source p dma cc) := by
  unfold Sprites.oam_change_source
  exact IrqOk.keep (ik_change h cc) rfl rfl

theorem ik_enable_display (h : IrqOk p) (cc : UInt64) : IrqOk (Sprites.enable_display p cc) :=
  h.keep rfl rfl

theorem ik_set_lcdc (h : IrqOk p) (lcdc : UInt8) (cc : UInt64) :
    IrqOk (Render.set_lcdc p lcdc cc) := by
  unfold Render.set_lcdc
  ik_intro rising p1 p2
  have h1 : IrqOk p1 := by
    refine ik_ite ?_ (ik_ite (ik_ite (ik_ite ?_ h) (ik_ite ?_ h)) h)
    · ik_intro q1 q2 q3 q4
      have k1 : IrqOk q1 := h.keep rfl rfl
      have k2 : IrqOk q2 := ik_reset k1 _ _
      have k3 : IrqOk q3 := ik_enable_display k2 _
      have k4 : IrqOk q4 := k3.keep rfl rfl
      exact k4.keep rfl rfl
    · exact h.keep rfl rfl
    · exact h.keep rfl rfl
  have h2 : IrqOk p2 := by
    refine ik_ite ?_ h1
    ik_intro q1
    have k1 : IrqOk q1 := ik_ite (ik_change h1 _) h1
    exact k1.keep rfl rfl
  exact h2.keep rfl rfl

theorem ik_set_dmg_go (which data : UInt8) : ∀ (fuel i : Nat) (q : Core), IrqOk q →
    IrqOk (Palette.set_dmg.go which data fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; exact h
  | succ fuel ih =>
    intro i q h
    unfold Palette.set_dmg.go
    split
    · refine ih _ _ ?_
      split <;> exact h.keep rfl rfl
    · exact h

theorem ik_set_dmg (h : IrqOk p) (which data : UInt8) : IrqOk (Palette.set_dmg p which data) := by
  unfold Palette.set_dmg
  exact ik_set_dmg_go which data 4 0 p h

theorem ik_dmg_palette_change (h : IrqOk p) (which data : UInt8) :
    IrqOk (Palette.dmg_palette_change p which data) := by
  unfold Palette.dmg_palette_change
  ik_intro p1
  have h1 : IrqOk p1 := by
    dsimp only [p1]
    split <;> exact h.keep rfl rfl
  exact ik_set_dmg h1 _ _

theorem ik_cgb_color_change (h : IrqOk p) (bg : Bool) (index : Nat) (data : UInt8) :
    IrqOk (Palette.cgb_color_change p bg index data) := by
  unfold Palette.cgb_color_change
  dsimp only
  split <;> exact h.keep rfl rfl

theorem ik_refresh_cgb : ∀ (fuel i : Nat) (q : Core), IrqOk q →
    IrqOk (Palette.refresh_cgb fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; exact h
  | succ fuel ih =>
    intro i q h
    unfold Palette.refresh_cgb
    split
    · exact ih _ _ (h.keep rfl rfl)
    · exact h

theorem ik_refresh_palettes (h : IrqOk p) : IrqOk (Palette.refresh_palettes p) := by
  unfold Palette.refresh_palettes
  split
  · exact ik_refresh_cgb _ _ _ h
  · exact ik_set_dmg (ik_set_dmg (ik_set_dmg h _ _) _ _) _ _

theorem ik_power_on_bg : ∀ (fuel i : Nat) (q : Core), IrqOk q →
    IrqOk (Palette.power_on_bg fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; exact h
  | succ fuel ih =>
    intro i q h
    unfold Palette.power_on_bg
    split
    · exact ih _ _ (h.keep rfl rfl)
    · exact h

theorem ik_power_on_dmg : ∀ (fuel i : Nat) (q : Core), IrqOk q →
    IrqOk (Palette.power_on_dmg fuel i q) := by
  intro fuel
  induction fuel with
  | zero => intro i q h; exact h
  | succ fuel ih =>
    intro i q h
    unfold Palette.power_on_dmg
    split
    · exact ih _ _ (h.keep rfl rfl)
    · exact h

theorem ik_power_on_palettes (h : IrqOk p) : IrqOk (Palette.power_on_palettes p) := by
  unfold Palette.power_on_palettes
  ik_intro p1 p2 p3
  have h1 : IrqOk p1 := ik_power_on_bg _ _ _ h
  have h2 : IrqOk p2 := ik_power_on_dmg _ _ _ h1
  have h3 : IrqOk p3 := ik_ite (h2.keep rfl rfl) h2
  exact ik_refresh_palettes h3

/-! ## The LCD writers -/

theorem ik_stat_triggers_dmg (h : IrqOk p) (old : UInt8) (cc : UInt64) :
    IrqOk (Lcd.stat_triggers_dmg p old cc).1 := by
  unfold Lcd.stat_triggers_dmg
  ik_intro lyc_hit
  split
  · ik_intro upper m0 cond r q m1
    have hq : IrqOk q := by
      show IrqOk r.1
      exact ik_pair_ite (ik_predict (ik_update h _) _) h
    exact ik_pair_ite hq hq
  · exact h

theorem ik_schedule_all (h : IrqOk p) (cc : UInt64) (from_m0 : Bool) :
    IrqOk (Lcd.schedule_all p cc from_m0) := by
  unfold Lcd.schedule_all
  ik_intro r p1 p2 p3 p4 p5 p6 stat p7 m0_on p8
  have h1 : IrqOk p1 := IrqOk.keep (ik_predict h 167) rfl rfl
  have h2 : IrqOk p2 := ik_lyc_reschedule h1 _
  have h3 : IrqOk p3 := h2.keep rfl rfl
  have h4 : IrqOk p4 := ik_set_ev h3 _ _
  have h5 : IrqOk p5 := ik_set_ev h4 _ _
  have h6 : IrqOk p6 := ik_set_ev h5 _ _
  have h7 : IrqOk p7 := ik_set_ev h6 _ _
  have h8 : IrqOk p8 := ik_ite (ik_set_ev (ik_predict h7 166) _ _) h7
  exact ik_ite (ik_set_ev h8 _ _) h8

theorem ik_speed_change (h : IrqOk p) (cc : UInt64) : IrqOk (Lcd.speed_change p cc) := by
  unfold Lcd.speed_change
  ik_intro p1 now0 vc p2 p3 p4 p5 now p6
  have h1 : IrqOk p1 := ik_update h _
  have h2 : IrqOk p2 := h1.keep rfl rfl
  have h3 : IrqOk p3 := ik_reader_update h2 _
  have h4 : IrqOk p4 := h3.keep rfl rfl
  have h5 : IrqOk p5 := h4.keep rfl rfl
  have h6 : IrqOk p6 := ik_reset h5 _ _
  exact ik_ite (ik_schedule_all h6 _ _) h6

theorem ik_lcdstat_change (h : IrqOk p) (data : UInt8) (cc : UInt64) :
    IrqOk (Lcd.lcdstat_change p data cc) := by
  unfold Lcd.lcdstat_change
  ik_intro p1 old p2 p3 p4
  have h1 : IrqOk p1 := ik_update h _
  have h2 : IrqOk p2 := h1.keep rfl rfl
  have h3 : IrqOk p3 := ik_lyc_stat_change h2 _ _
  have h4 : IrqOk p4 := by
    refine ik_ite ?_ h3
    ik_intro q1 q2 q3 r
    have k1 : IrqOk q1 := ik_ite (ik_set_ev (ik_predict (ik_update h3 _) _) _ _) h3
    have k2 : IrqOk q2 := ik_set_ev k1 _ _
    have k3 : IrqOk q3 := ik_set_ev k2 _ _
    have kr : IrqOk r.1 := ik_pair_ite k3 (ik_stat_triggers_dmg k3 _ _)
    exact ik_ite (irqOk_flag _ 2 0 (by decide)) kr
  exact ik_ms_stat_change h4 _ _

theorem ik_write_stat (h : IrqOk p) (data : UInt8) (cc : UInt64) :
    IrqOk (Lcd.write_stat p data cc) := by
  unfold Lcd.write_stat
  ik_intro p1 mask p2
  have h1 : IrqOk p1 := ik_lcdstat_change h _ _
  have h2 : IrqOk p2 := ik_ite (irqOk_flag _ 2 0 (by decide)) h1
  exact h2.keep rfl rfl

theorem ik_lyc_change (h : IrqOk p) (data : UInt8) (cc : UInt64) :
    IrqOk (Lcd.lyc_change p data cc) := by
  unfold Lcd.lyc_change
  ik_intro old
  refine ik_ite h ?_
  ik_intro p1 p2 p3
  have h1 : IrqOk p1 := ik_update h _
  have h2 : IrqOk p2 := ik_lyc_lyc_change h1 _ _
  have h3 : IrqOk p3 := ik_ms_lyc_change h2 _ _
  refine ik_ite ?_ h3
  ik_intro q
  have k : IrqOk q := ik_set_ev h3 _ _
  exact ik_ite (ik_ite (ik_set_ev k _ _) (irqOk_flag _ 2 0 (by decide))) k

theorem ik_wy_change (h : IrqOk p) (v : UInt8) (cc : UInt64) : IrqOk (Lcd.wy_change p v cc) := by
  unfold Lcd.wy_change
  ik_intro p1
  have h1 : IrqOk p1 := IrqOk.keep (ik_update h (cc + 1 + Lcd.cgbu p)) rfl rfl
  refine ik_ite (ik_set_ev h1 _ _) ?_
  ik_intro p2
  have h2 : IrqOk p2 := ik_update h1 _
  exact ik_mode3 (ik_wy2 h2)

theorem ik_oam_change (h : IrqOk p) (cc : UInt64) : IrqOk (Lcd.oam_change p cc) := by
  unfold Lcd.oam_change
  refine ik_ite ?_ h
  ik_intro p1
  have h1 : IrqOk p1 := ik_change (ik_update h _) _
  exact ik_set_ev h1 _ _

theorem ik_lcdc_change (h : IrqOk p) (data : UInt8) (cc : UInt64) :
    IrqOk (Lcd.lcdc_change p data cc) := by
  unfold Lcd.lcdc_change
  ik_intro old
  refine ik_ite ?_ (ik_ite (ik_ite ?_ ?_) (ik_set_lcdc (ik_update h _) _ _))
  · ik_intro q
    have k : IrqOk q := ik_set_lcdc (ik_update h _) _ _
    refine ik_ite ?_ (k.keep rfl rfl)
    ik_intro q1 q2 hdma q3
    have k1 : IrqOk q1 := ik_lyc_lcd_reset k
    have k2 : IrqOk q2 := k1.keep rfl rfl
    have k3 : IrqOk q3 := k2.keep rfl rfl
    exact ik_schedule_all k3 _ _
  · ik_intro q1 q2 q3 q4 q5
    have k1 : IrqOk q1 := ik_update h _
    have k2 : IrqOk q2 := ik_set_lcdc k1 _ _
    have k3 : IrqOk q3 := ik_update k2 _
    have k4 : IrqOk q4 := ik_set_lcdc k3 _ _
    have k5 : IrqOk q5 := ik_ite (ik_set_ev k4 _ _) k4
    exact ik_ite (ik_mode3 k5) k5
  · ik_intro q1 q2 q3
    have k1 : IrqOk q1 := ik_update h _
    have k2 : IrqOk q2 := ik_set_lcdc k1 _ _
    have k3 : IrqOk q3 := by
      refine ik_ite ?_ k2
      ik_intro q4
      have k4 : IrqOk q4 := ik_set_lcdc (ik_update k2 _) _ _
      exact ik_set_ev k4 _ _
    exact ik_ite (ik_mode3 k3) k3

theorem ik_write_lcdc (h : IrqOk p) (data : UInt8) (cc : UInt64) :
    IrqOk (Lcd.write_lcdc p data cc) := by
  unfold Lcd.write_lcdc
  refine ik_ite h ?_
  ik_intro q
  have k : IrqOk q := by
    refine ik_ite ?_ (ik_lcdc_change h _ _)
    ik_intro r q1 stat hdma_was q2 q3
    have k1 : IrqOk q1 := ik_pair_ite h (ik_get_stat h _ _)
    have k2 : IrqOk q2 := ik_lcdc_change k1 _ _
    have k3 : IrqOk q3 := k2.keep rfl rfl
    refine ik_ite (ik_ite (irqOk_flag _ 2 0 (by decide)) k3) ?_
    ik_intro q4 frame q5
    have k4 : IrqOk q4 := k3.keep rfl rfl
    have k5 : IrqOk q5 := k4.keep rfl rfl
    exact ik_ite (k5.keep rfl rfl) k5
  exact k.keep rfl rfl

theorem ik_write_dmg_palette (h : IrqOk p) (which v : UInt8) (cc : UInt64) :
    IrqOk (Lcd.write_dmg_palette p which v cc) := by
  unfold Lcd.write_dmg_palette
  ik_intro q
  have k : IrqOk q := ik_ite (ik_dmg_palette_change (ik_update h _) _ _) h
  split <;> exact k.keep rfl rfl

theorem ik_write_color (h : IrqOk p) (bg : Bool) (v : UInt8) (cc : UInt64) :
    IrqOk (Lcd.write_color p bg v cc) := by
  unfold Lcd.write_color
  refine ik_ite h ?_
  ik_intro reg index current q step next
  have k : IrqOk q := by
    refine ik_ite ?_ h
    ik_intro r
    have kr : IrqOk r.1 := ik_cgbp_accessible h _
    exact ik_ite (ik_cgb_color_change (ik_update kr _) _ _ _) kr
  exact ik_ite (k.keep rfl rfl) (k.keep rfl rfl)

-- `write_reg`: the 18-way match, one literal at a time (as `ik_read_reg`).
attribute [local irreducible] Lcd.write_lcdc Lcd.write_stat Lcd.scy_change Lcd.scx_change
  Lcd.lyc_change Lcd.write_dmg_palette Lcd.wy_change Lcd.wx_change Lcd.write_color in
open Lcd in
theorem ik_write_reg (h : IrqOk p) (addr : UInt16) (v : UInt8) (cc : UInt64) :
    IrqOk (Lcd.write_reg p addr v cc) := by
  by_cases e0 : addr = 0xFF40
  · subst e0
    have hh : Lcd.write_reg p 0xFF40 v cc = write_lcdc p v cc := rfl
    rw [hh]; exact ik_write_lcdc h _ _
  by_cases e1 : addr = 0xFF41
  · subst e1
    have hh : Lcd.write_reg p 0xFF41 v cc = write_stat p v cc := rfl
    rw [hh]; exact ik_write_stat h _ _
  by_cases e2 : addr = 0xFF42
  · subst e2
    have hh : Lcd.write_reg p 0xFF42 v cc = { scy_change p v cc with io_scy := v } := rfl
    rw [hh]; exact IrqOk.keep (ik_scy_change h v cc) rfl rfl
  by_cases e3 : addr = 0xFF43
  · subst e3
    have hh : Lcd.write_reg p 0xFF43 v cc = { scx_change p v cc with io_scx := v } := rfl
    rw [hh]; exact IrqOk.keep (ik_scx_change h v cc) rfl rfl
  by_cases e5 : addr = 0xFF45
  · subst e5
    have hh : Lcd.write_reg p 0xFF45 v cc = { lyc_change p v cc with io_lyc := v } := rfl
    rw [hh]; exact IrqOk.keep (ik_lyc_change h v cc) rfl rfl
  by_cases e6 : addr = 0xFF46
  · subst e6
    have hh : Lcd.write_reg p 0xFF46 v cc = { p with io_dma := v } := rfl
    rw [hh]; exact h.keep rfl rfl
  by_cases e7 : addr = 0xFF47
  · subst e7
    have hh : Lcd.write_reg p 0xFF47 v cc = write_dmg_palette p 0 v cc := rfl
    rw [hh]; exact ik_write_dmg_palette h _ _ _
  by_cases e8 : addr = 0xFF48
  · subst e8
    have hh : Lcd.write_reg p 0xFF48 v cc = write_dmg_palette p 1 v cc := rfl
    rw [hh]; exact ik_write_dmg_palette h _ _ _
  by_cases e9 : addr = 0xFF49
  · subst e9
    have hh : Lcd.write_reg p 0xFF49 v cc = write_dmg_palette p 2 v cc := rfl
    rw [hh]; exact ik_write_dmg_palette h _ _ _
  by_cases e10 : addr = 0xFF4A
  · subst e10
    have hh : Lcd.write_reg p 0xFF4A v cc = { wy_change p v cc with io_wy := v } := rfl
    rw [hh]; exact IrqOk.keep (ik_wy_change h v cc) rfl rfl
  by_cases e11 : addr = 0xFF4B
  · subst e11
    have hh : Lcd.write_reg p 0xFF4B v cc = { wx_change p v cc with io_wx := v } := rfl
    rw [hh]; exact IrqOk.keep (ik_wx_change h v cc) rfl rfl
  by_cases e12 : addr = 0xFF4F
  · subst e12
    have hh : Lcd.write_reg p 0xFF4F v cc =
        (if p.cgb && !p.cgb_dmg then { p with vram_bank := v &&& 1, io_vbk := 0xFE ||| v } else p) := rfl
    rw [hh]; exact ik_ite (h.keep rfl rfl) h
  by_cases e13 : addr = 0xFF68
  · subst e13
    have hh : Lcd.write_reg p 0xFF68 v cc =
        (if p.cgb then { p with io_bcps := v ||| 0x40 } else p) := rfl
    rw [hh]; exact ik_ite (h.keep rfl rfl) h
  by_cases e14 : addr = 0xFF6A
  · subst e14
    have hh : Lcd.write_reg p 0xFF6A v cc =
        (if p.cgb then { p with io_ocps := v ||| 0x40 } else p) := rfl
    rw [hh]; exact ik_ite (h.keep rfl rfl) h
  by_cases e15 : addr = 0xFF69
  · subst e15
    have hh : Lcd.write_reg p 0xFF69 v cc = write_color p true v cc := rfl
    rw [hh]; exact ik_write_color h _ _ _
  by_cases e16 : addr = 0xFF6B
  · subst e16
    have hh : Lcd.write_reg p 0xFF6B v cc = write_color p false v cc := rfl
    rw [hh]; exact ik_write_color h _ _ _
  by_cases e17 : addr = 0xFF6C
  · subst e17
    have hh : Lcd.write_reg p 0xFF6C v cc =
        (if p.cgb then { p with io_opri := v ||| 0xFE } else p) := rfl
    rw [hh]; exact ik_ite (h.keep rfl rfl) h
  unfold Lcd.write_reg Lcd.write_reg.match_1
  rw [dif_neg e0, dif_neg e1, dif_neg e2, dif_neg e3, dif_neg e5, dif_neg e6,
    dif_neg e7, dif_neg e8, dif_neg e9, dif_neg e10, dif_neg e11, dif_neg e12,
    dif_neg e13, dif_neg e14, dif_neg e15, dif_neg e16, dif_neg e17]
  exact h

theorem ik_cpu_write (h : IrqOk p) (addr : UInt16) (v : UInt8) : IrqOk (Lcd.cpu_write p addr v) := by
  unfold Lcd.cpu_write
  ik_intro cc
  refine ik_ite ?_ (ik_ite ?_ (ik_write_reg h _ _ _))
  · ik_intro r
    have kr : IrqOk r.1 := ik_vram_writable h _
    refine ik_ite ?_ kr
    ik_intro q
    have k : IrqOk q := ik_update kr _
    exact k.keep rfl rfl
  · ik_intro a r
    have kr : IrqOk r.1 := ik_oam_writable h _
    refine ik_ite ?_ kr
    ik_intro q
    have k : IrqOk q := ik_oam_change kr _
    exact ik_ite (k.keep rfl rfl) (k.keep rfl rfl)

theorem ik_position_state (h : IrqOk p) (vc : UInt64) : IrqOk (Lcd.position_state p vc) := by
  unfold Lcd.position_state
  ik_intro m3s lc
  refine ik_ite ?_ (h.keep rfl rfl)
  ik_intro pos at_ st q
  have k : IrqOk q := h.keep rfl rfl
  exact ik_ite (k.keep rfl rfl) k

theorem ik_lcd_post_boot (h : IrqOk p) (compat : Bool) (vc : UInt64) :
    IrqOk (Lcd.post_boot p compat vc) := by
  unfold Lcd.post_boot
  ik_intro cc p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 now r p12 p13 p14 p15 p16 p17 p18 stat p19 p20
  have h1 : IrqOk p1 := h.keep rfl rfl
  have h2 : IrqOk p2 := ik_ite (ik_dmg_palette_change h1 _ _) h1
  have h3 : IrqOk p3 := ik_ite (h2.keep rfl rfl) h2
  have h4 : IrqOk p4 := h3.keep rfl rfl
  have h5 : IrqOk p5 := ik_reset h4 _ _
  have h6 : IrqOk p6 := h5.keep rfl rfl
  have h7 : IrqOk p7 := ik_change h6 _
  have h8 : IrqOk p8 := ik_map_sprites h7
  have h9 : IrqOk p9 := h8.keep rfl rfl
  have h10 : IrqOk p10 := ik_position_state h9 _
  have h11 : IrqOk p11 := h10.keep rfl rfl
  have h12 : IrqOk p12 := IrqOk.keep (ik_predict h11 167) rfl rfl
  have h13 : IrqOk p13 := ik_lyc_reschedule h12 _
  have h14 : IrqOk p14 := h13.keep rfl rfl
  have h15 : IrqOk p15 := h14.keep rfl rfl
  have h16 : IrqOk p16 := ik_set_ev h15 _ _
  have h17 : IrqOk p17 := ik_set_ev h16 _ _
  have h18 : IrqOk p18 := ik_set_ev h17 _ _
  have h19 : IrqOk p19 := ik_set_ev h18 _ _
  have h20 : IrqOk p20 := ik_ite (ik_set_ev h19 _ _) h19
  exact ik_refresh_palettes h20

end W

/-! ## The `Ppu` operations -/

section P

attribute [local irreducible] Lcd.update Lcd.cpu_write Lcd.speed_change Lcd.enable_hdma
  Lcd.post_boot Palette.power_on_palettes Sprites.oam_change_source Sprites.schedule Ppu.refresh_ev_next Ppu.power_on
  Fifo.follow Fifo.Queue.cpu_write Fifo.load_registers

theorem ik_set_oam_dma (p : Ppu) (a : Bool) (h : IrqOk p.toCore) :
    IrqOk (Ppu.set_oam_dma p a).toCore := by
  unfold Ppu.set_oam_dma
  ik_intro f cc c
  show IrqOk c
  refine ik_ite h ?_
  ik_intro c1 c2 c3
  have h1 : IrqOk c1 := ik_update h _
  have h2 : IrqOk c2 := ik_oam_change_source h1 _ _
  have h3 : IrqOk c3 := ik_ite (ik_set_ev h2 _ _) h2
  exact ik_refresh_ev_next h3

theorem ik_set_double_speed (p : Ppu) (on : Bool) (h : IrqOk p.toCore) :
    IrqOk (Ppu.set_double_speed p on).toCore := by
  unfold Ppu.set_double_speed
  split
  · exact h
  · exact ik_refresh_ev_next (ik_speed_change h _)

theorem ik_write (p : Ppu) (a : UInt16) (v : UInt8) (h : IrqOk p.toCore) :
    IrqOk (Ppu.write p a v).toCore := by
  have e : (Ppu.write p a v).toCore = Ppu.refresh_ev_next (Lcd.cpu_write p.toCore a v) := by
    unfold Ppu.write
    dsimp only
    split <;> rfl
  rw [e]
  exact ik_refresh_ev_next (ik_cpu_write h a v)

theorem ik_enable_hdma_ppu (p : Ppu) (h : IrqOk p.toCore) : IrqOk (Ppu.enable_hdma p).toCore := by
  unfold Ppu.enable_hdma
  exact ik_refresh_ev_next (ik_enable_hdma h)

theorem ik_power_on (cgb : Bool) : IrqOk (Ppu.power_on cgb).toCore := by
  unfold Ppu.power_on Ppu.with_chip
  exact ik_power_on_palettes (fun _ => rfl)

theorem ik_ppu_post_boot (cgb compat : Bool) (ly : UInt8) (dot : UInt16) :
    IrqOk (Ppu.post_boot cgb compat ly dot).toCore := by
  unfold Ppu.post_boot
  exact ik_refresh_ev_next (ik_lcd_post_boot (ik_power_on cgb) _ _)

end P

end Ratboy.Ppu.GoodIrq
