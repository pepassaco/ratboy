/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.QuickObs
import RatboyModel.Ppu.EvLcd
import RatboyModel.Ppu.Ppu
/-! `r717_pixels` and `ds` are not written by the timing core (`ds` only by `speed_change`);
`ly_time`, `ev_ly`, `lcdc` are kept by the functions that do not catch up. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Ratboy.Ppu

open Lean Meta Elab Command in
/-- `r717_keep f`: `f` leaves `r717_pixels`, by unfolding and the lemmas before. -/
elab "r717_keep " f:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload f
  let (binders, stmt) ← liftTermElabM do
    let info ← getConstInfo name
    forallTelescopeReducing info.type fun xs ret => do
      let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut args : Array Term := #[]
      let mut core : Option Term := none
      let mut i := 0
      for x in xs do
        let d ← x.fvarId!.getDecl
        let nm := mkIdent (Name.mkSimple s!"a{i}")
        i := i + 1
        let ty ← PrettyPrinter.delab d.type
        binders := binders.push (← `(bracketedBinder| ($nm : $ty)))
        args := args.push nm
        if d.type.isConstOf ``Core && core.isNone then core := some nm
      let some c := core | throwError "r717_keep: no state argument"
      let fid := mkIdent name
      let call ← `(@$fid $args*)
      let lhs ← if ret.isConstOf ``Core then `(($call).r717_pixels)
        else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(($call).1.r717_pixels)
        else throwError "r717_keep: unsupported result"
      return (binders, ← `($lhs = Core.r717_pixels $c))
  let thm := mkIdent (`_root_ ++ name.appendAfter "_r717")
  let fid := mkIdent name
  elabCommand (← `(command| @[simp] theorem $thm $binders* : $stmt := by
    unfold $fid:ident
    all_goals (repeat' split)
    all_goals (first | (simp [apply_ite Prod.fst, apply_ite Core.r717_pixels]; done) | (simp [*, apply_ite Prod.fst, apply_ite Core.r717_pixels]; done) | rfl)))

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

@[simp] theorem refresh_ev_next_r717 (p : Core) : (Ppu.refresh_ev_next p).r717_pixels = p.r717_pixels := by
  simp only [Ppu.refresh_ev_next]

@[simp] theorem Render.update_r717 (p : Core) (cc : UInt64) : (Render.update p cc).r717_pixels = p.r717_pixels :=
  congrArg LcdView.r717_pixels (Render.update_lcdView p cc)

@[simp] theorem set_byte_r717 (p : Core) (i : Nat) (v : UInt8) : (OamBug.set_byte p i v).r717_pixels = p.r717_pixels := by
  unfold OamBug.set_byte
  repeat' split
  all_goals rfl

@[simp] theorem Palette.set_dmg_go_r717 (which data : UInt8) (n i : Nat) (p : Core) :
    (Palette.set_dmg.go which data n i p).r717_pixels = p.r717_pixels := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.set_dmg.go
    split
    · rw [ih]; split <;> rfl
    · rfl

@[simp] theorem Palette.set_dmg_r717 (p : Core) (which data : UInt8) :
    (Palette.set_dmg p which data).r717_pixels = p.r717_pixels := Palette.set_dmg_go_r717 _ _ _ _ _

@[simp] theorem Palette.refresh_cgb_r717 (n i : Nat) (p : Core) : (Palette.refresh_cgb n i p).r717_pixels = p.r717_pixels := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.refresh_cgb
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_bg_r717 (n i : Nat) (p : Core) : (Palette.power_on_bg n i p).r717_pixels = p.r717_pixels := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_bg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_dmg_r717 (n i : Nat) (p : Core) : (Palette.power_on_dmg n i p).r717_pixels = p.r717_pixels := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_dmg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_bg_r717 (n i : Nat) (p : Core) : (Palette.copy_bg n i p).r717_pixels = p.r717_pixels := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_bg
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_obj_r717 (n i : Nat) (p : Core) : (Palette.copy_obj n i p).r717_pixels = p.r717_pixels := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_obj
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem OamBug.write_corruption_go_r717 (row n i : Nat) (p : Core) :
    (OamBug.write_corruption_go row n i p).r717_pixels = p.r717_pixels := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.write_corruption_go
    rw [ih, set_byte_r717]

@[simp] theorem OamBug.copy_row_go_r717 (a b n i : Nat) (p : Core) :
    (OamBug.copy_row_go a b n i p).r717_pixels = p.r717_pixels := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.copy_row_go
    rw [ih, set_byte_r717]

@[simp] theorem OamBug.edge_read_go_r717 (a n i : Nat) (p : Core) :
    (OamBug.edge_read_go a n i p).r717_pixels = p.r717_pixels := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.edge_read_go
    rw [ih, set_byte_r717]

@[simp] theorem Sprites.copy_scanned_loop_r717 (n : Nat) (pos : UInt32) (p : Core) : (Sprites.copy_scanned_loop n pos p).r717_pixels = p.r717_pixels := by
  induction n generalizing pos p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.copy_scanned_loop
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.map_lines_r717 (n i ly e : Nat) (p : Core) : (Sprites.map_lines n i ly e p).r717_pixels = p.r717_pixels := by
  induction n generalizing ly p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_lines
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.map_entries_r717 (n i : Nat) (p : Core) : (Sprites.map_entries n i p).r717_pixels = p.r717_pixels := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_entries
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih, Sprites.map_lines_r717]; done))

@[simp] theorem Sprites.sort_shift_loop_r717 (ly : Nat) (ex : UInt8) (n b : Nat) (p : Core) : (Sprites.sort_shift ly ex n b p).1.r717_pixels = p.r717_pixels := by
  induction n generalizing b p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.sort_shift
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.sort_loop_r717 (ly m n a : Nat) (p : Core) : (Sprites.sort_loop ly m n a p).r717_pixels = p.r717_pixels := by
  induction n generalizing a p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.sort_loop
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih]; exact Sprites.sort_shift_loop_r717 _ _ _ _ _))

r717_keep Lycnt.reset
r717_keep Lycnt.ly_event
r717_keep Palette.refresh_palettes
r717_keep Palette.power_on_palettes
r717_keep Palette.copy_cgb_palettes_to_dmg
r717_keep Palette.dmg_palette_change
r717_keep Palette.cgb_color_change
r717_keep Sprites.copy_scanned
r717_keep Sprites.reader_update
r717_keep Sprites.change
r717_keep Sprites.oam_change_source
r717_keep Sprites.enable_display
r717_keep Sprites.map_sprites
r717_keep Sprites.sort_shift
r717_keep Sprites.ensure_sorted
r717_keep Sprites.do_event
r717_keep Predict.tile_sprites

theorem Predict.mutual_r717 (n : Nat) :
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), (Predict.tile n p pos tx c).1.r717_pixels = p.r717_pixels) ∧
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), (Predict.win n p pos tx c).1.r717_pixels = p.r717_pixels) ∧
    (∀ (p : Core) (w : UInt8) (tx : Int32), (Predict.next_line n p w tx).1.r717_pixels = p.r717_pixels) ∧
    (∀ (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32), (Predict.m3_start_f1 n p a b c d e f).1.r717_pixels = p.r717_pixels) ∧
    (∀ (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32), (Predict.m3_start_f0 n p a b c d e).1.r717_pixels = p.r717_pixels) ∧
    (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), (Predict.m2_ly0 n p a b c).1.r717_pixels = p.r717_pixels) ∧
    (∀ (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32), (Predict.m2_lynon0_f1 n p a b c d).1.r717_pixels = p.r717_pixels) ∧
    (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), (Predict.m2_lynon0_f0 n p a b c).1.r717_pixels = p.r717_pixels) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros
    · unfold Predict.tile
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_r717, Sprites.ensure_sorted_r717]; done))
    · unfold Predict.win
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_r717, Sprites.ensure_sorted_r717]; done))
    · unfold Predict.next_line
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_r717, Sprites.ensure_sorted_r717]; done))
    · unfold Predict.m3_start_f1
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_r717, Sprites.ensure_sorted_r717]; done))
    · unfold Predict.m3_start_f0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_r717, Sprites.ensure_sorted_r717]; done))
    · unfold Predict.m2_ly0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_r717, Sprites.ensure_sorted_r717]; done))
    · unfold Predict.m2_lynon0_f1
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_r717, Sprites.ensure_sorted_r717]; done))
    · unfold Predict.m2_lynon0_f0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_r717, Sprites.ensure_sorted_r717]; done))

@[simp] theorem Predict.tile_r717 (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : (Predict.tile n p pos tx c).1.r717_pixels = p.r717_pixels :=
  (Predict.mutual_r717 n).1 p pos tx c

@[simp] theorem Predict.win_r717 (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : (Predict.win n p pos tx c).1.r717_pixels = p.r717_pixels :=
  (Predict.mutual_r717 n).2.1 p pos tx c

@[simp] theorem Predict.next_line_r717 (n : Nat) (p : Core) (w : UInt8) (tx : Int32) : (Predict.next_line n p w tx).1.r717_pixels = p.r717_pixels :=
  (Predict.mutual_r717 n).2.2.1 p w tx

@[simp] theorem Predict.m3_start_f1_r717 (n : Nat) (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32) : (Predict.m3_start_f1 n p a b c d e f).1.r717_pixels = p.r717_pixels :=
  (Predict.mutual_r717 n).2.2.2.1 p a b c d e f

@[simp] theorem Predict.m3_start_f0_r717 (n : Nat) (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32) : (Predict.m3_start_f0 n p a b c d e).1.r717_pixels = p.r717_pixels :=
  (Predict.mutual_r717 n).2.2.2.2.1 p a b c d e

@[simp] theorem Predict.m2_ly0_r717 (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : (Predict.m2_ly0 n p a b c).1.r717_pixels = p.r717_pixels :=
  (Predict.mutual_r717 n).2.2.2.2.2.1 p a b c

@[simp] theorem Predict.m2_lynon0_f1_r717 (n : Nat) (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32) : (Predict.m2_lynon0_f1 n p a b c d).1.r717_pixels = p.r717_pixels :=
  (Predict.mutual_r717 n).2.2.2.2.2.2.1 p a b c d

@[simp] theorem Predict.m2_lynon0_f0_r717 (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : (Predict.m2_lynon0_f0 n p a b c).1.r717_pixels = p.r717_pixels :=
  (Predict.mutual_r717 n).2.2.2.2.2.2.2 p a b c

r717_keep Predict.tile_cur
r717_keep Predict.win_cur
r717_keep Predict.load
r717_keep Predict.from_state
r717_keep Predict.predicted_next_xpos_time
r717_keep Irqs.lyc_reg_change
r717_keep Irqs.lyc_stat_change
r717_keep Irqs.lyc_lyc_change
r717_keep Irqs.lyc_do_event
r717_keep Irqs.lyc_reschedule
r717_keep Irqs.lyc_lcd_reset
r717_keep Irqs.ms_lyc_change
r717_keep Irqs.ms_stat_change
r717_keep Irqs.ms_do_m0
r717_keep Irqs.ms_do_m1
r717_keep Irqs.ms_do_m2
r717_keep Lcd.set_ev
r717_keep Lcd.flag_irq
r717_keep Lcd.flag_hdma_video
r717_keep Lcd.mode3_cycles_change
r717_keep Lcd.mode2_irq_event
r717_keep Lcd.mem_event

theorem Lcd.update_loop_r717 (fuel : Nat) (p : Core) (cc : UInt64) :
    (Lcd.update_loop fuel p cc).r717_pixels = p.r717_pixels := by
  induction fuel generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Lcd.update_loop]
    repeat' split
    all_goals first
      | (rw [ih]; simp; done)
      | rfl

attribute [simp] Lcd.update_loop_r717

@[simp] theorem Lcd.update_r717 (p : Core) (cc : UInt64) : (Lcd.update p cc).r717_pixels = p.r717_pixels := by
  unfold Lcd.update
  split
  · rfl
  · simp

r717_keep Lcd.m0_time_of_current_line
r717_keep Lcd.is_hdma_period
r717_keep Lcd.enable_hdma
r717_keep Lcd.schedule_all
r717_keep Lcd.speed_change
r717_keep Lcd.stat_triggers_dmg
r717_keep Lcd.lcdstat_change
r717_keep Lcd.write_stat
r717_keep Lcd.lyc_change
@[simp] theorem Lcd.get_stat_r717 (p : Core) (lyc : UInt8) (cc : UInt64) : (Lcd.get_stat p lyc cc).1.r717_pixels = p.r717_pixels := by
  have r : ∀ (c : Bool) (q : Core), (if c then Lcd.m0_time_of_current_line q cc else (q, 0)).1.r717_pixels = q.r717_pixels := by
    intro c q
    cases c
    · rfl
    · exact Lcd.m0_time_of_current_line_r717 q cc
  unfold Lcd.get_stat
  cases (p.lcdc &&& 0x80 == 0)
  · exact (r _ _).trans (Lcd.update_r717 p cc)
  · rfl
r717_keep Lcd.get_ly_reg
r717_keep Lcd.vram_readable
r717_keep Lcd.vram_writable
r717_keep Lcd.cgbp_accessible
r717_keep Lcd.oam_readable
r717_keep Lcd.oam_writable
r717_keep Lcd.scx_change
r717_keep Lcd.scy_change
r717_keep Lcd.wx_change
r717_keep Lcd.wy_change
r717_keep Lcd.oam_change
r717_keep Render.set_lcdc
r717_keep Lcd.lcdc_change
r717_keep Lcd.write_lcdc
r717_keep Lcd.read_color
theorem r717_dite {c : Prop} [Decidable c] {t : c → Core} {e : ¬c → Core} {x : Bool}
    (h1 : ∀ h, (t h).r717_pixels = x) (h2 : ∀ h, (e h).r717_pixels = x) : (dite c t e).r717_pixels = x := by
  split
  · exact h1 _
  · exact h2 _

theorem r717_dite1 {β : Type} {c : Prop} [Decidable c] {t : c → Core × β} {e : ¬c → Core × β} {x : Bool}
    (h1 : ∀ h, (t h).1.r717_pixels = x) (h2 : ∀ h, (e h).1.r717_pixels = x) : (dite c t e).1.r717_pixels = x := by
  split
  · exact h1 _
  · exact h2 _

theorem Lcd.read_reg_r717 (p : Core) (addr : UInt16) (cc : UInt64) : (Lcd.read_reg p addr cc).1.r717_pixels = p.r717_pixels := by
  unfold Lcd.read_reg Lcd.read_reg.match_1
  repeat' refine r717_dite1 (fun h => ?_) (fun _ => ?_)
  · (try subst h); rfl
  · (try subst h); exact Lcd.get_stat_r717 p p.io_lyc cc
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); exact Lcd.get_ly_reg_r717 p cc
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); exact Lcd.read_color_r717 p true cc
  · (try subst h); exact Lcd.read_color_r717 p false cc
  · (try subst h); rfl
  · (try subst h); rfl
attribute [simp] Lcd.read_reg_r717
r717_keep Lcd.cpu_read
r717_keep Lcd.write_dmg_palette
r717_keep Lcd.write_color
theorem Lcd.write_reg_r717 (p : Core) (addr : UInt16) (v : UInt8) (cc : UInt64) :
    (Lcd.write_reg p addr v cc).r717_pixels = p.r717_pixels := by
  unfold Lcd.write_reg Lcd.write_reg.match_1
  repeat' refine r717_dite (fun h => ?_) (fun _ => ?_)
  · subst h; exact Lcd.write_lcdc_r717 p v cc
  · subst h; exact Lcd.write_stat_r717 p v cc
  · subst h; exact Lcd.scy_change_r717 p v cc
  · subst h; exact Lcd.scx_change_r717 p v cc
  · subst h; exact Lcd.lyc_change_r717 p v cc
  · subst h; rfl
  · subst h; exact Lcd.write_dmg_palette_r717 p 0 v cc
  · subst h; exact Lcd.write_dmg_palette_r717 p 1 v cc
  · subst h; exact Lcd.write_dmg_palette_r717 p 2 v cc
  · subst h; exact Lcd.wy_change_r717 p v cc
  · subst h; exact Lcd.wx_change_r717 p v cc
  · subst h; show Core.r717_pixels (if p.cgb && !p.cgb_dmg then { p with vram_bank := v &&& 1, io_vbk := 0xFE ||| v } else p) = p.r717_pixels; split <;> rfl
  · subst h; show Core.r717_pixels (if p.cgb then { p with io_bcps := v ||| 0x40 } else p) = p.r717_pixels; split <;> rfl
  · subst h; show Core.r717_pixels (if p.cgb then { p with io_ocps := v ||| 0x40 } else p) = p.r717_pixels; split <;> rfl
  · subst h; exact Lcd.write_color_r717 p true v cc
  · subst h; exact Lcd.write_color_r717 p false v cc
  · subst h; show Core.r717_pixels (if p.cgb then { p with io_opri := v ||| 0xFE } else p) = p.r717_pixels; split <;> rfl
  · rfl
attribute [simp] Lcd.write_reg_r717
r717_keep Lcd.cpu_write
r717_keep OamBug.set_word
r717_keep OamBug.copy_row
r717_keep OamBug.write_corruption
r717_keep OamBug.secondary
r717_keep OamBug.tertiary
r717_keep OamBug.quaternary
r717_keep OamBug.read_corruption
r717_keep OamBug.edge_read_last
r717_keep OamBug.edge_read
r717_keep OamBug.trigger
@[simp] theorem OamBug.dmg_edge_write_go1_r717 (ai n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go1 ai n i p).r717_pixels = p.r717_pixels := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go1
    dsimp only
    rw [ih]

@[simp] theorem OamBug.dmg_edge_write_go2_r717 (b n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go2 b n i p).r717_pixels = p.r717_pixels := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go2
    rw [ih]

r717_keep OamBug.dmg_edge_write



open Lean Meta Elab Command in
/-- `ds_keep f`: `f` leaves `ds`, by unfolding and the lemmas before. -/
elab "ds_keep " f:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload f
  let (binders, stmt) ← liftTermElabM do
    let info ← getConstInfo name
    forallTelescopeReducing info.type fun xs ret => do
      let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut args : Array Term := #[]
      let mut core : Option Term := none
      let mut i := 0
      for x in xs do
        let d ← x.fvarId!.getDecl
        let nm := mkIdent (Name.mkSimple s!"a{i}")
        i := i + 1
        let ty ← PrettyPrinter.delab d.type
        binders := binders.push (← `(bracketedBinder| ($nm : $ty)))
        args := args.push nm
        if d.type.isConstOf ``Core && core.isNone then core := some nm
      let some c := core | throwError "ds_keep: no state argument"
      let fid := mkIdent name
      let call ← `(@$fid $args*)
      let lhs ← if ret.isConstOf ``Core then `(($call).ds)
        else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(($call).1.ds)
        else throwError "ds_keep: unsupported result"
      return (binders, ← `($lhs = Core.ds $c))
  let thm := mkIdent (`_root_ ++ name.appendAfter "_ds")
  let fid := mkIdent name
  elabCommand (← `(command| @[simp] theorem $thm $binders* : $stmt := by
    unfold $fid:ident
    all_goals (repeat' split)
    all_goals (first | (simp [apply_ite Prod.fst, apply_ite Core.ds]; done) | (simp [*, apply_ite Prod.fst, apply_ite Core.ds]; done) | rfl)))

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

@[simp] theorem refresh_ev_next_ds (p : Core) : (Ppu.refresh_ev_next p).ds = p.ds := by
  simp only [Ppu.refresh_ev_next]

@[simp] theorem Render.update_ds (p : Core) (cc : UInt64) : (Render.update p cc).ds = p.ds :=
  congrArg LcdView.ds (Render.update_lcdView p cc)

@[simp] theorem set_byte_ds (p : Core) (i : Nat) (v : UInt8) : (OamBug.set_byte p i v).ds = p.ds := by
  unfold OamBug.set_byte
  repeat' split
  all_goals rfl

@[simp] theorem Palette.set_dmg_go_ds (which data : UInt8) (n i : Nat) (p : Core) :
    (Palette.set_dmg.go which data n i p).ds = p.ds := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.set_dmg.go
    split
    · rw [ih]; split <;> rfl
    · rfl

@[simp] theorem Palette.set_dmg_ds (p : Core) (which data : UInt8) :
    (Palette.set_dmg p which data).ds = p.ds := Palette.set_dmg_go_ds _ _ _ _ _

@[simp] theorem Palette.refresh_cgb_ds (n i : Nat) (p : Core) : (Palette.refresh_cgb n i p).ds = p.ds := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.refresh_cgb
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_bg_ds (n i : Nat) (p : Core) : (Palette.power_on_bg n i p).ds = p.ds := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_bg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_dmg_ds (n i : Nat) (p : Core) : (Palette.power_on_dmg n i p).ds = p.ds := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_dmg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_bg_ds (n i : Nat) (p : Core) : (Palette.copy_bg n i p).ds = p.ds := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_bg
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_obj_ds (n i : Nat) (p : Core) : (Palette.copy_obj n i p).ds = p.ds := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_obj
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem OamBug.write_corruption_go_ds (row n i : Nat) (p : Core) :
    (OamBug.write_corruption_go row n i p).ds = p.ds := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.write_corruption_go
    rw [ih, set_byte_ds]

@[simp] theorem OamBug.copy_row_go_ds (a b n i : Nat) (p : Core) :
    (OamBug.copy_row_go a b n i p).ds = p.ds := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.copy_row_go
    rw [ih, set_byte_ds]

@[simp] theorem OamBug.edge_read_go_ds (a n i : Nat) (p : Core) :
    (OamBug.edge_read_go a n i p).ds = p.ds := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.edge_read_go
    rw [ih, set_byte_ds]

@[simp] theorem Sprites.copy_scanned_loop_ds (n : Nat) (pos : UInt32) (p : Core) : (Sprites.copy_scanned_loop n pos p).ds = p.ds := by
  induction n generalizing pos p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.copy_scanned_loop
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.map_lines_ds (n i ly e : Nat) (p : Core) : (Sprites.map_lines n i ly e p).ds = p.ds := by
  induction n generalizing ly p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_lines
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.map_entries_ds (n i : Nat) (p : Core) : (Sprites.map_entries n i p).ds = p.ds := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_entries
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih, Sprites.map_lines_ds]; done))

@[simp] theorem Sprites.sort_shift_loop_ds (ly : Nat) (ex : UInt8) (n b : Nat) (p : Core) : (Sprites.sort_shift ly ex n b p).1.ds = p.ds := by
  induction n generalizing b p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.sort_shift
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.sort_loop_ds (ly m n a : Nat) (p : Core) : (Sprites.sort_loop ly m n a p).ds = p.ds := by
  induction n generalizing a p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.sort_loop
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih]; exact Sprites.sort_shift_loop_ds _ _ _ _ _))

ds_keep Lycnt.reset
ds_keep Lycnt.ly_event
ds_keep Palette.refresh_palettes
ds_keep Palette.power_on_palettes
ds_keep Palette.copy_cgb_palettes_to_dmg
ds_keep Palette.dmg_palette_change
ds_keep Palette.cgb_color_change
ds_keep Sprites.copy_scanned
ds_keep Sprites.reader_update
ds_keep Sprites.change
ds_keep Sprites.oam_change_source
ds_keep Sprites.enable_display
ds_keep Sprites.map_sprites
ds_keep Sprites.sort_shift
ds_keep Sprites.ensure_sorted
ds_keep Sprites.do_event
ds_keep Predict.tile_sprites

theorem Predict.mutual_ds (n : Nat) :
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), (Predict.tile n p pos tx c).1.ds = p.ds) ∧
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), (Predict.win n p pos tx c).1.ds = p.ds) ∧
    (∀ (p : Core) (w : UInt8) (tx : Int32), (Predict.next_line n p w tx).1.ds = p.ds) ∧
    (∀ (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32), (Predict.m3_start_f1 n p a b c d e f).1.ds = p.ds) ∧
    (∀ (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32), (Predict.m3_start_f0 n p a b c d e).1.ds = p.ds) ∧
    (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), (Predict.m2_ly0 n p a b c).1.ds = p.ds) ∧
    (∀ (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32), (Predict.m2_lynon0_f1 n p a b c d).1.ds = p.ds) ∧
    (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), (Predict.m2_lynon0_f0 n p a b c).1.ds = p.ds) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros
    · unfold Predict.tile
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ds, Sprites.ensure_sorted_ds]; done))
    · unfold Predict.win
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ds, Sprites.ensure_sorted_ds]; done))
    · unfold Predict.next_line
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ds, Sprites.ensure_sorted_ds]; done))
    · unfold Predict.m3_start_f1
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ds, Sprites.ensure_sorted_ds]; done))
    · unfold Predict.m3_start_f0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ds, Sprites.ensure_sorted_ds]; done))
    · unfold Predict.m2_ly0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ds, Sprites.ensure_sorted_ds]; done))
    · unfold Predict.m2_lynon0_f1
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ds, Sprites.ensure_sorted_ds]; done))
    · unfold Predict.m2_lynon0_f0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ds, Sprites.ensure_sorted_ds]; done))

@[simp] theorem Predict.tile_ds (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : (Predict.tile n p pos tx c).1.ds = p.ds :=
  (Predict.mutual_ds n).1 p pos tx c

@[simp] theorem Predict.win_ds (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : (Predict.win n p pos tx c).1.ds = p.ds :=
  (Predict.mutual_ds n).2.1 p pos tx c

@[simp] theorem Predict.next_line_ds (n : Nat) (p : Core) (w : UInt8) (tx : Int32) : (Predict.next_line n p w tx).1.ds = p.ds :=
  (Predict.mutual_ds n).2.2.1 p w tx

@[simp] theorem Predict.m3_start_f1_ds (n : Nat) (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32) : (Predict.m3_start_f1 n p a b c d e f).1.ds = p.ds :=
  (Predict.mutual_ds n).2.2.2.1 p a b c d e f

@[simp] theorem Predict.m3_start_f0_ds (n : Nat) (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32) : (Predict.m3_start_f0 n p a b c d e).1.ds = p.ds :=
  (Predict.mutual_ds n).2.2.2.2.1 p a b c d e

@[simp] theorem Predict.m2_ly0_ds (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : (Predict.m2_ly0 n p a b c).1.ds = p.ds :=
  (Predict.mutual_ds n).2.2.2.2.2.1 p a b c

@[simp] theorem Predict.m2_lynon0_f1_ds (n : Nat) (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32) : (Predict.m2_lynon0_f1 n p a b c d).1.ds = p.ds :=
  (Predict.mutual_ds n).2.2.2.2.2.2.1 p a b c d

@[simp] theorem Predict.m2_lynon0_f0_ds (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : (Predict.m2_lynon0_f0 n p a b c).1.ds = p.ds :=
  (Predict.mutual_ds n).2.2.2.2.2.2.2 p a b c

ds_keep Predict.tile_cur
ds_keep Predict.win_cur
ds_keep Predict.load
ds_keep Predict.from_state
ds_keep Predict.predicted_next_xpos_time
ds_keep Irqs.lyc_reg_change
ds_keep Irqs.lyc_stat_change
ds_keep Irqs.lyc_lyc_change
ds_keep Irqs.lyc_do_event
ds_keep Irqs.lyc_reschedule
ds_keep Irqs.lyc_lcd_reset
ds_keep Irqs.ms_lyc_change
ds_keep Irqs.ms_stat_change
ds_keep Irqs.ms_do_m0
ds_keep Irqs.ms_do_m1
ds_keep Irqs.ms_do_m2
ds_keep Lcd.set_ev
ds_keep Lcd.flag_irq
ds_keep Lcd.flag_hdma_video
ds_keep Lcd.mode3_cycles_change
ds_keep Lcd.mode2_irq_event
ds_keep Lcd.mem_event

theorem Lcd.update_loop_ds (fuel : Nat) (p : Core) (cc : UInt64) :
    (Lcd.update_loop fuel p cc).ds = p.ds := by
  induction fuel generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Lcd.update_loop]
    repeat' split
    all_goals first
      | (rw [ih]; simp; done)
      | rfl

attribute [simp] Lcd.update_loop_ds

@[simp] theorem Lcd.update_ds (p : Core) (cc : UInt64) : (Lcd.update p cc).ds = p.ds := by
  unfold Lcd.update
  split
  · rfl
  · simp

ds_keep Lcd.m0_time_of_current_line
ds_keep Lcd.is_hdma_period
ds_keep Lcd.enable_hdma
ds_keep Lcd.schedule_all
ds_keep Lcd.stat_triggers_dmg
ds_keep Lcd.lcdstat_change
ds_keep Lcd.write_stat
ds_keep Lcd.lyc_change
@[simp] theorem Lcd.get_stat_ds (p : Core) (lyc : UInt8) (cc : UInt64) : (Lcd.get_stat p lyc cc).1.ds = p.ds := by
  have r : ∀ (c : Bool) (q : Core), (if c then Lcd.m0_time_of_current_line q cc else (q, 0)).1.ds = q.ds := by
    intro c q
    cases c
    · rfl
    · exact Lcd.m0_time_of_current_line_ds q cc
  unfold Lcd.get_stat
  cases (p.lcdc &&& 0x80 == 0)
  · exact (r _ _).trans (Lcd.update_ds p cc)
  · rfl
ds_keep Lcd.get_ly_reg
ds_keep Lcd.vram_readable
ds_keep Lcd.vram_writable
ds_keep Lcd.cgbp_accessible
ds_keep Lcd.oam_readable
ds_keep Lcd.oam_writable
ds_keep Lcd.scx_change
ds_keep Lcd.scy_change
ds_keep Lcd.wx_change
ds_keep Lcd.wy_change
ds_keep Lcd.oam_change
ds_keep Render.set_lcdc
ds_keep Lcd.lcdc_change
ds_keep Lcd.write_lcdc
ds_keep Lcd.read_color
theorem ds_dite {c : Prop} [Decidable c] {t : c → Core} {e : ¬c → Core} {x : Bool}
    (h1 : ∀ h, (t h).ds = x) (h2 : ∀ h, (e h).ds = x) : (dite c t e).ds = x := by
  split
  · exact h1 _
  · exact h2 _

theorem ds_dite1 {β : Type} {c : Prop} [Decidable c] {t : c → Core × β} {e : ¬c → Core × β} {x : Bool}
    (h1 : ∀ h, (t h).1.ds = x) (h2 : ∀ h, (e h).1.ds = x) : (dite c t e).1.ds = x := by
  split
  · exact h1 _
  · exact h2 _

theorem Lcd.read_reg_ds (p : Core) (addr : UInt16) (cc : UInt64) : (Lcd.read_reg p addr cc).1.ds = p.ds := by
  unfold Lcd.read_reg Lcd.read_reg.match_1
  repeat' refine ds_dite1 (fun h => ?_) (fun _ => ?_)
  · (try subst h); rfl
  · (try subst h); exact Lcd.get_stat_ds p p.io_lyc cc
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); exact Lcd.get_ly_reg_ds p cc
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); exact Lcd.read_color_ds p true cc
  · (try subst h); exact Lcd.read_color_ds p false cc
  · (try subst h); rfl
  · (try subst h); rfl
attribute [simp] Lcd.read_reg_ds
ds_keep Lcd.cpu_read
ds_keep Lcd.write_dmg_palette
ds_keep Lcd.write_color
theorem Lcd.write_reg_ds (p : Core) (addr : UInt16) (v : UInt8) (cc : UInt64) :
    (Lcd.write_reg p addr v cc).ds = p.ds := by
  unfold Lcd.write_reg Lcd.write_reg.match_1
  repeat' refine ds_dite (fun h => ?_) (fun _ => ?_)
  · subst h; exact Lcd.write_lcdc_ds p v cc
  · subst h; exact Lcd.write_stat_ds p v cc
  · subst h; exact Lcd.scy_change_ds p v cc
  · subst h; exact Lcd.scx_change_ds p v cc
  · subst h; exact Lcd.lyc_change_ds p v cc
  · subst h; rfl
  · subst h; exact Lcd.write_dmg_palette_ds p 0 v cc
  · subst h; exact Lcd.write_dmg_palette_ds p 1 v cc
  · subst h; exact Lcd.write_dmg_palette_ds p 2 v cc
  · subst h; exact Lcd.wy_change_ds p v cc
  · subst h; exact Lcd.wx_change_ds p v cc
  · subst h; show Core.ds (if p.cgb && !p.cgb_dmg then { p with vram_bank := v &&& 1, io_vbk := 0xFE ||| v } else p) = p.ds; split <;> rfl
  · subst h; show Core.ds (if p.cgb then { p with io_bcps := v ||| 0x40 } else p) = p.ds; split <;> rfl
  · subst h; show Core.ds (if p.cgb then { p with io_ocps := v ||| 0x40 } else p) = p.ds; split <;> rfl
  · subst h; exact Lcd.write_color_ds p true v cc
  · subst h; exact Lcd.write_color_ds p false v cc
  · subst h; show Core.ds (if p.cgb then { p with io_opri := v ||| 0xFE } else p) = p.ds; split <;> rfl
  · rfl
attribute [simp] Lcd.write_reg_ds
ds_keep Lcd.cpu_write
ds_keep OamBug.set_word
ds_keep OamBug.copy_row
ds_keep OamBug.write_corruption
ds_keep OamBug.secondary
ds_keep OamBug.tertiary
ds_keep OamBug.quaternary
ds_keep OamBug.read_corruption
ds_keep OamBug.edge_read_last
ds_keep OamBug.edge_read
ds_keep OamBug.trigger
@[simp] theorem OamBug.dmg_edge_write_go1_ds (ai n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go1 ai n i p).ds = p.ds := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go1
    dsimp only
    rw [ih]

@[simp] theorem OamBug.dmg_edge_write_go2_ds (b n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go2 b n i p).ds = p.ds := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go2
    rw [ih]

ds_keep OamBug.dmg_edge_write



open Lean Meta Elab Command in
/-- `ly_time_keep f`: `f` leaves `ly_time`, by unfolding and the lemmas before. -/
elab "ly_time_keep " f:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload f
  let (binders, stmt) ← liftTermElabM do
    let info ← getConstInfo name
    forallTelescopeReducing info.type fun xs ret => do
      let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut args : Array Term := #[]
      let mut core : Option Term := none
      let mut i := 0
      for x in xs do
        let d ← x.fvarId!.getDecl
        let nm := mkIdent (Name.mkSimple s!"a{i}")
        i := i + 1
        let ty ← PrettyPrinter.delab d.type
        binders := binders.push (← `(bracketedBinder| ($nm : $ty)))
        args := args.push nm
        if d.type.isConstOf ``Core && core.isNone then core := some nm
      let some c := core | throwError "ly_time_keep: no state argument"
      let fid := mkIdent name
      let call ← `(@$fid $args*)
      let lhs ← if ret.isConstOf ``Core then `(($call).ly_time)
        else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(($call).1.ly_time)
        else throwError "ly_time_keep: unsupported result"
      return (binders, ← `($lhs = Core.ly_time $c))
  let thm := mkIdent (`_root_ ++ name.appendAfter "_ly_time")
  let fid := mkIdent name
  elabCommand (← `(command| @[simp] theorem $thm $binders* : $stmt := by
    unfold $fid:ident
    all_goals (repeat' split)
    all_goals (first | (simp [apply_ite Prod.fst, apply_ite Core.ly_time]; done) | (simp [*, apply_ite Prod.fst, apply_ite Core.ly_time]; done) | rfl)))

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

@[simp] theorem refresh_ev_next_ly_time (p : Core) : (Ppu.refresh_ev_next p).ly_time = p.ly_time := by
  simp only [Ppu.refresh_ev_next]

@[simp] theorem set_byte_ly_time (p : Core) (i : Nat) (v : UInt8) : (OamBug.set_byte p i v).ly_time = p.ly_time := by
  unfold OamBug.set_byte
  repeat' split
  all_goals rfl

@[simp] theorem Palette.set_dmg_go_ly_time (which data : UInt8) (n i : Nat) (p : Core) :
    (Palette.set_dmg.go which data n i p).ly_time = p.ly_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.set_dmg.go
    split
    · rw [ih]; split <;> rfl
    · rfl

@[simp] theorem Palette.set_dmg_ly_time (p : Core) (which data : UInt8) :
    (Palette.set_dmg p which data).ly_time = p.ly_time := Palette.set_dmg_go_ly_time _ _ _ _ _

@[simp] theorem Palette.refresh_cgb_ly_time (n i : Nat) (p : Core) : (Palette.refresh_cgb n i p).ly_time = p.ly_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.refresh_cgb
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_bg_ly_time (n i : Nat) (p : Core) : (Palette.power_on_bg n i p).ly_time = p.ly_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_bg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_dmg_ly_time (n i : Nat) (p : Core) : (Palette.power_on_dmg n i p).ly_time = p.ly_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_dmg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_bg_ly_time (n i : Nat) (p : Core) : (Palette.copy_bg n i p).ly_time = p.ly_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_bg
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_obj_ly_time (n i : Nat) (p : Core) : (Palette.copy_obj n i p).ly_time = p.ly_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_obj
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem OamBug.write_corruption_go_ly_time (row n i : Nat) (p : Core) :
    (OamBug.write_corruption_go row n i p).ly_time = p.ly_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.write_corruption_go
    rw [ih, set_byte_ly_time]

@[simp] theorem OamBug.copy_row_go_ly_time (a b n i : Nat) (p : Core) :
    (OamBug.copy_row_go a b n i p).ly_time = p.ly_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.copy_row_go
    rw [ih, set_byte_ly_time]

@[simp] theorem OamBug.edge_read_go_ly_time (a n i : Nat) (p : Core) :
    (OamBug.edge_read_go a n i p).ly_time = p.ly_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.edge_read_go
    rw [ih, set_byte_ly_time]

@[simp] theorem Sprites.copy_scanned_loop_ly_time (n : Nat) (pos : UInt32) (p : Core) : (Sprites.copy_scanned_loop n pos p).ly_time = p.ly_time := by
  induction n generalizing pos p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.copy_scanned_loop
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.map_lines_ly_time (n i ly e : Nat) (p : Core) : (Sprites.map_lines n i ly e p).ly_time = p.ly_time := by
  induction n generalizing ly p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_lines
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.map_entries_ly_time (n i : Nat) (p : Core) : (Sprites.map_entries n i p).ly_time = p.ly_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_entries
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih, Sprites.map_lines_ly_time]; done))

@[simp] theorem Sprites.sort_shift_loop_ly_time (ly : Nat) (ex : UInt8) (n b : Nat) (p : Core) : (Sprites.sort_shift ly ex n b p).1.ly_time = p.ly_time := by
  induction n generalizing b p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.sort_shift
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.sort_loop_ly_time (ly m n a : Nat) (p : Core) : (Sprites.sort_loop ly m n a p).ly_time = p.ly_time := by
  induction n generalizing a p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.sort_loop
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih]; exact Sprites.sort_shift_loop_ly_time _ _ _ _ _))

ly_time_keep Palette.refresh_palettes
ly_time_keep Palette.power_on_palettes
ly_time_keep Palette.copy_cgb_palettes_to_dmg
ly_time_keep Palette.dmg_palette_change
ly_time_keep Palette.cgb_color_change
ly_time_keep Sprites.copy_scanned
ly_time_keep Sprites.reader_update
ly_time_keep Sprites.change
ly_time_keep Sprites.oam_change_source
ly_time_keep Sprites.enable_display
ly_time_keep Sprites.map_sprites
ly_time_keep Sprites.sort_shift
ly_time_keep Sprites.ensure_sorted
ly_time_keep Sprites.do_event
ly_time_keep Predict.tile_sprites

theorem Predict.mutual_ly_time (n : Nat) :
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), (Predict.tile n p pos tx c).1.ly_time = p.ly_time) ∧
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), (Predict.win n p pos tx c).1.ly_time = p.ly_time) ∧
    (∀ (p : Core) (w : UInt8) (tx : Int32), (Predict.next_line n p w tx).1.ly_time = p.ly_time) ∧
    (∀ (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32), (Predict.m3_start_f1 n p a b c d e f).1.ly_time = p.ly_time) ∧
    (∀ (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32), (Predict.m3_start_f0 n p a b c d e).1.ly_time = p.ly_time) ∧
    (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), (Predict.m2_ly0 n p a b c).1.ly_time = p.ly_time) ∧
    (∀ (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32), (Predict.m2_lynon0_f1 n p a b c d).1.ly_time = p.ly_time) ∧
    (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), (Predict.m2_lynon0_f0 n p a b c).1.ly_time = p.ly_time) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros
    · unfold Predict.tile
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ly_time, Sprites.ensure_sorted_ly_time]; done))
    · unfold Predict.win
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ly_time, Sprites.ensure_sorted_ly_time]; done))
    · unfold Predict.next_line
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ly_time, Sprites.ensure_sorted_ly_time]; done))
    · unfold Predict.m3_start_f1
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ly_time, Sprites.ensure_sorted_ly_time]; done))
    · unfold Predict.m3_start_f0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ly_time, Sprites.ensure_sorted_ly_time]; done))
    · unfold Predict.m2_ly0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ly_time, Sprites.ensure_sorted_ly_time]; done))
    · unfold Predict.m2_lynon0_f1
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ly_time, Sprites.ensure_sorted_ly_time]; done))
    · unfold Predict.m2_lynon0_f0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ly_time, Sprites.ensure_sorted_ly_time]; done))

@[simp] theorem Predict.tile_ly_time (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : (Predict.tile n p pos tx c).1.ly_time = p.ly_time :=
  (Predict.mutual_ly_time n).1 p pos tx c

@[simp] theorem Predict.win_ly_time (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : (Predict.win n p pos tx c).1.ly_time = p.ly_time :=
  (Predict.mutual_ly_time n).2.1 p pos tx c

@[simp] theorem Predict.next_line_ly_time (n : Nat) (p : Core) (w : UInt8) (tx : Int32) : (Predict.next_line n p w tx).1.ly_time = p.ly_time :=
  (Predict.mutual_ly_time n).2.2.1 p w tx

@[simp] theorem Predict.m3_start_f1_ly_time (n : Nat) (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32) : (Predict.m3_start_f1 n p a b c d e f).1.ly_time = p.ly_time :=
  (Predict.mutual_ly_time n).2.2.2.1 p a b c d e f

@[simp] theorem Predict.m3_start_f0_ly_time (n : Nat) (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32) : (Predict.m3_start_f0 n p a b c d e).1.ly_time = p.ly_time :=
  (Predict.mutual_ly_time n).2.2.2.2.1 p a b c d e

@[simp] theorem Predict.m2_ly0_ly_time (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : (Predict.m2_ly0 n p a b c).1.ly_time = p.ly_time :=
  (Predict.mutual_ly_time n).2.2.2.2.2.1 p a b c

@[simp] theorem Predict.m2_lynon0_f1_ly_time (n : Nat) (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32) : (Predict.m2_lynon0_f1 n p a b c d).1.ly_time = p.ly_time :=
  (Predict.mutual_ly_time n).2.2.2.2.2.2.1 p a b c d

@[simp] theorem Predict.m2_lynon0_f0_ly_time (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : (Predict.m2_lynon0_f0 n p a b c).1.ly_time = p.ly_time :=
  (Predict.mutual_ly_time n).2.2.2.2.2.2.2 p a b c

ly_time_keep Predict.tile_cur
ly_time_keep Predict.win_cur
ly_time_keep Predict.load
ly_time_keep Predict.from_state
ly_time_keep Predict.predicted_next_xpos_time
ly_time_keep Irqs.lyc_reg_change
ly_time_keep Irqs.lyc_stat_change
ly_time_keep Irqs.lyc_lyc_change
ly_time_keep Irqs.lyc_do_event
ly_time_keep Irqs.lyc_reschedule
ly_time_keep Irqs.lyc_lcd_reset
ly_time_keep Irqs.ms_lyc_change
ly_time_keep Irqs.ms_stat_change
ly_time_keep Irqs.ms_do_m0
ly_time_keep Irqs.ms_do_m1
ly_time_keep Irqs.ms_do_m2
ly_time_keep Lcd.set_ev
ly_time_keep Lcd.flag_irq
ly_time_keep Lcd.flag_hdma_video
ly_time_keep Lcd.mode3_cycles_change
ly_time_keep Lcd.mode2_irq_event
ly_time_keep Lcd.mem_event

ly_time_keep OamBug.set_word
ly_time_keep OamBug.copy_row
ly_time_keep OamBug.write_corruption
ly_time_keep OamBug.secondary
ly_time_keep OamBug.tertiary
ly_time_keep OamBug.quaternary
ly_time_keep OamBug.read_corruption
ly_time_keep OamBug.edge_read_last
ly_time_keep OamBug.edge_read
@[simp] theorem OamBug.dmg_edge_write_go1_ly_time (ai n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go1 ai n i p).ly_time = p.ly_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go1
    dsimp only
    rw [ih]

@[simp] theorem OamBug.dmg_edge_write_go2_ly_time (b n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go2 b n i p).ly_time = p.ly_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go2
    rw [ih]

ly_time_keep OamBug.dmg_edge_write


ly_time_keep Lcd.schedule_all


open Lean Meta Elab Command in
/-- `ev_ly_keep f`: `f` leaves `ev_ly`, by unfolding and the lemmas before. -/
elab "ev_ly_keep " f:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload f
  let (binders, stmt) ← liftTermElabM do
    let info ← getConstInfo name
    forallTelescopeReducing info.type fun xs ret => do
      let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut args : Array Term := #[]
      let mut core : Option Term := none
      let mut i := 0
      for x in xs do
        let d ← x.fvarId!.getDecl
        let nm := mkIdent (Name.mkSimple s!"a{i}")
        i := i + 1
        let ty ← PrettyPrinter.delab d.type
        binders := binders.push (← `(bracketedBinder| ($nm : $ty)))
        args := args.push nm
        if d.type.isConstOf ``Core && core.isNone then core := some nm
      let some c := core | throwError "ev_ly_keep: no state argument"
      let fid := mkIdent name
      let call ← `(@$fid $args*)
      let lhs ← if ret.isConstOf ``Core then `(($call).ev_ly)
        else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(($call).1.ev_ly)
        else throwError "ev_ly_keep: unsupported result"
      return (binders, ← `($lhs = Core.ev_ly $c))
  let thm := mkIdent (`_root_ ++ name.appendAfter "_ev_ly")
  let fid := mkIdent name
  elabCommand (← `(command| @[simp] theorem $thm $binders* : $stmt := by
    unfold $fid:ident
    all_goals (repeat' split)
    all_goals (first | (simp [apply_ite Prod.fst, apply_ite Core.ev_ly]; done) | (simp [*, apply_ite Prod.fst, apply_ite Core.ev_ly]; done) | rfl)))

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

@[simp] theorem refresh_ev_next_ev_ly (p : Core) : (Ppu.refresh_ev_next p).ev_ly = p.ev_ly := by
  simp only [Ppu.refresh_ev_next]

@[simp] theorem set_byte_ev_ly (p : Core) (i : Nat) (v : UInt8) : (OamBug.set_byte p i v).ev_ly = p.ev_ly := by
  unfold OamBug.set_byte
  repeat' split
  all_goals rfl

@[simp] theorem Palette.set_dmg_go_ev_ly (which data : UInt8) (n i : Nat) (p : Core) :
    (Palette.set_dmg.go which data n i p).ev_ly = p.ev_ly := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.set_dmg.go
    split
    · rw [ih]; split <;> rfl
    · rfl

@[simp] theorem Palette.set_dmg_ev_ly (p : Core) (which data : UInt8) :
    (Palette.set_dmg p which data).ev_ly = p.ev_ly := Palette.set_dmg_go_ev_ly _ _ _ _ _

@[simp] theorem Palette.refresh_cgb_ev_ly (n i : Nat) (p : Core) : (Palette.refresh_cgb n i p).ev_ly = p.ev_ly := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.refresh_cgb
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_bg_ev_ly (n i : Nat) (p : Core) : (Palette.power_on_bg n i p).ev_ly = p.ev_ly := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_bg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_dmg_ev_ly (n i : Nat) (p : Core) : (Palette.power_on_dmg n i p).ev_ly = p.ev_ly := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_dmg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_bg_ev_ly (n i : Nat) (p : Core) : (Palette.copy_bg n i p).ev_ly = p.ev_ly := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_bg
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_obj_ev_ly (n i : Nat) (p : Core) : (Palette.copy_obj n i p).ev_ly = p.ev_ly := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_obj
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem OamBug.write_corruption_go_ev_ly (row n i : Nat) (p : Core) :
    (OamBug.write_corruption_go row n i p).ev_ly = p.ev_ly := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.write_corruption_go
    rw [ih, set_byte_ev_ly]

@[simp] theorem OamBug.copy_row_go_ev_ly (a b n i : Nat) (p : Core) :
    (OamBug.copy_row_go a b n i p).ev_ly = p.ev_ly := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.copy_row_go
    rw [ih, set_byte_ev_ly]

@[simp] theorem OamBug.edge_read_go_ev_ly (a n i : Nat) (p : Core) :
    (OamBug.edge_read_go a n i p).ev_ly = p.ev_ly := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.edge_read_go
    rw [ih, set_byte_ev_ly]

@[simp] theorem Sprites.copy_scanned_loop_ev_ly (n : Nat) (pos : UInt32) (p : Core) : (Sprites.copy_scanned_loop n pos p).ev_ly = p.ev_ly := by
  induction n generalizing pos p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.copy_scanned_loop
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.map_lines_ev_ly (n i ly e : Nat) (p : Core) : (Sprites.map_lines n i ly e p).ev_ly = p.ev_ly := by
  induction n generalizing ly p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_lines
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.map_entries_ev_ly (n i : Nat) (p : Core) : (Sprites.map_entries n i p).ev_ly = p.ev_ly := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_entries
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih, Sprites.map_lines_ev_ly]; done))

@[simp] theorem Sprites.sort_shift_loop_ev_ly (ly : Nat) (ex : UInt8) (n b : Nat) (p : Core) : (Sprites.sort_shift ly ex n b p).1.ev_ly = p.ev_ly := by
  induction n generalizing b p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.sort_shift
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.sort_loop_ev_ly (ly m n a : Nat) (p : Core) : (Sprites.sort_loop ly m n a p).ev_ly = p.ev_ly := by
  induction n generalizing a p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.sort_loop
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih]; exact Sprites.sort_shift_loop_ev_ly _ _ _ _ _))

ev_ly_keep Palette.refresh_palettes
ev_ly_keep Palette.power_on_palettes
ev_ly_keep Palette.copy_cgb_palettes_to_dmg
ev_ly_keep Palette.dmg_palette_change
ev_ly_keep Palette.cgb_color_change
ev_ly_keep Sprites.copy_scanned
ev_ly_keep Sprites.reader_update
ev_ly_keep Sprites.change
ev_ly_keep Sprites.oam_change_source
ev_ly_keep Sprites.enable_display
ev_ly_keep Sprites.map_sprites
ev_ly_keep Sprites.sort_shift
ev_ly_keep Sprites.ensure_sorted
ev_ly_keep Sprites.do_event
ev_ly_keep Predict.tile_sprites

theorem Predict.mutual_ev_ly (n : Nat) :
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), (Predict.tile n p pos tx c).1.ev_ly = p.ev_ly) ∧
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), (Predict.win n p pos tx c).1.ev_ly = p.ev_ly) ∧
    (∀ (p : Core) (w : UInt8) (tx : Int32), (Predict.next_line n p w tx).1.ev_ly = p.ev_ly) ∧
    (∀ (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32), (Predict.m3_start_f1 n p a b c d e f).1.ev_ly = p.ev_ly) ∧
    (∀ (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32), (Predict.m3_start_f0 n p a b c d e).1.ev_ly = p.ev_ly) ∧
    (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), (Predict.m2_ly0 n p a b c).1.ev_ly = p.ev_ly) ∧
    (∀ (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32), (Predict.m2_lynon0_f1 n p a b c d).1.ev_ly = p.ev_ly) ∧
    (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), (Predict.m2_lynon0_f0 n p a b c).1.ev_ly = p.ev_ly) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros
    · unfold Predict.tile
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ev_ly, Sprites.ensure_sorted_ev_ly]; done))
    · unfold Predict.win
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ev_ly, Sprites.ensure_sorted_ev_ly]; done))
    · unfold Predict.next_line
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ev_ly, Sprites.ensure_sorted_ev_ly]; done))
    · unfold Predict.m3_start_f1
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ev_ly, Sprites.ensure_sorted_ev_ly]; done))
    · unfold Predict.m3_start_f0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ev_ly, Sprites.ensure_sorted_ev_ly]; done))
    · unfold Predict.m2_ly0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ev_ly, Sprites.ensure_sorted_ev_ly]; done))
    · unfold Predict.m2_lynon0_f1
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ev_ly, Sprites.ensure_sorted_ev_ly]; done))
    · unfold Predict.m2_lynon0_f0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_ev_ly, Sprites.ensure_sorted_ev_ly]; done))

@[simp] theorem Predict.tile_ev_ly (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : (Predict.tile n p pos tx c).1.ev_ly = p.ev_ly :=
  (Predict.mutual_ev_ly n).1 p pos tx c

@[simp] theorem Predict.win_ev_ly (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : (Predict.win n p pos tx c).1.ev_ly = p.ev_ly :=
  (Predict.mutual_ev_ly n).2.1 p pos tx c

@[simp] theorem Predict.next_line_ev_ly (n : Nat) (p : Core) (w : UInt8) (tx : Int32) : (Predict.next_line n p w tx).1.ev_ly = p.ev_ly :=
  (Predict.mutual_ev_ly n).2.2.1 p w tx

@[simp] theorem Predict.m3_start_f1_ev_ly (n : Nat) (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32) : (Predict.m3_start_f1 n p a b c d e f).1.ev_ly = p.ev_ly :=
  (Predict.mutual_ev_ly n).2.2.2.1 p a b c d e f

@[simp] theorem Predict.m3_start_f0_ev_ly (n : Nat) (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32) : (Predict.m3_start_f0 n p a b c d e).1.ev_ly = p.ev_ly :=
  (Predict.mutual_ev_ly n).2.2.2.2.1 p a b c d e

@[simp] theorem Predict.m2_ly0_ev_ly (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : (Predict.m2_ly0 n p a b c).1.ev_ly = p.ev_ly :=
  (Predict.mutual_ev_ly n).2.2.2.2.2.1 p a b c

@[simp] theorem Predict.m2_lynon0_f1_ev_ly (n : Nat) (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32) : (Predict.m2_lynon0_f1 n p a b c d).1.ev_ly = p.ev_ly :=
  (Predict.mutual_ev_ly n).2.2.2.2.2.2.1 p a b c d

@[simp] theorem Predict.m2_lynon0_f0_ev_ly (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : (Predict.m2_lynon0_f0 n p a b c).1.ev_ly = p.ev_ly :=
  (Predict.mutual_ev_ly n).2.2.2.2.2.2.2 p a b c

ev_ly_keep Predict.tile_cur
ev_ly_keep Predict.win_cur
ev_ly_keep Predict.load
ev_ly_keep Predict.from_state
ev_ly_keep Predict.predicted_next_xpos_time
ev_ly_keep Irqs.lyc_reg_change
ev_ly_keep Irqs.lyc_stat_change
ev_ly_keep Irqs.lyc_lyc_change
ev_ly_keep Irqs.lyc_do_event
ev_ly_keep Irqs.lyc_reschedule
ev_ly_keep Irqs.lyc_lcd_reset
ev_ly_keep Irqs.ms_lyc_change
ev_ly_keep Irqs.ms_stat_change
ev_ly_keep Irqs.ms_do_m0
ev_ly_keep Irqs.ms_do_m1
ev_ly_keep Irqs.ms_do_m2
ev_ly_keep Lcd.set_ev
ev_ly_keep Lcd.flag_irq
ev_ly_keep Lcd.flag_hdma_video
ev_ly_keep Lcd.mode3_cycles_change
ev_ly_keep Lcd.mode2_irq_event
ev_ly_keep Lcd.mem_event

ev_ly_keep OamBug.set_word
ev_ly_keep OamBug.copy_row
ev_ly_keep OamBug.write_corruption
ev_ly_keep OamBug.secondary
ev_ly_keep OamBug.tertiary
ev_ly_keep OamBug.quaternary
ev_ly_keep OamBug.read_corruption
ev_ly_keep OamBug.edge_read_last
ev_ly_keep OamBug.edge_read
@[simp] theorem OamBug.dmg_edge_write_go1_ev_ly (ai n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go1 ai n i p).ev_ly = p.ev_ly := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go1
    dsimp only
    rw [ih]

@[simp] theorem OamBug.dmg_edge_write_go2_ev_ly (b n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go2 b n i p).ev_ly = p.ev_ly := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go2
    rw [ih]

ev_ly_keep OamBug.dmg_edge_write


ev_ly_keep Lycnt.reset
ev_ly_keep Lycnt.ly_event
ev_ly_keep Render.set_lcdc


open Lean Meta Elab Command in
/-- `lcdc_keep f`: `f` leaves `lcdc`, by unfolding and the lemmas before. -/
elab "lcdc_keep " f:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload f
  let (binders, stmt) ← liftTermElabM do
    let info ← getConstInfo name
    forallTelescopeReducing info.type fun xs ret => do
      let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut args : Array Term := #[]
      let mut core : Option Term := none
      let mut i := 0
      for x in xs do
        let d ← x.fvarId!.getDecl
        let nm := mkIdent (Name.mkSimple s!"a{i}")
        i := i + 1
        let ty ← PrettyPrinter.delab d.type
        binders := binders.push (← `(bracketedBinder| ($nm : $ty)))
        args := args.push nm
        if d.type.isConstOf ``Core && core.isNone then core := some nm
      let some c := core | throwError "lcdc_keep: no state argument"
      let fid := mkIdent name
      let call ← `(@$fid $args*)
      let lhs ← if ret.isConstOf ``Core then `(($call).lcdc)
        else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(($call).1.lcdc)
        else throwError "lcdc_keep: unsupported result"
      return (binders, ← `($lhs = Core.lcdc $c))
  let thm := mkIdent (`_root_ ++ name.appendAfter "_lcdc")
  let fid := mkIdent name
  elabCommand (← `(command| @[simp] theorem $thm $binders* : $stmt := by
    unfold $fid:ident
    all_goals (repeat' split)
    all_goals (first | (simp [apply_ite Prod.fst, apply_ite Core.lcdc]; done) | (simp [*, apply_ite Prod.fst, apply_ite Core.lcdc]; done) | rfl)))

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

@[simp] theorem refresh_ev_next_lcdc (p : Core) : (Ppu.refresh_ev_next p).lcdc = p.lcdc := by
  simp only [Ppu.refresh_ev_next]

@[simp] theorem set_byte_lcdc (p : Core) (i : Nat) (v : UInt8) : (OamBug.set_byte p i v).lcdc = p.lcdc := by
  unfold OamBug.set_byte
  repeat' split
  all_goals rfl

@[simp] theorem Palette.set_dmg_go_lcdc (which data : UInt8) (n i : Nat) (p : Core) :
    (Palette.set_dmg.go which data n i p).lcdc = p.lcdc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.set_dmg.go
    split
    · rw [ih]; split <;> rfl
    · rfl

@[simp] theorem Palette.set_dmg_lcdc (p : Core) (which data : UInt8) :
    (Palette.set_dmg p which data).lcdc = p.lcdc := Palette.set_dmg_go_lcdc _ _ _ _ _

@[simp] theorem Palette.refresh_cgb_lcdc (n i : Nat) (p : Core) : (Palette.refresh_cgb n i p).lcdc = p.lcdc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.refresh_cgb
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_bg_lcdc (n i : Nat) (p : Core) : (Palette.power_on_bg n i p).lcdc = p.lcdc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_bg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_dmg_lcdc (n i : Nat) (p : Core) : (Palette.power_on_dmg n i p).lcdc = p.lcdc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_dmg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_bg_lcdc (n i : Nat) (p : Core) : (Palette.copy_bg n i p).lcdc = p.lcdc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_bg
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_obj_lcdc (n i : Nat) (p : Core) : (Palette.copy_obj n i p).lcdc = p.lcdc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_obj
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem OamBug.write_corruption_go_lcdc (row n i : Nat) (p : Core) :
    (OamBug.write_corruption_go row n i p).lcdc = p.lcdc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.write_corruption_go
    rw [ih, set_byte_lcdc]

@[simp] theorem OamBug.copy_row_go_lcdc (a b n i : Nat) (p : Core) :
    (OamBug.copy_row_go a b n i p).lcdc = p.lcdc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.copy_row_go
    rw [ih, set_byte_lcdc]

@[simp] theorem OamBug.edge_read_go_lcdc (a n i : Nat) (p : Core) :
    (OamBug.edge_read_go a n i p).lcdc = p.lcdc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.edge_read_go
    rw [ih, set_byte_lcdc]

@[simp] theorem Sprites.copy_scanned_loop_lcdc (n : Nat) (pos : UInt32) (p : Core) : (Sprites.copy_scanned_loop n pos p).lcdc = p.lcdc := by
  induction n generalizing pos p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.copy_scanned_loop
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.map_lines_lcdc (n i ly e : Nat) (p : Core) : (Sprites.map_lines n i ly e p).lcdc = p.lcdc := by
  induction n generalizing ly p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_lines
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.map_entries_lcdc (n i : Nat) (p : Core) : (Sprites.map_entries n i p).lcdc = p.lcdc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_entries
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih, Sprites.map_lines_lcdc]; done))

@[simp] theorem Sprites.sort_shift_loop_lcdc (ly : Nat) (ex : UInt8) (n b : Nat) (p : Core) : (Sprites.sort_shift ly ex n b p).1.lcdc = p.lcdc := by
  induction n generalizing b p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.sort_shift
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.sort_loop_lcdc (ly m n a : Nat) (p : Core) : (Sprites.sort_loop ly m n a p).lcdc = p.lcdc := by
  induction n generalizing a p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.sort_loop
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih]; exact Sprites.sort_shift_loop_lcdc _ _ _ _ _))

lcdc_keep Palette.refresh_palettes
lcdc_keep Palette.power_on_palettes
lcdc_keep Palette.copy_cgb_palettes_to_dmg
lcdc_keep Palette.dmg_palette_change
lcdc_keep Palette.cgb_color_change
lcdc_keep Sprites.copy_scanned
lcdc_keep Sprites.reader_update
lcdc_keep Sprites.change
lcdc_keep Sprites.oam_change_source
lcdc_keep Sprites.enable_display
lcdc_keep Sprites.map_sprites
lcdc_keep Sprites.sort_shift
lcdc_keep Sprites.ensure_sorted
lcdc_keep Sprites.do_event
lcdc_keep Predict.tile_sprites

theorem Predict.mutual_lcdc (n : Nat) :
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), (Predict.tile n p pos tx c).1.lcdc = p.lcdc) ∧
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), (Predict.win n p pos tx c).1.lcdc = p.lcdc) ∧
    (∀ (p : Core) (w : UInt8) (tx : Int32), (Predict.next_line n p w tx).1.lcdc = p.lcdc) ∧
    (∀ (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32), (Predict.m3_start_f1 n p a b c d e f).1.lcdc = p.lcdc) ∧
    (∀ (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32), (Predict.m3_start_f0 n p a b c d e).1.lcdc = p.lcdc) ∧
    (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), (Predict.m2_ly0 n p a b c).1.lcdc = p.lcdc) ∧
    (∀ (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32), (Predict.m2_lynon0_f1 n p a b c d).1.lcdc = p.lcdc) ∧
    (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), (Predict.m2_lynon0_f0 n p a b c).1.lcdc = p.lcdc) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros
    · unfold Predict.tile
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_lcdc, Sprites.ensure_sorted_lcdc]; done))
    · unfold Predict.win
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_lcdc, Sprites.ensure_sorted_lcdc]; done))
    · unfold Predict.next_line
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_lcdc, Sprites.ensure_sorted_lcdc]; done))
    · unfold Predict.m3_start_f1
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_lcdc, Sprites.ensure_sorted_lcdc]; done))
    · unfold Predict.m3_start_f0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_lcdc, Sprites.ensure_sorted_lcdc]; done))
    · unfold Predict.m2_ly0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_lcdc, Sprites.ensure_sorted_lcdc]; done))
    · unfold Predict.m2_lynon0_f1
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_lcdc, Sprites.ensure_sorted_lcdc]; done))
    · unfold Predict.m2_lynon0_f0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_lcdc, Sprites.ensure_sorted_lcdc]; done))

@[simp] theorem Predict.tile_lcdc (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : (Predict.tile n p pos tx c).1.lcdc = p.lcdc :=
  (Predict.mutual_lcdc n).1 p pos tx c

@[simp] theorem Predict.win_lcdc (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : (Predict.win n p pos tx c).1.lcdc = p.lcdc :=
  (Predict.mutual_lcdc n).2.1 p pos tx c

@[simp] theorem Predict.next_line_lcdc (n : Nat) (p : Core) (w : UInt8) (tx : Int32) : (Predict.next_line n p w tx).1.lcdc = p.lcdc :=
  (Predict.mutual_lcdc n).2.2.1 p w tx

@[simp] theorem Predict.m3_start_f1_lcdc (n : Nat) (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32) : (Predict.m3_start_f1 n p a b c d e f).1.lcdc = p.lcdc :=
  (Predict.mutual_lcdc n).2.2.2.1 p a b c d e f

@[simp] theorem Predict.m3_start_f0_lcdc (n : Nat) (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32) : (Predict.m3_start_f0 n p a b c d e).1.lcdc = p.lcdc :=
  (Predict.mutual_lcdc n).2.2.2.2.1 p a b c d e

@[simp] theorem Predict.m2_ly0_lcdc (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : (Predict.m2_ly0 n p a b c).1.lcdc = p.lcdc :=
  (Predict.mutual_lcdc n).2.2.2.2.2.1 p a b c

@[simp] theorem Predict.m2_lynon0_f1_lcdc (n : Nat) (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32) : (Predict.m2_lynon0_f1 n p a b c d).1.lcdc = p.lcdc :=
  (Predict.mutual_lcdc n).2.2.2.2.2.2.1 p a b c d

@[simp] theorem Predict.m2_lynon0_f0_lcdc (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : (Predict.m2_lynon0_f0 n p a b c).1.lcdc = p.lcdc :=
  (Predict.mutual_lcdc n).2.2.2.2.2.2.2 p a b c

lcdc_keep Predict.tile_cur
lcdc_keep Predict.win_cur
lcdc_keep Predict.load
lcdc_keep Predict.from_state
lcdc_keep Predict.predicted_next_xpos_time
lcdc_keep Irqs.lyc_reg_change
lcdc_keep Irqs.lyc_stat_change
lcdc_keep Irqs.lyc_lyc_change
lcdc_keep Irqs.lyc_do_event
lcdc_keep Irqs.lyc_reschedule
lcdc_keep Irqs.lyc_lcd_reset
lcdc_keep Irqs.ms_lyc_change
lcdc_keep Irqs.ms_stat_change
lcdc_keep Irqs.ms_do_m0
lcdc_keep Irqs.ms_do_m1
lcdc_keep Irqs.ms_do_m2
lcdc_keep Lcd.set_ev
lcdc_keep Lcd.flag_irq
lcdc_keep Lcd.flag_hdma_video
lcdc_keep Lcd.mode3_cycles_change
lcdc_keep Lcd.mode2_irq_event
lcdc_keep Lcd.mem_event

lcdc_keep OamBug.set_word
lcdc_keep OamBug.copy_row
lcdc_keep OamBug.write_corruption
lcdc_keep OamBug.secondary
lcdc_keep OamBug.tertiary
lcdc_keep OamBug.quaternary
lcdc_keep OamBug.read_corruption
lcdc_keep OamBug.edge_read_last
lcdc_keep OamBug.edge_read
@[simp] theorem OamBug.dmg_edge_write_go1_lcdc (ai n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go1 ai n i p).lcdc = p.lcdc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go1
    dsimp only
    rw [ih]

@[simp] theorem OamBug.dmg_edge_write_go2_lcdc (b n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go2 b n i p).lcdc = p.lcdc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go2
    rw [ih]

lcdc_keep OamBug.dmg_edge_write


lcdc_keep Lycnt.reset
lcdc_keep Lycnt.ly_event
lcdc_keep Lcd.schedule_all

theorem Ppu_write_r717 (p : Ppu) (a : UInt16) (v : UInt8) : (Ppu.write p a v).r717_pixels = p.r717_pixels := by
  have k : (Ppu.refresh_ev_next (Lcd.cpu_write p.toCore a v)).r717_pixels = p.r717_pixels := by
    rw [refresh_ev_next_r717, Lcd.cpu_write_r717]
  unfold Ppu.write
  dsimp only
  split <;> exact k

theorem Ppu_enable_hdma_r717 (p : Ppu) : (Ppu.enable_hdma p).r717_pixels = p.r717_pixels := by
  show (Ppu.refresh_ev_next (Lcd.enable_hdma p.toCore)).r717_pixels = p.r717_pixels
  rw [refresh_ev_next_r717, Lcd.enable_hdma_r717]

theorem Ppu_set_oam_dma_r717 (p : Ppu) (on : Bool) : (Ppu.set_oam_dma p on).r717_pixels = p.r717_pixels := by
  unfold Ppu.set_oam_dma
  dsimp only
  split
  · rfl
  · rw [refresh_ev_next_r717]
    split <;> simp

theorem Ppu_write_ds (p : Ppu) (a : UInt16) (v : UInt8) : (Ppu.write p a v).ds = p.ds := by
  have k : (Ppu.refresh_ev_next (Lcd.cpu_write p.toCore a v)).ds = p.ds := by
    rw [refresh_ev_next_ds, Lcd.cpu_write_ds]
  unfold Ppu.write
  dsimp only
  split <;> exact k

theorem Ppu_enable_hdma_ds (p : Ppu) : (Ppu.enable_hdma p).ds = p.ds := by
  show (Ppu.refresh_ev_next (Lcd.enable_hdma p.toCore)).ds = p.ds
  rw [refresh_ev_next_ds, Lcd.enable_hdma_ds]

theorem Ppu_set_oam_dma_ds (p : Ppu) (on : Bool) : (Ppu.set_oam_dma p on).ds = p.ds := by
  unfold Ppu.set_oam_dma
  dsimp only
  split
  · rfl
  · rw [refresh_ev_next_ds]
    split <;> simp

theorem Ppu_set_double_speed_r717 (p : Ppu) (on : Bool) : (Ppu.set_double_speed p on).r717_pixels = p.r717_pixels := by
  unfold Ppu.set_double_speed
  split
  · rfl
  · show (Ppu.refresh_ev_next (Lcd.speed_change p.toCore _)).r717_pixels = p.r717_pixels
    rw [refresh_ev_next_r717, Lcd.speed_change_r717]

end Ratboy.Ppu
