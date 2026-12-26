/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import Lean
import RatboyModel.Ppu.QuickObs
import RatboyModel.Ppu.EvLcd
import RatboyModel.Ppu.Ppu
/-! `field_keeps f sfx`: the `f_sfx` lemmas "the function leaves `Core.f`" for the timing core
(`GoodFields.lean` uses it once per field). -/

namespace Ratboy.Ppu

theorem keep_dite {α : Type} (f : Core → α) {c : Prop} [Decidable c] {t : c → Core} {e : ¬c → Core} {x : α}
    (h1 : ∀ h, f (t h) = x) (h2 : ∀ h, f (e h) = x) : f (dite c t e) = x := by
  split
  · exact h1 _
  · exact h2 _

theorem keep_dite1 {α β : Type} (f : Core → α) {c : Prop} [Decidable c] {t : c → Core × β}
    {e : ¬c → Core × β} {x : α} (h1 : ∀ h, f (t h).1 = x) (h2 : ∀ h, f (e h).1 = x) :
    f (dite c t e).1 = x := by
  split
  · exact h1 _
  · exact h2 _

open Lean Meta Elab Command

/-- `field_keep f sfx g`: `g` leaves `Core.f` (lemma `g_sfx`), by unfolding and the lemmas before. -/
def fieldKeep (field : Name) (sfx : String) (g : Ident) : CommandElabM _root_.Unit := do
  let name ← liftCoreM <| realizeGlobalConstNoOverload g
  let proj := mkIdent (``Core ++ field)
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
      let some c := core | throwError "field_keep: no state argument"
      let call ← `(@$(mkIdent name) $args*)
      let lhs ← if ret.isConstOf ``Core then `($proj $call)
        else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `($proj ($call).1)
        else throwError "field_keep: unsupported result"
      return (binders, ← `($lhs = $proj $c))
  let thm := mkIdent (`_root_ ++ name.appendAfter ("_" ++ sfx))
  let fid := mkIdent name
  elabCommand (← `(command| @[simp] theorem $thm $binders* : $stmt := by
    unfold $fid:ident
    all_goals (repeat' split)
    all_goals (first | (simp [apply_ite Prod.fst, apply_ite $proj:ident]; done) | (simp [*, apply_ite Prod.fst, apply_ite $proj:ident]; done) | rfl)))

/-- All the `_sfx` lemmas of the field `f`. `r717_pixels` and `ds` go through `Lcd.update` and the
register ports (`ds` but for `speed_change`, which writes it); the other fields stop before the
catch-up. -/
syntax "field_keeps " ident ident : command

set_option maxRecDepth 20000 in

set_option hygiene false in
elab_rules : command
  | `(command| field_keeps $fld:ident $s:ident) => do
    let field := fld.getId
    let sfx := s.getId.toString
    let F := mkIdent (``Core ++ field)
    let V := mkIdent (`Ratboy.Ppu.LcdView ++ field)
    let L := fun (n : Name) => mkIdent (n.appendAfter ("_" ++ sfx))
    let R := L
    let full := sfx == "r717" || sfx == "ds"
    let keep := fun (g : Name) => (fieldKeep field sfx (mkIdent g) : CommandElabM _root_.Unit)
    elabCommand (← `(command|
      @[simp] theorem $(R `refresh_ev_next):ident (p : Core) : $F (Ppu.refresh_ev_next p) = $F p := by
        simp only [Ppu.refresh_ev_next]))
    if full then
      elabCommand (← `(command|
        @[simp] theorem $(R `Render.update):ident (p : Core) (cc : UInt64) : $F (Render.update p cc) = $F p :=
          congrArg $V (Render.update_lcdView p cc)))
    elabCommand (← `(command|
      @[simp] theorem $(R `set_byte):ident (p : Core) (i : Nat) (v : UInt8) : $F (OamBug.set_byte p i v) = $F p := by
        unfold OamBug.set_byte
        repeat' split
        all_goals rfl))
    elabCommand (← `(command|
      @[simp] theorem $(R `Palette.set_dmg_go):ident (which data : UInt8) (n i : Nat) (p : Core) :
          $F (Palette.set_dmg.go which data n i p) = $F p := by
        induction n generalizing i p with
        | zero => rfl
        | succ n ih =>
          unfold Palette.set_dmg.go
          split
          · rw [ih]; split <;> rfl
          · rfl))
    elabCommand (← `(command|
      @[simp] theorem $(R `Palette.set_dmg):ident (p : Core) (which data : UInt8) :
          $F (Palette.set_dmg p which data) = $F p := $(L `Palette.set_dmg_go):term _ _ _ _ _))
    elabCommand (← `(command|
      @[simp] theorem $(R `Palette.refresh_cgb):ident (n i : Nat) (p : Core) : $F (Palette.refresh_cgb n i p) = $F p := by
        induction n generalizing i p with
        | zero => rfl
        | succ n ih =>
          unfold Palette.refresh_cgb
          dsimp only
          split
          · rw [ih]
          · rfl))
    elabCommand (← `(command|
      @[simp] theorem $(R `Palette.power_on_bg):ident (n i : Nat) (p : Core) : $F (Palette.power_on_bg n i p) = $F p := by
        induction n generalizing i p with
        | zero => rfl
        | succ n ih =>
          unfold Palette.power_on_bg
          split
          · rw [ih]
          · rfl))
    elabCommand (← `(command|
      @[simp] theorem $(R `Palette.power_on_dmg):ident (n i : Nat) (p : Core) : $F (Palette.power_on_dmg n i p) = $F p := by
        induction n generalizing i p with
        | zero => rfl
        | succ n ih =>
          unfold Palette.power_on_dmg
          split
          · rw [ih]
          · rfl))
    elabCommand (← `(command|
      @[simp] theorem $(R `Palette.copy_bg):ident (n i : Nat) (p : Core) : $F (Palette.copy_bg n i p) = $F p := by
        induction n generalizing i p with
        | zero => rfl
        | succ n ih =>
          unfold Palette.copy_bg
          dsimp only
          split
          · rw [ih]
          · rfl))
    elabCommand (← `(command|
      @[simp] theorem $(R `Palette.copy_obj):ident (n i : Nat) (p : Core) : $F (Palette.copy_obj n i p) = $F p := by
        induction n generalizing i p with
        | zero => rfl
        | succ n ih =>
          unfold Palette.copy_obj
          dsimp only
          split
          · rw [ih]
          · rfl))
    elabCommand (← `(command|
      @[simp] theorem $(R `OamBug.write_corruption_go):ident (row n i : Nat) (p : Core) :
          $F (OamBug.write_corruption_go row n i p) = $F p := by
        induction n generalizing i p with
        | zero => rfl
        | succ n ih =>
          unfold OamBug.write_corruption_go
          rw [ih, $(L `set_byte):term]))
    elabCommand (← `(command|
      @[simp] theorem $(R `OamBug.copy_row_go):ident (a b n i : Nat) (p : Core) :
          $F (OamBug.copy_row_go a b n i p) = $F p := by
        induction n generalizing i p with
        | zero => rfl
        | succ n ih =>
          unfold OamBug.copy_row_go
          rw [ih, $(L `set_byte):term]))
    elabCommand (← `(command|
      @[simp] theorem $(R `OamBug.edge_read_go):ident (a n i : Nat) (p : Core) :
          $F (OamBug.edge_read_go a n i p) = $F p := by
        induction n generalizing i p with
        | zero => rfl
        | succ n ih =>
          unfold OamBug.edge_read_go
          rw [ih, $(L `set_byte):term]))
    elabCommand (← `(command|
      @[simp] theorem $(R `Sprites.copy_scanned_loop):ident (n : Nat) (pos : UInt32) (p : Core) : $F (Sprites.copy_scanned_loop n pos p) = $F p := by
        induction n generalizing pos p with
        | zero => rfl
        | succ n ih =>
          unfold Sprites.copy_scanned_loop
          dsimp only
          repeat' split
          all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))))
    elabCommand (← `(command|
      @[simp] theorem $(R `Sprites.map_lines):ident (n i ly e : Nat) (p : Core) : $F (Sprites.map_lines n i ly e p) = $F p := by
        induction n generalizing ly p with
        | zero => rfl
        | succ n ih =>
          unfold Sprites.map_lines
          dsimp only
          repeat' split
          all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))))
    elabCommand (← `(command|
      @[simp] theorem $(R `Sprites.map_entries):ident (n i : Nat) (p : Core) : $F (Sprites.map_entries n i p) = $F p := by
        induction n generalizing i p with
        | zero => rfl
        | succ n ih =>
          unfold Sprites.map_entries
          dsimp only
          repeat' split
          all_goals (first | (simp only [ih, $(L `Sprites.map_lines):term]; done) | rfl | (simp only [ih, $(L `Sprites.map_lines):term]; (repeat' split); all_goals rfl))))
    elabCommand (← `(command|
      @[simp] theorem $(R `Sprites.sort_shift_loop):ident (ly : Nat) (ex : UInt8) (n b : Nat) (p : Core) : $F (Sprites.sort_shift ly ex n b p).1 = $F p := by
        induction n generalizing b p with
        | zero => rfl
        | succ n ih =>
          unfold Sprites.sort_shift
          dsimp only
          repeat' split
          all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))))
    elabCommand (← `(command|
      @[simp] theorem $(R `Sprites.sort_loop):ident (ly m n a : Nat) (p : Core) : $F (Sprites.sort_loop ly m n a p) = $F p := by
        induction n generalizing a p with
        | zero => rfl
        | succ n ih =>
          unfold Sprites.sort_loop
          dsimp only
          repeat' split
          all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih]; exact $(L `Sprites.sort_shift_loop):term _ _ _ _ _))))
    if full then
      keep `Lycnt.reset
      keep `Lycnt.ly_event
    keep `Palette.refresh_palettes
    keep `Palette.power_on_palettes
    keep `Palette.copy_cgb_palettes_to_dmg
    keep `Palette.dmg_palette_change
    keep `Palette.cgb_color_change
    keep `Sprites.copy_scanned
    keep `Sprites.reader_update
    keep `Sprites.change
    keep `Sprites.oam_change_source
    keep `Sprites.enable_display
    keep `Sprites.map_sprites
    keep `Sprites.sort_shift
    keep `Sprites.ensure_sorted
    keep `Sprites.do_event
    keep `Predict.tile_sprites
    elabCommand (← `(command|
      theorem $(R `Predict.mutual):ident (n : Nat) :
          (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), $F (Predict.tile n p pos tx c).1 = $F p) ∧
          (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), $F (Predict.win n p pos tx c).1 = $F p) ∧
          (∀ (p : Core) (w : UInt8) (tx : Int32), $F (Predict.next_line n p w tx).1 = $F p) ∧
          (∀ (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32), $F (Predict.m3_start_f1 n p a b c d e f).1 = $F p) ∧
          (∀ (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32), $F (Predict.m3_start_f0 n p a b c d e).1 = $F p) ∧
          (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), $F (Predict.m2_ly0 n p a b c).1 = $F p) ∧
          (∀ (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32), $F (Predict.m2_lynon0_f1 n p a b c d).1 = $F p) ∧
          (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), $F (Predict.m2_lynon0_f0 n p a b c).1 = $F p) := by
        induction n with
        | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl
        | succ n ih =>
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros
          · unfold Predict.tile
            dsimp only
            repeat' split
            all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, $(L `Predict.tile_sprites):term, $(L `Sprites.ensure_sorted):term]; done))
          · unfold Predict.win
            dsimp only
            repeat' split
            all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, $(L `Predict.tile_sprites):term, $(L `Sprites.ensure_sorted):term]; done))
          · unfold Predict.next_line
            dsimp only
            repeat' split
            all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, $(L `Predict.tile_sprites):term, $(L `Sprites.ensure_sorted):term]; done))
          · unfold Predict.m3_start_f1
            dsimp only
            repeat' split
            all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, $(L `Predict.tile_sprites):term, $(L `Sprites.ensure_sorted):term]; done))
          · unfold Predict.m3_start_f0
            dsimp only
            repeat' split
            all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, $(L `Predict.tile_sprites):term, $(L `Sprites.ensure_sorted):term]; done))
          · unfold Predict.m2_ly0
            dsimp only
            repeat' split
            all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, $(L `Predict.tile_sprites):term, $(L `Sprites.ensure_sorted):term]; done))
          · unfold Predict.m2_lynon0_f1
            dsimp only
            repeat' split
            all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, $(L `Predict.tile_sprites):term, $(L `Sprites.ensure_sorted):term]; done))
          · unfold Predict.m2_lynon0_f0
            dsimp only
            repeat' split
            all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, $(L `Predict.tile_sprites):term, $(L `Sprites.ensure_sorted):term]; done))))
    elabCommand (← `(command|
      @[simp] theorem $(R `Predict.tile):ident (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : $F (Predict.tile n p pos tx c).1 = $F p :=
        ($(L `Predict.mutual):term n).1 p pos tx c))
    elabCommand (← `(command|
      @[simp] theorem $(R `Predict.win):ident (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : $F (Predict.win n p pos tx c).1 = $F p :=
        ($(L `Predict.mutual):term n).2.1 p pos tx c))
    elabCommand (← `(command|
      @[simp] theorem $(R `Predict.next_line):ident (n : Nat) (p : Core) (w : UInt8) (tx : Int32) : $F (Predict.next_line n p w tx).1 = $F p :=
        ($(L `Predict.mutual):term n).2.2.1 p w tx))
    elabCommand (← `(command|
      @[simp] theorem $(R `Predict.m3_start_f1):ident (n : Nat) (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32) : $F (Predict.m3_start_f1 n p a b c d e f).1 = $F p :=
        ($(L `Predict.mutual):term n).2.2.2.1 p a b c d e f))
    elabCommand (← `(command|
      @[simp] theorem $(R `Predict.m3_start_f0):ident (n : Nat) (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32) : $F (Predict.m3_start_f0 n p a b c d e).1 = $F p :=
        ($(L `Predict.mutual):term n).2.2.2.2.1 p a b c d e))
    elabCommand (← `(command|
      @[simp] theorem $(R `Predict.m2_ly0):ident (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : $F (Predict.m2_ly0 n p a b c).1 = $F p :=
        ($(L `Predict.mutual):term n).2.2.2.2.2.1 p a b c))
    elabCommand (← `(command|
      @[simp] theorem $(R `Predict.m2_lynon0_f1):ident (n : Nat) (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32) : $F (Predict.m2_lynon0_f1 n p a b c d).1 = $F p :=
        ($(L `Predict.mutual):term n).2.2.2.2.2.2.1 p a b c d))
    elabCommand (← `(command|
      @[simp] theorem $(R `Predict.m2_lynon0_f0):ident (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : $F (Predict.m2_lynon0_f0 n p a b c).1 = $F p :=
        ($(L `Predict.mutual):term n).2.2.2.2.2.2.2 p a b c))
    keep `Predict.tile_cur
    keep `Predict.win_cur
    keep `Predict.load
    keep `Predict.from_state
    keep `Predict.predicted_next_xpos_time
    keep `Irqs.lyc_reg_change
    keep `Irqs.lyc_stat_change
    keep `Irqs.lyc_lyc_change
    keep `Irqs.lyc_do_event
    keep `Irqs.lyc_reschedule
    keep `Irqs.lyc_lcd_reset
    keep `Irqs.ms_lyc_change
    keep `Irqs.ms_stat_change
    keep `Irqs.ms_do_m0
    keep `Irqs.ms_do_m1
    keep `Irqs.ms_do_m2
    keep `Lcd.set_ev
    keep `Lcd.flag_irq
    keep `Lcd.flag_hdma_video
    keep `Lcd.mode3_cycles_change
    keep `Lcd.mode2_irq_event
    keep `Lcd.mem_event
    if full then
      elabCommand (← `(command|
        theorem $(R `Lcd.update_loop):ident (fuel : Nat) (p : Core) (cc : UInt64) :
            $F (Lcd.update_loop fuel p cc) = $F p := by
          induction fuel generalizing p with
          | zero => rfl
          | succ n ih =>
            simp only [Lcd.update_loop]
            repeat' split
            all_goals first
              | (rw [ih]; simp; done)
              | rfl))
      elabCommand (← `(command|
        attribute [simp] $(L `Lcd.update_loop):ident))
      elabCommand (← `(command|
        @[simp] theorem $(R `Lcd.update):ident (p : Core) (cc : UInt64) : $F (Lcd.update p cc) = $F p := by
          unfold Lcd.update
          split
          · rfl
          · simp))
      keep `Lcd.m0_time_of_current_line
      keep `Lcd.is_hdma_period
      keep `Lcd.enable_hdma
      keep `Lcd.schedule_all
    if sfx == "r717" then
      keep `Lcd.speed_change
    if full then
      keep `Lcd.stat_triggers_dmg
      keep `Lcd.lcdstat_change
      keep `Lcd.write_stat
      keep `Lcd.lyc_change
      elabCommand (← `(command|
        @[simp] theorem $(R `Lcd.get_stat):ident (p : Core) (lyc : UInt8) (cc : UInt64) : $F (Lcd.get_stat p lyc cc).1 = $F p := by
          have r : ∀ (c : Bool) (q : Core), $F (if c then Lcd.m0_time_of_current_line q cc else (q, 0)).1 = $F q := by
            intro c q
            cases c
            · rfl
            · exact $(L `Lcd.m0_time_of_current_line):term q cc
          unfold Lcd.get_stat
          cases (p.lcdc &&& 0x80 == 0)
          · exact (r _ _).trans ($(L `Lcd.update):term p cc)
          · rfl))
      keep `Lcd.get_ly_reg
      keep `Lcd.vram_readable
      keep `Lcd.vram_writable
      keep `Lcd.cgbp_accessible
      keep `Lcd.oam_readable
      keep `Lcd.oam_writable
      keep `Lcd.scx_change
      keep `Lcd.scy_change
      keep `Lcd.wx_change
      keep `Lcd.wy_change
      keep `Lcd.oam_change
      keep `Render.set_lcdc
      keep `Lcd.lcdc_change
      keep `Lcd.write_lcdc
      keep `Lcd.read_color
      elabCommand (← `(command|
        theorem $(R `Lcd.read_reg):ident (p : Core) (addr : UInt16) (cc : UInt64) : $F (Lcd.read_reg p addr cc).1 = $F p := by
          unfold Lcd.read_reg Lcd.read_reg.match_1
          repeat' refine keep_dite1 $F (fun h => ?_) (fun _ => ?_)
          · (try subst h); rfl
          · (try subst h); exact $(L `Lcd.get_stat):term p p.io_lyc cc
          · (try subst h); rfl
          · (try subst h); rfl
          · (try subst h); exact $(L `Lcd.get_ly_reg):term p cc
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
          · (try subst h); exact $(L `Lcd.read_color):term p true cc
          · (try subst h); exact $(L `Lcd.read_color):term p false cc
          · (try subst h); rfl
          · (try subst h); rfl))
      elabCommand (← `(command|
        attribute [simp] $(L `Lcd.read_reg):ident))
      keep `Lcd.cpu_read
      keep `Lcd.write_dmg_palette
      keep `Lcd.write_color
      elabCommand (← `(command|
        theorem $(R `Lcd.write_reg):ident (p : Core) (addr : UInt16) (v : UInt8) (cc : UInt64) :
            $F (Lcd.write_reg p addr v cc) = $F p := by
          unfold Lcd.write_reg Lcd.write_reg.match_1
          repeat' refine keep_dite $F (fun h => ?_) (fun _ => ?_)
          · subst h; exact $(L `Lcd.write_lcdc):term p v cc
          · subst h; exact $(L `Lcd.write_stat):term p v cc
          · subst h; exact $(L `Lcd.scy_change):term p v cc
          · subst h; exact $(L `Lcd.scx_change):term p v cc
          · subst h; exact $(L `Lcd.lyc_change):term p v cc
          · subst h; rfl
          · subst h; exact $(L `Lcd.write_dmg_palette):term p 0 v cc
          · subst h; exact $(L `Lcd.write_dmg_palette):term p 1 v cc
          · subst h; exact $(L `Lcd.write_dmg_palette):term p 2 v cc
          · subst h; exact $(L `Lcd.wy_change):term p v cc
          · subst h; exact $(L `Lcd.wx_change):term p v cc
          · subst h; show $F (if p.cgb && !p.cgb_dmg then { p with vram_bank := v &&& 1, io_vbk := 0xFE ||| v } else p) = $F p; split <;> rfl
          · subst h; show $F (if p.cgb then { p with io_bcps := v ||| 0x40 } else p) = $F p; split <;> rfl
          · subst h; show $F (if p.cgb then { p with io_ocps := v ||| 0x40 } else p) = $F p; split <;> rfl
          · subst h; exact $(L `Lcd.write_color):term p true v cc
          · subst h; exact $(L `Lcd.write_color):term p false v cc
          · subst h; show $F (if p.cgb then { p with io_opri := v ||| 0xFE } else p) = $F p; split <;> rfl
          · rfl))
      elabCommand (← `(command|
        attribute [simp] $(L `Lcd.write_reg):ident))
      keep `Lcd.cpu_write
    keep `OamBug.set_word
    keep `OamBug.copy_row
    keep `OamBug.write_corruption
    keep `OamBug.secondary
    keep `OamBug.tertiary
    keep `OamBug.quaternary
    keep `OamBug.read_corruption
    keep `OamBug.edge_read_last
    keep `OamBug.edge_read
    if full then
      keep `OamBug.trigger
    elabCommand (← `(command|
      @[simp] theorem $(R `OamBug.dmg_edge_write_go1):ident (ai n i : Nat) (p : Core) :
          $F (OamBug.dmg_edge_write_go1 ai n i p) = $F p := by
        induction n generalizing i p with
        | zero => rfl
        | succ n ih =>
          unfold OamBug.dmg_edge_write_go1
          dsimp only
          rw [ih]))
    elabCommand (← `(command|
      @[simp] theorem $(R `OamBug.dmg_edge_write_go2):ident (b n i : Nat) (p : Core) :
          $F (OamBug.dmg_edge_write_go2 b n i p) = $F p := by
        induction n generalizing i p with
        | zero => rfl
        | succ n ih =>
          unfold OamBug.dmg_edge_write_go2
          rw [ih]))
    keep `OamBug.dmg_edge_write
    if !full then
      if sfx != "ly_time" then
        keep `Lycnt.reset
        keep `Lycnt.ly_event
      if sfx == "ev_ly" then keep `Render.set_lcdc
      else keep `Lcd.schedule_all

end Ratboy.Ppu
