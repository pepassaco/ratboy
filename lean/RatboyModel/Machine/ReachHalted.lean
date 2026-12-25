/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachCc
import RatboyModel.Ppu.HaltPpu
/-! The PPU's copy of the CPU's halt flag is written only by `set_halted`: every function of the
timing core leaves it. The lemmas are those of `ReachCc`, for this field. -/

namespace Ratboy.Ppu

/-- The clock of a state, or of the state part of a result. -/
class HProj (α : Type) where cpu_halted : α → Bool
instance : HProj Core := ⟨Core.cpu_halted⟩
instance {β : Type} : HProj (Core × β) := ⟨fun r => r.1.cpu_halted⟩

/-- A state fixed by setting the times has the clock set. -/
theorem of_nat {x : Core} {b c : Bool} (h : x = setH b x) (hb : b = c) : x.cpu_halted = c := by
  rw [h]; exact hb

theorem of_nat1 {β : Type} {x : Core × β} {b c : Bool} (h : x = setH1 b x) (hb : b = c) :
    x.1.cpu_halted = c := by
  rw [h]; exact hb

open Lean Meta Elab Command in
/-- `hlt_keep f`: `f` leaves `cc`, by unfolding and the lemmas before. -/
elab "hlt_keep " f:ident : command => do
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
      let some c := core | throwError "hlt_keep: no state argument"
      let fid := mkIdent name
      let call ← `(@$fid $args*)
      let lhs ← if ret.isConstOf ``Core then `(($call).cpu_halted)
        else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(($call).1.cpu_halted)
        else throwError "hlt_keep: unsupported result"
      return (binders, ← `($lhs = Core.cpu_halted $c))
  let thm := mkIdent (`_root_ ++ name.appendAfter "_hlt")
  let fid := mkIdent name
  let evn := name.appendAfter "_halt"
  if (← getEnv).contains evn && !(name == ``Lcd.mem_event) then
    -- it commutes with setting `cc`: set it to what it is
    let (cargs, c) ← liftTermElabM do
      let info ← getConstInfo name
      forallTelescopeReducing info.type fun xs _ => do
        let mut args : Array Term := #[]
        let mut core : Option Term := none
        let mut i := 0
        for x in xs do
          let nm := mkIdent (Name.mkSimple s!"a{i}")
          i := i + 1
          args := args.push nm
          if (← x.fvarId!.getDecl).type.isConstOf ``Core && core.isNone then core := some nm
        return (args, core.get!)
    let pos ← liftTermElabM do
      let info ← getConstInfo evn
      forallTelescopeReducing info.type fun xs _ => do
        let mut i := 0
        for x in xs do
          if (← x.fvarId!.getDecl).userName.eraseMacroScopes == `hb then return i
          i := i + 1
        throwError "hlt_keep: {evn} takes no times"
    let b ← `((Core.cpu_halted $c))
    let eid := mkIdent evn
    let cargs := cargs.insertIdx! pos b
    elabCommand (← `(command| @[simp] theorem $thm $binders* : $stmt := by
      first | exact of_nat (@$eid $cargs*) rfl | exact of_nat1 (@$eid $cargs*) rfl))
  else
    elabCommand (← `(command| @[simp] theorem $thm $binders* : $stmt := by
      unfold $fid:ident
      all_goals (repeat' split)
      all_goals (first | (simp [apply_ite Prod.fst, apply_ite Core.cpu_halted]; done) | (simp [*, apply_ite Prod.fst, apply_ite Core.cpu_halted]; done) | rfl)))

end Ratboy.Ppu

namespace Ratboy.Ppu

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

@[simp] theorem refresh_ev_next_hlt (p : Core) : (Ppu.refresh_ev_next p).cpu_halted = p.cpu_halted := by
  simp only [Ppu.refresh_ev_next]

hlt_keep Render.update

@[simp] theorem set_byte_hlt (p : Core) (i : Nat) (v : UInt8) : (OamBug.set_byte p i v).cpu_halted = p.cpu_halted := by
  unfold OamBug.set_byte
  repeat' split
  all_goals rfl

@[simp] theorem Palette.set_dmg_go_hlt (which data : UInt8) (n i : Nat) (p : Core) :
    (Palette.set_dmg.go which data n i p).cpu_halted = p.cpu_halted := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.set_dmg.go
    split
    · rw [ih]; split <;> rfl
    · rfl

@[simp] theorem Palette.set_dmg_hlt' (p : Core) (which data : UInt8) :
    (Palette.set_dmg p which data).cpu_halted = p.cpu_halted := Palette.set_dmg_go_hlt _ _ _ _ _

@[simp] theorem Palette.refresh_cgb_hlt (n i : Nat) (p : Core) : (Palette.refresh_cgb n i p).cpu_halted = p.cpu_halted := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.refresh_cgb
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_bg_hlt (n i : Nat) (p : Core) : (Palette.power_on_bg n i p).cpu_halted = p.cpu_halted := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_bg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_dmg_hlt (n i : Nat) (p : Core) : (Palette.power_on_dmg n i p).cpu_halted = p.cpu_halted := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_dmg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_bg_hlt (n i : Nat) (p : Core) : (Palette.copy_bg n i p).cpu_halted = p.cpu_halted := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_bg
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_obj_hlt (n i : Nat) (p : Core) : (Palette.copy_obj n i p).cpu_halted = p.cpu_halted := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_obj
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem OamBug.write_corruption_go_hlt' (row n i : Nat) (p : Core) :
    (OamBug.write_corruption_go row n i p).cpu_halted = p.cpu_halted := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.write_corruption_go
    rw [ih, set_byte_hlt]

@[simp] theorem OamBug.copy_row_go_hlt' (a b n i : Nat) (p : Core) :
    (OamBug.copy_row_go a b n i p).cpu_halted = p.cpu_halted := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.copy_row_go
    rw [ih, set_byte_hlt]

@[simp] theorem OamBug.edge_read_go_hlt' (a n i : Nat) (p : Core) :
    (OamBug.edge_read_go a n i p).cpu_halted = p.cpu_halted := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.edge_read_go
    rw [ih, set_byte_hlt]

hlt_keep Lycnt.reset
hlt_keep Lycnt.ly_event
hlt_keep Palette.refresh_palettes
hlt_keep Palette.power_on_palettes
hlt_keep Palette.copy_cgb_palettes_to_dmg
hlt_keep Palette.dmg_palette_change
hlt_keep Palette.cgb_color_change
hlt_keep Sprites.copy_scanned
hlt_keep Sprites.reader_update
hlt_keep Sprites.change
hlt_keep Sprites.oam_change_source
hlt_keep Sprites.enable_display
hlt_keep Sprites.map_sprites
hlt_keep Sprites.sort_shift
hlt_keep Sprites.ensure_sorted
hlt_keep Sprites.do_event
hlt_keep Predict.tile_sprites
hlt_keep Predict.m3_start_f1
hlt_keep Predict.m3_start_f0
hlt_keep Predict.m2_ly0
hlt_keep Predict.m2_lynon0_f1
hlt_keep Predict.m2_lynon0_f0
hlt_keep Predict.next_line
hlt_keep Predict.tile_cur
hlt_keep Predict.win_cur
hlt_keep Predict.load
hlt_keep Predict.from_state
hlt_keep Predict.predicted_next_xpos_time
hlt_keep Irqs.lyc_reg_change
hlt_keep Irqs.lyc_stat_change
hlt_keep Irqs.lyc_lyc_change
hlt_keep Irqs.lyc_do_event
hlt_keep Irqs.lyc_reschedule
hlt_keep Irqs.lyc_lcd_reset
hlt_keep Irqs.ms_lyc_change
hlt_keep Irqs.ms_stat_change
hlt_keep Irqs.ms_do_m0
hlt_keep Irqs.ms_do_m1
hlt_keep Irqs.ms_do_m2
hlt_keep Lcd.set_ev
hlt_keep Lcd.flag_irq
hlt_keep Lcd.flag_hdma_video
hlt_keep Lcd.mode3_cycles_change
hlt_keep Lcd.mode2_irq_event
hlt_keep Lcd.mem_event

theorem Lcd.update_loop_hlt (fuel : Nat) (p : Core) (cc : UInt64) :
    (Lcd.update_loop fuel p cc).cpu_halted = p.cpu_halted := by
  induction fuel generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Lcd.update_loop]
    repeat' split
    all_goals first
      | (rw [ih]; simp; done)
      | rfl

attribute [simp] Lcd.update_loop_hlt

@[simp] theorem Lcd.update_hlt (p : Core) (cc : UInt64) : (Lcd.update p cc).cpu_halted = p.cpu_halted := by
  unfold Lcd.update
  split
  · rfl
  · simp

hlt_keep Lcd.m0_time_of_current_line
hlt_keep Lcd.is_hdma_period
hlt_keep Lcd.enable_hdma
hlt_keep Lcd.schedule_all
hlt_keep Lcd.speed_change
hlt_keep Lcd.stat_triggers_dmg
hlt_keep Lcd.lcdstat_change
hlt_keep Lcd.write_stat
hlt_keep Lcd.lyc_change
@[simp] theorem Lcd.get_stat_hlt (p : Core) (lyc : UInt8) (cc : UInt64) : (Lcd.get_stat p lyc cc).1.cpu_halted = p.cpu_halted := by
  have r : ∀ (c : Bool) (q : Core), (if c then Lcd.m0_time_of_current_line q cc else (q, 0)).1.cpu_halted = q.cpu_halted := by
    intro c q
    cases c
    · rfl
    · exact Lcd.m0_time_of_current_line_hlt q cc
  unfold Lcd.get_stat
  cases (p.lcdc &&& 0x80 == 0)
  · exact (r _ _).trans (Lcd.update_hlt p cc)
  · rfl
hlt_keep Lcd.get_ly_reg
hlt_keep Lcd.vram_readable
hlt_keep Lcd.vram_writable
hlt_keep Lcd.cgbp_accessible
hlt_keep Lcd.oam_readable
hlt_keep Lcd.oam_writable
hlt_keep Lcd.scx_change
hlt_keep Lcd.scy_change
hlt_keep Lcd.wx_change
hlt_keep Lcd.wy_change
hlt_keep Lcd.oam_change
hlt_keep Render.set_lcdc
hlt_keep Lcd.lcdc_change
hlt_keep Lcd.write_lcdc
hlt_keep Lcd.read_color
theorem hl_dite {c : Prop} [Decidable c] {t : c → Core} {e : ¬c → Core} {x : Bool}
    (h1 : ∀ h, (t h).cpu_halted = x) (h2 : ∀ h, (e h).cpu_halted = x) : (dite c t e).cpu_halted = x := by
  split
  · exact h1 _
  · exact h2 _

theorem hl_dite1 {β : Type} {c : Prop} [Decidable c] {t : c → Core × β} {e : ¬c → Core × β} {x : Bool}
    (h1 : ∀ h, (t h).1.cpu_halted = x) (h2 : ∀ h, (e h).1.cpu_halted = x) : (dite c t e).1.cpu_halted = x := by
  split
  · exact h1 _
  · exact h2 _

theorem Lcd.read_reg_hlt (p : Core) (addr : UInt16) (cc : UInt64) : (Lcd.read_reg p addr cc).1.cpu_halted = p.cpu_halted := by
  unfold Lcd.read_reg Lcd.read_reg.match_1
  repeat' refine hl_dite1 (fun h => ?_) (fun _ => ?_)
  · (try subst h); rfl
  · (try subst h); exact Lcd.get_stat_hlt p p.io_lyc cc
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); exact Lcd.get_ly_reg_hlt p cc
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
  · (try subst h); exact Lcd.read_color_hlt p true cc
  · (try subst h); exact Lcd.read_color_hlt p false cc
  · (try subst h); rfl
  · (try subst h); rfl
attribute [simp] Lcd.read_reg_hlt
hlt_keep Lcd.cpu_read
hlt_keep Lcd.write_dmg_palette
hlt_keep Lcd.write_color
theorem Lcd.write_reg_hlt (p : Core) (addr : UInt16) (v : UInt8) (cc : UInt64) :
    (Lcd.write_reg p addr v cc).cpu_halted = p.cpu_halted := by
  unfold Lcd.write_reg Lcd.write_reg.match_1
  repeat' refine hl_dite (fun h => ?_) (fun _ => ?_)
  · subst h; exact Lcd.write_lcdc_hlt p v cc
  · subst h; exact Lcd.write_stat_hlt p v cc
  · subst h; exact Lcd.scy_change_hlt p v cc
  · subst h; exact Lcd.scx_change_hlt p v cc
  · subst h; exact Lcd.lyc_change_hlt p v cc
  · subst h; rfl
  · subst h; exact Lcd.write_dmg_palette_hlt p 0 v cc
  · subst h; exact Lcd.write_dmg_palette_hlt p 1 v cc
  · subst h; exact Lcd.write_dmg_palette_hlt p 2 v cc
  · subst h; exact Lcd.wy_change_hlt p v cc
  · subst h; exact Lcd.wx_change_hlt p v cc
  · subst h; show Core.cpu_halted (if p.cgb && !p.cgb_dmg then { p with vram_bank := v &&& 1, io_vbk := 0xFE ||| v } else p) = p.cpu_halted; split <;> rfl
  · subst h; show Core.cpu_halted (if p.cgb then { p with io_bcps := v ||| 0x40 } else p) = p.cpu_halted; split <;> rfl
  · subst h; show Core.cpu_halted (if p.cgb then { p with io_ocps := v ||| 0x40 } else p) = p.cpu_halted; split <;> rfl
  · subst h; exact Lcd.write_color_hlt p true v cc
  · subst h; exact Lcd.write_color_hlt p false v cc
  · subst h; show Core.cpu_halted (if p.cgb then { p with io_opri := v ||| 0xFE } else p) = p.cpu_halted; split <;> rfl
  · rfl
attribute [simp] Lcd.write_reg_hlt
hlt_keep Lcd.cpu_write
hlt_keep Lcd.position_state
theorem Lcd.post_boot_hlt (p : Core) (compat : Bool) (vc : UInt64) : (Lcd.post_boot p compat vc).cpu_halted = p.cpu_halted := by
  unfold Lcd.post_boot
  extract_lets cc0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 nw rr q12 q13 q14 q15 q16 q17 q18 st q19 q20 q21
  have h_q1 : q1.cpu_halted = p.cpu_halted := by
    simp only [q1]
    all_goals (repeat' split)
    all_goals (try simp )
  have h_q2 : q2.cpu_halted = p.cpu_halted := by
    simp only [q2]
    all_goals (repeat' split)
    all_goals (try simp [h_q1])
  have h_q3 : q3.cpu_halted = p.cpu_halted := by
    simp only [q3]
    all_goals (repeat' split)
    all_goals (try simp [h_q2])
  have h_q4 : q4.cpu_halted = p.cpu_halted := by
    simp only [q4]
    all_goals (repeat' split)
    all_goals (try simp [h_q3])
  have h_q5 : q5.cpu_halted = p.cpu_halted := by
    simp only [q5]
    all_goals (repeat' split)
    all_goals (try simp [h_q4])
  have h_q6 : q6.cpu_halted = p.cpu_halted := by
    simp only [q6]
    all_goals (repeat' split)
    all_goals (try simp [h_q5])
  have h_q7 : q7.cpu_halted = p.cpu_halted := by
    simp only [q7]
    all_goals (repeat' split)
    all_goals (try simp [h_q6])
  have h_q8 : q8.cpu_halted = p.cpu_halted := by
    simp only [q8]
    all_goals (repeat' split)
    all_goals (try simp [h_q7])
  have h_q9 : q9.cpu_halted = p.cpu_halted := by
    simp only [q9]
    all_goals (repeat' split)
    all_goals (try simp [h_q8])
  have h_q10 : q10.cpu_halted = p.cpu_halted := by
    simp only [q10]
    all_goals (repeat' split)
    all_goals (try simp [h_q9])
  have h_q11 : q11.cpu_halted = p.cpu_halted := by
    simp only [q11]
    all_goals (repeat' split)
    all_goals (try simp [h_q10])
  have h_q12 : q12.cpu_halted = p.cpu_halted := by
    simp only [q12, rr]
    all_goals (repeat' split)
    all_goals (try simp [h_q11])
  have h_q13 : q13.cpu_halted = p.cpu_halted := by
    simp only [q13]
    all_goals (repeat' split)
    all_goals (try simp [h_q12])
  have h_q14 : q14.cpu_halted = p.cpu_halted := by
    simp only [q14]
    all_goals (repeat' split)
    all_goals (try simp [h_q13])
  have h_q15 : q15.cpu_halted = p.cpu_halted := by
    simp only [q15]
    all_goals (repeat' split)
    all_goals (try simp [h_q14])
  have h_q16 : q16.cpu_halted = p.cpu_halted := by
    simp only [q16]
    all_goals (repeat' split)
    all_goals (try simp [h_q15])
  have h_q17 : q17.cpu_halted = p.cpu_halted := by
    simp only [q17]
    all_goals (repeat' split)
    all_goals (try simp [h_q16])
  have h_q18 : q18.cpu_halted = p.cpu_halted := by
    simp only [q18]
    all_goals (repeat' split)
    all_goals (try simp [h_q17])
  have h_st : st.cpu_halted = p.cpu_halted := by
    simp only [st]
    all_goals (repeat' split)
    all_goals (try simp [h_q18])
  have h_q20 : q20.cpu_halted = p.cpu_halted := by
    simp only [q20]
    all_goals (repeat' split)
    all_goals (try simp [h_st])
  have h_q21 : q21.cpu_halted = p.cpu_halted := by
    simp only [q21]
    all_goals (repeat' split)
    all_goals (try simp [h_q20])
  rw [Palette.refresh_palettes_hlt]; exact h_q21
hlt_keep OamBug.set_word
hlt_keep OamBug.copy_row
hlt_keep OamBug.write_corruption
hlt_keep OamBug.secondary
hlt_keep OamBug.tertiary
hlt_keep OamBug.quaternary
hlt_keep OamBug.read_corruption
hlt_keep OamBug.edge_read_last
hlt_keep OamBug.edge_read
hlt_keep OamBug.trigger
@[simp] theorem OamBug.dmg_edge_write_go1_hlt (ai n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go1 ai n i p).cpu_halted = p.cpu_halted := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go1
    dsimp only
    rw [ih]

@[simp] theorem OamBug.dmg_edge_write_go2_hlt (b n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go2 b n i p).cpu_halted = p.cpu_halted := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go2
    rw [ih]

hlt_keep OamBug.dmg_edge_write

end Ratboy.Ppu
