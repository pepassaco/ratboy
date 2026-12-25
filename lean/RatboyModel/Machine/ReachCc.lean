/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.QuickObs
import RatboyModel.Ppu.EvLcd
/-! The PPU's clock `cc` is written only by a dot: every function of the timing core leaves it. -/

namespace Ratboy.Ppu

/-- The clock of a state, or of the state part of a result. -/
class Proj (α : Type) where cc : α → UInt64
instance : Proj Core := ⟨Core.cc⟩
instance {β : Type} : Proj (Core × β) := ⟨fun r => r.1.cc⟩

/-- A state fixed by setting the times has the clock set. -/
theorem of_evn {x : Core} {b : UInt64 × UInt64} {c : UInt64} (h : x = setE b x) (hb : b.1 = c) :
    x.cc = c := by
  rw [h]; exact hb

theorem of_evn1 {β : Type} {x : Core × β} {b : UInt64 × UInt64} {c : UInt64} (h : x = setE1 b x)
    (hb : b.1 = c) : x.1.cc = c := by
  rw [h]; exact hb

open Lean Meta Elab Command in
/-- `cc_keep f`: `f` leaves `cc`, by unfolding and the lemmas before. -/
elab "cc_keep " f:ident : command => do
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
      let some c := core | throwError "cc_keep: no state argument"
      let fid := mkIdent name
      let call ← `(@$fid $args*)
      let lhs ← if ret.isConstOf ``Core then `(($call).cc)
        else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(($call).1.cc)
        else throwError "cc_keep: unsupported result"
      return (binders, ← `($lhs = Core.cc $c))
  let thm := mkIdent (`_root_ ++ name.appendAfter "_cc")
  let fid := mkIdent name
  let evn := name.appendAfter "_evn"
  if (← getEnv).contains evn then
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
          if (← x.fvarId!.getDecl).type.isAppOf ``Prod then return i
          i := i + 1
        throwError "cc_keep: {evn} takes no times"
    let b ← `((Core.cc $c, Core.ev_next $c))
    let eid := mkIdent evn
    let cargs := cargs.insertIdx! pos b
    elabCommand (← `(command| @[simp] theorem $thm $binders* : $stmt := by
      first | exact of_evn (@$eid $cargs*) rfl | exact of_evn1 (@$eid $cargs*) rfl))
  else
    elabCommand (← `(command| @[simp] theorem $thm $binders* : $stmt := by
      unfold $fid:ident
      all_goals (repeat' split)
      all_goals (first | (simp [apply_ite Prod.fst, apply_ite Core.cc]; done) | (simp [*, apply_ite Prod.fst, apply_ite Core.cc]; done) | rfl)))

end Ratboy.Ppu

namespace Ratboy.Ppu

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

@[simp] theorem refresh_ev_next_cc (p : Core) : (Ppu.refresh_ev_next p).cc = p.cc := by
  simp only [Ppu.refresh_ev_next]

@[simp] theorem Render.update_cc (p : Core) (cc : UInt64) : (Render.update p cc).cc = p.cc :=
  congrArg LcdView.cc (Render.update_lcdView p cc)

@[simp] theorem set_byte_cc (p : Core) (i : Nat) (v : UInt8) : (OamBug.set_byte p i v).cc = p.cc := by
  unfold OamBug.set_byte
  repeat' split
  all_goals rfl

@[simp] theorem Palette.set_dmg_go_cc (which data : UInt8) (n i : Nat) (p : Core) :
    (Palette.set_dmg.go which data n i p).cc = p.cc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.set_dmg.go
    split
    · rw [ih]; split <;> rfl
    · rfl

@[simp] theorem Palette.set_dmg_cc' (p : Core) (which data : UInt8) :
    (Palette.set_dmg p which data).cc = p.cc := Palette.set_dmg_go_cc _ _ _ _ _

@[simp] theorem Palette.refresh_cgb_cc (n i : Nat) (p : Core) : (Palette.refresh_cgb n i p).cc = p.cc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.refresh_cgb
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_bg_cc (n i : Nat) (p : Core) : (Palette.power_on_bg n i p).cc = p.cc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_bg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.power_on_dmg_cc (n i : Nat) (p : Core) : (Palette.power_on_dmg n i p).cc = p.cc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.power_on_dmg
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_bg_cc (n i : Nat) (p : Core) : (Palette.copy_bg n i p).cc = p.cc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_bg
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem Palette.copy_obj_cc (n i : Nat) (p : Core) : (Palette.copy_obj n i p).cc = p.cc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_obj
    dsimp only
    split
    · rw [ih]
    · rfl

@[simp] theorem OamBug.write_corruption_go_cc' (row n i : Nat) (p : Core) :
    (OamBug.write_corruption_go row n i p).cc = p.cc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.write_corruption_go
    rw [ih, set_byte_cc]

@[simp] theorem OamBug.copy_row_go_cc' (a b n i : Nat) (p : Core) :
    (OamBug.copy_row_go a b n i p).cc = p.cc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.copy_row_go
    rw [ih, set_byte_cc]

@[simp] theorem OamBug.edge_read_go_cc' (a n i : Nat) (p : Core) :
    (OamBug.edge_read_go a n i p).cc = p.cc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.edge_read_go
    rw [ih, set_byte_cc]

cc_keep Lycnt.reset
cc_keep Lycnt.ly_event
cc_keep Palette.refresh_palettes
cc_keep Palette.power_on_palettes
cc_keep Palette.copy_cgb_palettes_to_dmg
cc_keep Palette.dmg_palette_change
cc_keep Palette.cgb_color_change
cc_keep Sprites.copy_scanned
cc_keep Sprites.reader_update
cc_keep Sprites.change
cc_keep Sprites.oam_change_source
cc_keep Sprites.enable_display
cc_keep Sprites.map_sprites
cc_keep Sprites.sort_shift
cc_keep Sprites.ensure_sorted
cc_keep Sprites.do_event
cc_keep Predict.tile_sprites
cc_keep Predict.m3_start_f1
cc_keep Predict.m3_start_f0
cc_keep Predict.m2_ly0
cc_keep Predict.m2_lynon0_f1
cc_keep Predict.m2_lynon0_f0
cc_keep Predict.next_line
cc_keep Predict.tile_cur
cc_keep Predict.win_cur
cc_keep Predict.load
cc_keep Predict.from_state
cc_keep Predict.predicted_next_xpos_time
cc_keep Irqs.lyc_reg_change
cc_keep Irqs.lyc_stat_change
cc_keep Irqs.lyc_lyc_change
cc_keep Irqs.lyc_do_event
cc_keep Irqs.lyc_reschedule
cc_keep Irqs.lyc_lcd_reset
cc_keep Irqs.ms_lyc_change
cc_keep Irqs.ms_stat_change
cc_keep Irqs.ms_do_m0
cc_keep Irqs.ms_do_m1
cc_keep Irqs.ms_do_m2
cc_keep Lcd.set_ev
cc_keep Lcd.flag_irq
cc_keep Lcd.flag_hdma_video
cc_keep Lcd.mode3_cycles_change
cc_keep Lcd.mode2_irq_event
cc_keep Lcd.mem_event

theorem Lcd.update_loop_cc (fuel : Nat) (p : Core) (cc : UInt64) :
    (Lcd.update_loop fuel p cc).cc = p.cc := by
  induction fuel generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Lcd.update_loop]
    repeat' split
    all_goals first
      | (rw [ih]; simp; done)
      | rfl

attribute [simp] Lcd.update_loop_cc

@[simp] theorem Lcd.update_cc (p : Core) (cc : UInt64) : (Lcd.update p cc).cc = p.cc := by
  unfold Lcd.update
  split
  · rfl
  · simp

cc_keep Lcd.m0_time_of_current_line
cc_keep Lcd.is_hdma_period
cc_keep Lcd.enable_hdma
cc_keep Lcd.schedule_all
cc_keep Lcd.speed_change
cc_keep Lcd.stat_triggers_dmg
cc_keep Lcd.lcdstat_change
cc_keep Lcd.write_stat
cc_keep Lcd.lyc_change
@[simp] theorem Lcd.get_stat_cc (p : Core) (lyc : UInt8) (cc : UInt64) : (Lcd.get_stat p lyc cc).1.cc = p.cc := by
  have r : ∀ (c : Bool) (q : Core), (if c then Lcd.m0_time_of_current_line q cc else (q, 0)).1.cc = q.cc := by
    intro c q
    cases c
    · rfl
    · exact Lcd.m0_time_of_current_line_cc q cc
  unfold Lcd.get_stat
  cases (p.lcdc &&& 0x80 == 0)
  · exact (r _ _).trans (Lcd.update_cc p cc)
  · rfl
cc_keep Lcd.get_ly_reg
cc_keep Lcd.vram_readable
cc_keep Lcd.vram_writable
cc_keep Lcd.cgbp_accessible
cc_keep Lcd.oam_readable
cc_keep Lcd.oam_writable
cc_keep Lcd.scx_change
cc_keep Lcd.scy_change
cc_keep Lcd.wx_change
cc_keep Lcd.wy_change
cc_keep Lcd.oam_change
cc_keep Render.set_lcdc
cc_keep Lcd.lcdc_change
cc_keep Lcd.write_lcdc
cc_keep Lcd.read_color
theorem cc_dite {c : Prop} [Decidable c] {t : c → Core} {e : ¬c → Core} {x : UInt64}
    (h1 : ∀ h, (t h).cc = x) (h2 : ∀ h, (e h).cc = x) : (dite c t e).cc = x := by
  split
  · exact h1 _
  · exact h2 _

theorem cc_dite1 {β : Type} {c : Prop} [Decidable c] {t : c → Core × β} {e : ¬c → Core × β} {x : UInt64}
    (h1 : ∀ h, (t h).1.cc = x) (h2 : ∀ h, (e h).1.cc = x) : (dite c t e).1.cc = x := by
  split
  · exact h1 _
  · exact h2 _

theorem Lcd.read_reg_cc (p : Core) (addr : UInt16) (cc : UInt64) : (Lcd.read_reg p addr cc).1.cc = p.cc := by
  unfold Lcd.read_reg Lcd.read_reg.match_1
  repeat' refine cc_dite1 (fun h => ?_) (fun _ => ?_)
  · (try subst h); rfl
  · (try subst h); exact Lcd.get_stat_cc p p.io_lyc cc
  · (try subst h); rfl
  · (try subst h); rfl
  · (try subst h); exact Lcd.get_ly_reg_cc p cc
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
  · (try subst h); exact Lcd.read_color_cc p true cc
  · (try subst h); exact Lcd.read_color_cc p false cc
  · (try subst h); rfl
  · (try subst h); rfl
attribute [simp] Lcd.read_reg_cc
cc_keep Lcd.cpu_read
cc_keep Lcd.write_dmg_palette
cc_keep Lcd.write_color
theorem Lcd.write_reg_cc (p : Core) (addr : UInt16) (v : UInt8) (cc : UInt64) :
    (Lcd.write_reg p addr v cc).cc = p.cc := by
  unfold Lcd.write_reg Lcd.write_reg.match_1
  repeat' refine cc_dite (fun h => ?_) (fun _ => ?_)
  · subst h; exact Lcd.write_lcdc_cc p v cc
  · subst h; exact Lcd.write_stat_cc p v cc
  · subst h; exact Lcd.scy_change_cc p v cc
  · subst h; exact Lcd.scx_change_cc p v cc
  · subst h; exact Lcd.lyc_change_cc p v cc
  · subst h; rfl
  · subst h; exact Lcd.write_dmg_palette_cc p 0 v cc
  · subst h; exact Lcd.write_dmg_palette_cc p 1 v cc
  · subst h; exact Lcd.write_dmg_palette_cc p 2 v cc
  · subst h; exact Lcd.wy_change_cc p v cc
  · subst h; exact Lcd.wx_change_cc p v cc
  · subst h; show Core.cc (if p.cgb && !p.cgb_dmg then { p with vram_bank := v &&& 1, io_vbk := 0xFE ||| v } else p) = p.cc; split <;> rfl
  · subst h; show Core.cc (if p.cgb then { p with io_bcps := v ||| 0x40 } else p) = p.cc; split <;> rfl
  · subst h; show Core.cc (if p.cgb then { p with io_ocps := v ||| 0x40 } else p) = p.cc; split <;> rfl
  · subst h; exact Lcd.write_color_cc p true v cc
  · subst h; exact Lcd.write_color_cc p false v cc
  · subst h; show Core.cc (if p.cgb then { p with io_opri := v ||| 0xFE } else p) = p.cc; split <;> rfl
  · rfl
attribute [simp] Lcd.write_reg_cc
cc_keep Lcd.cpu_write
cc_keep Lcd.position_state
theorem Lcd.post_boot_cc (p : Core) (compat : Bool) (vc : UInt64) : (Lcd.post_boot p compat vc).cc = p.cc := by
  unfold Lcd.post_boot
  extract_lets cc0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10 q11 nw rr q12 q13 q14 q15 q16 q17 q18 st q19 q20 q21
  have h_q1 : q1.cc = p.cc := by
    simp only [q1]
    all_goals (repeat' split)
    all_goals (try simp )
  have h_q2 : q2.cc = p.cc := by
    simp only [q2]
    all_goals (repeat' split)
    all_goals (try simp [h_q1])
  have h_q3 : q3.cc = p.cc := by
    simp only [q3]
    all_goals (repeat' split)
    all_goals (try simp [h_q2])
  have h_q4 : q4.cc = p.cc := by
    simp only [q4]
    all_goals (repeat' split)
    all_goals (try simp [h_q3])
  have h_q5 : q5.cc = p.cc := by
    simp only [q5]
    all_goals (repeat' split)
    all_goals (try simp [h_q4])
  have h_q6 : q6.cc = p.cc := by
    simp only [q6]
    all_goals (repeat' split)
    all_goals (try simp [h_q5])
  have h_q7 : q7.cc = p.cc := by
    simp only [q7]
    all_goals (repeat' split)
    all_goals (try simp [h_q6])
  have h_q8 : q8.cc = p.cc := by
    simp only [q8]
    all_goals (repeat' split)
    all_goals (try simp [h_q7])
  have h_q9 : q9.cc = p.cc := by
    simp only [q9]
    all_goals (repeat' split)
    all_goals (try simp [h_q8])
  have h_q10 : q10.cc = p.cc := by
    simp only [q10]
    all_goals (repeat' split)
    all_goals (try simp [h_q9])
  have h_q11 : q11.cc = p.cc := by
    simp only [q11]
    all_goals (repeat' split)
    all_goals (try simp [h_q10])
  have h_q12 : q12.cc = p.cc := by
    simp only [q12, rr]
    all_goals (repeat' split)
    all_goals (try simp [h_q11])
  have h_q13 : q13.cc = p.cc := by
    simp only [q13]
    all_goals (repeat' split)
    all_goals (try simp [h_q12])
  have h_q14 : q14.cc = p.cc := by
    simp only [q14]
    all_goals (repeat' split)
    all_goals (try simp [h_q13])
  have h_q15 : q15.cc = p.cc := by
    simp only [q15]
    all_goals (repeat' split)
    all_goals (try simp [h_q14])
  have h_q16 : q16.cc = p.cc := by
    simp only [q16]
    all_goals (repeat' split)
    all_goals (try simp [h_q15])
  have h_q17 : q17.cc = p.cc := by
    simp only [q17]
    all_goals (repeat' split)
    all_goals (try simp [h_q16])
  have h_q18 : q18.cc = p.cc := by
    simp only [q18]
    all_goals (repeat' split)
    all_goals (try simp [h_q17])
  have h_st : st.cc = p.cc := by
    simp only [st]
    all_goals (repeat' split)
    all_goals (try simp [h_q18])
  have h_q20 : q20.cc = p.cc := by
    simp only [q20]
    all_goals (repeat' split)
    all_goals (try simp [h_st])
  have h_q21 : q21.cc = p.cc := by
    simp only [q21]
    all_goals (repeat' split)
    all_goals (try simp [h_q20])
  rw [Palette.refresh_palettes_cc]; exact h_q21
cc_keep OamBug.set_word
cc_keep OamBug.copy_row
cc_keep OamBug.write_corruption
cc_keep OamBug.secondary
cc_keep OamBug.tertiary
cc_keep OamBug.quaternary
cc_keep OamBug.read_corruption
cc_keep OamBug.edge_read_last
cc_keep OamBug.edge_read
cc_keep OamBug.trigger
@[simp] theorem OamBug.dmg_edge_write_go1_cc (ai n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go1 ai n i p).cc = p.cc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go1
    dsimp only
    rw [ih]

@[simp] theorem OamBug.dmg_edge_write_go2_cc (b n i : Nat) (p : Core) :
    (OamBug.dmg_edge_write_go2 b n i p).cc = p.cc := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold OamBug.dmg_edge_write_go2
    rw [ih]

cc_keep OamBug.dmg_edge_write

end Ratboy.Ppu
