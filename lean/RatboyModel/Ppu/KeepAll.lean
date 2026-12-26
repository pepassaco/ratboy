/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.KeepNat
/-! `kh` lemmas for the PPU callees of `LCD` and `PPU`: the field `oam_dma` is preserved. The
recursive helpers (fuel loops and the `Predict` mutual block) are proved by induction on the fuel;
`Sprites.oam_change_source` writes `oam_dma` and is not covered (it is only called by
`Ppu.set_oam_dma`). -/


namespace Ratboy.Ppu

/-- One step of a fuel loop: unfold, then push the projection through `if`/`match`, using the
induction hypotheses and the `kh` set. -/
macro "keep_loop" : tactic =>
  `(tactic| ((try simp only [*, od_ite, fst_ite, kh_ite_self, kh]) <;>
      (repeat' (split <;> (try simp only [*, od_ite, fst_ite, kh_ite_self, kh]))) <;> (try rfl)))

-- Lycnt
keep_nat Lycnt.reset
keep_nat Lycnt.ly_event

-- Irqs
keep_nat Irqs.lyc_reg_change
keep_nat Irqs.lyc_stat_change
keep_nat Irqs.lyc_lyc_change
keep_nat Irqs.lyc_do_event
keep_nat Irqs.lyc_reschedule
keep_nat Irqs.lyc_lcd_reset
keep_nat Irqs.ms_lyc_change
keep_nat Irqs.ms_stat_change
keep_nat Irqs.ms_do_m0
keep_nat Irqs.ms_do_m1
keep_nat Irqs.ms_do_m2

-- Palette
keep_nat Palette.set_dmg.go by 2

keep_nat Palette.refresh_cgb by 0

keep_nat Palette.power_on_bg by 0

keep_nat Palette.power_on_dmg by 0

keep_nat Palette.copy_bg by 0

keep_nat Palette.copy_obj by 0

keep_nat Palette.set_dmg
keep_nat Palette.refresh_palettes
keep_nat Palette.power_on_palettes
keep_nat Palette.copy_cgb_palettes_to_dmg
keep_nat Palette.dmg_palette_change
keep_nat Palette.cgb_color_change

-- Sprites
keep_nat Sprites.copy_scanned_loop by 0

keep_nat Sprites.map_lines by 0

keep_nat Sprites.map_entries by 0

keep_nat Sprites.sort_shift by 2

keep_nat Sprites.sort_loop by 2

keep_nat Sprites.copy_scanned
keep_nat Sprites.reader_update
keep_nat Sprites.change
keep_nat Sprites.enable_display
keep_nat Sprites.map_sprites
keep_nat Sprites.ensure_sorted
keep_nat Sprites.do_event

-- Predict
keep_nat Predict.tile_sprites

theorem Predict.mutual_od : ∀ n : Nat,
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32),
      (Predict.tile n p pos tx c).1.oam_dma = p.oam_dma) ∧
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32),
      (Predict.win n p pos tx c).1.oam_dma = p.oam_dma) ∧
    (∀ (p : Core) (wds : UInt8) (tx : Int32), (Predict.next_line n p wds tx).1.oam_dma = p.oam_dma) ∧
    (∀ (p : Core) (xpos : UInt32) (ly wds : UInt8) (wm : Bool) (tx : Int32) (c : UInt32),
      (Predict.m3_start_f1 n p xpos ly wm wds tx c).1.oam_dma = p.oam_dma) ∧
    (∀ (p : Core) (ly wds : UInt8) (wm : Bool) (tx : Int32) (c : UInt32),
      (Predict.m3_start_f0 n p ly wm wds tx c).1.oam_dma = p.oam_dma) ∧
    (∀ (p : Core) (wds : UInt8) (tx : Int32) (c : UInt32),
      (Predict.m2_ly0 n p wds tx c).1.oam_dma = p.oam_dma) ∧
    (∀ (p : Core) (wm : Bool) (wds : UInt8) (tx : Int32) (c : UInt32),
      (Predict.m2_lynon0_f1 n p wm wds tx c).1.oam_dma = p.oam_dma) ∧
    (∀ (p : Core) (wds : UInt8) (tx : Int32) (c : UInt32),
      (Predict.m2_lynon0_f0 n p wds tx c).1.oam_dma = p.oam_dma) := by
  intro n
  induction n with
  | zero =>
    simp only [Predict.tile, Predict.win, Predict.next_line, Predict.m3_start_f1,
      Predict.m3_start_f0, Predict.m2_ly0, Predict.m2_lynon0_f1, Predict.m2_lynon0_f0,
      implies_true, and_self]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    simp only [Predict.tile, Predict.win, Predict.next_line, Predict.m3_start_f1,
      Predict.m3_start_f0, Predict.m2_ly0, Predict.m2_lynon0_f1, Predict.m2_lynon0_f0]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      keep_loop

@[kh] theorem Predict.tile_od : ∀ (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32),
    (Predict.tile n p pos tx c).1.oam_dma = p.oam_dma := fun n => (Predict.mutual_od n).1
@[kh] theorem Predict.win_od : ∀ (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32),
    (Predict.win n p pos tx c).1.oam_dma = p.oam_dma := fun n => (Predict.mutual_od n).2.1
@[kh] theorem Predict.next_line_od : ∀ (n : Nat) (p : Core) (wds : UInt8) (tx : Int32),
    (Predict.next_line n p wds tx).1.oam_dma = p.oam_dma := fun n => (Predict.mutual_od n).2.2.1
@[kh] theorem Predict.m3_start_f1_od : ∀ (n : Nat) (p : Core) (xpos : UInt32) (ly wds : UInt8)
    (wm : Bool) (tx : Int32) (c : UInt32),
    (Predict.m3_start_f1 n p xpos ly wm wds tx c).1.oam_dma = p.oam_dma :=
  fun n => (Predict.mutual_od n).2.2.2.1
@[kh] theorem Predict.m3_start_f0_od : ∀ (n : Nat) (p : Core) (ly wds : UInt8) (wm : Bool)
    (tx : Int32) (c : UInt32),
    (Predict.m3_start_f0 n p ly wm wds tx c).1.oam_dma = p.oam_dma :=
  fun n => (Predict.mutual_od n).2.2.2.2.1
@[kh] theorem Predict.m2_ly0_od : ∀ (n : Nat) (p : Core) (wds : UInt8) (tx : Int32) (c : UInt32),
    (Predict.m2_ly0 n p wds tx c).1.oam_dma = p.oam_dma :=
  fun n => (Predict.mutual_od n).2.2.2.2.2.1
@[kh] theorem Predict.m2_lynon0_f1_od : ∀ (n : Nat) (p : Core) (wm : Bool) (wds : UInt8)
    (tx : Int32) (c : UInt32),
    (Predict.m2_lynon0_f1 n p wm wds tx c).1.oam_dma = p.oam_dma :=
  fun n => (Predict.mutual_od n).2.2.2.2.2.2.1
@[kh] theorem Predict.m2_lynon0_f0_od : ∀ (n : Nat) (p : Core) (wds : UInt8) (tx : Int32)
    (c : UInt32),
    (Predict.m2_lynon0_f0 n p wds tx c).1.oam_dma = p.oam_dma :=
  fun n => (Predict.mutual_od n).2.2.2.2.2.2.2

keep_nat Predict.tile_cur
keep_nat Predict.win_cur
keep_nat Predict.load
keep_nat Predict.from_state
keep_nat Predict.predicted_next_xpos_time

-- Lcd
keep_nat Lcd.set_ev
keep_nat Lcd.flag_irq
keep_nat Lcd.flag_hdma_video
keep_nat Lcd.mode3_cycles_change
keep_nat Lcd.mode2_irq_event
keep_nat Lcd.mem_event

keep_nat Lcd.update_loop by 0

keep_nat Render.set_lcdc
keep_nat Lcd.update
keep_nat Lcd.m0_time_of_current_line
keep_nat Lcd.is_hdma_period
keep_nat Lcd.enable_hdma
keep_nat Lcd.schedule_all
keep_nat Lcd.speed_change
keep_nat Lcd.stat_triggers_dmg
keep_nat Lcd.lcdstat_change
keep_nat Lcd.write_stat
keep_nat Lcd.lyc_change
keep_nat Lcd.get_stat
keep_nat Lcd.get_ly_reg
keep_nat Lcd.vram_readable
keep_nat Lcd.vram_writable
keep_nat Lcd.cgbp_accessible
keep_nat Lcd.oam_readable
keep_nat Lcd.oam_writable
keep_nat Lcd.scx_change
keep_nat Lcd.scy_change
keep_nat Lcd.wx_change
keep_nat Lcd.wy_change
keep_nat Lcd.oam_change
keep_nat Lcd.lcdc_change
keep_nat Lcd.write_lcdc
keep_nat Lcd.read_color

keep_nat Lcd.write_dmg_palette
keep_nat Lcd.write_color

keep_nat Lcd.position_state
@[kh] theorem Lcd.post_boot_od (p : Core) (compat : Bool) (vc : UInt64) :
    (Lcd.post_boot p compat vc).oam_dma = p.oam_dma := by
  unfold Lcd.post_boot; dsimp only; keep_tac

-- OamBug
keep_nat OamBug.set_byte
keep_nat OamBug.set_word

keep_nat OamBug.write_corruption_go by 1

keep_nat OamBug.copy_row_go by 2

keep_nat OamBug.edge_read_go by 1

keep_nat OamBug.dmg_edge_write_go1 by 1

keep_nat OamBug.dmg_edge_write_go2 by 1

keep_nat OamBug.write_corruption
keep_nat OamBug.copy_row
keep_nat OamBug.secondary
keep_nat OamBug.tertiary
keep_nat OamBug.quaternary
keep_nat OamBug.read_corruption
keep_nat OamBug.edge_read_last
keep_nat OamBug.edge_read
keep_nat OamBug.trigger
keep_nat OamBug.dmg_edge_write

-- Ppu (Core level). `split` is too deep on the register dispatch; `dite` by `dite`.
theorem od_dite {c : Prop} [Decidable c] {t : c → Core} {e : ¬c → Core} {x : Bool}
    (h1 : ∀ h, (t h).oam_dma = x) (h2 : ∀ h, (e h).oam_dma = x) : (dite c t e).oam_dma = x := by
  split
  · exact h1 _
  · exact h2 _

theorem od_dite1 {β : Type} {c : Prop} [Decidable c] {t : c → Core × β} {e : ¬c → Core × β} {x : Bool}
    (h1 : ∀ h, (t h).1.oam_dma = x) (h2 : ∀ h, (e h).1.oam_dma = x) : (dite c t e).1.oam_dma = x := by
  split
  · exact h1 _
  · exact h2 _

@[kh] theorem Lcd.write_reg_kh (p : Core) (addr : UInt16) (v : UInt8) (cc : UInt64) :
    (Lcd.write_reg p addr v cc).oam_dma = p.oam_dma := by
  unfold Lcd.write_reg Lcd.write_reg.match_1
  repeat' refine od_dite (fun h => ?_) (fun _ => ?_)
  all_goals (try subst h)
  all_goals keep_tac

@[kh] theorem Lcd.read_reg_kh (p : Core) (addr : UInt16) (cc : UInt64) :
    (Lcd.read_reg p addr cc).1.oam_dma = p.oam_dma := by
  unfold Lcd.read_reg Lcd.read_reg.match_1
  repeat' refine od_dite1 (fun h => ?_) (fun _ => ?_)
  all_goals (try subst h)
  all_goals keep_tac

keep_nat Lcd.cpu_write
keep_nat Lcd.cpu_read


keep_nat Ppu.flush_go by 0

keep_nat Ppu.refresh_ev_next
keep_nat Ppu.flush
keep_nat Ppu.dot_core

-- Ppu-level loops
@[kh] theorem Ppu.load_palettes_go_od (bg obj : ByteArray) : ∀ (n i : Nat) (p : Ppu),
    (Ppu.load_palettes_go bg obj n i p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p; simp only [Ppu.load_palettes_go]
  | succ n ih => intro i p; simp only [Ppu.load_palettes_go]; keep_loop

@[kh] theorem Ppu.load_extra_oam_go_od (b : ByteArray) : ∀ (n i : Nat) (p : Ppu),
    (Ppu.load_extra_oam_go b n i p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p; simp only [Ppu.load_extra_oam_go]
  | succ n ih => intro i p; simp only [Ppu.load_extra_oam_go]; keep_loop


theorem Ppu.load_palettes_go_rd (bg obj : ByteArray) : ∀ (n i : Nat) (p : Ppu),
    (Ppu.load_palettes_go bg obj n i p).render = p.render := by
  intro n
  induction n with
  | zero => intro i p; simp only [Ppu.load_palettes_go]
  | succ n ih => intro i p; simp only [Ppu.load_palettes_go]; (repeat' split) <;> simp only [ih] <;> rfl

theorem Ppu.load_extra_oam_go_rd (b : ByteArray) : ∀ (n i : Nat) (p : Ppu),
    (Ppu.load_extra_oam_go b n i p).render = p.render := by
  intro n
  induction n with
  | zero => intro i p; simp only [Ppu.load_extra_oam_go]
  | succ n ih => intro i p; simp only [Ppu.load_extra_oam_go]; (repeat' split) <;> simp only [ih] <;> rfl

-- Ppu-level ops: `oam_dma` and `render` are preserved (`write`, `read` and `set_oam_dma` are
-- excluded: `write`/`read` go through the blocked `Lcd.cpu_write`/`Lcd.cpu_read`).
open Lean Meta Elab Command in
/-- `keep_op f`: the operation `f` on `Ppu` keeps `oam_dma` and the renderer. -/
local elab "keep_op " f:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload f
  let (binders, od, rd) ← liftTermElabM do
    let info ← getConstInfo name
    forallTelescopeReducing info.type fun xs ret => do
      let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut args : Array Term := #[]
      for x in xs do
        let d ← x.fvarId!.getDecl
        let nm := mkIdent d.userName.eraseMacroScopes
        let ty ← PrettyPrinter.delab d.type
        binders := binders.push (← `(bracketedBinder| ($nm : $ty)))
        args := args.push nm
      let call ← `(@$(mkIdent name) $args*)
      let s ← if ret.isAppOfArity ``Prod 2 then `(($call).1) else pure call
      let p := args[0]!
      return (binders, ← `(($s).oam_dma = ($p).oam_dma), ← `(($s).render = ($p).render))
  let thm := mkIdent (`_root_.Ratboy.Ppu ++ f.getId.appendAfter "_od")
  elabCommand (← `(command| theorem $thm $binders* : $od ∧ $rd := by
    refine ⟨?_, ?_⟩
    · unfold $f:ident; keep_tac
    · unfold $f:ident; (repeat' split) <;> rfl))

keep_op Ppu.set_halted
keep_op Ppu.set_double_speed
keep_op Ppu.set_compat
keep_op Ppu.oam_read_blocked
keep_op Ppu.oam_write_blocked
keep_op Ppu.sync_ahead
keep_op Ppu.hdma_period
keep_op Ppu.take_hdma_request
keep_op Ppu.irq_lines
keep_op Ppu.enable_hdma
keep_op Ppu.disable_hdma
keep_op Ppu.dma_write
keep_op Ppu.set_hdma_in_progress
keep_op Ppu.set_stopped
keep_op Ppu.stat_mode
keep_op Ppu.oam_bug
keep_op Ppu.write
keep_op Ppu.read

theorem Ppu.load_palettes_od (p : Ppu) (bg obj : ByteArray) :
    (Ppu.load_palettes p bg obj).oam_dma = p.oam_dma ∧
      (Ppu.load_palettes p bg obj).render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.load_palettes; keep_tac
  · unfold Ppu.load_palettes; dsimp only; simp only [Ppu.load_palettes_go_rd]

theorem Ppu.load_extra_oam_od (p : Ppu) (b : ByteArray) :
    (Ppu.load_extra_oam p b).oam_dma = p.oam_dma ∧
      (Ppu.load_extra_oam p b).render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.load_extra_oam; keep_tac
  · unfold Ppu.load_extra_oam; simp only [Ppu.load_extra_oam_go_rd]

end Ratboy.Ppu
