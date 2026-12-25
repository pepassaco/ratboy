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
@[kh] theorem Palette.set_dmg.go_od (w d : UInt8) : ∀ (n i : Nat) (p : Core),
    (Palette.set_dmg.go w d n i p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p; simp only [Palette.set_dmg.go]
  | succ n ih => intro i p; simp only [Palette.set_dmg.go]; keep_loop

@[kh] theorem Palette.refresh_cgb_od : ∀ (n i : Nat) (p : Core),
    (Palette.refresh_cgb n i p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p; simp only [Palette.refresh_cgb]
  | succ n ih => intro i p; simp only [Palette.refresh_cgb]; keep_loop

@[kh] theorem Palette.power_on_bg_od : ∀ (n i : Nat) (p : Core),
    (Palette.power_on_bg n i p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p; simp only [Palette.power_on_bg]
  | succ n ih => intro i p; simp only [Palette.power_on_bg]; keep_loop

@[kh] theorem Palette.power_on_dmg_od : ∀ (n k : Nat) (p : Core),
    (Palette.power_on_dmg n k p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro k p; simp only [Palette.power_on_dmg]
  | succ n ih => intro k p; simp only [Palette.power_on_dmg]; keep_loop

@[kh] theorem Palette.copy_bg_od : ∀ (n i : Nat) (p : Core),
    (Palette.copy_bg n i p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p; simp only [Palette.copy_bg]
  | succ n ih => intro i p; simp only [Palette.copy_bg]; keep_loop

@[kh] theorem Palette.copy_obj_od : ∀ (n k : Nat) (p : Core),
    (Palette.copy_obj n k p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro k p; simp only [Palette.copy_obj]
  | succ n ih => intro k p; simp only [Palette.copy_obj]; keep_loop

keep_nat Palette.set_dmg
keep_nat Palette.refresh_palettes
keep_nat Palette.power_on_palettes
keep_nat Palette.copy_cgb_palettes_to_dmg
keep_nat Palette.dmg_palette_change
keep_nat Palette.cgb_color_change

-- Sprites
@[kh] theorem Sprites.copy_scanned_loop_od : ∀ (n : Nat) (pos : UInt32) (p : Core),
    (Sprites.copy_scanned_loop n pos p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro pos p; simp only [Sprites.copy_scanned_loop]
  | succ n ih => intro pos p; simp only [Sprites.copy_scanned_loop]; keep_loop

@[kh] theorem Sprites.map_lines_od : ∀ (n i ly e : Nat) (p : Core),
    (Sprites.map_lines n i ly e p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i ly e p; simp only [Sprites.map_lines]
  | succ n ih => intro i ly e p; simp only [Sprites.map_lines]; keep_loop

@[kh] theorem Sprites.map_entries_od : ∀ (n i : Nat) (p : Core),
    (Sprites.map_entries n i p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p; simp only [Sprites.map_entries]
  | succ n ih => intro i p; simp only [Sprites.map_entries]; keep_loop

@[kh] theorem Sprites.sort_shift_od (ly : Nat) (ex : UInt8) : ∀ (n b : Nat) (p : Core),
    (Sprites.sort_shift ly ex n b p).1.oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro b p; simp only [Sprites.sort_shift]
  | succ n ih => intro b p; simp only [Sprites.sort_shift]; keep_loop

@[kh] theorem Sprites.sort_loop_od (ly n' : Nat) : ∀ (n a : Nat) (p : Core),
    (Sprites.sort_loop ly n' n a p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro a p; simp only [Sprites.sort_loop]
  | succ n ih => intro a p; simp only [Sprites.sort_loop]; keep_loop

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

@[kh] theorem Lcd.update_loop_od : ∀ (n : Nat) (p : Core) (cc : UInt64),
    (Lcd.update_loop n p cc).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro p cc; simp only [Lcd.update_loop]
  | succ n ih => intro p cc; simp only [Lcd.update_loop]; keep_loop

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

@[kh] theorem OamBug.write_corruption_go_od (row : Nat) : ∀ (n i : Nat) (p : Core),
    (OamBug.write_corruption_go row n i p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p; simp only [OamBug.write_corruption_go]
  | succ n ih => intro i p; simp only [OamBug.write_corruption_go]; keep_loop

@[kh] theorem OamBug.copy_row_go_od (src dst : Nat) : ∀ (n i : Nat) (p : Core),
    (OamBug.copy_row_go src dst n i p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p; simp only [OamBug.copy_row_go]
  | succ n ih => intro i p; simp only [OamBug.copy_row_go]; keep_loop

@[kh] theorem OamBug.edge_read_go_od (base : Nat) : ∀ (n i : Nat) (p : Core),
    (OamBug.edge_read_go base n i p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p; simp only [OamBug.edge_read_go]
  | succ n ih => intro i p; simp only [OamBug.edge_read_go]; keep_loop

@[kh] theorem OamBug.dmg_edge_write_go1_od (ai : Nat) : ∀ (n i : Nat) (p : Core),
    (OamBug.dmg_edge_write_go1 ai n i p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p; simp only [OamBug.dmg_edge_write_go1]
  | succ n ih => intro i p; simp only [OamBug.dmg_edge_write_go1]; keep_loop

@[kh] theorem OamBug.dmg_edge_write_go2_od (b : Nat) : ∀ (n i : Nat) (p : Core),
    (OamBug.dmg_edge_write_go2 b n i p).oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p; simp only [OamBug.dmg_edge_write_go2]
  | succ n ih => intro i p; simp only [OamBug.dmg_edge_write_go2]; keep_loop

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

-- Ppu (Core level)
open Lcd in
@[kh] theorem Lcd.write_reg_kh (p : Core) (addr : UInt16) (v : UInt8) (cc : UInt64) :
    (Lcd.write_reg p addr v cc).oam_dma = p.oam_dma := by
  by_cases e0 : addr = 0xFF40
  · subst e0
    have h : Lcd.write_reg p 0xFF40 v cc =
      (write_lcdc p v cc) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e1 : addr = 0xFF41
  · subst e1
    have h : Lcd.write_reg p 0xFF41 v cc =
      (write_stat p v cc) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e2 : addr = 0xFF42
  · subst e2
    have h : Lcd.write_reg p 0xFF42 v cc =
      ({ scy_change p v cc with io_scy := v }) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e3 : addr = 0xFF43
  · subst e3
    have h : Lcd.write_reg p 0xFF43 v cc =
      ({ scx_change p v cc with io_scx := v }) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e4 : addr = 0xFF45
  · subst e4
    have h : Lcd.write_reg p 0xFF45 v cc =
      ({ lyc_change p v cc with io_lyc := v }) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e5 : addr = 0xFF46
  · subst e5
    have h : Lcd.write_reg p 0xFF46 v cc =
      ({ p with io_dma := v }) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e6 : addr = 0xFF47
  · subst e6
    have h : Lcd.write_reg p 0xFF47 v cc =
      (write_dmg_palette p 0 v cc) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e7 : addr = 0xFF48
  · subst e7
    have h : Lcd.write_reg p 0xFF48 v cc =
      (write_dmg_palette p 1 v cc) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e8 : addr = 0xFF49
  · subst e8
    have h : Lcd.write_reg p 0xFF49 v cc =
      (write_dmg_palette p 2 v cc) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e9 : addr = 0xFF4A
  · subst e9
    have h : Lcd.write_reg p 0xFF4A v cc =
      ({ wy_change p v cc with io_wy := v }) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e10 : addr = 0xFF4B
  · subst e10
    have h : Lcd.write_reg p 0xFF4B v cc =
      ({ wx_change p v cc with io_wx := v }) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e11 : addr = 0xFF4F
  · subst e11
    have h : Lcd.write_reg p 0xFF4F v cc =
      (if p.cgb && !p.cgb_dmg then { p with vram_bank := v &&& 1, io_vbk := 0xFE ||| v } else p) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e12 : addr = 0xFF68
  · subst e12
    have h : Lcd.write_reg p 0xFF68 v cc =
      (if p.cgb then { p with io_bcps := v ||| 0x40 } else p) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e13 : addr = 0xFF6A
  · subst e13
    have h : Lcd.write_reg p 0xFF6A v cc =
      (if p.cgb then { p with io_ocps := v ||| 0x40 } else p) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e14 : addr = 0xFF69
  · subst e14
    have h : Lcd.write_reg p 0xFF69 v cc =
      (write_color p true v cc) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e15 : addr = 0xFF6B
  · subst e15
    have h : Lcd.write_reg p 0xFF6B v cc =
      (write_color p false v cc) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e16 : addr = 0xFF6C
  · subst e16
    have h : Lcd.write_reg p 0xFF6C v cc =
      (if p.cgb then { p with io_opri := v ||| 0xFE } else p) := rfl
    rw [h]
    all_goals keep_tac
  unfold Lcd.write_reg Lcd.write_reg.match_1
  rw [dif_neg e0, dif_neg e1, dif_neg e2, dif_neg e3, dif_neg e4, dif_neg e5, dif_neg e6, dif_neg e7, dif_neg e8, dif_neg e9, dif_neg e10, dif_neg e11, dif_neg e12, dif_neg e13, dif_neg e14, dif_neg e15, dif_neg e16]
  all_goals rfl

open Lcd in
@[kh] theorem Lcd.read_reg_kh (p : Core) (addr : UInt16) (cc : UInt64) :
    (Lcd.read_reg p addr cc).1.oam_dma = p.oam_dma := by
  by_cases e0 : addr = 0xFF40
  · subst e0
    have h : Lcd.read_reg p 0xFF40 cc =
      ((p, p.io_lcdc)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e1 : addr = 0xFF41
  · subst e1
    have h : Lcd.read_reg p 0xFF41 cc =
      

        let r := get_stat p p.io_lyc cc
        (r.1, p.io_stat ||| r.2) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e2 : addr = 0xFF42
  · subst e2
    have h : Lcd.read_reg p 0xFF42 cc =
      ((p, p.io_scy)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e3 : addr = 0xFF43
  · subst e3
    have h : Lcd.read_reg p 0xFF43 cc =
      ((p, p.io_scx)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e4 : addr = 0xFF44
  · subst e4
    have h : Lcd.read_reg p 0xFF44 cc =
      (get_ly_reg p cc) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e5 : addr = 0xFF45
  · subst e5
    have h : Lcd.read_reg p 0xFF45 cc =
      ((p, p.io_lyc)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e6 : addr = 0xFF46
  · subst e6
    have h : Lcd.read_reg p 0xFF46 cc =
      ((p, p.io_dma)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e7 : addr = 0xFF47
  · subst e7
    have h : Lcd.read_reg p 0xFF47 cc =
      ((p, p.io_bgp)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e8 : addr = 0xFF48
  · subst e8
    have h : Lcd.read_reg p 0xFF48 cc =
      ((p, p.io_obp0)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e9 : addr = 0xFF49
  · subst e9
    have h : Lcd.read_reg p 0xFF49 cc =
      ((p, p.io_obp1)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e10 : addr = 0xFF4A
  · subst e10
    have h : Lcd.read_reg p 0xFF4A cc =
      ((p, p.io_wy)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e11 : addr = 0xFF4B
  · subst e11
    have h : Lcd.read_reg p 0xFF4B cc =
      ((p, p.io_wx)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e12 : addr = 0xFF4F
  · subst e12
    have h : Lcd.read_reg p 0xFF4F cc =
      ((p, p.io_vbk)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e13 : addr = 0xFF68
  · subst e13
    have h : Lcd.read_reg p 0xFF68 cc =
      ((p, p.io_bcps)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e14 : addr = 0xFF6A
  · subst e14
    have h : Lcd.read_reg p 0xFF6A cc =
      ((p, p.io_ocps)) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e15 : addr = 0xFF69
  · subst e15
    have h : Lcd.read_reg p 0xFF69 cc =
      (read_color p true cc) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e16 : addr = 0xFF6B
  · subst e16
    have h : Lcd.read_reg p 0xFF6B cc =
      (read_color p false cc) := rfl
    rw [h]
    all_goals keep_tac
  by_cases e17 : addr = 0xFF6C
  · subst e17
    have h : Lcd.read_reg p 0xFF6C cc =
      ((p, p.io_opri)) := rfl
    rw [h]
    all_goals keep_tac
  unfold Lcd.read_reg Lcd.read_reg.match_1
  rw [dif_neg e0, dif_neg e1, dif_neg e2, dif_neg e3, dif_neg e4, dif_neg e5, dif_neg e6, dif_neg e7, dif_neg e8, dif_neg e9, dif_neg e10, dif_neg e11, dif_neg e12, dif_neg e13, dif_neg e14, dif_neg e15, dif_neg e16, dif_neg e17]
  all_goals rfl

keep_nat Lcd.cpu_write
keep_nat Lcd.cpu_read


@[kh] theorem Ppu.flush_go_od : ∀ (n i : Nat) (p : Core) (v : Video),
    (Ppu.flush_go n i p v).1.oam_dma = p.oam_dma := by
  intro n
  induction n with
  | zero => intro i p v; simp only [Ppu.flush_go]
  | succ n ih => intro i p v; simp only [Ppu.flush_go]; keep_loop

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
theorem Ppu.set_halted_od (p : Ppu) (on : Bool) :
    (Ppu.set_halted p on).oam_dma = p.oam_dma ∧ (Ppu.set_halted p on).render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.set_halted; keep_tac
  · unfold Ppu.set_halted; (repeat' split) <;> rfl

theorem Ppu.set_double_speed_od (p : Ppu) (on : Bool) :
    (Ppu.set_double_speed p on).oam_dma = p.oam_dma ∧
      (Ppu.set_double_speed p on).render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.set_double_speed; keep_tac
  · unfold Ppu.set_double_speed; (repeat' split) <;> rfl

theorem Ppu.set_compat_od (p : Ppu) (on : Bool) :
    (Ppu.set_compat p on).oam_dma = p.oam_dma ∧ (Ppu.set_compat p on).render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.set_compat; keep_tac
  · unfold Ppu.set_compat; (repeat' split) <;> rfl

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

theorem Ppu.oam_read_blocked_od (p : Ppu) :
    (Ppu.oam_read_blocked p).1.oam_dma = p.oam_dma ∧ (Ppu.oam_read_blocked p).1.render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.oam_read_blocked; keep_tac
  · unfold Ppu.oam_read_blocked; (repeat' split) <;> rfl

theorem Ppu.oam_write_blocked_od (p : Ppu) :
    (Ppu.oam_write_blocked p).1.oam_dma = p.oam_dma ∧
      (Ppu.oam_write_blocked p).1.render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.oam_write_blocked; keep_tac
  · unfold Ppu.oam_write_blocked; (repeat' split) <;> rfl

theorem Ppu.sync_ahead_od (p : Ppu) (ahead : UInt8) (v : Video) :
    (Ppu.sync_ahead p ahead v).1.oam_dma = p.oam_dma ∧
      (Ppu.sync_ahead p ahead v).1.render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.sync_ahead; keep_tac
  · unfold Ppu.sync_ahead; (repeat' split) <;> rfl

theorem Ppu.hdma_period_od (p : Ppu) :
    (Ppu.hdma_period p).1.oam_dma = p.oam_dma ∧ (Ppu.hdma_period p).1.render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.hdma_period; keep_tac
  · unfold Ppu.hdma_period; (repeat' split) <;> rfl

theorem Ppu.take_hdma_request_od (p : Ppu) :
    (Ppu.take_hdma_request p).1.oam_dma = p.oam_dma ∧
      (Ppu.take_hdma_request p).1.render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.take_hdma_request; keep_tac
  · unfold Ppu.take_hdma_request; (repeat' split) <;> rfl

theorem Ppu.irq_lines_od (p : Ppu) :
    (Ppu.irq_lines p).1.oam_dma = p.oam_dma ∧ (Ppu.irq_lines p).1.render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.irq_lines; keep_tac
  · unfold Ppu.irq_lines; (repeat' split) <;> rfl

theorem Ppu.enable_hdma_od (p : Ppu) :
    (Ppu.enable_hdma p).oam_dma = p.oam_dma ∧ (Ppu.enable_hdma p).render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.enable_hdma; keep_tac
  · unfold Ppu.enable_hdma; (repeat' split) <;> rfl

theorem Ppu.disable_hdma_od (p : Ppu) :
    (Ppu.disable_hdma p).oam_dma = p.oam_dma ∧ (Ppu.disable_hdma p).render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.disable_hdma; keep_tac
  · unfold Ppu.disable_hdma; (repeat' split) <;> rfl

theorem Ppu.dma_write_od (p : Ppu) (index v : UInt8) :
    (Ppu.dma_write p index v).oam_dma = p.oam_dma ∧ (Ppu.dma_write p index v).render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.dma_write; keep_tac
  · unfold Ppu.dma_write; (repeat' split) <;> rfl

theorem Ppu.set_hdma_in_progress_od (p : Ppu) (on : Bool) :
    (Ppu.set_hdma_in_progress p on).oam_dma = p.oam_dma ∧
      (Ppu.set_hdma_in_progress p on).render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.set_hdma_in_progress; keep_tac
  · unfold Ppu.set_hdma_in_progress; (repeat' split) <;> rfl

theorem Ppu.set_stopped_od (p : Ppu) (on : Bool) :
    (Ppu.set_stopped p on).oam_dma = p.oam_dma ∧ (Ppu.set_stopped p on).render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.set_stopped; keep_tac
  · unfold Ppu.set_stopped; (repeat' split) <;> rfl

theorem Ppu.stat_mode_od (p : Ppu) :
    (Ppu.stat_mode p).1.oam_dma = p.oam_dma ∧ (Ppu.stat_mode p).1.render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.stat_mode; keep_tac
  · unfold Ppu.stat_mode; (repeat' split) <;> rfl

theorem Ppu.oam_bug_od (p : Ppu) (addr : UInt16) (kind : UInt8) :
    (Ppu.oam_bug p addr kind).oam_dma = p.oam_dma ∧ (Ppu.oam_bug p addr kind).render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.oam_bug; keep_tac
  · unfold Ppu.oam_bug; (repeat' split) <;> rfl

theorem Ppu.write_od (p : Ppu) (addr : UInt16) (v : UInt8) :
    (Ppu.write p addr v).oam_dma = p.oam_dma ∧ (Ppu.write p addr v).render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.write; keep_tac
  · unfold Ppu.write; (repeat' split) <;> rfl

theorem Ppu.read_od (p : Ppu) (addr : UInt16) :
    (Ppu.read p addr).1.oam_dma = p.oam_dma ∧ (Ppu.read p addr).1.render = p.render := by
  refine ⟨?_, ?_⟩
  · unfold Ppu.read; keep_tac
  · unfold Ppu.read; (repeat' split) <;> rfl


end Ratboy.Ppu
