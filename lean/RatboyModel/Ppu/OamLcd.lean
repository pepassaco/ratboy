/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.OamAll
/-! `setO` through the predictor and the events. -/

namespace Ratboy.Ppu
open Ratboy.Ppu
set_option maxHeartbeats 400000

oam_nat Predict.win_en
oam_nat Predict.obj_en
oam_nat Predict.add_loop by 5
oam_nat Predict.add_sprite_cycles
oam_nat Predict.tile_sprites

/-! The mutual group of the predictor. -/
theorem _root_.Ratboy.Ppu.Predict.mutual_setO (n : Nat) :
    (∀ p ho pos tx c, Predict.tile n (setO ho p) pos tx c = setO1 ho (Predict.tile n p pos tx c)) ∧
    (∀ p ho pos tx c, Predict.win n (setO ho p) pos tx c = setO1 ho (Predict.win n p pos tx c)) ∧
    (∀ p ho w tx, Predict.next_line n (setO ho p) w tx = setO1 ho (Predict.next_line n p w tx)) ∧
    (∀ p ho a b c d e f, Predict.m3_start_f1 n (setO ho p) a b c d e f = setO1 ho (Predict.m3_start_f1 n p a b c d e f)) ∧
    (∀ p ho a b c d e, Predict.m3_start_f0 n (setO ho p) a b c d e = setO1 ho (Predict.m3_start_f0 n p a b c d e)) ∧
    (∀ p ho a b c, Predict.m2_ly0 n (setO ho p) a b c = setO1 ho (Predict.m2_ly0 n p a b c)) ∧
    (∀ p ho a b c d, Predict.m2_lynon0_f1 n (setO ho p) a b c d = setO1 ho (Predict.m2_lynon0_f1 n p a b c d)) ∧
    (∀ p ho a b c, Predict.m2_lynon0_f0 n (setO ho p) a b c = setO1 ho (Predict.m2_lynon0_f0 n p a b c)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [Predict.tile, Predict.win, Predict.next_line, Predict.m3_start_f1, Predict.m3_start_f0,
        Predict.m2_ly0, Predict.m2_lynon0_f1, Predict.m2_lynon0_f0, setO1_mk]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p ho pos tx c; unfold Predict.tile; oam_go
    · intro p ho pos tx c; unfold Predict.win; oam_go
    · intro p ho w tx; unfold Predict.next_line; oam_go
    · intro p ho a b c d e f; unfold Predict.m3_start_f1; oam_go
    · intro p ho a b c d e; unfold Predict.m3_start_f0; oam_go
    · intro p ho a b c; unfold Predict.m2_ly0; oam_go
    · intro p ho a b c d; unfold Predict.m2_lynon0_f1; oam_go
    · intro p ho a b c; unfold Predict.m2_lynon0_f0; oam_go

@[oamk] theorem _root_.Ratboy.Ppu.Predict.tile_setO (n p ho pos tx c) :
    Predict.tile n (setO ho p) pos tx c = setO1 ho (Predict.tile n p pos tx c) :=
  (Predict.mutual_setO n).1 p ho pos tx c
@[oamk] theorem _root_.Ratboy.Ppu.Predict.win_setO (n p ho pos tx c) :
    Predict.win n (setO ho p) pos tx c = setO1 ho (Predict.win n p pos tx c) :=
  (Predict.mutual_setO n).2.1 p ho pos tx c
@[oamk] theorem _root_.Ratboy.Ppu.Predict.m3_start_f1_setO (n p ho a b c d e f) :
    Predict.m3_start_f1 n (setO ho p) a b c d e f = setO1 ho (Predict.m3_start_f1 n p a b c d e f) :=
  (Predict.mutual_setO n).2.2.2.1 p ho a b c d e f
@[oamk] theorem _root_.Ratboy.Ppu.Predict.m3_start_f0_setO (n p ho a b c d e) :
    Predict.m3_start_f0 n (setO ho p) a b c d e = setO1 ho (Predict.m3_start_f0 n p a b c d e) :=
  (Predict.mutual_setO n).2.2.2.2.1 p ho a b c d e
@[oamk] theorem _root_.Ratboy.Ppu.Predict.m2_ly0_setO (n p ho a b c) :
    Predict.m2_ly0 n (setO ho p) a b c = setO1 ho (Predict.m2_ly0 n p a b c) :=
  (Predict.mutual_setO n).2.2.2.2.2.1 p ho a b c
@[oamk] theorem _root_.Ratboy.Ppu.Predict.m2_lynon0_f1_setO (n p ho a b c d) :
    Predict.m2_lynon0_f1 n (setO ho p) a b c d = setO1 ho (Predict.m2_lynon0_f1 n p a b c d) :=
  (Predict.mutual_setO n).2.2.2.2.2.2.1 p ho a b c d
@[oamk] theorem _root_.Ratboy.Ppu.Predict.m2_lynon0_f0_setO (n p ho a b c) :
    Predict.m2_lynon0_f0 n (setO ho p) a b c = setO1 ho (Predict.m2_lynon0_f0 n p a b c) :=
  (Predict.mutual_setO n).2.2.2.2.2.2.2 p ho a b c

oam_nat Predict.tile_cur
oam_nat Predict.win_cur
oam_nat Predict.load

@[oamk] theorem _root_.Ratboy.Ppu.Predict.from_state_setO (p : Core) (tx : Int32) (c : UInt32) (ho : ByteArray) :
    Predict.from_state (setO ho p) tx c = setO1 ho (Predict.from_state p tx c) := by
  unfold Predict.from_state
  simp only [setO.state, setO.win_draw_state, setO.we_master, setO.ly_time, setO.now, setO.ly, setO.xpos,
    setO.endx]
  cases p.state <;> simp only [oamk]

oam_nat Predict.predicted_next_xpos_time

oam_nat Lcd.set_ev
oam_nat Lcd.flag_irq
oam_nat Lcd.inc_ly
oam_nat Irqs.schedule
oam_nat Irqs.lyc_do_event
oam_nat Irqs.ms_do_m0
oam_nat Irqs.ms_do_m1
oam_nat Irqs.ms_do_m2
oam_nat Core.evAt
oam_nat Lcd.mode3_cycles_change
oam_nat Lcd.mode2_irq_event
oam_nat Lcd.next_mem_event_go by 1
oam_nat Lcd.next_mem_event

oam_nat Lcd.flag_hdma_video

@[oamk] theorem _root_.Ratboy.Ppu.Lcd.mem_event_setO (p : Core) (idx : Nat) (t : UInt64) (ho : ByteArray) :
    Lcd.mem_event (setO ho p) idx t = setO ho (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split <;> oam_go

oam_nat Lcd.update_loop by 0
oam_nat Lcd.update
oam_nat Ppu.flush_go by 0
oam_nat Ppu.flush
oam_nat Ppu.refresh_ev_next_go by 1
oam_nat Ppu.refresh_ev_next
oam_nat Ppu.dot_core

end Ratboy.Ppu
