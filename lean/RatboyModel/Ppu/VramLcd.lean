/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.VramAll
/-! `setV` through the predictor and the events. -/

namespace Ratboy.Ppu
open Ratboy.Ppu
set_option maxHeartbeats 400000

vram_nat Predict.win_en
vram_nat Predict.obj_en
vram_nat Predict.add_loop by 5
vram_nat Predict.add_sprite_cycles
vram_nat Predict.tile_sprites

/-! The mutual group of the predictor. -/
theorem _root_.Ratboy.Ppu.Predict.mutual_setV (n : Nat) :
    (∀ p hv pos tx c, Predict.tile n (setV hv p) pos tx c = setV1 hv (Predict.tile n p pos tx c)) ∧
    (∀ p hv pos tx c, Predict.win n (setV hv p) pos tx c = setV1 hv (Predict.win n p pos tx c)) ∧
    (∀ p hv w tx, Predict.next_line n (setV hv p) w tx = setV1 hv (Predict.next_line n p w tx)) ∧
    (∀ p hv a b c d e f, Predict.m3_start_f1 n (setV hv p) a b c d e f = setV1 hv (Predict.m3_start_f1 n p a b c d e f)) ∧
    (∀ p hv a b c d e, Predict.m3_start_f0 n (setV hv p) a b c d e = setV1 hv (Predict.m3_start_f0 n p a b c d e)) ∧
    (∀ p hv a b c, Predict.m2_ly0 n (setV hv p) a b c = setV1 hv (Predict.m2_ly0 n p a b c)) ∧
    (∀ p hv a b c d, Predict.m2_lynon0_f1 n (setV hv p) a b c d = setV1 hv (Predict.m2_lynon0_f1 n p a b c d)) ∧
    (∀ p hv a b c, Predict.m2_lynon0_f0 n (setV hv p) a b c = setV1 hv (Predict.m2_lynon0_f0 n p a b c)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [Predict.tile, Predict.win, Predict.next_line, Predict.m3_start_f1, Predict.m3_start_f0,
        Predict.m2_ly0, Predict.m2_lynon0_f1, Predict.m2_lynon0_f0, setV1_mk]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hv pos tx c; unfold Predict.tile; vram_go
    · intro p hv pos tx c; unfold Predict.win; vram_go
    · intro p hv w tx; unfold Predict.next_line; vram_go
    · intro p hv a b c d e f; unfold Predict.m3_start_f1; vram_go
    · intro p hv a b c d e; unfold Predict.m3_start_f0; vram_go
    · intro p hv a b c; unfold Predict.m2_ly0; vram_go
    · intro p hv a b c d; unfold Predict.m2_lynon0_f1; vram_go
    · intro p hv a b c; unfold Predict.m2_lynon0_f0; vram_go

@[vramk] theorem _root_.Ratboy.Ppu.Predict.tile_setV (n p hv pos tx c) :
    Predict.tile n (setV hv p) pos tx c = setV1 hv (Predict.tile n p pos tx c) :=
  (Predict.mutual_setV n).1 p hv pos tx c
@[vramk] theorem _root_.Ratboy.Ppu.Predict.win_setV (n p hv pos tx c) :
    Predict.win n (setV hv p) pos tx c = setV1 hv (Predict.win n p pos tx c) :=
  (Predict.mutual_setV n).2.1 p hv pos tx c
@[vramk] theorem _root_.Ratboy.Ppu.Predict.m3_start_f1_setV (n p hv a b c d e f) :
    Predict.m3_start_f1 n (setV hv p) a b c d e f = setV1 hv (Predict.m3_start_f1 n p a b c d e f) :=
  (Predict.mutual_setV n).2.2.2.1 p hv a b c d e f
@[vramk] theorem _root_.Ratboy.Ppu.Predict.m3_start_f0_setV (n p hv a b c d e) :
    Predict.m3_start_f0 n (setV hv p) a b c d e = setV1 hv (Predict.m3_start_f0 n p a b c d e) :=
  (Predict.mutual_setV n).2.2.2.2.1 p hv a b c d e
@[vramk] theorem _root_.Ratboy.Ppu.Predict.m2_ly0_setV (n p hv a b c) :
    Predict.m2_ly0 n (setV hv p) a b c = setV1 hv (Predict.m2_ly0 n p a b c) :=
  (Predict.mutual_setV n).2.2.2.2.2.1 p hv a b c
@[vramk] theorem _root_.Ratboy.Ppu.Predict.m2_lynon0_f1_setV (n p hv a b c d) :
    Predict.m2_lynon0_f1 n (setV hv p) a b c d = setV1 hv (Predict.m2_lynon0_f1 n p a b c d) :=
  (Predict.mutual_setV n).2.2.2.2.2.2.1 p hv a b c d
@[vramk] theorem _root_.Ratboy.Ppu.Predict.m2_lynon0_f0_setV (n p hv a b c) :
    Predict.m2_lynon0_f0 n (setV hv p) a b c = setV1 hv (Predict.m2_lynon0_f0 n p a b c) :=
  (Predict.mutual_setV n).2.2.2.2.2.2.2 p hv a b c

vram_nat Predict.tile_cur
vram_nat Predict.win_cur
vram_nat Predict.load

@[vramk] theorem _root_.Ratboy.Ppu.Predict.from_state_setV (p : Core) (tx : Int32) (c : UInt32) (hv : ByteArray) :
    Predict.from_state (setV hv p) tx c = setV1 hv (Predict.from_state p tx c) := by
  unfold Predict.from_state
  simp only [setV.state, setV.win_draw_state, setV.we_master, setV.ly_time, setV.now, setV.ly, setV.xpos,
    setV.endx]
  cases p.state <;> simp only [vramk]

vram_nat Predict.predicted_next_xpos_time

vram_nat Lcd.set_ev
vram_nat Lcd.flag_irq
vram_nat Lcd.inc_ly
vram_nat Irqs.schedule
vram_nat Irqs.lyc_do_event
vram_nat Irqs.ms_do_m0
vram_nat Irqs.ms_do_m1
vram_nat Irqs.ms_do_m2
vram_nat Core.evAt
vram_nat Lcd.mode3_cycles_change
vram_nat Lcd.mode2_irq_event
vram_nat Lcd.next_mem_event_go by 1
vram_nat Lcd.next_mem_event

vram_nat Lcd.flag_hdma_video

@[vramk] theorem _root_.Ratboy.Ppu.Lcd.mem_event_setV (p : Core) (idx : Nat) (t : UInt64) (hv : ByteArray) :
    Lcd.mem_event (setV hv p) idx t = setV hv (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split <;> vram_go

vram_nat Ppu.flush_go by 0
vram_nat Ppu.flush
vram_nat Ppu.refresh_ev_next_go by 1
vram_nat Ppu.refresh_ev_next

end Ratboy.Ppu
