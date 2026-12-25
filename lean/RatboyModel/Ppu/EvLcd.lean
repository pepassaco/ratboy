/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.EvAll
/-! The halt flag through the predictor and the events. -/

namespace Ratboy.Ppu
set_option maxHeartbeats 400000

ev_nat Predict.win_en
ev_nat Predict.obj_en
ev_nat Predict.add_loop by 5
ev_nat Predict.add_sprite_cycles
ev_nat Predict.tile_sprites

/-! The mutual group of the predictor. -/
theorem _root_.Ratboy.Ppu.Predict.mutual_evn (n : Nat) :
    (∀ p hb pos tx c, Predict.tile n (setE hb p) pos tx c = setE1 hb (Predict.tile n p pos tx c)) ∧
    (∀ p hb pos tx c, Predict.win n (setE hb p) pos tx c = setE1 hb (Predict.win n p pos tx c)) ∧
    (∀ p hb w tx, Predict.next_line n (setE hb p) w tx = setE1 hb (Predict.next_line n p w tx)) ∧
    (∀ p hb a b c d e f, Predict.m3_start_f1 n (setE hb p) a b c d e f = setE1 hb (Predict.m3_start_f1 n p a b c d e f)) ∧
    (∀ p hb a b c d e, Predict.m3_start_f0 n (setE hb p) a b c d e = setE1 hb (Predict.m3_start_f0 n p a b c d e)) ∧
    (∀ p hb a b c, Predict.m2_ly0 n (setE hb p) a b c = setE1 hb (Predict.m2_ly0 n p a b c)) ∧
    (∀ p hb a b c d, Predict.m2_lynon0_f1 n (setE hb p) a b c d = setE1 hb (Predict.m2_lynon0_f1 n p a b c d)) ∧
    (∀ p hb a b c, Predict.m2_lynon0_f0 n (setE hb p) a b c = setE1 hb (Predict.m2_lynon0_f0 n p a b c)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [Predict.tile, Predict.win, Predict.next_line, Predict.m3_start_f1, Predict.m3_start_f0,
        Predict.m2_ly0, Predict.m2_lynon0_f1, Predict.m2_lynon0_f0, setE1_mk]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hb pos tx c; unfold Predict.tile; evn_go
    · intro p hb pos tx c; unfold Predict.win; evn_go
    · intro p hb w tx; unfold Predict.next_line; evn_go
    · intro p hb a b c d e f; unfold Predict.m3_start_f1; evn_go
    · intro p hb a b c d e; unfold Predict.m3_start_f0; evn_go
    · intro p hb a b c; unfold Predict.m2_ly0; evn_go
    · intro p hb a b c d; unfold Predict.m2_lynon0_f1; evn_go
    · intro p hb a b c; unfold Predict.m2_lynon0_f0; evn_go

@[evn] theorem _root_.Ratboy.Ppu.Predict.tile_evn (n p hb pos tx c) :
    Predict.tile n (setE hb p) pos tx c = setE1 hb (Predict.tile n p pos tx c) :=
  (Predict.mutual_evn n).1 p hb pos tx c
@[evn] theorem _root_.Ratboy.Ppu.Predict.win_evn (n p hb pos tx c) :
    Predict.win n (setE hb p) pos tx c = setE1 hb (Predict.win n p pos tx c) :=
  (Predict.mutual_evn n).2.1 p hb pos tx c
@[evn] theorem _root_.Ratboy.Ppu.Predict.m3_start_f1_evn (n p hb a b c d e f) :
    Predict.m3_start_f1 n (setE hb p) a b c d e f = setE1 hb (Predict.m3_start_f1 n p a b c d e f) :=
  (Predict.mutual_evn n).2.2.2.1 p hb a b c d e f
@[evn] theorem _root_.Ratboy.Ppu.Predict.m3_start_f0_evn (n p hb a b c d e) :
    Predict.m3_start_f0 n (setE hb p) a b c d e = setE1 hb (Predict.m3_start_f0 n p a b c d e) :=
  (Predict.mutual_evn n).2.2.2.2.1 p hb a b c d e
@[evn] theorem _root_.Ratboy.Ppu.Predict.m2_ly0_evn (n p hb a b c) :
    Predict.m2_ly0 n (setE hb p) a b c = setE1 hb (Predict.m2_ly0 n p a b c) :=
  (Predict.mutual_evn n).2.2.2.2.2.1 p hb a b c
@[evn] theorem _root_.Ratboy.Ppu.Predict.m2_lynon0_f1_evn (n p hb a b c d) :
    Predict.m2_lynon0_f1 n (setE hb p) a b c d = setE1 hb (Predict.m2_lynon0_f1 n p a b c d) :=
  (Predict.mutual_evn n).2.2.2.2.2.2.1 p hb a b c d
@[evn] theorem _root_.Ratboy.Ppu.Predict.m2_lynon0_f0_evn (n p hb a b c) :
    Predict.m2_lynon0_f0 n (setE hb p) a b c = setE1 hb (Predict.m2_lynon0_f0 n p a b c) :=
  (Predict.mutual_evn n).2.2.2.2.2.2.2 p hb a b c

ev_nat Predict.tile_cur
ev_nat Predict.win_cur
ev_nat Predict.load

@[evn] theorem _root_.Ratboy.Ppu.Predict.from_state_evn (p : Core) (tx : Int32) (c : UInt32) (hb : UInt64 × UInt64) :
    Predict.from_state (setE hb p) tx c = setE1 hb (Predict.from_state p tx c) := by
  unfold Predict.from_state
  simp only [setE.state, setE.win_draw_state, setE.we_master, setE.ly_time, setE.now, setE.ly, setE.xpos,
    setE.endx]
  cases p.state <;> simp only [evn]

ev_nat Predict.predicted_next_xpos_time

ev_nat Lcd.set_ev
ev_nat Lcd.flag_irq
ev_nat Lcd.inc_ly
ev_nat Irqs.schedule
ev_nat Irqs.lyc_do_event
ev_nat Irqs.ms_do_m0
ev_nat Irqs.ms_do_m1
ev_nat Irqs.ms_do_m2
ev_nat Core.evAt
ev_nat Lcd.mode3_cycles_change
ev_nat Lcd.mode2_irq_event
ev_nat Lcd.next_mem_event_go by 1
ev_nat Lcd.next_mem_event

ev_nat Lcd.flag_hdma_video

theorem _root_.Ratboy.Ppu.Lcd.mem_event_evn (p : Core) (idx : Nat) (t : UInt64) (hb : UInt64 × UInt64) :
    Lcd.mem_event (setE hb p) idx t = setE hb (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split <;> evn_go

end Ratboy.Ppu
