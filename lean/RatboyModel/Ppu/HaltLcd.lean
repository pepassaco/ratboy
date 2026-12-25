/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.HaltAll
/-! The halt flag through the predictor and the events. -/

namespace Ratboy.Ppu
set_option maxHeartbeats 400000

halt_nat Predict.win_en
halt_nat Predict.obj_en
halt_nat Predict.add_loop by 5
halt_nat Predict.add_sprite_cycles
halt_nat Predict.tile_sprites

/-! The mutual group of the predictor. -/
theorem _root_.Ratboy.Ppu.Predict.mutual_halt (n : Nat) :
    (∀ p hb pos tx c, Predict.tile n (setH hb p) pos tx c = setH1 hb (Predict.tile n p pos tx c)) ∧
    (∀ p hb pos tx c, Predict.win n (setH hb p) pos tx c = setH1 hb (Predict.win n p pos tx c)) ∧
    (∀ p hb w tx, Predict.next_line n (setH hb p) w tx = setH1 hb (Predict.next_line n p w tx)) ∧
    (∀ p hb a b c d e f, Predict.m3_start_f1 n (setH hb p) a b c d e f = setH1 hb (Predict.m3_start_f1 n p a b c d e f)) ∧
    (∀ p hb a b c d e, Predict.m3_start_f0 n (setH hb p) a b c d e = setH1 hb (Predict.m3_start_f0 n p a b c d e)) ∧
    (∀ p hb a b c, Predict.m2_ly0 n (setH hb p) a b c = setH1 hb (Predict.m2_ly0 n p a b c)) ∧
    (∀ p hb a b c d, Predict.m2_lynon0_f1 n (setH hb p) a b c d = setH1 hb (Predict.m2_lynon0_f1 n p a b c d)) ∧
    (∀ p hb a b c, Predict.m2_lynon0_f0 n (setH hb p) a b c = setH1 hb (Predict.m2_lynon0_f0 n p a b c)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [Predict.tile, Predict.win, Predict.next_line, Predict.m3_start_f1, Predict.m3_start_f0,
        Predict.m2_ly0, Predict.m2_lynon0_f1, Predict.m2_lynon0_f0, setH1_mk]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hb pos tx c; unfold Predict.tile; halt_go
    · intro p hb pos tx c; unfold Predict.win; halt_go
    · intro p hb w tx; unfold Predict.next_line; halt_go
    · intro p hb a b c d e f; unfold Predict.m3_start_f1; halt_go
    · intro p hb a b c d e; unfold Predict.m3_start_f0; halt_go
    · intro p hb a b c; unfold Predict.m2_ly0; halt_go
    · intro p hb a b c d; unfold Predict.m2_lynon0_f1; halt_go
    · intro p hb a b c; unfold Predict.m2_lynon0_f0; halt_go

@[halt] theorem _root_.Ratboy.Ppu.Predict.tile_halt (n p hb pos tx c) :
    Predict.tile n (setH hb p) pos tx c = setH1 hb (Predict.tile n p pos tx c) :=
  (Predict.mutual_halt n).1 p hb pos tx c
@[halt] theorem _root_.Ratboy.Ppu.Predict.win_halt (n p hb pos tx c) :
    Predict.win n (setH hb p) pos tx c = setH1 hb (Predict.win n p pos tx c) :=
  (Predict.mutual_halt n).2.1 p hb pos tx c
@[halt] theorem _root_.Ratboy.Ppu.Predict.m3_start_f1_halt (n p hb a b c d e f) :
    Predict.m3_start_f1 n (setH hb p) a b c d e f = setH1 hb (Predict.m3_start_f1 n p a b c d e f) :=
  (Predict.mutual_halt n).2.2.2.1 p hb a b c d e f
@[halt] theorem _root_.Ratboy.Ppu.Predict.m3_start_f0_halt (n p hb a b c d e) :
    Predict.m3_start_f0 n (setH hb p) a b c d e = setH1 hb (Predict.m3_start_f0 n p a b c d e) :=
  (Predict.mutual_halt n).2.2.2.2.1 p hb a b c d e
@[halt] theorem _root_.Ratboy.Ppu.Predict.m2_ly0_halt (n p hb a b c) :
    Predict.m2_ly0 n (setH hb p) a b c = setH1 hb (Predict.m2_ly0 n p a b c) :=
  (Predict.mutual_halt n).2.2.2.2.2.1 p hb a b c
@[halt] theorem _root_.Ratboy.Ppu.Predict.m2_lynon0_f1_halt (n p hb a b c d) :
    Predict.m2_lynon0_f1 n (setH hb p) a b c d = setH1 hb (Predict.m2_lynon0_f1 n p a b c d) :=
  (Predict.mutual_halt n).2.2.2.2.2.2.1 p hb a b c d
@[halt] theorem _root_.Ratboy.Ppu.Predict.m2_lynon0_f0_halt (n p hb a b c) :
    Predict.m2_lynon0_f0 n (setH hb p) a b c = setH1 hb (Predict.m2_lynon0_f0 n p a b c) :=
  (Predict.mutual_halt n).2.2.2.2.2.2.2 p hb a b c

halt_nat Predict.tile_cur
halt_nat Predict.win_cur
halt_nat Predict.load

@[halt] theorem _root_.Ratboy.Ppu.Predict.from_state_halt (p : Core) (tx : Int32) (c : UInt32) (hb : Bool) :
    Predict.from_state (setH hb p) tx c = setH1 hb (Predict.from_state p tx c) := by
  unfold Predict.from_state
  simp only [setH.state, setH.win_draw_state, setH.we_master, setH.ly_time, setH.now, setH.ly, setH.xpos,
    setH.endx]
  cases p.state <;> simp only [halt]

halt_nat Predict.predicted_next_xpos_time

halt_nat Lcd.set_ev
halt_nat Lcd.flag_irq
halt_nat Lcd.inc_ly
halt_nat Irqs.schedule
halt_nat Irqs.lyc_do_event
halt_nat Irqs.ms_do_m0
halt_nat Irqs.ms_do_m1
halt_nat Irqs.ms_do_m2
halt_nat Core.evAt
halt_nat Lcd.mode3_cycles_change
halt_nat Lcd.mode2_irq_event
halt_nat Lcd.next_mem_event_go by 1
halt_nat Lcd.next_mem_event

theorem _root_.Ratboy.Ppu.Lcd.mem_event_halt (p : Core) (idx : Nat) (t : UInt64) (hb : Bool) (h : idx ≠ 5) :
    Lcd.mem_event (setH hb p) idx t = setH hb (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split <;> first | exact absurd rfl h | halt_go

halt_nat Ppu.flush_go by 0
halt_nat Ppu.flush
halt_nat Ppu.refresh_ev_next_go by 1
halt_nat Ppu.refresh_ev_next

end Ratboy.Ppu
