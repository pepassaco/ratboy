/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.FlagAll
/-! The hflag flag through the predictor and the events. -/

namespace Ratboy.Ppu
set_option maxHeartbeats 400000

hf_nat Predict.win_en
hf_nat Predict.obj_en
hf_nat Predict.add_loop by 5
hf_nat Predict.add_sprite_cycles
hf_nat Predict.tile_sprites

/-! The mutual group of the predictor. -/
theorem _root_.Ratboy.Ppu.Predict.mutual_hf (n : Nat) :
    (∀ p hb pos tx c, Predict.tile n (setF hb p) pos tx c = setF1 hb (Predict.tile n p pos tx c)) ∧
    (∀ p hb pos tx c, Predict.win n (setF hb p) pos tx c = setF1 hb (Predict.win n p pos tx c)) ∧
    (∀ p hb w tx, Predict.next_line n (setF hb p) w tx = setF1 hb (Predict.next_line n p w tx)) ∧
    (∀ p hb a b c d e f, Predict.m3_start_f1 n (setF hb p) a b c d e f = setF1 hb (Predict.m3_start_f1 n p a b c d e f)) ∧
    (∀ p hb a b c d e, Predict.m3_start_f0 n (setF hb p) a b c d e = setF1 hb (Predict.m3_start_f0 n p a b c d e)) ∧
    (∀ p hb a b c, Predict.m2_ly0 n (setF hb p) a b c = setF1 hb (Predict.m2_ly0 n p a b c)) ∧
    (∀ p hb a b c d, Predict.m2_lynon0_f1 n (setF hb p) a b c d = setF1 hb (Predict.m2_lynon0_f1 n p a b c d)) ∧
    (∀ p hb a b c, Predict.m2_lynon0_f0 n (setF hb p) a b c = setF1 hb (Predict.m2_lynon0_f0 n p a b c)) := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [Predict.tile, Predict.win, Predict.next_line, Predict.m3_start_f1, Predict.m3_start_f0,
        Predict.m2_ly0, Predict.m2_lynon0_f1, Predict.m2_lynon0_f0, setF1_mk]
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p hb pos tx c; unfold Predict.tile; hf_go
    · intro p hb pos tx c; unfold Predict.win; hf_go
    · intro p hb w tx; unfold Predict.next_line; hf_go
    · intro p hb a b c d e f; unfold Predict.m3_start_f1; hf_go
    · intro p hb a b c d e; unfold Predict.m3_start_f0; hf_go
    · intro p hb a b c; unfold Predict.m2_ly0; hf_go
    · intro p hb a b c d; unfold Predict.m2_lynon0_f1; hf_go
    · intro p hb a b c; unfold Predict.m2_lynon0_f0; hf_go

@[hflag] theorem _root_.Ratboy.Ppu.Predict.tile_hf (n p hb pos tx c) :
    Predict.tile n (setF hb p) pos tx c = setF1 hb (Predict.tile n p pos tx c) :=
  (Predict.mutual_hf n).1 p hb pos tx c
@[hflag] theorem _root_.Ratboy.Ppu.Predict.win_hf (n p hb pos tx c) :
    Predict.win n (setF hb p) pos tx c = setF1 hb (Predict.win n p pos tx c) :=
  (Predict.mutual_hf n).2.1 p hb pos tx c
@[hflag] theorem _root_.Ratboy.Ppu.Predict.m3_start_f1_hf (n p hb a b c d e f) :
    Predict.m3_start_f1 n (setF hb p) a b c d e f = setF1 hb (Predict.m3_start_f1 n p a b c d e f) :=
  (Predict.mutual_hf n).2.2.2.1 p hb a b c d e f
@[hflag] theorem _root_.Ratboy.Ppu.Predict.m3_start_f0_hf (n p hb a b c d e) :
    Predict.m3_start_f0 n (setF hb p) a b c d e = setF1 hb (Predict.m3_start_f0 n p a b c d e) :=
  (Predict.mutual_hf n).2.2.2.2.1 p hb a b c d e
@[hflag] theorem _root_.Ratboy.Ppu.Predict.m2_ly0_hf (n p hb a b c) :
    Predict.m2_ly0 n (setF hb p) a b c = setF1 hb (Predict.m2_ly0 n p a b c) :=
  (Predict.mutual_hf n).2.2.2.2.2.1 p hb a b c
@[hflag] theorem _root_.Ratboy.Ppu.Predict.m2_lynon0_f1_hf (n p hb a b c d) :
    Predict.m2_lynon0_f1 n (setF hb p) a b c d = setF1 hb (Predict.m2_lynon0_f1 n p a b c d) :=
  (Predict.mutual_hf n).2.2.2.2.2.2.1 p hb a b c d
@[hflag] theorem _root_.Ratboy.Ppu.Predict.m2_lynon0_f0_hf (n p hb a b c) :
    Predict.m2_lynon0_f0 n (setF hb p) a b c = setF1 hb (Predict.m2_lynon0_f0 n p a b c) :=
  (Predict.mutual_hf n).2.2.2.2.2.2.2 p hb a b c

hf_nat Predict.tile_cur
hf_nat Predict.win_cur
hf_nat Predict.load

@[hflag] theorem _root_.Ratboy.Ppu.Predict.from_state_hf (p : Core) (tx : Int32) (c : UInt32) (hb : HF) :
    Predict.from_state (setF hb p) tx c = setF1 hb (Predict.from_state p tx c) := by
  unfold Predict.from_state
  simp only [setF.state, setF.win_draw_state, setF.we_master, setF.ly_time, setF.now, setF.ly, setF.xpos,
    setF.endx]
  cases p.state <;> simp only [hflag]

hf_nat Predict.predicted_next_xpos_time

hf_nat Lcd.set_ev
hf_nat Lcd.flag_irq
hf_nat Lcd.inc_ly
hf_nat Irqs.schedule
hf_nat Irqs.lyc_do_event
hf_nat Irqs.ms_do_m0
hf_nat Irqs.ms_do_m1
hf_nat Irqs.ms_do_m2
hf_nat Core.evAt
hf_nat Lcd.mode3_cycles_change
hf_nat Lcd.mode2_irq_event
hf_nat Lcd.next_mem_event_go by 1
hf_nat Lcd.next_mem_event

theorem _root_.Ratboy.Ppu.Lcd.mem_event_hf (p : Core) (idx : Nat) (t : UInt64) (hb : HF) (h : idx ≠ 5) :
    Lcd.mem_event (setF hb p) idx t = setF hb (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split <;> first | exact absurd rfl h | hf_go

hf_nat Ppu.flush_go by 0
hf_nat Ppu.flush
hf_nat Ppu.refresh_ev_next_go by 1
hf_nat Ppu.refresh_ev_next

end Ratboy.Ppu
