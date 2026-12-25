/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.HdmaLink
import RatboyModel.Gb.SpeedTheorems
import RatboyModel.Spec.GbIrq
/-! The speed switch's and STOP's own state: `speed.rt` `reset_counter`, `count_reset`,
`pause_step`, `flip_speed` and `clock.rt` `shorten_pause`, against `specs/GbHdma.antt`. The sound
unit and serial port parts of `reset_counter` are their crates' specifications and are not repeated
here. -/

namespace Ratboy.Gb.Speed

open Ratboy.Gb RatboyModel.Spec Ratboy.Timer

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- `reset_counter`: the timer's reset and its interrupt request. -/
theorem reset_counter_eq (g : Gb P A) (switching : Bool) :
    absTimer (reset_counter g switching).timer
        = GbHdma.reset_timer (absTimer g.timer) switching ∧
      (reset_counter g switching).iflag.toNat
        = GbIrq.request g.iflag.toNat
            (GbHdma.reset_irq (absTimer g.timer) (GbTimer.apu_bit g.double_speed) switching) 4 := by
  have a := apu_bit_abs g.double_speed
  have shape : ∀ s : Bool,
      let r := if s then g.timer.speed_switch_reset (apu_bit g.double_speed) 0
               else g.timer.reset_counter (apu_bit g.double_speed) 0
      (reset_counter g s).timer = r.1 ∧
        (reset_counter g s).iflag = if r.2.irq then g.iflag ||| 0x04 else g.iflag := by
    intro s r
    unfold reset_counter
    dsimp only
    change (if r.2.irq = true then ({ g with timer := r.1, iflag := g.iflag ||| 0x04 } : Gb P A)
        else { g with timer := r.1 }).timer = r.1 ∧
      (if r.2.irq = true then ({ g with timer := r.1, iflag := g.iflag ||| 0x04 } : Gb P A)
        else { g with timer := r.1 }).iflag = if r.2.irq = true then g.iflag ||| 0x04 else g.iflag
    cases r.2.irq <;> exact ⟨rfl, rfl⟩
  have bits : ∀ irq : Bool, (if irq then g.iflag ||| 0x04 else g.iflag).toNat
      = GbIrq.request g.iflag.toNat irq 4 := by
    intro irq
    cases irq
    · rfl
    · show (g.iflag ||| 4).toNat = Nat.lor g.iflag.toNat 4
      rw [UInt8.toNat_or]; rfl
  obtain ⟨st, si⟩ := shape switching
  rw [st, si, bits]
  cases switching
  · have w := reset_counter_abs g.timer (apu_bit g.double_speed) 0
    have e : GbHdma.reset_irq (absTimer g.timer) (GbTimer.apu_bit g.double_speed) false
        = (g.timer.reset_counter (apu_bit g.double_speed) 0).2.irq := by
      have := congrArg GbTimer.EdgesCore.irq w.2
      rw [a] at this
      exact this.symm
    rw [e]
    exact ⟨w.1, rfl⟩
  · have w := speed_switch_reset_abs g.timer (apu_bit g.double_speed) 0
    have e : GbHdma.reset_irq (absTimer g.timer) (GbTimer.apu_bit g.double_speed) true
        = (g.timer.speed_switch_reset (apu_bit g.double_speed) 0).2.irq := by
      have := congrArg GbTimer.EdgesCore.irq w.2
      rw [a] at this
      exact this.symm
    rw [e]
    exact ⟨w.1, rfl⟩

theorem beq32_zero (x : UInt32) : Nat.beq x.toNat 0 = (x == 0) := by
  by_cases h : x = 0
  · subst h; rfl
  · have n : x.toNat ≠ 0 := fun c => h (UInt32.toNat_inj.mp c)
    have l : Nat.beq x.toNat 0 = false := by
      cases e : Nat.beq x.toNat 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) n
    rw [l, beq_false_of_ne h]

theorem pos32 (x : UInt32) : (decide (x > 0)) = !Nat.beq x.toNat 0 := by
  rw [beq32_zero]
  by_cases h : x = 0
  · subst h; rfl
  · have n : x.toNat ≠ 0 := fun c => h (UInt32.toNat_inj.mp c)
    have l : x > 0 := UInt32.lt_iff_toNat_lt.mpr (show 0 < x.toNat by omega)
    rw [beq_false_of_ne h]
    exact decide_eq_true l

theorem sub_one (x : UInt32) (h : 0 < x.toNat) : (x - 1).toNat = x.toNat - 1 := by
  rw [UInt32.toNat_sub_of_le]
  · rfl
  · rw [UInt32.le_iff_toNat_le]; exact h

/-- `count_reset` (the running half of `after_clock`): the counter and whether the reset is due. -/
theorem count_reset_eq (g : Gb P A) :
    (after_running g).switch_pause.toNat
        = GbHdma.running_pause g.switch_pause.toNat g.counter_reset_due ∧
      (after_running g).counter_reset_due
        = GbHdma.due_left g.counter_reset_due
            (GbHdma.reset_now g.switch_pause.toNat g.counter_reset_due) := by
  have rc : ∀ (x : Gb P A), (reset_counter x true).switch_pause = x.switch_pause ∧
      (reset_counter x true).counter_reset_due = x.counter_reset_due := by
    intro x
    unfold reset_counter
    simp only [apply_ite Gb.switch_pause, apply_ite Gb.counter_reset_due, ite_self, and_self]
  have lc : GbHdma.late_counting g.switch_pause.toNat g.counter_reset_due
      = (decide (g.switch_pause > 0) && g.counter_reset_due) := by
    unfold GbHdma.late_counting
    rw [pos32]
  simp only [GbHdma.running_pause, GbHdma.reset_now, GbHdma.due_left, lc]
  unfold after_running
  cases c : (decide (g.switch_pause > 0) && g.counter_reset_due)
  · simp only [Bool.false_eq_true, if_false, Bool.false_and, Bool.not_false, Bool.and_true]
    exact ⟨rfl, trivial⟩
  · have both := Bool.and_eq_true_iff.mp c
    have p : 0 < g.switch_pause.toNat :=
      UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true both.1)
    have s := sub_one _ p
    have z : Nat.beq (g.switch_pause.toNat - 1) 0 = (g.switch_pause - 1 == 0) := by
      rw [← s, beq32_zero]
    simp only [if_true, Bool.true_and, z]
    cases h : (g.switch_pause - 1 == 0)
    · simp only [Bool.false_eq_true, if_false, Bool.not_false, Bool.and_true]
      exact ⟨s, trivial⟩
    · simp only [if_true, Bool.not_true, Bool.and_false]
      refine ⟨?_, (rc _).2⟩
      rw [(rc _).1]; exact s

/-- `pause_step` (a pause M-cycle of `after_clock`). -/
theorem pause_step_eq (g : Gb P A) (h : 0 < g.switch_pause.toNat) :
    let pending := g.ie &&& g.iflag &&& 0x1F
    (after_paused g).switch_pause.toNat
        = GbHdma.paused_pause g.switch_pause.toNat pending.toNat g.counter_reset_due ∧
      (after_paused g).cpu
        = if GbHdma.pause_over g.switch_pause.toNat pending.toNat then Cpu.leave_stop g.cpu
          else g.cpu := by
  intro pending
  have s := sub_one _ h
  have z : Nat.beq (g.switch_pause.toNat - 1) 0 = (g.switch_pause - 1 == 0) := by
    rw [← s, beq32_zero]
  have first : Nat.beq g.switch_pause.toNat 32768 = (g.switch_pause == SWITCH_PAUSE_M) := by
    have e : SWITCH_PAUSE_M = 32768 := pause_length
    rw [e]
    by_cases k : g.switch_pause = 32768
    · rw [k]; rfl
    · have n : g.switch_pause.toNat ≠ 32768 := fun c => k (UInt32.toNat_inj.mp c)
      have l : Nat.beq g.switch_pause.toNat 32768 = false := by
        cases e' : Nat.beq g.switch_pause.toNat 32768
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true e') n
      rw [l, beq_false_of_ne k]
  have pn : Nat.beq pending.toNat 0 = (pending == 0) := Ratboy.Gb.Hdma.beq8_nat pending 0
  have over : GbHdma.pause_over g.switch_pause.toNat pending.toNat
      = ((pending != 0 && !(g.switch_pause == SWITCH_PAUSE_M)) || (g.switch_pause - 1 == 0)) := by
    unfold GbHdma.pause_over
    dsimp only
    rw [pn, first, z]
    rfl
  have pp : ∀ (a b : Nat) (d : Bool), GbHdma.paused_pause a b d
      = (match GbHdma.pause_over a b with
        | true => (match d with | true => 2 | false => 0)
        | false => a - 1) := fun _ _ _ => rfl
  rw [pp, over]
  unfold after_paused
  dsimp only
  change (if ((pending != 0 && !(g.switch_pause == SWITCH_PAUSE_M)) || (g.switch_pause - 1 == 0)) = true
      then _ else _ : Gb P A).switch_pause.toNat = _ ∧
    (if ((pending != 0 && !(g.switch_pause == SWITCH_PAUSE_M)) || (g.switch_pause - 1 == 0)) = true
      then _ else _ : Gb P A).cpu = _
  cases c : ((pending != 0 && !(g.switch_pause == SWITCH_PAUSE_M)) || (g.switch_pause - 1 == 0))
  · simp only [Bool.false_eq_true, if_false]
    exact ⟨s, trivial⟩
  · simp only [if_true]
    refine ⟨?_, trivial⟩
    cases g.counter_reset_due <;> rfl

/-- `flip_speed`, the tail of `switch_speed`. -/
theorem flip_speed_eq (g : Gb P A) :
    (switch_speed g).double_speed = !g.double_speed ∧ (switch_speed g).speed_armed = false ∧
      (switch_speed g).switch_pause.toNat = 32768 := by
  refine ⟨switch_toggles g, (switch_speed_sets g).2.1, ?_⟩
  rw [(switch_speed_sets g).1]; rfl

end Ratboy.Gb.Speed

namespace Ratboy.Gb.Clock

open Ratboy.Gb RatboyModel.Spec

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- `shorten_pause`: a transfer inside the pause counts toward it. -/
theorem shorten_pause_eq (g : Gb P A) :
    (shorten_pause g).switch_pause.toNat
      = GbHdma.shortened g.switch_pause.toNat (g.cpu.phase == .stopped) := by
  have c : Nat.ble 18 g.switch_pause.toNat = decide (g.switch_pause > 17) := by
    by_cases h : g.switch_pause > 17
    · have : 17 < g.switch_pause.toNat := UInt32.lt_iff_toNat_lt.mp h
      rw [decide_eq_true h]
      exact Nat.ble_eq_true_of_le this
    · have : ¬ 17 < g.switch_pause.toNat := fun c => h (UInt32.lt_iff_toNat_lt.mpr c)
      rw [decide_eq_false h]
      cases e : Nat.ble 18 g.switch_pause.toNat
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true e) (by omega)
  have sh : ∀ (a : Nat) (b : Bool), GbHdma.shortened a b
      = (match b && Nat.ble 18 a with | true => a - 17 | false => a) := fun _ _ => rfl
  rw [sh, c]
  unfold shorten_pause
  cases h : (g.cpu.phase == .stopped && decide (g.switch_pause > 17))
  · rfl
  · have both := Bool.and_eq_true_iff.mp h
    have p : 17 < g.switch_pause.toNat := UInt32.lt_iff_toNat_lt.mp (of_decide_eq_true both.2)
    simp only [if_true]
    rw [UInt32.toNat_sub_of_le]
    · rfl
    · rw [UInt32.le_iff_toNat_le]; show 17 ≤ _; omega

end Ratboy.Gb.Clock
