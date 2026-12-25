/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.HdmaTheorems
/-! The CGB speed switch: it flips KEY1's speed bit and pauses the CPU for 32768 M-cycles unless an
interrupt ends the pause. -/

namespace Ratboy.Gb.Speed

open Ratboy.Gb

variable {P A : Type} [DmaPpu P] [ClockApu A]

theorem pause_length : SWITCH_PAUSE_M = 32768 := by decide

/-- A switch sets the pause, clears KEY1's armed bit and flips the speed. -/
theorem switch_speed_sets (g : Gb P A) :
    (switch_speed g).switch_pause = 32768 ∧ (switch_speed g).speed_armed = false ∧
      (switch_speed g).double_speed = !(Hdma.speed_switch (switch_counter g)).double_speed := by
  unfold switch_speed
  dsimp only
  exact ⟨pause_length, rfl, rfl⟩

theorem switch_counter_speed (g : Gb P A) :
    (switch_counter g).double_speed = g.double_speed ∧ (switch_counter g).config = g.config := by
  unfold switch_counter reset_counter
  simp only [apply_ite Gb.double_speed, apply_ite Gb.config, ite_self, and_self]

theorem read_plain_speed (g : Gb P A) (a : UInt16) :
    (read_plain g a).1.double_speed = g.double_speed := by
  unfold read_plain
  simp only [apply_ite Prod.fst, apply_ite Gb.double_speed, ite_self]

theorem speed_switch_speed (g : Gb P A) : (Hdma.speed_switch g).double_speed = g.double_speed := by
  have poll_ds : ∀ x : Gb P A, (Hdma.poll x).double_speed = x.double_speed := by
    intro x
    unfold Hdma.poll Hdma.take_request
    dsimp only
    split <;> rfl
  have per_ds : ∀ x : Gb P A, (Hdma.enabled_in_period x).1.double_speed = x.double_speed := by
    intro x
    unfold Hdma.enabled_in_period Hdma.hdma_period
    split <;> rfl
  have pre_ds : ∀ x : Gb P A, (Hdma.keep_prefetch x).double_speed = x.double_speed := by
    intro x
    unfold Hdma.keep_prefetch
    exact read_plain_speed _ _
  have b : (Hdma.enabled_in_period (Hdma.poll g)).1.double_speed = g.double_speed :=
    (per_ds _).trans (poll_ds _)
  unfold Hdma.speed_switch
  simp only [apply_ite Gb.double_speed, pre_ds, b, ite_self]

/-- **The switch toggles KEY1's speed bit** (bit 7). -/
theorem switch_toggles (g : Gb P A) :
    (switch_speed g).double_speed = !g.double_speed := by
  rw [(switch_speed_sets g).2.2, speed_switch_speed, (switch_counter_speed g).1]

theorem key1_bit7 (g : Gb P A) (h : g.config.is_cgb = true) :
    read_key1 g &&& 0x80 = if g.double_speed then 0x80 else 0 := by
  unfold read_key1
  rw [h]
  cases g.double_speed <;> cases g.speed_armed <;> rfl

/-! ## The pause -/

/-- `n` pause M-cycles, as far as the pause goes. -/
def pause_steps : Nat → Gb P A → Gb P A
  | 0, g => g
  | n + 1, g => after_clock (pause_steps n g)

/-- A speed switch's pause, at its start or later, with no interrupt pending. -/
structure Pausing (g : Gb P A) (left : Nat) : Prop where
  stopped : g.cpu.phase = .stopped
  left_eq : g.switch_pause.toNat = left
  quiet : g.ie &&& g.iflag &&& 0x1F = 0

theorem after_clock_pausing (g : Gb P A) (left : Nat) (h : Pausing g left) (hl : 1 < left) :
    after_clock g = { g with switch_pause := g.switch_pause - 1 } ∧
      Pausing (after_clock g) (left - 1) := by
  have pos : g.switch_pause > 0 := by
    apply UInt32.lt_iff_toNat_lt.mpr
    show 0 < g.switch_pause.toNat
    rw [h.left_eq]; omega
  have sub : (g.switch_pause - 1).toNat = left - 1 := by
    rw [UInt32.toNat_sub_of_le]
    · rw [h.left_eq]; rfl
    · rw [UInt32.le_iff_toNat_le, h.left_eq]; show 1 ≤ left; omega
  have nz : (g.switch_pause - 1 == 0) = false := by
    apply beq_false_of_ne
    intro c
    rw [c] at sub
    have : (0 : Nat) = left - 1 := sub
    omega
  have e : after_clock g = { g with switch_pause := g.switch_pause - 1 } := by
    unfold after_clock
    have s : (!(g.cpu.phase == .stopped)) = false := by rw [h.stopped]; rfl
    rw [s]
    simp only [Bool.false_eq_true, if_false, pos, if_true]
    unfold after_paused
    dsimp only
    have np : (g.ie &&& g.iflag &&& 31 != 0) = false := by rw [h.quiet]; rfl
    simp only [np, nz, Bool.false_and, Bool.or_self, Bool.false_eq_true, if_false]
  refine ⟨e, ?_⟩
  rw [e]
  exact ⟨h.stopped, sub, h.quiet⟩

theorem pause_counts (g : Gb P A) (left : Nat) (h : Pausing g left) (n : Nat) (hn : n < left) :
    Pausing (pause_steps n g) (left - n) ∧ (pause_steps n g).cpu = g.cpu ∧
      (pause_steps n g).counter_reset_due = g.counter_reset_due := by
  induction n with
  | zero => exact ⟨h, rfl, rfl⟩
  | succ n ih =>
    obtain ⟨p, c, d⟩ := ih (by omega)
    have s := after_clock_pausing _ _ p (by omega)
    refine ⟨?_, ?_, ?_⟩
    · have : left - (n + 1) = left - n - 1 := by omega
      rw [this]; exact s.2
    · show (after_clock _).cpu = _
      rw [s.1]; exact c
    · show (after_clock _).counter_reset_due = _
      rw [s.1]; exact d

theorem last_pause (g : Gb P A) (h : Pausing g 1) :
    (after_clock g).cpu = Cpu.leave_stop g.cpu ∧
      (after_clock g).switch_pause = if g.counter_reset_due then RESET_AFTER_WAKE_M else 0 := by
  have one : g.switch_pause = 1 := by
    apply UInt32.toNat_inj.mp
    rw [h.left_eq]; rfl
  unfold after_clock
  have s : (!(g.cpu.phase == .stopped)) = false := by rw [h.stopped]; rfl
  have pos : g.switch_pause > 0 := by rw [one]; decide
  rw [s]
  simp only [Bool.false_eq_true, if_false, pos, if_true]
  unfold after_paused
  dsimp only
  have z : (g.switch_pause - 1 == 0) = true := by rw [one]; rfl
  simp only [z, Bool.or_true, if_true, and_self]

/-- **The pause is `n` M-cycles long** when no interrupt comes: after fewer than `n` the CPU is
still stopped, and the `n`-th ends the STOP (the next cycle fetches). From `switch_speed`,
`n` = 32768 (`switch_speed_sets`, `pause_length`). -/
theorem pause_ends (g : Gb P A) (n : Nat) (h : Pausing g n) (pos : 0 < n) :
    (∀ k, k < n → (pause_steps k g).cpu.phase = .stopped) ∧
      (pause_steps n g).cpu.phase = .fetch := by
  constructor
  · intro k hk
    exact (pause_counts g n h k hk).1.stopped
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨p, c, _⟩ := pause_counts g (m + 1) h m (by omega)
    have e : m + 1 - m = 1 := by omega
    rw [e] at p
    show (after_clock (pause_steps m g)).cpu.phase = _
    rw [(last_pause _ p).1, c]
    unfold Cpu.leave_stop
    have s : (g.cpu.phase == .stopped) = true := by rw [h.stopped]; rfl
    rw [s]
    rfl

end Ratboy.Gb.Speed
