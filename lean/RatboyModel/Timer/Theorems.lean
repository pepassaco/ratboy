/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Timer
import RatboyModel.Gb.Irq
/-! When a TIMA overflow requests its interrupt. -/

namespace Ratboy.Timer

/-- A tick requests the interrupt only at the end of cycle A of an overflow. -/
theorem tick_irq_from_overflow (t : Timer) (a s : UInt16) (h : (t.tick a s).2.irq = true) :
    t.reload = .Overflowed ∧ t.reload_t - 1 = 0 ∧ t.irq_sent = false := by
  have h' : (t.step_reload).2 = true := h
  unfold Timer.step_reload at h'
  cases hr : t.reload with
  | Idle => simp [hr] at h'
  | Reloaded => simp [hr] at h'; split at h' <;> simp at h'
  | Overflowed =>
    simp only [hr] at h'
    split at h'
    · rename_i h0
      exact ⟨rfl, by simpa using h0, by simpa using h'⟩
    · simp at h'

theorem tac_bit_cases (tac : UInt8) :
    (tac_bit tac).toNat = 512 ∨ (tac_bit tac).toNat = 8 ∨ (tac_bit tac).toNat = 32 ∨
      (tac_bit tac).toNat = 128 := by
  unfold tac_bit
  split <;> simp

theorem and_bit_ne_zero (x k : Nat) : x &&& 2 ^ k ≠ 0 ↔ x / 2 ^ k % 2 = 1 := by
  have hbit : x.testBit k = decide (x / 2 ^ k % 2 = 1) := Nat.testBit_eq_decide_div_mod_eq
  constructor
  · intro h
    by_cases hb : x / 2 ^ k % 2 = 1
    · exact hb
    · refine absurd (Nat.eq_of_testBit_eq fun i => ?_) h
      rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : k = i
      · subst hi
        rw [hbit, decide_eq_false hb, Bool.false_and]
      · rw [decide_eq_false hi, Bool.and_false]
  · intro h e
    have := congrArg (fun n => n.testBit k) e
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Nat.zero_testBit, Bool.and_true] at this
    rw [hbit, decide_eq_true h] at this
    exact Bool.noConfusion this

/-- A falling edge of any bit the timer can watch is a carry out of the low four bits. -/
theorem falling_edge_low (c : UInt16) (tac : UInt8) (h1 : signal c tac = true)
    (h2 : signal (c + 1) tac = false) : (c.toNat + 1) % 16 = 0 := by
  unfold signal at h1 h2
  rw [Bool.and_eq_true] at h1
  obtain ⟨he, hb⟩ := h1
  rw [he, Bool.true_and] at h2
  have hb' : c.toNat &&& (tac_bit tac).toNat ≠ 0 := by
    intro h
    have : c &&& tac_bit tac = 0 := UInt16.toNat_inj.mp (by simpa using h)
    simp [this] at hb
  have h2' : (c.toNat + 1) % 65536 &&& (tac_bit tac).toNat = 0 := by
    have : (c + 1) &&& tac_bit tac = 0 := by simpa using h2
    simpa [UInt16.toNat_and, UInt16.toNat_add] using congrArg UInt16.toNat this
  have hc : c.toNat < 65536 := c.toNat_lt
  rcases tac_bit_cases tac with h | h | h | h <;> rw [h] at hb' h2'
  · have e1 := (and_bit_ne_zero c.toNat 9).mp hb'
    have e2 : ¬((c.toNat + 1) % 65536 / 2 ^ 9 % 2 = 1) :=
      fun x => (and_bit_ne_zero _ 9).mpr x h2'
    omega
  · have e1 := (and_bit_ne_zero c.toNat 3).mp hb'
    have e2 : ¬((c.toNat + 1) % 65536 / 2 ^ 3 % 2 = 1) :=
      fun x => (and_bit_ne_zero _ 3).mpr x h2'
    omega
  · have e1 := (and_bit_ne_zero c.toNat 5).mp hb'
    have e2 : ¬((c.toNat + 1) % 65536 / 2 ^ 5 % 2 = 1) :=
      fun x => (and_bit_ne_zero _ 5).mpr x h2'
    omega
  · have e1 := (and_bit_ne_zero c.toNat 7).mp hb'
    have e2 : ¬((c.toNat + 1) % 65536 / 2 ^ 7 % 2 = 1) :=
      fun x => (and_bit_ne_zero _ 7).mpr x h2'
    omega

/-- Away from that carry the counter only advances. -/
theorem step_count_quiet (t : Timer) (h : (t.counter.toNat + 1) % 16 ≠ 0) :
    t.step_count = { t with counter := t.counter + 1 } := by
  have hno : (signal t.counter t.tac && !signal (t.counter + 1) t.tac) = false := by
    cases h1 : signal t.counter t.tac with
    | false => rfl
    | true =>
      cases h2 : signal (t.counter + 1) t.tac with
      | true => rfl
      | false => exact absurd (falling_edge_low _ _ h1 h2) h
  simp [Timer.step_count, hno]

/-- One T-cycle of cycle A before its last: nothing is requested and TIMA stays. -/
theorem tick_cycle_a (t : Timer) (a s : UInt16) (hr : t.reload = .Overflowed)
    (hn : t.reload_t - 1 ≠ 0) (hc : (t.counter.toNat + 1) % 16 ≠ 0) :
    (t.tick a s).2.irq = false ∧
      (t.tick a s).1 = { t with reload_t := t.reload_t - 1, counter := t.counter + 1 } := by
  have hs : t.step_reload = ({ t with reload_t := t.reload_t - 1 }, false) := by
    simp [Timer.step_reload, hr, hn]
  refine ⟨?_, ?_⟩
  · show (t.step_reload).2 = false
    rw [hs]
  · show (t.step_reload).1.step_count = _
    rw [hs]
    exact step_count_quiet { t with reload_t := t.reload_t - 1 } hc

/-- The last T-cycle of cycle A: TMA is loaded and the interrupt requested. -/
theorem tick_reload (t : Timer) (a s : UInt16) (hr : t.reload = .Overflowed)
    (hn : t.reload_t - 1 = 0) (hs : t.irq_sent = false) (hc : (t.counter.toNat + 1) % 16 ≠ 0) :
    (t.tick a s).2.irq = true ∧ (t.tick a s).1.tima = t.tma ∧ (t.tick a s).1.reload = .Reloaded := by
  have h : t.step_reload =
      ({ t with reload_t := RELOAD_T, tima := t.tma, reload := .Reloaded }, true) := by
    unfold Timer.step_reload
    rw [hr]
    dsimp only
    rw [hn, hs]
    rfl
  have q := step_count_quiet
    { t with reload_t := RELOAD_T, tima := t.tma, reload := .Reloaded } hc
  refine ⟨?_, ?_, ?_⟩
  · show (t.step_reload).2 = true
    rw [h]
  · show ((t.step_reload).1.step_count).tima = t.tma
    rw [h]
    exact congrArg Timer.tima q
  · show ((t.step_reload).1.step_count).reload = .Reloaded
    rw [h]
    exact congrArg Timer.reload q

/-- The state right after a tick in which TIMA overflowed. -/
theorem tick_overflow (t : Timer) (a s : UInt16) (hr : t.reload = .Idle) (hf : t.tima = 0xFF)
    (h1 : signal t.counter t.tac = true) (h2 : signal (t.counter + 1) t.tac = false) :
    (t.tick a s).2.irq = false ∧
    (t.tick a s).1 = { t with counter := t.counter + 1, tima := 0, reload := .Overflowed,
                              reload_t := 4, irq_sent := false } ∧
    (t.tick a s).1.counter.toNat % 16 = 0 := by
  have hs : t.step_reload = (t, false) := by simp [Timer.step_reload, hr]
  have h : (t.tick a s).1 = { t with counter := t.counter + 1, tima := 0, reload := .Overflowed,
                                      reload_t := 4, irq_sent := false } := by
    show (t.step_reload).1.step_count = _
    rw [hs]
    unfold Timer.step_count
    dsimp only
    rw [h1, h2]
    show Timer.increment { t with counter := t.counter + 1 } = _
    unfold Timer.increment
    dsimp only
    rw [hf]
    rfl
  refine ⟨?_, h, ?_⟩
  · show (t.step_reload).2 = false
    rw [hs]
  · rw [h]
    have := falling_edge_low _ _ h1 h2
    have hlt : t.counter.toNat < 65536 := t.counter.toNat_lt
    simp [UInt16.toNat_add]
    omega

/-- `n` T-cycles with no register write. -/
def Timer.ticks (t : Timer) (a s : UInt16) : Nat → Timer
  | 0 => t
  | n + 1 => ((t.ticks a s n).tick a s).1

/-- After the overflowing T-cycle, with no register write: the interrupt is requested by the
fourth T-cycle and not by the three before; until then TIMA reads 0, then TMA. -/
theorem overflow_irq_timing (t : Timer) (a s : UInt16) (hr : t.reload = .Overflowed)
    (hn : t.reload_t = 4) (hs : t.irq_sent = false) (hz : t.tima = 0)
    (hc : t.counter.toNat % 16 = 0) :
    (∀ n, n < 3 → ((t.ticks a s n).tick a s).2.irq = false ∧ (t.ticks a s (n + 1)).tima = 0) ∧
    ((t.ticks a s 3).tick a s).2.irq = true ∧ (t.ticks a s 4).tima = t.tma := by
  have hlt : t.counter.toNat < 65536 := t.counter.toNat_lt
  have q0 : (t.counter.toNat + 1) % 16 ≠ 0 := by omega
  have q1 : ((t.counter + 1).toNat + 1) % 16 ≠ 0 := by simp [UInt16.toNat_add]; omega
  have q2 : ((t.counter + 1 + 1).toNat + 1) % 16 ≠ 0 := by simp [UInt16.toNat_add]; omega
  have q3 : ((t.counter + 1 + 1 + 1).toNat + 1) % 16 ≠ 0 := by simp [UInt16.toNat_add]; omega
  have s1 := tick_cycle_a t a s hr (by rw [hn]; decide) q0
  have e1 : t.ticks a s 1 = { t with reload_t := 3, counter := t.counter + 1 } := by
    show (t.tick a s).1 = _
    rw [s1.2, hn]; rfl
  have s2 := tick_cycle_a (t.ticks a s 1) a s (by rw [e1]; exact hr) (by rw [e1]; show (3 : UInt8) - 1 ≠ 0; decide)
    (by rw [e1]; exact q1)
  have e2 : t.ticks a s 2 = { t with reload_t := 2, counter := t.counter + 1 + 1 } := by
    show ((t.ticks a s 1).tick a s).1 = _
    rw [s2.2, e1]
    dsimp only
    rw [show (3 : UInt8) - 1 = 2 by decide]
  have s3 := tick_cycle_a (t.ticks a s 2) a s (by rw [e2]; exact hr) (by rw [e2]; show (2 : UInt8) - 1 ≠ 0; decide)
    (by rw [e2]; exact q2)
  have e3 : t.ticks a s 3 = { t with reload_t := 1, counter := t.counter + 1 + 1 + 1 } := by
    show ((t.ticks a s 2).tick a s).1 = _
    rw [s3.2, e2]
    dsimp only
    rw [show (2 : UInt8) - 1 = 1 by decide]
  have s4 := tick_reload (t.ticks a s 3) a s (by rw [e3]; exact hr)
    (by rw [e3]; show (1 : UInt8) - 1 = 0; decide) (by rw [e3]; exact hs) (by rw [e3]; exact q3)
  refine ⟨?_, s4.1, ?_⟩
  · intro n hn3
    match n, hn3 with
    | 0, _ => exact ⟨s1.1, by rw [e1]; exact hz⟩
    | 1, _ => exact ⟨s2.1, by rw [e2]; exact hz⟩
    | 2, _ => exact ⟨s3.1, by rw [e3]; exact hz⟩
  · show ((t.ticks a s 3).tick a s).1.tima = t.tma
    rw [s4.2.1, e3]

/-- A DIV write in cycle A requests the interrupt at once. -/
theorem write_div_in_cycle_a (t : Timer) (a s : UInt16) (hr : t.reload = .Overflowed)
    (he : t.tac &&& 4 ≠ 0) (hs : t.irq_sent = false) : (t.write_div a s).2.irq = true := by
  unfold Timer.write_div
  simp [hr, he, hs]
  split <;> simp

/-- A TIMA write in cycle A cancels the reload and its interrupt. -/
theorem write_tima_in_cycle_a_cancels (t : Timer) (v : UInt8) (a s : UInt16)
    (hr : t.reload = .Overflowed) : ((t.write_tima v).tick a s).2.irq = false := by
  have : t.write_tima v = { t with tima := v, reload := .Idle } := by simp [Timer.write_tima, hr]
  rw [this]
  rfl

end Ratboy.Timer

namespace Ratboy.Gb

/-- At the console, the timer's request is IF bit 2 in the same T-cycle. -/
theorem t_cycle_sets_if (s : Irqs) (h : (s.timer.tick (Timer.apu_bit false) 0).2.irq = true) :
    s.t_cycle.iflag = s.iflag ||| 0x04 := by
  simp [Irqs.t_cycle, Irqs.apply_edges, Irqs.request, h]

end Ratboy.Gb
