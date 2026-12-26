/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Apu.Apu
/-! The bulk path equals stepping: `Gsr.run n` is `n` calls of `Gsr.tick`. -/

namespace Ratboy.Apu

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-- `Nat.and_two_pow_sub_one_eq_mod` and `Int32.toInt_lt` without `Classical.choice`. -/
theorem testBit_mask (n : Nat) : ∀ i, (2 ^ n - 1).testBit i = decide (i < n) := by
  induction n with
  | zero =>
    intro i
    rw [show 2 ^ 0 - 1 = 0 from rfl, Nat.zero_testBit]
    exact (decide_eq_false (Nat.not_lt_zero i)).symm
  | succ n ih =>
    have p : 0 < 2 ^ n := Nat.pow_pos (by omega)
    have e : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega
    intro i
    cases i with
    | zero =>
      rw [Nat.testBit_zero]
      have : (2 ^ (n + 1) - 1) % 2 = 1 := by omega
      rw [this]
      exact (decide_eq_true (Nat.succ_pos n)).symm
    | succ i =>
      have d : (2 ^ (n + 1) - 1) / 2 = 2 ^ n - 1 := by omega
      rw [Nat.testBit_succ, d, ih i]
      exact decide_eq_decide.mpr ⟨Nat.succ_lt_succ, Nat.lt_of_succ_lt_succ⟩

theorem and_mask (x n : Nat) : x &&& (2 ^ n - 1) = x % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, testBit_mask, Nat.testBit_mod_two_pow, Bool.and_comm]

theorem int32_bounds (x : Int32) : -2147483648 ≤ x.toInt ∧ x.toInt < 2147483648 := by
  have h := x.toBitVec.isLt
  have e : x.toInt = x.toBitVec.toInt := rfl
  rw [e, BitVec.toInt_eq_toNat_cond]
  by_cases c : 2 * x.toBitVec.toNat < 2 ^ 32
  · rw [if_pos c]; constructor <;> omega
  · rw [if_neg c]; constructor <;> omega

/-- `n` APU steps. -/
def Gsr.steps : Nat → Gsr → Gsr
  | 0, g => g
  | n + 1, g => Gsr.steps n g.step

theorem Gsr.ticks_add (m n : Nat) (g : Gsr) : g.ticks (m + n) = (g.ticks m).ticks n := by
  induction m generalizing g with
  | zero => simp [Gsr.ticks]
  | succ m ih => rw [Nat.succ_add]; exact ih g.tick

/-! ## The invariant `run` needs: the pulse channels' periods are not zero

With a zero period the Rattle `events` would divide by zero. No write can make one. -/

def Gsr.WF (g : Gsr) : Prop := 0 < g.ch1.period.toNat ∧ 0 < g.ch2.period.toNat

theorem period_pos (f : UInt16) (h1 : f.toNat ≠ 2048) (h2 : f.toNat ≠ 34816) :
    0 < ((2048 - f) * 2 : UInt16).toNat := by
  have hf : f.toNat < 65536 := f.toNat_lt
  simp only [UInt16.toNat_mul, UInt16.toNat_sub]
  have : (2048 : UInt16).toNat = 2048 := rfl
  have : (2 : UInt16).toNat = 2 := rfl
  simp only [*]
  omega

theorem period_pos_of_lt (f : UInt16) (h : f.toNat < 2048) : 0 < ((2048 - f) * 2 : UInt16).toNat :=
  period_pos f (by omega) (by omega)

theorem period_pos_of_bit (f : UInt16) (h : (f &&& 2048 == 0) = true) :
    0 < ((2048 - f) * 2 : UInt16).toNat := by
  have h' : f &&& 2048 = 0 := by simpa using h
  refine period_pos f (fun e => ?_) (fun e => ?_)
  · have : f = 2048 := UInt16.toNat_inj.mp e
    subst this; exact absurd h' (by decide)
  · have : f = 34816 := UInt16.toNat_inj.mp e
    subst this; exact absurd h' (by decide)

theorem Square.write_freq_pos (s : Square) (f : UInt16) (h : f.toNat < 2048) :
    0 < (s.write_freq f).period.toNat := by
  unfold Square.write_freq
  split <;> exact period_pos_of_lt f h

theorem Square.write_nr3_pos (s : Square) (v : UInt8) : 0 < (s.write_nr3 v).period.toNat := by
  apply Square.write_freq_pos
  have hv : v.toNat < 2 ^ 11 := Nat.lt_trans v.toNat_lt (by decide)
  have h7 : s.freq.toNat &&& 1792 < 2 ^ 11 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  have := Nat.or_lt_two_pow h7 hv
  simpa using this

theorem Square.write_duty_nr4_pos (s : Square) (v : UInt8) (cc odd : UInt16) (on : Bool) :
    0 < (s.write_duty_nr4 v cc odd on).period.toNat := by
  have h : 0 < (s.write_freq (((v &&& 7).toUInt16 <<< 8) ||| (s.freq &&& 0xFF))).period.toNat := by
    apply Square.write_freq_pos
    have h1 : ((v &&& 7).toUInt16 <<< 8).toNat < 2 ^ 11 := by
      have : (v &&& 7).toNat ≤ 7 := by
        rw [UInt8.toNat_and]; exact Nat.and_le_right
      simp [UInt16.toNat_shiftLeft, Nat.shiftLeft_eq] at this ⊢
      omega
    have h2 : (s.freq &&& 0xFF).toNat < 2 ^ 11 := by
      rw [UInt16.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have := Nat.or_lt_two_pow h1 h2
    rwa [UInt16.toNat_or]
  unfold Square.write_duty_nr4
  dsimp only
  split <;> exact h

/-! ### Fields the square operations keep -/

@[simp] theorem Square.advance_period (s : Square) : s.advance.period = s.period := rfl
@[simp] theorem Square.step_duty_period (s : Square) : s.step_duty.period = s.period := by
  unfold Square.step_duty; dsimp only; split <;> rfl
@[simp] theorem Square.step_env_len_period (s : Square) :
    s.step_envelope_and_length.period = s.period := rfl
@[simp] theorem Square.write_nr1_period (s : Square) (v cc) : (s.write_nr1 v cc).period = s.period := rfl
@[simp] theorem Square.write_nr2_period (s : Square) (v) : (s.write_nr2 v).period = s.period := rfl
@[simp] theorem Square.write_length_nr4_period (s : Square) (v cc) :
    (s.write_length_nr4 v cc).period = s.period := rfl
@[simp] theorem Square.reset_period (s : Square) : s.reset.period = s.period := rfl

/-! ### Preservation -/

/-- `g'` has the same pulse periods as `g`. -/
def Gsr.SamePeriods (g g' : Gsr) : Prop := g'.ch1.period = g.ch1.period ∧ g'.ch2.period = g.ch2.period

theorem Gsr.WF_of_same {g g' : Gsr} (h : g.SamePeriods g') (w : g.WF) : g'.WF := by
  unfold Gsr.WF at *; rw [h.1, h.2]; exact w

theorem Gsr.WF_sweep_frequency {g : Gsr} : g.SamePeriods g.sweep_frequency.1 := by
  unfold Gsr.sweep_frequency Gsr.SamePeriods
  dsimp only
  split <;> split <;> exact ⟨rfl, rfl⟩

theorem Gsr.WF_with_sweep (g : Gsr) (s : Sweep) : ({ g with sweep := s } : Gsr).WF ↔ g.WF := Iff.rfl

theorem Gsr.WF_step_sweep {g : Gsr} (w : g.WF) : g.step_sweep.WF := by
  have freq_ok : ∀ h : Gsr, h.WF → h.sweep_frequency.1.WF :=
    fun h wh => Gsr.WF_of_same Gsr.WF_sweep_frequency wh
  have set_ok : ∀ (h : Gsr) (f : UInt16) (s : Sweep), h.WF → (f &&& 2048 == 0) = true →
      ({ h with sweep := s, ch1 := h.ch1.set_freq f } : Gsr).WF :=
    fun h f s wh hf => ⟨period_pos_of_bit f hf, wh.2⟩
  have w1 : ({ g with sweep := { g.sweep with cd := (due g.sweep.cd).1 } } : Gsr).WF := w
  obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := g
  unfold Gsr.step_sweep
  dsimp only
  split
  · exact ⟨w.1, w.2⟩
  split
  · exact ⟨w.1, w.2⟩
  apply (Gsr.WF_with_sweep _ _).mpr
  split
  · rename_i h
    rw [Bool.and_eq_true] at h
    exact freq_ok _ (set_ok _ _ _ (freq_ok _ w1) h.1)
  · exact freq_ok _ w1

theorem Gsr.WF_step_square1 {g : Gsr} (w : g.WF) : g.step_square1.WF := by
  unfold Gsr.step_square1
  have w1 : ({ g with ch1 := g.ch1.step_duty } : Gsr).WF :=
    ⟨by simpa using w.1, w.2⟩
  have w2 := Gsr.WF_step_sweep w1
  exact ⟨w2.1, w2.2⟩

theorem Gsr.WF_step_square2 {g : Gsr} (w : g.WF) : g.step_square2.WF :=
  ⟨w.1, by unfold Gsr.step_square2; simpa using w.2⟩

theorem Gsr.same_step_wave (g : Gsr) : g.SamePeriods g.step_wave := ⟨rfl, rfl⟩
theorem Gsr.same_step_noise (g : Gsr) : g.SamePeriods g.step_noise := ⟨rfl, rfl⟩

theorem Gsr.WF_step {g : Gsr} (w : g.WF) : g.step.WF := by
  unfold Gsr.step
  have w0 : ({ g with cc := (g.cc + 1) &&& 0x7FFF } : Gsr).WF := w
  exact Gsr.WF_of_same (Gsr.same_step_noise _) (Gsr.WF_of_same (Gsr.same_step_wave _)
    (Gsr.WF_step_square2 (Gsr.WF_step_square1 w0)))

theorem Gsr.WF_tick {g : Gsr} (w : g.WF) : g.tick.WF := by
  unfold Gsr.tick
  dsimp only
  split
  · split
    · exact w
    · exact Gsr.WF_step (g := { g with dot_phase := !g.dot_phase }) w
  · exact w

theorem Gsr.WF_ticks (n : Nat) {g : Gsr} (w : g.WF) : (g.ticks n).WF := by
  induction n generalizing g with
  | zero => exact w
  | succ n ih => exact ih (Gsr.WF_tick w)

/-! ## `step` does not look at the dot counters -/

theorem Gsr.sweep_frequency_dots (g : Gsr) (p : Bool) (k : UInt8) :
    ({ g with dot_phase := p, skip := k } : Gsr).sweep_frequency
      = ({ g.sweep_frequency.1 with dot_phase := p, skip := k }, g.sweep_frequency.2) := by
  unfold Gsr.sweep_frequency
  dsimp only
  split <;> split <;> rfl

theorem Gsr.step_sweep_dots (g : Gsr) (p : Bool) (k : UInt8) :
    ({ g with dot_phase := p, skip := k } : Gsr).step_sweep
      = { g.step_sweep with dot_phase := p, skip := k } := by
  unfold Gsr.step_sweep
  dsimp only
  split
  · rfl
  split
  · rfl
  have h := Gsr.sweep_frequency_dots
    { g with sweep := { g.sweep with cd := (due g.sweep.cd).1 } } p k
  dsimp only at h
  simp only [h]
  generalize Gsr.sweep_frequency { g with sweep := { g.sweep with cd := (due g.sweep.cd).1 } } = r
  obtain ⟨r, f⟩ := r
  dsimp only
  split
  · rename_i c
    have h2 := Gsr.sweep_frequency_dots
      { r with sweep := { r.sweep with shadow := f }, ch1 := r.ch1.set_freq f } p k
    dsimp only at h2
    simp only [h2]
  · rfl

theorem Gsr.step_square1_dots (g : Gsr) (p : Bool) (k : UInt8) :
    ({ g with dot_phase := p, skip := k } : Gsr).step_square1
      = { g.step_square1 with dot_phase := p, skip := k } := by
  unfold Gsr.step_square1
  dsimp only
  have h := Gsr.step_sweep_dots { g with ch1 := g.ch1.step_duty } p k
  dsimp only at h
  simp only [h]

theorem Gsr.step_square2_dots (g : Gsr) (p : Bool) (k : UInt8) :
    ({ g with dot_phase := p, skip := k } : Gsr).step_square2
      = { g.step_square2 with dot_phase := p, skip := k } := by
  cases g
  rfl
theorem Gsr.step_wave_dots (g : Gsr) (p : Bool) (k : UInt8) :
    ({ g with dot_phase := p, skip := k } : Gsr).step_wave
      = { g.step_wave with dot_phase := p, skip := k } := by
  cases g
  unfold Gsr.step_wave
  dsimp only
  repeat' (first | rfl | split)
theorem Gsr.step_noise_dots (g : Gsr) (p : Bool) (k : UInt8) :
    ({ g with dot_phase := p, skip := k } : Gsr).step_noise
      = { g.step_noise with dot_phase := p, skip := k } := by
  cases g
  unfold Gsr.step_noise
  dsimp only
  repeat' (first | rfl | split)

theorem Gsr.step_dots (g : Gsr) (p : Bool) (k : UInt8) :
    ({ g with dot_phase := p, skip := k } : Gsr).step = { g.step with dot_phase := p, skip := k } := by
  have h : ({ ({ g with dot_phase := p, skip := k } : Gsr) with cc := (g.cc + 1) &&& 0x7FFF } : Gsr)
      = { ({ g with cc := (g.cc + 1) &&& 0x7FFF } : Gsr) with dot_phase := p, skip := k } := rfl
  unfold Gsr.step
  dsimp only
  rw [h, Gsr.step_square1_dots, Gsr.step_square2_dots, Gsr.step_wave_dots, Gsr.step_noise_dots]

theorem Gsr.step_keeps_dots (g : Gsr) : g.step.dot_phase = g.dot_phase ∧ g.step.skip = g.skip := by
  have h := Gsr.step_dots g g.dot_phase g.skip
  have e : ({ g with dot_phase := g.dot_phase, skip := g.skip } : Gsr) = g := rfl
  rw [e] at h
  exact ⟨by rw [h], by rw [h]⟩

theorem Gsr.tick_tick (g : Gsr) (hp : g.dot_phase = true) (hs : g.skip = 0) : g.tick.tick = g.step := by
  have h1 : g.tick = { g with dot_phase := false }.step := by
    unfold Gsr.tick; simp [hp, hs]
  have e : ({ g with dot_phase := false } : Gsr) = { g with dot_phase := false, skip := g.skip } := rfl
  rw [h1, e, Gsr.step_dots]
  have d := Gsr.step_keeps_dots g
  rw [hp, hs] at d
  rw [hs]
  generalize g.step = t at d ⊢
  obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := t
  obtain ⟨d1, d2⟩ := d
  dsimp only at d1 d2
  subst d1 d2
  rfl

theorem Gsr.ticks_two_mul (k : Nat) (g : Gsr) (hp : g.dot_phase = true) (hs : g.skip = 0) :
    g.ticks (2 * k) = g.steps k := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    have e : g.ticks (2 * (k + 1)) = g.tick.tick.ticks (2 * k) := rfl
    rw [e, Gsr.tick_tick g hp hs]
    have d := Gsr.step_keeps_dots g
    exact ih g.step (d.1.trans hp) (d.2.trans hs)

/-! ## A step between rare events -/

/-- A countdown that does not expire within `k` steps. -/
def Far (cd : Int32) (k : Nat) : Prop := cd ≠ OFF → (k : Int) < cd.toInt

/-- A generator's countdown the closed form covers. -/
def Live (cd : Int32) : Prop := cd ≠ OFF → 1 ≤ cd.toInt

structure Gsr.Quiet (g : Gsr) (k : Nat) : Prop where
  g1 : Live g.ch1.cd
  g2 : Live g.ch2.cd
  g3 : Live g.ch3.cd
  g4 : 1 ≤ g.ch4.cd.toInt
  e1 : Far g.ch1.env.cd k
  l1 : Far g.ch1.length.cd k
  sw : Far g.sweep.cd k
  e2 : Far g.ch2.env.cd k
  l2 : Far g.ch2.length.cd k
  l3 : Far g.ch3.length.cd k
  e4 : Far g.ch4.env.cd k
  l4 : Far g.ch4.length.cd k

/-! `simp` closes these through `Int32`'s order instances, which use `Classical.choice`. -/
theorem beq_off_false {x : Int32} (h : x ≠ OFF) : (x == OFF) = false := decide_eq_false h
theorem beq_off_true {x : Int32} (h : x = OFF) : (x == OFF) = true := decide_eq_true h
theorem bne_off_true {x : Int32} (h : x ≠ OFF) : (x != OFF) = true := by
  unfold bne; rw [beq_off_false h]; rfl

theorem toInt_OFF : OFF.toInt = 2147483647 := by decide

theorem toInt_le_OFF (x : Int32) : x.toInt ≤ 2147483647 := by
  have := int32_bounds x; omega

theorem ne_OFF_of_toInt_lt {x : Int32} (h : x.toInt < 2147483647) : x ≠ OFF := by
  intro e; rw [e, toInt_OFF] at h; omega

theorem toInt_pred {x : Int32} (h : 1 ≤ x.toInt) : (x - 1).toInt = x.toInt - 1 := by
  have h2 := int32_bounds x
  rw [Int32.toInt_sub]
  have : (1 : Int32).toInt = 1 := by decide
  rw [this]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem le_zero_iff (x : Int32) : x ≤ 0 ↔ x.toInt ≤ 0 := by
  rw [Int32.le_iff_toInt_le]; exact Iff.rfl

theorem ofNat_toNat_toInt {x : Int32} (h : 0 ≤ x.toInt) : Int32.ofNat x.toInt.toNat = x := by
  apply Int32.toInt_inj.mp
  have h2 := int32_bounds x
  rw [Int32.toInt_ofNat_of_lt (by omega)]
  omega

theorem sub_pred (x b : Int32) : x - 1 - b = x - (b + 1) := by
  apply Int32.toBitVec_inj.mp
  simp only [Int32.toBitVec_sub, Int32.toBitVec_add]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_add]
  omega

theorem sub_zero32 (x : Int32) : x - 0 = x := by
  apply Int32.toBitVec_inj.mp
  simp [Int32.toBitVec_sub]

theorem down_succ (cd : Int32) (k : Nat) (h : Far cd (k + 1)) :
    down (down cd 1) (Int32.ofNat (k % 0x80000000)) = down cd (Int32.ofNat ((k + 1) % 0x80000000)) := by
  unfold down
  by_cases hc : cd = OFF
  · have o : (cd != OFF) = false := by rw [hc]; decide
    simp only [o, Bool.false_eq_true, if_false]
  have hk := h hc
  have hle := toInt_le_OFF cd
  have h1 : (cd - 1 : Int32) ≠ OFF := by
    apply ne_OFF_of_toInt_lt
    rw [toInt_pred (by omega)]; omega
  have a : (cd != OFF) = true := bne_off_true hc
  have b : (cd - 1 != OFF) = true := bne_off_true h1
  simp only [a, b, if_true]
  rw [sub_pred, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Int32.ofNat_add]
  rfl

theorem down_zero (cd : Int32) : down cd (Int32.ofNat (0 % 0x80000000)) = cd := by
  unfold down
  split
  · exact sub_zero32 cd
  · rfl

theorem Far.down {cd : Int32} {k : Nat} (h : Far cd (k + 1)) : Far (Ratboy.Apu.down cd 1) k := by
  intro hne
  unfold Ratboy.Apu.down at hne ⊢
  by_cases hc : cd = OFF
  · simp [hc] at hne
  have hk := h hc
  have a : (cd != OFF) = true := bne_off_true hc
  simp only [a, if_true] at hne ⊢
  rw [toInt_pred (by omega)]; omega

theorem due_quiet (cd : Int32) (k : Nat) (h : Far cd (k + 1)) : due cd = (down cd 1, false) := by
  unfold due down
  by_cases hc : cd = OFF
  · have o : (cd != OFF) = false := by rw [hc]; decide
    have o' : (cd == OFF) = true := beq_off_true hc
    simp only [o, o', Bool.false_eq_true, if_false, if_true]
  have hk := h hc
  have a : (cd == OFF) = false := beq_off_false hc
  have b : (cd != OFF) = true := bne_off_true hc
  simp only [a, b, if_true, Bool.false_eq_true, if_false]
  congr 1
  apply decide_eq_false
  rw [le_zero_iff, toInt_pred (by omega)]; omega

theorem Envelope.step_quiet (e : Envelope) (k : Nat) (h : Far e.cd (k + 1)) :
    e.step = { e with cd := down e.cd 1 } := by
  unfold Envelope.step
  rw [due_quiet _ k h]
  rfl

theorem Length.step_quiet (l : Length) (k : Nat) (h : Far l.cd (k + 1)) :
    l.step = ({ l with cd := down l.cd 1 }, false) := by
  unfold Length.step
  rw [due_quiet _ k h]
  rfl

/-! ### `events` -/

theorem events_zero (cd p : Int32) (h : 1 ≤ cd.toInt) : events cd p 0 = (0, cd, false) := by
  unfold events
  have : 0 < cd.toInt.toNat := by omega
  simp only [this, if_true, Nat.sub_zero]
  rw [ofNat_toNat_toInt (by omega)]

theorem events_later (cd p : Int32) (k : Nat) (h : 1 < cd.toInt) :
    events cd p (k + 1) = events (cd - 1) p k := by
  have e : (cd - 1).toInt.toNat = cd.toInt.toNat - 1 := by
    rw [toInt_pred (by omega)]; omega
  unfold events
  simp only [e]
  by_cases hk : k + 1 < cd.toInt.toNat
  · have hk' : k < cd.toInt.toNat - 1 := by omega
    simp only [hk, hk', if_true]
    have : cd.toInt.toNat - (k + 1) = cd.toInt.toNat - 1 - k := by omega
    rw [this]
  · have hk' : ¬ k < cd.toInt.toNat - 1 := by omega
    simp only [hk, hk', if_false]
    have a : k + 1 - cd.toInt.toNat = k - (cd.toInt.toNat - 1) := by omega
    rw [a]
    have b : ∀ x : Nat, cd.toInt.toNat + x - (k + 1) = cd.toInt.toNat - 1 + x - k := by omega
    rw [b]

/-- The first step is an event: the countdown reloads `p`. -/
theorem events_now (cd p : Int32) (k : Nat) (h : cd.toInt = 1) (hp : 1 ≤ p.toInt) :
    events cd p (k + 1) =
      ((events p p k).1 + 1, (events p p k).2.1, if k = 0 then true else (events p p k).2.2) := by
  have c : cd.toInt.toNat = 1 := by omega
  have hp' : 0 < p.toInt.toNat := by omega
  have p0 : (p == 0) = false := by
    apply decide_eq_false
    intro e
    rw [e] at hp
    exact absurd hp (by decide)
  unfold events
  simp only [c, p0, Bool.false_eq_true, if_false]
  have hk : ¬ k + 1 < 1 := by omega
  simp only [hk, if_false, Nat.add_sub_cancel]
  generalize p.toInt.toNat = q at hp' ⊢
  by_cases hq : k < q
  · have d : k / q = 0 := Nat.div_eq_of_lt hq
    have m : k % q = k := Nat.mod_eq_of_lt hq
    simp only [hq, if_true, d, m]
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show Int32.ofNat (1 + (1 + 0) * q - (k + 1)) = Int32.ofNat (q - k)
      congr 1; omega
    · show (k == 0) = if k = 0 then true else false
      cases k with
      | zero => rfl
      | succ k => rfl
  · have hq' : q ≤ k := by omega
    have d : k / q = (k - q) / q + 1 := Nat.div_eq_sub_div hp' hq'
    have m : k % q = (k - q) % q := Nat.mod_eq_sub_mod hq'
    have nz : k ≠ 0 := by omega
    simp only [hq, if_false, nz, d, m]
    refine Prod.ext (by show 1 + ((k - q) / q + 1) = 1 + (k - q) / q + 1; omega) (Prod.ext ?_ rfl)
    show Int32.ofNat (1 + (1 + ((k - q) / q + 1)) * q - (k + 1))
      = Int32.ofNat (q + (1 + (k - q) / q) * q - k)
    congr 1
    have : (1 + ((k - q) / q + 1)) * q = q + (1 + (k - q) / q) * q := by
      rw [Nat.add_comm 1 ((k - q) / q + 1), Nat.add_mul, Nat.one_mul, Nat.add_comm _ q,
        Nat.add_comm ((k - q) / q) 1]
    omega

/-! ### The pulse generator -/

theorem toInt_i32u16 (x : UInt16) : (i32u16 x).toInt = x.toNat := by
  have := x.toNat_lt
  unfold i32u16
  exact Int32.toInt_ofNat_of_lt (by omega)

theorem pos_succ (x : UInt8) : (x + 1) &&& 7 = UInt8.ofNat ((x.toNat + 1) % 8) := by
  apply UInt8.toNat_inj.mp
  have a : (7 : UInt8).toNat = 2 ^ 3 - 1 := rfl
  have b : (1 : UInt8).toNat = 1 := rfl
  rw [UInt8.toNat_and, UInt8.toNat_add, a, b, and_mask, UInt8.toNat_ofNat']
  have := x.toNat_lt
  omega

theorem toNat_pos8 (n : Nat) : (UInt8.ofNat (n % 8)).toNat = n % 8 := by
  rw [UInt8.toNat_ofNat']; omega

/-- The waveform position after `n` advances. -/
def Square.moved (s : Square) (n : Nat) : Square :=
  let pos := UInt8.ofNat ((s.pos.toNat + n) % 8)
  { s with pos := pos,
           high := (DUTIES >>> ((s.duty &&& 3).toUInt32 * 8 + pos.toUInt32)) &&& 1 != 0,
           reloaded := true }

theorem Square.advance_moved (s : Square) :
    ({ s with reloaded := true } : Square).advance = s.moved 1 := by
  unfold Square.advance Square.moved
  simp only [pos_succ]

theorem Square.skip_advance (s : Square) (count : Nat) (h : 0 < count) :
    ({ ({ s with pos := UInt8.ofNat ((s.pos.toNat + count - 1) % 8) } : Square).advance with
        reloaded := true } : Square) = s.moved count := by
  have e : ((s.pos.toNat + count - 1) % 8 + 1) % 8 = (s.pos.toNat + count) % 8 := by omega
  unfold Square.advance Square.moved
  simp only [pos_succ, toNat_pos8, e]

theorem Square.moved_moved (s : Square) (a b : Nat) : (s.moved a).moved b = s.moved (a + b) := by
  have e : ((s.pos.toNat + a) % 8 + b) % 8 = (s.pos.toNat + (a + b)) % 8 := by omega
  unfold Square.moved
  simp only [toNat_pos8, e]

theorem skip_duty_eq (s : Square) (k : Nat) (h : s.cd ≠ OFF) :
    skip_duty s k =
      if 0 < (events s.cd (i32u16 s.period) k).1 then
        ({ s with cd := (events s.cd (i32u16 s.period) k).2.1 } : Square).moved
          (events s.cd (i32u16 s.period) k).1
      else { s with cd := (events s.cd (i32u16 s.period) k).2.1 } := by
  unfold skip_duty
  have a : (s.cd == OFF) = false := beq_off_false h
  simp only [a, Bool.false_eq_true, if_false]
  split
  · rename_i c
    exact Square.skip_advance { s with cd := _ } _ c
  · rfl

theorem skip_duty_off (s : Square) (k : Nat) (h : s.cd = OFF) : skip_duty s k = s := by
  unfold skip_duty; rw [if_pos (beq_off_true h)]

theorem step_duty_off (s : Square) (h : s.cd = OFF) : s.step_duty = s := by
  unfold Square.step_duty due
  have a : (s.cd == OFF) = true := beq_off_true h
  simp [a]

theorem step_duty_later (s : Square) (h : s.cd ≠ OFF) (c : 1 < s.cd.toInt) :
    s.step_duty = { s with cd := s.cd - 1 } := by
  unfold Square.step_duty due
  have a : (s.cd == OFF) = false := beq_off_false h
  have b : decide (s.cd - 1 ≤ 0) = false := by
    apply decide_eq_false
    rw [le_zero_iff, toInt_pred (by omega)]; omega
  simp [a, b]

theorem step_duty_now (s : Square) (h : s.cd ≠ OFF) (c : s.cd.toInt = 1) :
    s.step_duty = ({ s with cd := i32u16 s.period } : Square).moved 1 := by
  have z : s.cd - 1 = 0 := by
    apply Int32.toInt_inj.mp
    rw [toInt_pred (by omega), c]; rfl
  have zadd : (0 : Int32) + i32u16 s.period = i32u16 s.period := by
    apply Int32.toBitVec_inj.mp; simp
  unfold Square.step_duty due
  have a : (s.cd == OFF) = false := beq_off_false h
  have b : decide ((0 : Int32) ≤ 0) = true := by decide
  simp only [a, Bool.false_eq_true, if_false, z, b, Bool.not_true, zadd]
  exact Square.advance_moved { s with cd := i32u16 s.period }

theorem step_duty_live (s : Square) (hs : Live s.cd) (hp : 0 < s.period.toNat) :
    Live s.step_duty.cd := by
  by_cases h : s.cd = OFF
  · rw [step_duty_off s h]; exact hs
  have c1 := hs h
  by_cases c : s.cd.toInt = 1
  · rw [step_duty_now s h c]
    intro _
    show 1 ≤ (i32u16 s.period).toInt
    rw [toInt_i32u16]; omega
  · rw [step_duty_later s h (by omega)]
    intro _
    show 1 ≤ (s.cd - 1).toInt
    rw [toInt_pred c1]; omega

theorem skip_duty_succ (s : Square) (k : Nat) (hs : Live s.cd) (hp : 0 < s.period.toNat) :
    skip_duty s (k + 1) = skip_duty s.step_duty k := by
  by_cases h : s.cd = OFF
  · rw [step_duty_off s h, skip_duty_off s _ h, skip_duty_off s _ h]
  have c1 := hs h
  have hper : 1 ≤ (i32u16 s.period).toInt := by rw [toInt_i32u16]; omega
  rw [skip_duty_eq s _ h]
  by_cases c : s.cd.toInt = 1
  · rw [step_duty_now s h c, events_now _ _ k c hper]
    have hne : (({ s with cd := i32u16 s.period } : Square).moved 1).cd ≠ OFF := by
      show i32u16 s.period ≠ OFF
      apply ne_OFF_of_toInt_lt
      rw [toInt_i32u16]; have := s.period.toNat_lt; omega
    rw [skip_duty_eq _ _ hne]
    have e1 : (({ s with cd := i32u16 s.period } : Square).moved 1).cd = i32u16 s.period := rfl
    have e2 : (({ s with cd := i32u16 s.period } : Square).moved 1).period = s.period := rfl
    simp only [e1, e2]
    generalize events (i32u16 s.period) (i32u16 s.period) k = ev
    have pos : 0 < ev.1 + 1 := by omega
    simp only [pos, if_true]
    split
    · show ({ s with cd := ev.2.1 } : Square).moved (ev.1 + 1)
        = (({ s with cd := ev.2.1 } : Square).moved 1).moved ev.1
      rw [Square.moved_moved, Nat.add_comm]
    · rename_i z
      have : ev.1 = 0 := by omega
      rw [this]
      rfl
  · have c2 : 1 < s.cd.toInt := by omega
    rw [step_duty_later s h c2, events_later _ _ k c2]
    have hne : ({ s with cd := s.cd - 1 } : Square).cd ≠ OFF := by
      show s.cd - 1 ≠ OFF
      apply ne_OFF_of_toInt_lt
      rw [toInt_pred c1]; have := toInt_le_OFF s.cd; omega
    rw [skip_duty_eq _ _ hne]

theorem skip_duty_zero (s : Square) (hs : Live s.cd) : skip_duty s 0 = s := by
  by_cases h : s.cd = OFF
  · exact skip_duty_off s _ h
  rw [skip_duty_eq s _ h, events_zero _ _ (hs h)]
  rfl

theorem skip_duty_env_len (s : Square) (e : Envelope) (l : Length) (k : Nat) :
    skip_duty { s with env := e, length := l } k = { skip_duty s k with env := e, length := l } := by
  by_cases h : s.cd = OFF
  · rw [skip_duty_off s k h, skip_duty_off _ k (by exact h)]
  rw [skip_duty_eq s k h, skip_duty_eq _ k (by exact h)]
  dsimp only
  split <;> rfl

theorem skip_duty_keeps (s : Square) (k : Nat) :
    (skip_duty s k).env = s.env ∧ (skip_duty s k).length = s.length
      ∧ (skip_duty s k).period = s.period := by
  by_cases h : s.cd = OFF
  · rw [skip_duty_off s k h]; exact ⟨rfl, rfl, rfl⟩
  rw [skip_duty_eq s k h]
  split <;> exact ⟨rfl, rfl, rfl⟩

/-! ### A pulse channel without rare events -/

def Square.skipped (s : Square) (k : Nat) : Square :=
  let by_ : Int32 := Int32.ofNat (k % 0x80000000)
  let t := skip_duty s k
  { t with env := { t.env with cd := down t.env.cd by_ },
           length := { t.length with cd := down t.length.cd by_ } }

def Square.stepped (s : Square) : Square :=
  let t := s.step_duty
  { t with env := { t.env with cd := down t.env.cd 1 },
           length := { t.length with cd := down t.length.cd 1 } }

theorem Square.step_duty_keeps (s : Square) :
    s.step_duty.env = s.env ∧ s.step_duty.length = s.length ∧ s.step_duty.master = s.master := by
  unfold Square.step_duty
  dsimp only
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem Square.quiet_step (s : Square) (k : Nat) (he : Far s.env.cd (k + 1))
    (hl : Far s.length.cd (k + 1)) : s.step_duty.step_envelope_and_length = s.stepped := by
  have d := Square.step_duty_keeps s
  unfold Square.step_envelope_and_length Square.stepped
  simp only [d.1, d.2.1, Envelope.step_quiet _ k he, Length.step_quiet _ k hl,
    Bool.false_eq_true, if_false]

theorem Square.skipped_succ (s : Square) (k : Nat) (hs : Live s.cd) (hp : 0 < s.period.toNat)
    (he : Far s.env.cd (k + 1)) (hl : Far s.length.cd (k + 1)) :
    s.skipped (k + 1) = s.stepped.skipped k := by
  have a := skip_duty_keeps s (k + 1)
  have d := Square.step_duty_keeps s
  unfold Square.skipped Square.stepped
  dsimp only
  rw [skip_duty_env_len s.step_duty, ← skip_duty_succ s k hs hp]
  simp only [a.1, a.2.1, d.1, d.2.1, down_succ _ k he, down_succ _ k hl]

theorem Square.skipped_zero (s : Square) (hs : Live s.cd) : s.skipped 0 = s := by
  unfold Square.skipped
  dsimp only
  rw [skip_duty_zero s hs, down_zero, down_zero]

theorem Square.stepped_live (s : Square) (hs : Live s.cd) (hp : 0 < s.period.toNat) :
    Live s.stepped.cd := step_duty_live s hs hp

/-! ### The wave channel -/

/-- The wave position after `n` samples. -/
def Wave.moved (w : Wave) (regs : Vector UInt8 0x30) (n : Nat) : Wave :=
  let pos := UInt8.ofNat ((w.pos.toNat + n) % 32)
  { w with pos := pos, buf := regs[WAVE_RAM + (pos >>> 1).toNat]! }

def Wave.gen (w : Wave) (regs : Vector UInt8 0x30) (k : Nat) : Wave :=
  if w.cd == OFF then { w with just_read := false }
  else
    let ev := events w.cd w.period k
    let v := { w with cd := ev.2.1 }
    let v := if ev.1 > 0 then v.moved regs ev.1 else v
    { v with just_read := ev.2.2 }

theorem Gsr.skip_wave_eq (g : Gsr) (k : Nat) :
    g.skip_wave k = { g with ch3 := g.ch3.gen g.regs k } := by
  unfold Gsr.skip_wave Wave.gen Wave.moved
  split <;> rfl

def Wave.gen1 (w : Wave) (regs : Vector UInt8 0x30) : Wave :=
  let w := { w with just_read := false }
  let (cd, d) := due w.cd
  let w := { w with cd := cd }
  if d then
    let pos := (w.pos + 1) &&& 0x1F
    { w with cd := w.cd + w.period, pos := pos,
             buf := regs[WAVE_RAM + (pos >>> 1).toNat]!, just_read := true }
  else w

theorem wpos_succ (x : UInt8) : (x + 1) &&& 0x1F = UInt8.ofNat ((x.toNat + 1) % 32) := by
  apply UInt8.toNat_inj.mp
  have a : (0x1F : UInt8).toNat = 2 ^ 5 - 1 := rfl
  have b : (1 : UInt8).toNat = 1 := rfl
  rw [UInt8.toNat_and, UInt8.toNat_add, a, b, and_mask, UInt8.toNat_ofNat']
  have := x.toNat_lt
  omega

theorem Wave.moved_moved (w : Wave) (regs : Vector UInt8 0x30) (a b : Nat) :
    (w.moved regs a).moved regs b = w.moved regs (a + b) := by
  have e : ((w.pos.toNat + a) % 32 + b) % 32 = (w.pos.toNat + (a + b)) % 32 := by omega
  have t : (UInt8.ofNat ((w.pos.toNat + a) % 32)).toNat = (w.pos.toNat + a) % 32 := by
    rw [UInt8.toNat_ofNat']; omega
  unfold Wave.moved
  simp only [t, e]

theorem Wave.period_pos (w : Wave) : 1 ≤ w.period.toInt ∧ w.period.toInt ≤ 2048 := by
  have key : ∀ a : UInt8, ∀ b : Fin 256,
      let p := (0x800 : Int32) - ((i32u8 (a &&& 7) <<< 8) ||| i32u8 (UInt8.ofNat b.val))
      1 ≤ p.toInt ∧ p.toInt ≤ 2048 := by
    intro a
    have e : a &&& 7 = UInt8.ofNat (a.toNat % 8) := by
      apply UInt8.toNat_inj.mp
      have s : (7 : UInt8).toNat = 2 ^ 3 - 1 := rfl
      rw [UInt8.toNat_and, s, and_mask, UInt8.toNat_ofNat']
      omega
    rw [e]
    have h : ∀ i : Fin 8, ∀ b : Fin 256,
        let p := (0x800 : Int32) - ((i32u8 (UInt8.ofNat i.val) <<< 8) ||| i32u8 (UInt8.ofNat b.val))
        1 ≤ p.toInt ∧ p.toInt ≤ 2048 := by decide +kernel
    exact h ⟨a.toNat % 8, by omega⟩
  have := key w.nr4 ⟨w.nr3.toNat, w.nr3.toNat_lt⟩
  simpa [Wave.period] using this

theorem Wave.gen1_off (w : Wave) (regs : Vector UInt8 0x30) (h : w.cd = OFF) :
    w.gen1 regs = { w with just_read := false } := by
  unfold Wave.gen1 due
  have a : (w.cd == OFF) = true := beq_off_true h
  simp [a]

theorem Wave.gen1_later (w : Wave) (regs : Vector UInt8 0x30) (h : w.cd ≠ OFF) (c : 1 < w.cd.toInt) :
    w.gen1 regs = { w with cd := w.cd - 1, just_read := false } := by
  unfold Wave.gen1 due
  have a : (w.cd == OFF) = false := beq_off_false h
  have b : decide (w.cd - 1 ≤ 0) = false := by
    apply decide_eq_false
    rw [le_zero_iff, toInt_pred (by omega)]; omega
  simp [a, b]

theorem Wave.gen1_now (w : Wave) (regs : Vector UInt8 0x30) (h : w.cd ≠ OFF) (c : w.cd.toInt = 1) :
    w.gen1 regs = { ({ w with cd := w.period } : Wave).moved regs 1 with just_read := true } := by
  have z : w.cd - 1 = 0 := by
    apply Int32.toInt_inj.mp
    rw [toInt_pred (by omega), c]; rfl
  have zadd : ∀ x : Int32, (0 : Int32) + x = x := by
    intro x; apply Int32.toBitVec_inj.mp; simp
  unfold Wave.gen1 due Wave.moved
  have a : (w.cd == OFF) = false := beq_off_false h
  have b : decide ((0 : Int32) ≤ 0) = true := by decide
  simp only [a, Bool.false_eq_true, if_false, z, b, if_true, zadd, wpos_succ]
  rfl

theorem Wave.gen1_live (w : Wave) (regs : Vector UInt8 0x30) (hw : Live w.cd) : Live (w.gen1 regs).cd := by
  by_cases h : w.cd = OFF
  · rw [w.gen1_off regs h]; exact hw
  have c1 := hw h
  by_cases c : w.cd.toInt = 1
  · rw [w.gen1_now regs h c]
    intro _; exact w.period_pos.1
  · rw [w.gen1_later regs h (by omega)]
    intro _
    show 1 ≤ (w.cd - 1).toInt
    rw [toInt_pred c1]; omega

theorem Wave.gen_one (w : Wave) (regs : Vector UInt8 0x30) (hw : Live w.cd) : w.gen regs 1 = w.gen1 regs := by
  by_cases h : w.cd = OFF
  · rw [w.gen1_off regs h]; unfold Wave.gen
    have a : (w.cd == OFF) = true := by rw [h]; rfl
    have b : (({ w with just_read := false } : Wave).cd == OFF) = true := a
    simp only [a, b, if_true]
  have c1 := hw h
  have a : (w.cd == OFF) = false := beq_off_false h
  unfold Wave.gen
  simp only [a, Bool.false_eq_true, if_false]
  by_cases c : w.cd.toInt = 1
  · rw [w.gen1_now regs h c, events_now _ _ 0 c w.period_pos.1, events_zero _ _ w.period_pos.1]
    rfl
  · have c2 : 1 < w.cd.toInt := by omega
    have c3 : 1 ≤ (w.cd - 1).toInt := by rw [toInt_pred c1]; omega
    rw [w.gen1_later regs h c2, events_later _ _ 0 c2, events_zero _ _ c3]
    rfl

/-- `gen` on a running channel. -/
theorem Wave.gen_on (w : Wave) (regs : Vector UInt8 0x30) (k : Nat) (h : w.cd ≠ OFF) :
    w.gen regs k =
      { (if (events w.cd w.period k).1 > 0 then
          ({ w with cd := (events w.cd w.period k).2.1 } : Wave).moved regs (events w.cd w.period k).1
        else { w with cd := (events w.cd w.period k).2.1 })
        with just_read := (events w.cd w.period k).2.2 } := by
  have a : (w.cd == OFF) = false := beq_off_false h
  unfold Wave.gen
  simp only [a, Bool.false_eq_true, if_false]

/-- The state after the sample read by this step. -/
def Wave.sampled (w : Wave) (regs : Vector UInt8 0x30) : Wave :=
  { dac := w.dac, nr3 := w.nr3, nr4 := w.nr4, length := w.length, cd := w.period,
    just_read := true, pos := UInt8.ofNat ((w.pos.toNat + 1) % 32), shift := w.shift,
    buf := regs[WAVE_RAM + (UInt8.ofNat ((w.pos.toNat + 1) % 32) >>> 1).toNat]!, master := w.master }

theorem Wave.sampled_cd (w : Wave) (regs : Vector UInt8 0x30) : (w.sampled regs).cd = w.period := rfl
theorem Wave.sampled_period (w : Wave) (regs : Vector UInt8 0x30) :
    (w.sampled regs).period = w.period := rfl

/-- One more sample folded into the closed form. -/
theorem Wave.sampled_moved (w : Wave) (regs : Vector UInt8 0x30) (cd : Int32) (n : Nat) (j : Bool) :
    ({ ({ w.sampled regs with cd := cd } : Wave).moved regs n with just_read := j } : Wave)
      = { ({ w with cd := cd } : Wave).moved regs (n + 1) with just_read := j } := by
  have e : ((w.pos.toNat + 1) % 32 + n) % 32 = (w.pos.toNat + (n + 1)) % 32 := by omega
  have t : (UInt8.ofNat ((w.pos.toNat + 1) % 32)).toNat = (w.pos.toNat + 1) % 32 := by
    rw [UInt8.toNat_ofNat']; omega
  unfold Wave.moved Wave.sampled
  dsimp only
  simp only [t, e]

theorem Wave.sampled_still (w : Wave) (regs : Vector UInt8 0x30) (cd : Int32) (j : Bool) :
    ({ w.sampled regs with cd := cd, just_read := j } : Wave)
      = { ({ w with cd := cd } : Wave).moved regs 1 with just_read := j } := rfl

theorem Wave.gen1_sampled (w : Wave) (regs : Vector UInt8 0x30) (h : w.cd ≠ OFF)
    (c : w.cd.toInt = 1) : w.gen1 regs = w.sampled regs := by
  rw [w.gen1_now regs h c]
  rfl

theorem Wave.gen_succ (w : Wave) (regs : Vector UInt8 0x30) (k : Nat) (hk : 0 < k) (hw : Live w.cd) :
    w.gen regs (k + 1) = (w.gen1 regs).gen regs k := by
  by_cases h : w.cd = OFF
  · rw [w.gen1_off regs h]; unfold Wave.gen
    have a : (w.cd == OFF) = true := by rw [h]; rfl
    have b : (({ w with just_read := false } : Wave).cd == OFF) = true := a
    simp only [a, b, if_true]
  have c1 := hw h
  rw [w.gen_on regs _ h]
  by_cases c : w.cd.toInt = 1
  · have hne : w.period ≠ OFF := by
      apply ne_OFF_of_toInt_lt; have := w.period_pos.2; omega
    rw [w.gen1_sampled regs h c, Wave.gen_on (w.sampled regs) regs k (by rw [Wave.sampled_cd]; exact hne),
      Wave.sampled_cd, Wave.sampled_period, events_now _ _ k c w.period_pos.1]
    generalize events w.period w.period k = ev
    have nz : k ≠ 0 := by omega
    have pos : ev.1 + 1 > 0 := by omega
    simp only [nz, pos, if_true, if_false]
    by_cases z : ev.1 > 0
    · simp only [z, if_true]
      exact (w.sampled_moved regs ev.2.1 ev.1 ev.2.2).symm
    · have z0 : ev.1 = 0 := by omega
      simp only [z, if_false, z0, Nat.zero_add]
      exact (w.sampled_still regs ev.2.1 ev.2.2).symm
  · have c2 : 1 < w.cd.toInt := by omega
    have hne : w.cd - 1 ≠ OFF := by
      apply ne_OFF_of_toInt_lt
      rw [toInt_pred c1]; have := toInt_le_OFF w.cd; omega
    have q : ({ w with cd := w.cd - 1, just_read := false } : Wave).period = w.period := rfl
    rw [w.gen1_later regs h c2, Wave.gen_on _ regs k (by exact hne), events_later _ _ k c2]
    simp only [q]
    split <;> rfl

def Wave.skipped (w : Wave) (regs : Vector UInt8 0x30) (k : Nat) : Wave :=
  let t := w.gen regs k
  { t with length := { t.length with cd := down t.length.cd (Int32.ofNat (k % 0x80000000)) } }

def Wave.stepped (w : Wave) (regs : Vector UInt8 0x30) : Wave :=
  let t := w.gen1 regs
  { t with length := { t.length with cd := down t.length.cd 1 } }

theorem Wave.gen_length (w : Wave) (regs : Vector UInt8 0x30) (k) : (w.gen regs k).length = w.length := by
  unfold Wave.gen Wave.moved
  split
  · rfl
  · dsimp only; split <;> rfl

theorem Wave.gen1_length (w : Wave) (regs : Vector UInt8 0x30) : (w.gen1 regs).length = w.length := by
  unfold Wave.gen1
  dsimp only
  split <;> rfl

theorem Wave.gen_set_length (w : Wave) (regs : Vector UInt8 0x30) (l : Length) (k) :
    ({ w with length := l } : Wave).gen regs k = { w.gen regs k with length := l } := by
  have p : ({ w with length := l } : Wave).period = w.period := rfl
  unfold Wave.gen Wave.moved
  simp only [p]
  split
  · rfl
  · dsimp only; split <;> rfl

theorem Wave.skipped_one (w : Wave) (regs : Vector UInt8 0x30) (hw : Live w.cd) : w.skipped regs 1 = w.stepped regs := by
  unfold Wave.skipped Wave.stepped
  rw [w.gen_one regs hw]
  rfl

theorem Wave.skipped_succ (w : Wave) (regs : Vector UInt8 0x30) (k : Nat) (hk : 0 < k) (hw : Live w.cd)
    (hl : Far w.length.cd (k + 1)) : w.skipped regs (k + 1) = (w.stepped regs).skipped regs k := by
  unfold Wave.skipped Wave.stepped
  dsimp only
  rw [Wave.gen_set_length (w.gen1 regs) regs, ← w.gen_succ regs k hk hw]
  simp only [Wave.gen_length, Wave.gen1_length, down_succ _ k hl]

/-! ### The noise generator -/

theorem Noise.shift_keeps (n : Noise) :
    n.shift.nr3 = n.nr3 ∧ n.shift.master = n.master ∧ n.shift.live = n.live
      ∧ n.shift.cd = n.cd ∧ n.shift.env = n.env ∧ n.shift.length = n.length
      ∧ n.shift.counter = n.counter := by
  unfold Noise.shift
  split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem shift_times_keeps (k : Nat) (n : Noise) :
    (shift_times n k).nr3 = n.nr3 ∧ (shift_times n k).master = n.master
      ∧ (shift_times n k).live = n.live ∧ (shift_times n k).cd = n.cd
      ∧ (shift_times n k).env = n.env ∧ (shift_times n k).length = n.length
      ∧ (shift_times n k).counter = n.counter := by
  induction k generalizing n with
  | zero => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    have a := ih n.shift
    have b := n.shift_keeps
    exact ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.1.trans b.2.2.1, a.2.2.2.1.trans b.2.2.2.1,
      a.2.2.2.2.1.trans b.2.2.2.2.1, a.2.2.2.2.2.1.trans b.2.2.2.2.2.1,
      a.2.2.2.2.2.2.trans b.2.2.2.2.2.2⟩

/-- `shift` does not look at the other units' fields. -/
theorem Noise.shift_set (n : Noise) (cd : Int32) (e : Envelope) (l : Length) (c : UInt16) :
    ({ n with cd := cd, env := e, length := l, counter := c } : Noise).shift
      = { n.shift with cd := cd, env := e, length := l, counter := c } := by
  unfold Noise.shift
  dsimp only
  split <;> rfl

theorem shift_times_set (k : Nat) (n : Noise) (cd : Int32) (e : Envelope) (l : Length) (c : UInt16) :
    shift_times { n with cd := cd, env := e, length := l, counter := c } k
      = { shift_times n k with cd := cd, env := e, length := l, counter := c } := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    show shift_times ({ n with cd := cd, env := e, length := l, counter := c } : Noise).shift k = _
    rw [n.shift_set, ih n.shift]
    rfl

theorem shift_times_add (a b : Nat) (n : Noise) :
    shift_times n (a + b) = shift_times (shift_times n a) b := by
  induction a generalizing n with
  | zero => simp only [Nat.zero_add]; rfl
  | succ a ih => rw [Nat.succ_add]; exact ih n.shift

/-- How often bit `s` of a counter rises in `count` steps from `old`. -/
def rises (old count s : Nat) : Nat :=
  (old + 2 ^ s + count) / (2 * 2 ^ s) - (old + 2 ^ s) / (2 * 2 ^ s)

theorem rises_succ (old count s : Nat) (ho : old < 16384) (hs : s < 14) :
    rises old (count + 1) s = rises old 1 s + rises ((old + 1) % 16384) count s := by
  have key : ∀ h : Nat, 2 * h = 2 ^ (s + 1) → 0 < h → ∃ m : Nat, 0 < m ∧ 16384 = m * (2 * h) := by
    intro h e p
    refine ⟨2 ^ (13 - s), Nat.pow_pos (by omega), ?_⟩
    rw [e, ← Nat.pow_add]
    have : 13 - s + (s + 1) = 14 := by omega
    rw [this]
  have p : 0 < 2 ^ s := Nat.pow_pos (by omega)
  have e : 2 * 2 ^ s = 2 ^ (s + 1) := by rw [Nat.pow_succ]; omega
  obtain ⟨m, _, hm⟩ := key (2 ^ s) e p
  unfold rises
  have mono : ∀ x y : Nat, x ≤ y → x / (2 * 2 ^ s) ≤ y / (2 * 2 ^ s) :=
    fun x y h => Nat.div_le_div_right h
  have q : 0 < 2 * 2 ^ s := by omega
  have wrap : ∀ x, (16384 + x) / (2 * 2 ^ s) = m + x / (2 * 2 ^ s) := by
    intro x
    rw [hm, Nat.add_comm, Nat.add_mul_div_right _ _ q, Nat.add_comm]
  have a := mono (old + 2 ^ s) (old + 2 ^ s + 1) (by omega)
  have b := mono (old + 2 ^ s + 1) (old + 2 ^ s + (count + 1)) (by omega)
  by_cases w : old + 1 = 16384
  · have z : (old + 1) % 16384 = 0 := by rw [w]
    have x1 : old + 2 ^ s + 1 = 16384 + 2 ^ s := by omega
    have x2 : old + 2 ^ s + (count + 1) = 16384 + (2 ^ s + count) := by omega
    have c := mono (2 ^ s) (2 ^ s + count) (by omega)
    rw [z, Nat.zero_add]
    rw [x1] at a b ⊢
    rw [x2] at b ⊢
    rw [wrap] at a b ⊢
    rw [wrap] at b ⊢
    omega
  · have z : (old + 1) % 16384 = old + 1 := Nat.mod_eq_of_lt (by omega)
    have x1 : old + 1 + 2 ^ s = old + 2 ^ s + 1 := by omega
    have x2 : old + 1 + 2 ^ s + count = old + 2 ^ s + (count + 1) := by omega
    rw [z, x2, x1]
    omega

theorem tap_table : ∀ s : Fin 14, ∀ c : Fin 2, True := fun _ _ => trivial

theorem tap_toNat (c : UInt16) (nr3 : UInt8) :
    tap c nr3 = (decide (nr3.toNat / 16 < 14) && decide (c.toNat / 2 ^ (nr3.toNat / 16) % 2 = 1)) := by
  have sh : (nr3 >>> (4 : UInt8)).toNat = nr3.toNat / 16 := by
    have a : (4 : UInt8).toNat % 8 = 4 := rfl
    rw [UInt8.toNat_shiftRight, a, Nat.shiftRight_eq_div_pow]
  have lt : decide (nr3 >>> (4 : UInt8) < (14 : UInt8)) = decide (nr3.toNat / 16 < 14) := by
    apply decide_eq_decide.mpr
    rw [UInt8.lt_iff_toNat_lt, sh]
    exact Iff.rfl
  unfold tap
  dsimp only
  rw [lt]
  by_cases h : nr3.toNat / 16 < 14
  · rw [decide_eq_true h, Bool.true_and, Bool.true_and]
    have k : ((nr3 >>> (4 : UInt8)) &&& (15 : UInt8)).toUInt16.toNat % 16 = nr3.toNat / 16 := by
      have f : (15 : UInt8).toNat = 2 ^ 4 - 1 := rfl
      rw [UInt8.toNat_toUInt16, UInt8.toNat_and, f, and_mask, sh]
      omega
    have v : ((c >>> ((nr3 >>> (4 : UInt8)) &&& (15 : UInt8)).toUInt16) &&& 1).toNat
        = c.toNat / 2 ^ (nr3.toNat / 16) % 2 := by
      have one : (1 : UInt16).toNat = 2 ^ 1 - 1 := rfl
      rw [UInt16.toNat_and, one, and_mask, UInt16.toNat_shiftRight, k, Nat.shiftRight_eq_div_pow]
    by_cases b : c.toNat / 2 ^ (nr3.toNat / 16) % 2 = 1
    · rw [decide_eq_true b]
      have n : (c >>> ((nr3 >>> (4 : UInt8)) &&& (15 : UInt8)).toUInt16) &&& 1 ≠ 0 := by
        intro e
        have t := congrArg UInt16.toNat e
        rw [v, b] at t
        exact absurd t (by decide)
      unfold bne
      rw [beq_eq_false_iff_ne.mpr n]
      rfl
    · rw [decide_eq_false b]
      have z : (c >>> ((nr3 >>> (4 : UInt8)) &&& (15 : UInt8)).toUInt16) &&& 1 = 0 := by
        apply UInt16.toNat_inj.mp
        rw [v]
        show _ = 0
        omega
      unfold bne
      rw [beq_iff_eq.mpr z]
      rfl
  · rw [decide_eq_false h]
    rfl

/-- Reducing by `a * b` with `b` even keeps the parity of `x / a`. -/
theorem mod_div_parity (x a b m : Nat) (ha : 0 < a) (hb : b = 2 * m) :
    x % (a * b) / a % 2 = x / a % 2 := by
  have d : x / a = x % (a * b) / a + b * (x / (a * b)) := by
    have h := Nat.add_mul_div_left (x % (a * b)) (b * (x / (a * b))) ha
    rw [← Nat.mul_assoc, Nat.mod_add_div] at h
    exact h
  rw [d, hb, Nat.mul_assoc, Nat.add_mul_mod_self_left]

/-- One step of the counter rises the selected bit iff `tap` goes from low to high. -/
theorem rises_one (old : Nat) (s : Nat) (ho : old < 16384) (hs : s < 14) :
    rises old 1 s =
      if old / 2 ^ s % 2 ≠ 1 ∧ (old + 1) % 16384 / 2 ^ s % 2 = 1 then 1 else 0 := by
  have q : rises old 1 s = if old / 2 ^ s % 2 = 1 then 0
      else if (old + 1) % 16384 / 2 ^ s % 2 = 1 then 1 else 0 := by
    unfold rises
    match s, hs with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
    | 13, _ =>
      simp only [Nat.reducePow, Nat.reduceMul]
      repeat' split
      all_goals omega
    | n + 14, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 14 n))
  rw [q]
  refine Decidable.byCases (p := old / 2 ^ s % 2 = 1) (fun x => ?_) (fun x => ?_)
  · rw [if_pos x, if_neg (fun c => c.1 x)]
  · rw [if_neg x]
    refine Decidable.byCases (p := (old + 1) % 16384 / 2 ^ s % 2 = 1) (fun y => ?_) (fun y => ?_)
    · rw [if_pos y, if_pos ⟨x, y⟩]
    · rw [if_neg y, if_neg (fun c => y c.2)]

/-- The counter's part of `skip_noise`, after the countdown. -/
def Noise.counted (n : Noise) (count : Nat) : Noise :=
  if count = 0 then n else
  let old := (n.counter &&& 0x3FFF).toNat
  let n := { n with counter := UInt16.ofNat ((old + count) % 0x4000) }
  if (decide (n.nr3 >>> (4 : UInt8) < (14 : UInt8)) && (n.master || n.live)) = true then
    let half : Nat := 2 ^ ((n.nr3 >>> (4 : UInt8)) &&& (15 : UInt8)).toNat
    let at_ := old + half
    shift_times n ((at_ + count) / (2 * half) - at_ / (2 * half))
  else n

def Noise.gen (n : Noise) (k : Nat) : Noise :=
  let ev := events n.cd (prescale n.nr3) k
  ({ n with cd := ev.2.1 } : Noise).counted ev.1

theorem Gsr.skip_noise_eq (g : Gsr) (k : Nat) : g.skip_noise k = { g with ch4 := g.ch4.gen k } := by
  unfold Gsr.skip_noise Noise.gen Noise.counted
  dsimp only
  generalize events g.ch4.cd (prescale g.ch4.nr3) k = ev
  by_cases c : ev.1 = 0
  · rw [if_pos c, if_pos c]
  · rw [if_neg c, if_neg c]
    split <;> rfl

/-- One step of the counter, the register clocked on a rise. -/
def Noise.bumped (n : Noise) : Noise :=
  let m := { n with counter := (n.counter + 1) &&& 0x3FFF }
  if (!tap n.counter n.nr3 && tap m.counter m.nr3 && (m.master || m.live)) = true then m.shift
  else m

def Noise.gen1 (n : Noise) : Noise :=
  let n := { n with cd := n.cd - 1 }
  if n.cd ≤ 0 then ({ n with cd := n.cd + prescale n.nr3 } : Noise).bumped else n

theorem noise_prescale_pos (nr3 : UInt8) : 1 ≤ (prescale nr3).toInt := by
  have h : ∀ i : Fin 256, 1 ≤ (prescale (UInt8.ofNat i.val)).toInt := by decide +kernel
  simpa only [UInt8.ofNat_toNat] using h ⟨nr3.toNat, nr3.toNat_lt⟩

theorem low14 (c : UInt16) : (c &&& 0x3FFF).toNat = c.toNat % 16384 := by
  have m : (0x3FFF : UInt16).toNat = 2 ^ 14 - 1 := rfl
  rw [UInt16.toNat_and, m, and_mask]

/-- Fields a register shift keeps may be written back. -/
theorem Noise.with_same (x : Noise) (cd : Int32) (e : Envelope) (l : Length) (c : UInt16)
    (he : x.env = e) (hl : x.length = l) (hc : x.counter = c) :
    ({ x with cd := cd, env := e, length := l, counter := c } : Noise) = { x with cd := cd } := by
  subst he hl hc; rfl

theorem Noise.counted_zero (n : Noise) : n.counted 0 = n := by
  unfold Noise.counted; rw [if_pos rfl]

theorem Noise.counted_cd (n : Noise) (cd : Int32) (count : Nat) :
    ({ n with cd := cd } : Noise).counted count = { n.counted count with cd := cd } := by
  unfold Noise.counted
  dsimp only
  split
  · rfl
  split
  · have k := fun m => shift_times_keeps m
      ({ n with counter := UInt16.ofNat (((n.counter &&& 0x3FFF).toNat + count) % 0x4000) } : Noise)
    have h := fun m => shift_times_set m
      ({ n with counter := UInt16.ofNat (((n.counter &&& 0x3FFF).toNat + count) % 0x4000) } : Noise)
      cd n.env n.length (UInt16.ofNat (((n.counter &&& 0x3FFF).toNat + count) % 0x4000))
    exact (h _).trans (Noise.with_same _ _ _ _ _ (k _).2.2.2.2.1 (k _).2.2.2.2.2.1 (k _).2.2.2.2.2.2)
  · rfl

theorem Noise.bumped_cd (n : Noise) (cd : Int32) :
    ({ n with cd := cd } : Noise).bumped = { n.bumped with cd := cd } := by
  have h := Noise.shift_set ({ n with counter := (n.counter + 1) &&& 0x3FFF } : Noise) cd n.env
    n.length ((n.counter + 1) &&& 0x3FFF)
  have k := Noise.shift_keeps ({ n with counter := (n.counter + 1) &&& 0x3FFF } : Noise)
  unfold Noise.bumped
  dsimp only
  split
  · exact h.trans (Noise.with_same _ _ _ _ _ k.2.2.2.2.1 k.2.2.2.2.2.1 k.2.2.2.2.2.2)
  · rfl

/-- One more counter step folded into the closed form. -/
theorem Noise.counted_succ (n : Noise) (count : Nat) :
    n.counted (count + 1) = n.bumped.counted count := by
  have ho : (n.counter &&& 0x3FFF).toNat < 16384 := by rw [low14]; omega
  have c1 : ((n.counter + 1) &&& 0x3FFF).toNat = ((n.counter &&& 0x3FFF).toNat + 1) % 16384 := by
    rw [low14, low14, UInt16.toNat_add]
    have one : (1 : UInt16).toNat = 1 := rfl
    rw [one]; omega
  have old1 : (((n.counter + 1) &&& 0x3FFF) &&& 0x3FFF).toNat
      = ((n.counter &&& 0x3FFF).toNat + 1) % 16384 := by
    rw [low14, c1]; omega
  have total : (((n.counter &&& 0x3FFF).toNat + 1) % 16384 + count) % 0x4000
      = ((n.counter &&& 0x3FFF).toNat + (count + 1)) % 0x4000 := by omega
  have value : ((n.counter + 1) &&& 0x3FFF) = UInt16.ofNat (((n.counter &&& 0x3FFF).toNat + 1) % 0x4000) := by
    apply UInt16.toNat_inj.mp
    rw [c1, UInt16.toNat_ofNat']; omega
  have sh : ((n.nr3 >>> (4 : UInt8)) &&& (15 : UInt8)).toNat = n.nr3.toNat / 16 := by
    have a : (4 : UInt8).toNat % 8 = 4 := rfl
    have f : (15 : UInt8).toNat = 2 ^ 4 - 1 := rfl
    rw [UInt8.toNat_and, f, and_mask, UInt8.toNat_shiftRight, a, Nat.shiftRight_eq_div_pow]
    have := n.nr3.toNat_lt
    omega
  have lt14 : decide (n.nr3 >>> (4 : UInt8) < (14 : UInt8)) = decide (n.nr3.toNat / 16 < 14) := by
    apply decide_eq_decide.mpr
    have a : (4 : UInt8).toNat % 8 = 4 := rfl
    rw [UInt8.lt_iff_toNat_lt, UInt8.toNat_shiftRight, a, Nat.shiftRight_eq_div_pow]
    exact Iff.rfl
  -- The fields `bumped` keeps.
  have keeps : n.bumped.nr3 = n.nr3 ∧ n.bumped.master = n.master ∧ n.bumped.live = n.live
      ∧ n.bumped.counter = (n.counter + 1) &&& 0x3FFF := by
    unfold Noise.bumped
    dsimp only
    split
    · have k := Noise.shift_keeps ({ n with counter := (n.counter + 1) &&& 0x3FFF } : Noise)
      exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.2.2.2⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩
  -- What `bumped` does to the register: as many shifts as rises.
  have bumped_eq : n.bumped =
      if (decide (n.nr3.toNat / 16 < 14) && (n.master || n.live)) = true then
        shift_times ({ n with counter := (n.counter + 1) &&& 0x3FFF } : Noise)
          (rises (n.counter &&& 0x3FFF).toNat 1 (n.nr3.toNat / 16))
      else { n with counter := (n.counter + 1) &&& 0x3FFF } := by
    have t0 : tap n.counter n.nr3 = tap (n.counter &&& 0x3FFF) n.nr3 := by
      rw [tap_toNat, tap_toNat, low14]
      by_cases s : n.nr3.toNat / 16 < 14
      · have e : n.counter.toNat % 16384 / 2 ^ (n.nr3.toNat / 16) % 2
            = n.counter.toNat / 2 ^ (n.nr3.toNat / 16) % 2 := by
          have split : (16384 : Nat) = 2 ^ (n.nr3.toNat / 16) * 2 ^ (14 - n.nr3.toNat / 16) := by
            rw [← Nat.pow_add]
            have : n.nr3.toNat / 16 + (14 - n.nr3.toNat / 16) = 14 := by omega
            rw [this]
          have even : 2 ^ (14 - n.nr3.toNat / 16) = 2 * 2 ^ (13 - n.nr3.toNat / 16) := by
            have : 14 - n.nr3.toNat / 16 = (13 - n.nr3.toNat / 16) + 1 := by omega
            rw [this, Nat.pow_succ, Nat.mul_comm]
          rw [split]
          exact mod_div_parity _ _ _ (2 ^ (13 - n.nr3.toNat / 16)) (Nat.two_pow_pos _) even
        rw [e]
      · rw [decide_eq_false s]
        rfl
    show (if (!tap n.counter n.nr3 && tap ((n.counter + 1) &&& 0x3FFF) n.nr3
          && (n.master || n.live)) = true then
        ({ n with counter := (n.counter + 1) &&& 0x3FFF } : Noise).shift
      else { n with counter := (n.counter + 1) &&& 0x3FFF }) = _
    by_cases s : n.nr3.toNat / 16 < 14
    · have before : tap n.counter n.nr3
          = decide ((n.counter &&& 0x3FFF).toNat / 2 ^ (n.nr3.toNat / 16) % 2 = 1) := by
        rw [t0, tap_toNat, decide_eq_true s, Bool.true_and]
      have after : tap ((n.counter + 1) &&& 0x3FFF) n.nr3
          = decide (((n.counter &&& 0x3FFF).toNat + 1) % 16384 / 2 ^ (n.nr3.toNat / 16) % 2 = 1) := by
        rw [tap_toNat, decide_eq_true s, Bool.true_and, c1]
      have r : rises (n.counter &&& 0x3FFF).toNat 1 (n.nr3.toNat / 16)
          = if (!(decide ((n.counter &&& 0x3FFF).toNat / 2 ^ (n.nr3.toNat / 16) % 2 = 1))
              && decide (((n.counter &&& 0x3FFF).toNat + 1) % 16384 / 2 ^ (n.nr3.toNat / 16) % 2 = 1))
              = true then 1 else 0 := by
        rw [rises_one _ _ ho s]
        by_cases x : (n.counter &&& 0x3FFF).toNat / 2 ^ (n.nr3.toNat / 16) % 2 = 1
        · rw [decide_eq_true x, if_neg (fun c => c.1 x)]; rfl
        · by_cases y : ((n.counter &&& 0x3FFF).toNat + 1) % 16384 / 2 ^ (n.nr3.toNat / 16) % 2 = 1
          · rw [decide_eq_false x, decide_eq_true y, if_pos ⟨x, y⟩]; rfl
          · rw [decide_eq_false x, decide_eq_false y, if_neg (fun c => y c.2)]; rfl
      rw [before, after, decide_eq_true s, Bool.true_and, r]
      generalize decide ((n.counter &&& 0x3FFF).toNat / 2 ^ (n.nr3.toNat / 16) % 2 = 1) = a
      generalize decide (((n.counter &&& 0x3FFF).toNat + 1) % 16384 / 2 ^ (n.nr3.toNat / 16) % 2 = 1) = b
      generalize (n.master || n.live) = c
      cases a <;> cases b <;> cases c <;> rfl
    · have off : tap ((n.counter + 1) &&& 0x3FFF) n.nr3 = false := by
        rw [tap_toNat, decide_eq_false s]; rfl
      rw [off, decide_eq_false s]
      simp only [Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false]
  unfold Noise.counted
  dsimp only
  rw [if_neg (Nat.succ_ne_zero count), keeps.1, keeps.2.1, keeps.2.2.1, keeps.2.2.2, old1, total]
  rw [lt14, sh]
  by_cases z : count = 0
  · subst z
    rw [if_pos rfl, bumped_eq, value]
    have v : ((n.counter &&& 0x3FFF).toNat + (0 + 1)) % 0x4000
        = ((n.counter &&& 0x3FFF).toNat + 1) % 0x4000 := by rw [Nat.zero_add]
    rw [v]
    rfl
  rw [if_neg z, bumped_eq]
  cases a : decide (n.nr3.toNat / 16 < 14) && (n.master || n.live)
  · simp only [Bool.false_eq_true, if_false]
  · simp only [if_true]
    have s : n.nr3.toNat / 16 < 14 := by
      rw [Bool.and_eq_true_iff] at a
      exact of_decide_eq_true a.1
    have add := rises_succ (n.counter &&& 0x3FFF).toNat count (n.nr3.toNat / 16) ho s
    unfold rises at add ⊢
    rw [add, shift_times_add]
    have set := shift_times_set
      (rises (n.counter &&& 0x3FFF).toNat 1 (n.nr3.toNat / 16))
      ({ n with counter := (n.counter + 1) &&& 0x3FFF } : Noise)
      n.cd n.env n.length (UInt16.ofNat (((n.counter &&& 0x3FFF).toNat + (count + 1)) % 0x4000))
    unfold rises at set
    have k := shift_times_keeps
      (rises (n.counter &&& 0x3FFF).toNat 1 (n.nr3.toNat / 16))
      ({ n with counter := (n.counter + 1) &&& 0x3FFF } : Noise)
    unfold rises at k
    have lhs := Noise.with_same
      (shift_times ({ n with counter := (n.counter + 1) &&& 0x3FFF } : Noise)
        (((n.counter &&& 0x3FFF).toNat + 2 ^ (n.nr3.toNat / 16) + 1) / (2 * 2 ^ (n.nr3.toNat / 16))
          - ((n.counter &&& 0x3FFF).toNat + 2 ^ (n.nr3.toNat / 16)) / (2 * 2 ^ (n.nr3.toNat / 16))))
    have w : ∀ (y : Noise) (c : UInt16), y.cd = n.cd → y.env = n.env → y.length = n.length →
        ({ y with cd := n.cd, env := n.env, length := n.length, counter := c } : Noise)
          = { y with counter := c } := by
      intro y c a b d
      rw [← a, ← b, ← d]
    refine congrArg (fun x => shift_times x _) ?_
    refine (set.trans (w _ _ k.2.2.2.1 k.2.2.2.2.1 k.2.2.2.2.2.1)).trans ?_
    generalize shift_times ({ n with counter := (n.counter + 1) &&& 0x3FFF } : Noise) _ = y at k ⊢
    obtain ⟨env, len, nr3, counter, reg, cd, live, nr4, master⟩ := y
    obtain ⟨k1, k2, k3, _⟩ := k
    dsimp only at k1 k2 k3 ⊢
    subst k1 k2 k3
    rfl

def Noise.skipped (n : Noise) (k : Nat) : Noise :=
  let by_ : Int32 := Int32.ofNat (k % 0x80000000)
  let t := n.gen k
  { t with env := { t.env with cd := down t.env.cd by_ },
           length := { t.length with cd := down t.length.cd by_ } }

def Noise.stepped (n : Noise) : Noise :=
  let t := n.gen1
  { t with env := { t.env with cd := down t.env.cd 1 },
           length := { t.length with cd := down t.length.cd 1 } }

theorem Noise.counted_keeps (n : Noise) (count : Nat) :
    (n.counted count).env = n.env ∧ (n.counted count).length = n.length
      ∧ (n.counted count).cd = n.cd := by
  unfold Noise.counted
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl⟩
  split
  · have s := shift_times_keeps
      (((n.counter &&& 0x3FFF).toNat + 2 ^ ((n.nr3 >>> (4 : UInt8)) &&& (15 : UInt8)).toNat + count)
          / (2 * 2 ^ ((n.nr3 >>> (4 : UInt8)) &&& (15 : UInt8)).toNat)
        - ((n.counter &&& 0x3FFF).toNat + 2 ^ ((n.nr3 >>> (4 : UInt8)) &&& (15 : UInt8)).toNat)
          / (2 * 2 ^ ((n.nr3 >>> (4 : UInt8)) &&& (15 : UInt8)).toNat))
      ({ n with counter := UInt16.ofNat (((n.counter &&& 0x3FFF).toNat + count) % 0x4000) } : Noise)
    exact ⟨s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.1⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem Noise.gen_keeps (n : Noise) (k : Nat) : (n.gen k).env = n.env ∧ (n.gen k).length = n.length := by
  unfold Noise.gen
  dsimp only
  have h := Noise.counted_keeps ({ n with cd := (events n.cd (prescale n.nr3) k).2.1 } : Noise)
    (events n.cd (prescale n.nr3) k).1
  exact ⟨h.1, h.2.1⟩

theorem Noise.bumped_keeps (n : Noise) :
    n.bumped.env = n.env ∧ n.bumped.length = n.length ∧ n.bumped.cd = n.cd
      ∧ n.bumped.nr3 = n.nr3 ∧ n.bumped.master = n.master := by
  unfold Noise.bumped
  dsimp only
  split
  · have k := Noise.shift_keeps ({ n with counter := (n.counter + 1) &&& 0x3FFF } : Noise)
    exact ⟨k.2.2.2.2.1, k.2.2.2.2.2.1, k.2.2.2.1, k.1, k.2.1⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Noise.gen1_keeps (n : Noise) : n.gen1.env = n.env ∧ n.gen1.length = n.length
    ∧ n.gen1.master = n.master := by
  unfold Noise.gen1
  dsimp only
  split
  · have k := Noise.bumped_keeps ({ n with cd := n.cd - 1 + prescale n.nr3 } : Noise)
    exact ⟨k.1, k.2.1, k.2.2.2.2⟩
  · exact ⟨rfl, rfl, rfl⟩

theorem Noise.gen1_later (n : Noise) (c : 1 < n.cd.toInt) : n.gen1 = { n with cd := n.cd - 1 } := by
  unfold Noise.gen1
  have b : ¬ (n.cd - 1 ≤ 0) := by
    rw [le_zero_iff, toInt_pred (by omega)]; omega
  dsimp only
  rw [if_neg b]

theorem Noise.gen1_now (n : Noise) (c : n.cd.toInt = 1) :
    n.gen1 = ({ n with cd := prescale n.nr3 } : Noise).bumped := by
  have z : n.cd - 1 = 0 := by
    apply Int32.toInt_inj.mp
    rw [toInt_pred (by omega), c]; rfl
  have zadd : (0 : Int32) + prescale n.nr3 = prescale n.nr3 := by
    apply Int32.toBitVec_inj.mp; simp
  have b : (0 : Int32) ≤ 0 := by decide
  unfold Noise.gen1
  dsimp only
  rw [z, if_pos b, zadd]

theorem Noise.gen1_cd (n : Noise) (hn : 1 ≤ n.cd.toInt) : 1 ≤ n.gen1.cd.toInt := by
  by_cases c : n.cd.toInt = 1
  · rw [n.gen1_now c, (Noise.bumped_keeps _).2.2.1]
    exact noise_prescale_pos _
  · rw [n.gen1_later (by omega)]
    show 1 ≤ (n.cd - 1).toInt
    rw [toInt_pred hn]; omega

theorem Noise.gen_zero (n : Noise) (hn : 1 ≤ n.cd.toInt) : n.gen 0 = n := by
  unfold Noise.gen
  rw [events_zero _ _ hn]
  dsimp only
  rw [Noise.counted_zero]

theorem Noise.gen_succ (n : Noise) (k : Nat) (hn : 1 ≤ n.cd.toInt) : n.gen (k + 1) = n.gen1.gen k := by
  by_cases c : n.cd.toInt = 1
  · rw [n.gen1_now c]
    have hp : 1 ≤ (prescale n.nr3).toInt := noise_prescale_pos _
    have b := Noise.bumped_keeps ({ n with cd := prescale n.nr3 } : Noise)
    unfold Noise.gen
    dsimp only
    rw [events_now _ _ k c hp, b.2.2.1, b.2.2.2.1]
    dsimp only
    generalize events (prescale n.nr3) (prescale n.nr3) k = ev
    rw [Noise.counted_succ]
    have e : ({ n with cd := ev.2.1 } : Noise).bumped
        = { ({ n with cd := prescale n.nr3 } : Noise).bumped with cd := ev.2.1 } := by
      rw [Noise.bumped_cd n ev.2.1, Noise.bumped_cd n (prescale n.nr3)]
    rw [e]
    simp only [b.2.2.2.1]
  · have c2 : 1 < n.cd.toInt := by omega
    rw [n.gen1_later c2]
    unfold Noise.gen
    dsimp only
    rw [events_later _ _ k c2]

theorem Noise.gen_set (n : Noise) (e : Envelope) (l : Length) (k : Nat) :
    ({ n with env := e, length := l } : Noise).gen k = { n.gen k with env := e, length := l } := by
  have h : ∀ (m : Noise) (count : Nat),
      ({ m with env := e, length := l } : Noise).counted count
        = { m.counted count with env := e, length := l } := by
    intro m count
    unfold Noise.counted
    dsimp only
    split
    · rfl
    split
    · have k := fun j => shift_times_keeps j
        ({ m with counter := UInt16.ofNat (((m.counter &&& 0x3FFF).toNat + count) % 0x4000) } : Noise)
      have h := fun j => shift_times_set j
        ({ m with counter := UInt16.ofNat (((m.counter &&& 0x3FFF).toNat + count) % 0x4000) } : Noise)
        m.cd e l (UInt16.ofNat (((m.counter &&& 0x3FFF).toNat + count) % 0x4000))
      have w : ∀ (y : Noise), y.cd = m.cd → y.counter
            = UInt16.ofNat (((m.counter &&& 0x3FFF).toNat + count) % 0x4000) →
          ({ y with cd := m.cd, env := e, length := l,
                    counter := UInt16.ofNat (((m.counter &&& 0x3FFF).toNat + count) % 0x4000) } : Noise)
            = { y with env := e, length := l } := by
        intro y a b
        rw [← a, ← b]
      exact (h _).trans (w _ (k _).2.2.2.1 (k _).2.2.2.2.2.2)
    · rfl
  unfold Noise.gen
  dsimp only
  exact h ({ n with cd := (events n.cd (prescale n.nr3) k).2.1 } : Noise)
    (events n.cd (prescale n.nr3) k).1

theorem Noise.skipped_succ (n : Noise) (k : Nat) (hn : 1 ≤ n.cd.toInt)
    (he : Far n.env.cd (k + 1)) (hl : Far n.length.cd (k + 1)) :
    n.skipped (k + 1) = n.stepped.skipped k := by
  have a := n.gen_keeps (k + 1)
  have d := n.gen1_keeps
  unfold Noise.skipped Noise.stepped
  dsimp only
  rw [Noise.gen_set n.gen1, ← n.gen_succ k hn]
  simp only [a.1, a.2, d.1, d.2.1, down_succ _ k he, down_succ _ k hl]

theorem Noise.skipped_zero (n : Noise) (hn : 1 ≤ n.cd.toInt) : n.skipped 0 = n := by
  unfold Noise.skipped
  dsimp only
  rw [n.gen_zero hn, down_zero, down_zero]

/-! ### The whole unit -/

theorem Gsr.skip_quiet_eq (g : Gsr) (k : Nat) :
    g.skip_quiet k = { g with
      cc := UInt16.ofNat ((g.cc.toNat + k) % 0x8000)
      ch1 := g.ch1.skipped k
      ch2 := g.ch2.skipped k
      sweep := { g.sweep with cd := down g.sweep.cd (Int32.ofNat (k % 0x80000000)) }
      ch3 := g.ch3.skipped g.regs k
      ch4 := g.ch4.skipped k } := by
  unfold Gsr.skip_quiet
  simp only [Gsr.skip_noise_eq, Gsr.skip_wave_eq]
  unfold Square.skipped Wave.skipped Noise.skipped
  dsimp only
  rw [Wave.gen_set_length, Noise.gen_set]
  simp only [Wave.gen_length, (Noise.gen_keeps _ _).1, (Noise.gen_keeps _ _).2]

theorem cc_step (c : UInt16) : (c + 1) &&& 0x7FFF = UInt16.ofNat ((c.toNat + 1) % 0x8000) := by
  apply UInt16.toNat_inj.mp
  have a : (0x7FFF : UInt16).toNat = 2 ^ 15 - 1 := rfl
  have b : (1 : UInt16).toNat = 1 := rfl
  rw [UInt16.toNat_and, UInt16.toNat_add, a, b, and_mask, UInt16.toNat_ofNat']
  have := c.toNat_lt
  omega

theorem Gsr.step_quiet (g : Gsr) (k : Nat) (q : g.Quiet (k + 1)) :
    g.step = { g with
      cc := (g.cc + 1) &&& 0x7FFF
      ch1 := g.ch1.stepped
      ch2 := g.ch2.stepped
      sweep := { g.sweep with cd := down g.sweep.cd 1 }
      ch3 := g.ch3.stepped g.regs
      ch4 := g.ch4.stepped } := by
  have hsw : ∀ h : Gsr, h.sweep = g.sweep →
      h.step_sweep = { h with sweep := { h.sweep with cd := down g.sweep.cd 1 } } := by
    intro h e
    unfold Gsr.step_sweep
    rw [e, due_quiet _ k q.sw]
    rfl
  have h1 : ∀ h : Gsr, h.sweep = g.sweep → h.ch1 = g.ch1 →
      h.step_square1 = { h with ch1 := g.ch1.stepped,
                                sweep := { g.sweep with cd := down g.sweep.cd 1 } } := by
    intro h e e1
    unfold Gsr.step_square1
    have s := hsw { h with ch1 := h.ch1.step_duty } e
    dsimp only at s ⊢
    rw [s]
    rw [e1, e, Square.quiet_step _ k q.e1 q.l1]
  have h2 : ∀ h : Gsr, h.ch2 = g.ch2 → h.step_square2 = { h with ch2 := g.ch2.stepped } := by
    intro h e
    unfold Gsr.step_square2
    dsimp only
    rw [e, Square.quiet_step _ k q.e2 q.l2]
  have h3 : ∀ h : Gsr, h.ch3 = g.ch3 → h.regs = g.regs →
      h.step_wave = { h with ch3 := g.ch3.stepped g.regs } := by
    intro h e er
    have u : h.step_wave =
        (let w := h.ch3.gen1 h.regs
         let (len, expired) := w.length.step
         let w := { w with length := len }
         { h with ch3 := if expired then w.stop else w }) := rfl
    rw [u, e, er]
    have l : (g.ch3.gen1 g.regs).length.step
        = ({ g.ch3.length with cd := down g.ch3.length.cd 1 }, false) := by
      rw [Wave.gen1_length]; exact Length.step_quiet _ k q.l3
    simp only [l, Bool.false_eq_true, if_false]
    unfold Wave.stepped
    simp only [Wave.gen1_length]
  have h4 : ∀ h : Gsr, h.ch4 = g.ch4 → h.step_noise = { h with ch4 := g.ch4.stepped } := by
    intro h e
    have u : h.step_noise =
        (let n := h.ch4.gen1
         let n := { n with env := n.env.step }
         let (len, expired) := n.length.step
         let n := { n with length := len }
         { h with ch4 := if expired then n.stop else n }) := rfl
    rw [u, e]
    have v : g.ch4.gen1.env.step = { g.ch4.env with cd := down g.ch4.env.cd 1 } := by
      rw [(Noise.gen1_keeps _).1]; exact Envelope.step_quiet _ k q.e4
    have l : g.ch4.gen1.length.step
        = ({ g.ch4.length with cd := down g.ch4.length.cd 1 }, false) := by
      rw [(Noise.gen1_keeps _).2.1]; exact Length.step_quiet _ k q.l4
    simp only [v, l, Bool.false_eq_true, if_false]
    unfold Noise.stepped
    simp only [(Noise.gen1_keeps _).1, (Noise.gen1_keeps _).2.1]
  unfold Gsr.step
  dsimp only
  rw [h1, h2, h3, h4] <;> rfl

theorem Gsr.quiet_step {g : Gsr} {k : Nat} (hk : 0 < k) (w : g.WF) (q : g.Quiet (k + 1)) :
    g.step.Quiet k := by
  rw [Gsr.step_quiet g k q]
  have s1 := Square.step_duty_keeps g.ch1
  have s2 := Square.step_duty_keeps g.ch2
  have n := g.ch4.gen1_keeps
  refine ⟨step_duty_live _ q.g1 w.1, step_duty_live _ q.g2 w.2, g.ch3.gen1_live _ q.g3,
    g.ch4.gen1_cd q.g4, ?_, ?_, q.sw.down, ?_, ?_, ?_, ?_, ?_⟩
  · show Far (down g.ch1.step_duty.env.cd 1) k
    rw [s1.1]; exact q.e1.down
  · show Far (down g.ch1.step_duty.length.cd 1) k
    rw [s1.2.1]; exact q.l1.down
  · show Far (down g.ch2.step_duty.env.cd 1) k
    rw [s2.1]; exact q.e2.down
  · show Far (down g.ch2.step_duty.length.cd 1) k
    rw [s2.2.1]; exact q.l2.down
  · show Far (down (g.ch3.gen1 g.regs).length.cd 1) k
    rw [Wave.gen1_length]; exact q.l3.down
  · show Far (down g.ch4.gen1.env.cd 1) k
    rw [n.1]; exact q.e4.down
  · show Far (down g.ch4.gen1.length.cd 1) k
    rw [n.2.1]; exact q.l4.down

theorem Gsr.skip_quiet_one (g : Gsr) (w : g.WF) (q : g.Quiet 1) : g.skip_quiet 1 = g.step := by
  have a1 := Square.skipped_succ g.ch1 0 q.g1 w.1 q.e1 q.l1
  have a2 := Square.skipped_succ g.ch2 0 q.g2 w.2 q.e2 q.l2
  have a4 := Noise.skipped_succ g.ch4 0 q.g4 q.e4 q.l4
  rw [Square.skipped_zero _ (Square.stepped_live _ q.g1 w.1)] at a1
  rw [Square.skipped_zero _ (Square.stepped_live _ q.g2 w.2)] at a2
  rw [Noise.skipped_zero _ (by exact g.ch4.gen1_cd q.g4)] at a4
  rw [Gsr.skip_quiet_eq, Gsr.step_quiet g 0 q, a1, a2, a4, Wave.skipped_one _ _ q.g3, ← cc_step,
    ← down_succ _ 0 q.sw, down_zero]

theorem Gsr.skip_quiet_succ (g : Gsr) (k : Nat) (hk : 0 < k) (w : g.WF) (q : g.Quiet (k + 1)) :
    g.skip_quiet (k + 1) = g.step.skip_quiet k := by
  rw [Gsr.skip_quiet_eq, Gsr.skip_quiet_eq, Gsr.step_quiet g k q]
  dsimp only
  rw [Square.skipped_succ g.ch1 k q.g1 w.1 q.e1 q.l1, Square.skipped_succ g.ch2 k q.g2 w.2 q.e2 q.l2,
    Wave.skipped_succ g.ch3 g.regs k hk q.g3 q.l3, Noise.skipped_succ g.ch4 k q.g4 q.e4 q.l4,
    down_succ _ k q.sw]
  have c : (g.cc.toNat + (k + 1)) % 32768
      = (((g.cc + 1) &&& 0x7FFF).toNat + k) % 32768 := by
    rw [cc_step, UInt16.toNat_ofNat']
    omega
  rw [c]

theorem Gsr.skip_quiet_steps (k : Nat) (hk : 0 < k) (g : Gsr) (w : g.WF) (q : g.Quiet k) :
    g.skip_quiet k = g.steps k := by
  induction k generalizing g with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact g.skip_quiet_one w q
    | succ k =>
      rw [g.skip_quiet_succ (k + 1) (by omega) w q]
      exact ih (by omega) g.step (Gsr.WF_step w) (Gsr.quiet_step (by omega) w q)

/-! ## `quiet_steps` -/

theorem foldl_min_le (l : List Int32) (init : Nat) :
    let r := l.foldl (fun first cd => if until_ cd < first then until_ cd else first) init
    r ≤ init ∧ ∀ cd ∈ l, r ≤ until_ cd := by
  induction l generalizing init with
  | nil => exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
  | cons x xs ih =>
    have h := ih (if until_ x < init then until_ x else init)
    dsimp only at h ⊢
    rw [List.foldl_cons]
    refine ⟨Nat.le_trans h.1 (by split <;> omega), fun cd hc => ?_⟩
    rcases List.mem_cons.mp hc with e | m
    · subst e; exact Nat.le_trans h.1 (by split <;> omega)
    · exact h.2 cd m

theorem far_of_until (cd : Int32) (k : Nat) (hk : 0 < k) (h : k < until_ cd) : Far cd k := by
  intro hne
  unfold until_ at h
  have a : (cd == OFF) = false := beq_off_false hne
  simp only [a, Bool.false_eq_true, if_false] at h
  split at h
  · omega
  · omega

theorem live_of_not {cd : Int32} (h : (cd != OFF && decide (cd < 1)) = false) : Live cd := by
  intro hne
  have a : (cd != OFF) = true := bne_off_true hne
  rw [a, Bool.true_and, decide_eq_false_iff_not, Int32.lt_iff_toInt_lt] at h
  have : (1 : Int32).toInt = 1 := by decide
  omega

theorem Gsr.quiet_steps_spec (g : Gsr) (most : Nat) (h : 0 < g.quiet_steps most) :
    g.Quiet (g.quiet_steps most) ∧ g.quiet_steps most ≤ most := by
  unfold Gsr.quiet_steps at h ⊢
  split at h
  · exact absurd h (Nat.lt_irrefl 0)
  rename_i c1
  split at h
  · exact absurd h (Nat.lt_irrefl 0)
  rename_i c2
  rw [if_neg c1, if_neg c2]
  rw [Bool.not_eq_true, Bool.or_eq_false_iff] at c1 c2
  have live1 := live_of_not c1.1
  have live2 := live_of_not c1.2
  have live3 := live_of_not c2.1
  have live4 : 1 ≤ g.ch4.cd.toInt := by
    have h4 := c2.2
    rw [decide_eq_false_iff_not, Int32.lt_iff_toInt_lt] at h4
    have : (1 : Int32).toInt = 1 := by decide
    omega
  have m := (foldl_min_le g.rare (until_ g.ch1.env.cd)).2
  dsimp only at h m ⊢
  revert h m
  generalize g.rare.foldl (fun first cd => if until_ cd < first then until_ cd else first)
    (until_ g.ch1.env.cd) = first
  intro h m
  have key : ∀ k, 0 < k → k < first → g.Quiet k := by
    intro k hk hlt
    have far : ∀ cd ∈ g.rare, Far cd k :=
      fun cd hc => far_of_until cd k hk (Nat.lt_of_lt_of_le hlt (m cd hc))
    exact ⟨live1, live2, live3, live4,
      far _ (by simp [Gsr.rare]), far _ (by simp [Gsr.rare]), far _ (by simp [Gsr.rare]),
      far _ (by simp [Gsr.rare]), far _ (by simp [Gsr.rare]), far _ (by simp [Gsr.rare]),
      far _ (by simp [Gsr.rare]), far _ (by simp [Gsr.rare])⟩
  split at h
  · rename_i hlt
    rw [if_pos hlt]
    exact ⟨key _ h (by omega), by omega⟩
  · rename_i hge
    rw [if_neg hge]
    exact ⟨key _ h (by omega), Nat.le_refl _⟩

/-! ## The theorem -/

/-- The bulk path equals stepping. -/
theorem Gsr.run_eq_ticks (n : Nat) (g : Gsr) (w : g.WF) : g.run n = g.ticks n := by
  induction n using Nat.strongRecOn generalizing g with
  | ind n ih =>
    have one : 0 < n → g.tick.run (n - 1) = g.ticks n := by
      intro hn
      rw [ih (n - 1) (by omega) g.tick (Gsr.WF_tick w)]
      cases n with
      | zero => omega
      | succ n => rfl
    rw [Gsr.run]
    split
    case isFalse h0 =>
      have : n = 0 := by omega
      subst this; rfl
    rename_i hn
    split
    case isFalse => exact one hn
    rename_i c
    dsimp only
    split
    case isFalse => exact one hn
    rename_i hk
    have spec := g.quiet_steps_spec (n / 2) hk
    rw [Bool.and_eq_true, Bool.and_eq_true] at c
    have hp : g.dot_phase = true := c.1.2
    have hs : g.skip = 0 := by simpa using c.2
    generalize g.quiet_steps (n / 2) = k at hk spec ⊢
    have eq : g.skip_quiet k = g.ticks (2 * k) := by
      rw [g.skip_quiet_steps k hk w spec.1, g.ticks_two_mul k hp hs]
    rw [eq, ih (n - 2 * k) (by omega) _ (Gsr.WF_ticks _ w), ← Gsr.ticks_add]
    congr 1
    omega

end Ratboy.Apu
