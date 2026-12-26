/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Apu.LinkGsr
/-! The whole unit (`Gsr`): the model's functions are the specification's. -/

namespace Ratboy.Apu

open RatboyModel.Prelude
open RatboyModel.Spec
open RatboyModel.Spec.ApuState
open RatboyModel.Spec.ApuUnits
open RatboyModel.Spec.ApuSquare
open RatboyModel.Spec.ApuChannels
open RatboyModel.Spec.ApuGsr

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def absSweep (s : Sweep) : ApuSweep :=
  { cd := s.cd.toInt, shadow := s.shadow.toNat, nr0 := s.nr0.toNat, neg := s.neg }

def absCore (g : Gsr) : ApuCore :=
  { cgb := g.cgb, agb := g.agb, double_speed := g.double_speed, lu_odd := g.lu_odd, dot_phase := g.dot_phase,
    skip := g.skip.toNat, clk := g.cc.toNat, enabled := g.enabled,
    regs := g.regs.toList.map UInt8.toNat, ch1 := absSquare g.ch1, ch2 := absSquare g.ch2,
    sweep := absSweep g.sweep, ch3 := absWave g.ch3, ch4 := absNoise g.ch4 }

/-! ## Registers -/

theorem listGetElem?_eq {A : Type} (l : List A) (i : Nat) : listGetElem? l i = l[i]? := by
  induction l generalizing i with
  | nil => rfl
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem reg_abs (g : Gsr) (i : Nat) (h : i < 48) : apu_reg (absCore g) i = g.regs[i]!.toNat := by
  unfold apu_reg absCore
  dsimp only
  have l : g.regs.toList.length = 48 := by simp
  rw [listGetElem?_eq, List.getElem?_map, List.getElem?_eq_getElem (by omega),
    getElem!_pos g.regs i h]
  rfl

theorem set_abs (g : Gsr) (i : Nat) (x : UInt8) :
    apu_set_reg (absCore g) i x.toNat = absCore { g with regs := g.regs.set! i x } := by
  have e : (g.regs.set! i x).toList = g.regs.toList.set i x := by
    show (g.regs.toArray.set! i x).toList = g.regs.toArray.toList.set i x
    rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]
  unfold apu_set_reg absCore
  dsimp only
  rw [e, List.map_set]

/-! ## Sweep -/

theorem sweep_delta (g : Gsr) :
    (g.sweep.shadow >>> (g.sweep.nr0 &&& 7).toUInt16).toNat = apu_sweep_delta (absCore g) := by
  have h : (g.sweep.nr0 &&& 7).toNat ≤ 7 := by rw [UInt8.toNat_and]; exact Nat.and_le_right
  have k : (g.sweep.nr0 &&& 7).toUInt16.toNat % 16 = Nat.land g.sweep.nr0.toNat 7 := by
    rw [UInt8.toNat_toUInt16, Nat.mod_eq_of_lt (by omega), and8]
    rfl
  unfold apu_sweep_delta absCore absSweep
  dsimp only
  rw [UInt16.toNat_shiftRight, k, Nat.shiftRight_eq_div_pow]

theorem sweep_next (g : Gsr) : g.sweep_frequency.2.toNat = apu_sweep_next (absCore g) := by
  have c8 : (g.sweep.nr0 &&& 8 != 0) = !Nat.beq (Nat.land g.sweep.nr0.toNat 8) 0 := bit_of _ 8 8 rfl
  have d := sweep_delta g
  have sh : (absCore g).sweep.shadow = g.sweep.shadow.toNat := rfl
  have nr : (absCore g).sweep.nr0 = g.sweep.nr0.toNat := rfl
  have v : g.sweep_frequency.2 = if (g.sweep.nr0 &&& 8 != 0) = true then
        g.sweep.shadow - (g.sweep.shadow >>> (g.sweep.nr0 &&& 7).toUInt16)
      else g.sweep.shadow + (g.sweep.shadow >>> (g.sweep.nr0 &&& 7).toUInt16) := rfl
  unfold apu_sweep_next
  dsimp only
  rw [v, c8, ← d, sh, nr]
  have a := g.sweep.shadow.toNat_lt
  generalize g.sweep.shadow >>> (g.sweep.nr0 &&& 7).toUInt16 = x
  have b := x.toNat_lt
  cases Nat.beq (Nat.land g.sweep.nr0.toNat 8) 0
  · simp only [Bool.not_false, if_true]
    rw [UInt16.toNat_sub]; omega
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [UInt16.toNat_add]

theorem sweep_checked (g : Gsr) : absCore g.sweep_frequency.1 = apu_sweep_checked (absCore g) := by
  have c8 : (g.sweep.nr0 &&& 8 != 0) = !Nat.beq (Nat.land g.sweep.nr0.toNat 8) 0 := bit_of _ 8 8 rfl
  have nr : (absCore g).sweep.nr0 = g.sweep.nr0.toNat := rfl
  have bit : (g.sweep_frequency.2 &&& 2048 != 0)
      = !Nat.beq (Nat.land (apu_sweep_next (absCore g)) 2048) 0 := by
    rw [← sweep_next]; exact some16 _ _
  have v : g.sweep_frequency.1 =
      (let g1 := if (g.sweep.nr0 &&& 8 != 0) = true then
          { g with sweep := { g.sweep with neg := true } } else g
       if (g.sweep_frequency.2 &&& 2048 != 0) = true then
          { g1 with ch1 := { g1.ch1 with master := false } } else g1) := rfl
  unfold apu_sweep_checked apu_sweep_negated apu_ch1_off
  dsimp only
  rw [v, bit, c8, nr]
  cases Nat.beq (Nat.land g.sweep.nr0.toNat 8) 0 <;>
    cases Nat.beq (Nat.land (apu_sweep_next (absCore g)) 2048) 0 <;> rfl

theorem sweep_cd (g : Gsr) (cd : Int32) :
    absCore { g with sweep := { g.sweep with cd := cd } } = apu_sweep_cd (absCore g) cd.toInt := rfl

theorem period14 : ∀ p : Fin 8, ((i32u8 (UInt8.ofNat p.val)) <<< 14).toInt = ((p.val * 16384 : Nat) : Int)
    ∧ (i32u8 (UInt8.ofNat p.val) == 0) = Nat.beq p.val 0 := by decide +kernel

theorem sweep_period (x : UInt8) : ∃ p : Fin 8, (x >>> (4 : UInt8)) &&& (7 : UInt8) = UInt8.ofNat p.val
    ∧ Nat.land (x.toNat / 16) 7 = p.val := by
  obtain ⟨p, hp, np⟩ := low3 (x >>> (4 : UInt8))
  refine ⟨p, hp, ?_⟩
  have a : (4 : UInt8).toNat % 8 = 4 := rfl
  rw [← np, UInt8.toNat_shiftRight, a, Nat.shiftRight_eq_div_pow]

theorem add_cd (g : Gsr) (k : Int32) (steps : Nat) (h : k.toInt = ((steps * 16384 : Nat) : Int)) :
    absCore { g with sweep := { g.sweep with cd := g.sweep.cd + k } }
      = apu_sweep_add_cd (absCore g) steps := by
  unfold apu_sweep_add_cd
  dsimp only
  have c : (absCore g).sweep.cd = g.sweep.cd.toInt := rfl
  rw [c, add_wrap g.sweep.cd k (Int.ofNat (steps * 16384)) h]
  rfl

/-- What `step_sweep` does when the event is due. -/
def sweep_event (h : Gsr) : Gsr :=
  let period : Int32 := i32u8 ((h.sweep.nr0 >>> (4 : UInt8)) &&& (7 : UInt8))
  if (period == 0) = true then
    { h with sweep := { h.sweep with cd := h.sweep.cd + ((8 : Int32) <<< 14) } }
  else
    let k := h.sweep_frequency.1
    let f := h.sweep_frequency.2
    let k := if ((f &&& 2048 == 0) && (k.sweep.nr0 &&& 7 != 0)) = true then
        ({ k with sweep := { k.sweep with shadow := f },
                  ch1 := k.ch1.set_freq f } : Gsr).sweep_frequency.1
      else k
    { k with sweep := { k.sweep with cd := k.sweep.cd + (period <<< 14) } }

theorem step_sweep_cases (g : Gsr) : g.step_sweep =
    if (due g.sweep.cd).2 = true then
      sweep_event { g with sweep := { g.sweep with cd := (due g.sweep.cd).1 } }
    else { g with sweep := { g.sweep with cd := (due g.sweep.cd).1 } } := by
  unfold Gsr.step_sweep sweep_event
  generalize due g.sweep.cd = r
  obtain ⟨cd', fired⟩ := r
  cases fired <;> rfl

theorem sweep_event_eq (h : Gsr) : absCore (sweep_event h) = apu_sweep_event (absCore h) := by
  unfold sweep_event apu_sweep_event apu_sweep_period
  dsimp only
  obtain ⟨p, hp, np⟩ := sweep_period h.sweep.nr0
  have P := period14 p
  have nr : (absCore h).sweep.nr0 = h.sweep.nr0.toNat := rfl
  rw [hp, nr, np, P.2]
  cases Nat.beq p.val 0
  · simp only [Bool.false_eq_true, if_false]
    rw [← sweep_next, ← sweep_checked]
    refine (add_cd _ _ p.val P.1).trans ?_
    congr 1
    unfold apu_sweep_apply
    dsimp only
    generalize h.sweep_frequency.1 = k
    generalize h.sweep_frequency.2 = f
    have c1 : (f &&& 2048 == 0) = Nat.beq (Nat.land f.toNat 2048) 0 := zero16 f 2048
    have c2 : (k.sweep.nr0 &&& 7 != 0) = !Nat.beq (Nat.land (absCore k).sweep.nr0 7) 0 :=
      bit_of _ 7 7 rfl
    rw [c1, c2]
    cases Nat.beq (Nat.land f.toNat 2048) 0 && !Nat.beq (Nat.land (absCore k).sweep.nr0 7) 0
    · rfl
    · simp only [if_true]
      rw [sweep_checked]
      congr 1
      unfold apu_sweep_store absCore absSweep
      dsimp only
      rw [square_set_freq_eq]
  · simp only [if_true]
    have k : ((8 : Int32) <<< 14).toInt = ((8 * 16384 : Nat) : Int) := by decide
    exact add_cd h _ 8 k

theorem step_sweep_eq (g : Gsr) : absCore g.step_sweep = apu_step_sweep (absCore g) := by
  have d := due_eq g.sweep.cd
  have cd : (absCore g).sweep.cd = g.sweep.cd.toInt := rfl
  rw [step_sweep_cases]
  unfold apu_step_sweep
  dsimp only
  rw [cd, ← d.2, ← d.1, ← sweep_cd]
  generalize due g.sweep.cd = r
  obtain ⟨cd', fired⟩ := r
  cases fired
  · rfl
  · simp only [if_true]
    exact sweep_event_eq _

/-! ## Steps and ticks -/

theorem step_square1_eq (g : Gsr) : absCore g.step_square1 = apu_step_square1 (absCore g) := by
  have a : absCore { g with ch1 := g.ch1.step_duty } = apu_step_ch1 (absCore g) := by
    unfold apu_step_ch1 absCore
    dsimp only
    rw [square_step_duty_eq]
  have b : ∀ h : Gsr, absCore { h with ch1 := h.ch1.step_envelope_and_length }
      = apu_step_ch1_units (absCore h) := by
    intro h
    unfold apu_step_ch1_units absCore
    dsimp only
    rw [square_step_units_eq]
  unfold Gsr.step_square1 apu_step_square1
  dsimp only
  rw [b, step_sweep_eq, a]

theorem step_square2_eq (g : Gsr) : absCore g.step_square2 = apu_step_square2 (absCore g) := by
  have c : (absCore g).ch2 = absSquare g.ch2 := rfl
  unfold Gsr.step_square2 apu_step_square2
  dsimp only
  rw [c, ← square_step_duty_eq, ← square_step_units_eq]
  rfl

theorem step_wave_eq (g : Gsr) : absCore g.step_wave = apu_step_wave (absCore g) := by
  have d := due_eq g.ch3.cd
  have u : g.step_wave =
      (let w := { g.ch3 with just_read := false }
       let w := w.gen1 g.regs
       let w := if (w.length.step).2 = true then ({ w with length := w.length.step.1 } : Wave).stop
         else { w with length := w.length.step.1 }
       { g with ch3 := w }) := rfl
  have clock : ∀ w : Wave, absWave (w.gen1 g.regs)
      = apu_wave_clock (absCore g) (absWave { w with just_read := false }) := by
    intro w
    have d := due_eq w.cd
    have cd : (absWave { w with just_read := false }).cd = w.cd.toInt := rfl
    unfold Wave.gen1 apu_wave_clock
    dsimp only
    rw [cd, ← d.2, ← d.1]
    generalize due w.cd = r
    obtain ⟨cd', fired⟩ := r
    dsimp only
    cases fired
    · rfl
    simp only [if_true]
    unfold apu_wave_sampled
    have pos : ((w.pos + 1) &&& 0x1F).toNat = Nat.land ((w.pos.toNat + 1) % 256) 31 := by
      rw [and8, UInt8.toNat_add]; rfl
    have half : (((w.pos + 1) &&& 0x1F) >>> 1).toNat = ((w.pos + 1) &&& 0x1F).toNat / 2 := by
      have a : (1 : UInt8).toNat % 8 = 1 := rfl
      rw [UInt8.toNat_shiftRight, a, Nat.shiftRight_eq_div_pow]
    have lt : ((w.pos + 1) &&& 0x1F).toNat < 32 := by
      rw [UInt8.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have pp : (absWave { w with just_read := false }).pos = w.pos.toNat := rfl
    have per : ∀ x : ApuWave, x.nr3 = w.nr3.toNat → x.nr4 = w.nr4.toNat →
        apu_wave_period x = w.period.toInt := by
      intro x a b
      rw [wave_period_eq w]
      unfold apu_wave_period absWave
      dsimp only
      rw [a, b]
    dsimp only
    rw [pp, ← pos, per _ rfl rfl, ← half, reg_abs g (32 + (((w.pos + 1) &&& 0x1F) >>> 1).toNat)
      (by rw [half]; omega)]
    have add := add_wrap cd' w.period w.period.toInt rfl
    unfold absWave
    dsimp only
    rw [add]
    rfl
  have len : ∀ w : Wave, absWave
      (if (w.length.step).2 = true then ({ w with length := w.length.step.1 } : Wave).stop
        else { w with length := w.length.step.1 }) = apu_wave_length (absWave w) := by
    intro w
    have l := len_step_eq w.length
    have le : (absWave w).length = absLength w.length := rfl
    unfold apu_wave_length
    dsimp only
    rw [le, ← l.1, ← l.2]
    generalize w.length.step = r
    obtain ⟨len, expired⟩ := r
    cases expired
    · rfl
    · simp only [if_true]
      rw [wave_stop_eq]
      rfl
  unfold apu_step_wave
  rw [u]
  dsimp only
  have c : (absCore g).ch3 = absWave g.ch3 := rfl
  have j : ({ absWave g.ch3 with just_read := false } : ApuWave)
      = absWave { ({ g.ch3 with just_read := false } : Wave) with just_read := false } := rfl
  rw [c, j, ← clock, ← len]
  rfl

/-- The register clocked on a rise of the selected counter bit. -/
theorem noise_clocked_eq (before : Bool) (n : Noise) :
    absNoise (if (!before && tap n.counter n.nr3 && (n.master || n.live)) = true then n.shift else n)
      = apu_noise_clocked before (absNoise n) := by
  have t : tap n.counter n.nr3 = apu_noise_tap (absNoise n).counter (absNoise n).nr3 := tap_eq _ _
  have m : (absNoise n).master = n.master := rfl
  have l : (absNoise n).live = n.live := rfl
  unfold apu_noise_clocked
  dsimp only
  rw [← t, m, l]
  cases !before && tap n.counter n.nr3 && (n.master || n.live)
  · rfl
  · simp only [if_true]
    exact noise_shift_eq n

theorem noise_event_eq (n : Noise) :
    absNoise ({ n with cd := n.cd + prescale n.nr3 } : Noise).bumped = apu_noise_event (absNoise n) := by
  have t : tap n.counter n.nr3 = apu_noise_tap (absNoise n).counter (absNoise n).nr3 := tap_eq _ _
  have c : ((n.counter + 1) &&& 0x3FFF).toNat = Nat.land ((n.counter.toNat + 1) % 65536) 16383 := by
    rw [and16, UInt16.toNat_add]; rfl
  have stepped : apu_noise_stepped (absNoise n)
      = absNoise { n with cd := n.cd + prescale n.nr3, counter := (n.counter + 1) &&& 0x3FFF } := by
    have nr : (absNoise n).nr3 = n.nr3.toNat := rfl
    have cd : (absNoise n).cd = n.cd.toInt := rfl
    have k : (absNoise n).counter = n.counter.toNat := rfl
    unfold apu_noise_stepped
    dsimp only
    rw [nr, cd, k, add_wrap n.cd (prescale n.nr3) _ (noise_prescale_eq n.nr3), ← c]
    rfl
  unfold apu_noise_event
  dsimp only
  rw [← t, stepped, ← noise_clocked_eq]
  rfl

theorem step_noise_eq (g : Gsr) : absCore g.step_noise = apu_step_noise (absCore g) := by
  have u : g.step_noise =
      (let n := g.ch4.gen1
       let n := { n with env := n.env.step }
       let n := if (n.length.step).2 = true then ({ n with length := n.length.step.1 } : Noise).stop
         else { n with length := n.length.step.1 }
       { g with ch4 := n }) := rfl
  have clock : ∀ n : Noise, absNoise n.gen1 = apu_noise_clock (absNoise n) := by
    intro n
    have one : Int.ofNat 1 = (1 : Int32).toInt := by decide
    have z : Int.ofNat 0 = (0 : Int32).toInt := by decide
    have counted : apu_noise_counted (absNoise n) = absNoise { n with cd := n.cd - 1 } := by
      unfold apu_noise_counted absNoise
      dsimp only
      rw [intSub_eq, one, wrap32_sub]
    have le : intLeb (n.cd - 1).toInt (Int.ofNat 0) = decide (n.cd - 1 ≤ 0) := by
      rw [intLeb_eq, z]
      exact decide_eq_decide.mpr Int32.le_iff_toInt_le.symm
    have le' : (absNoise { n with cd := n.cd - 1 }).cd = (n.cd - 1).toInt := rfl
    have d : Noise.gen1 n
        = if n.cd - 1 ≤ 0 then ({ n with cd := n.cd - 1 + prescale n.nr3 } : Noise).bumped
          else { n with cd := n.cd - 1 } := rfl
    rw [d]
    unfold apu_noise_clock
    dsimp only
    rw [counted, le', le]
    by_cases h : n.cd - 1 ≤ 0
    · rw [if_pos h, decide_eq_true h]
      exact noise_event_eq { n with cd := n.cd - 1 }
    · rw [if_neg h, decide_eq_false h]
  have units : ∀ n : Noise, absNoise
      (let m := { n with env := n.env.step }
       if (m.length.step).2 = true then ({ m with length := m.length.step.1 } : Noise).stop
        else { m with length := m.length.step.1 }) = apu_noise_units (absNoise n) := by
    intro n
    have e := env_step_eq n.env
    have l := len_step_eq n.length
    have le : (absNoise n).length = absLength n.length := rfl
    have en : (absNoise n).env = absEnvelope n.env := rfl
    unfold apu_noise_units
    dsimp only
    rw [le, en, ← e, ← l.1, ← l.2]
    generalize n.length.step = r
    obtain ⟨len, expired⟩ := r
    cases expired <;> rfl
  unfold apu_step_noise
  rw [u]
  have c : (absCore g).ch4 = absNoise g.ch4 := rfl
  dsimp only
  rw [c, ← clock, ← units]
  rfl

theorem advance_cc (g : Gsr) :
    absCore { g with cc := (g.cc + 1) &&& 0x7FFF } = apu_advance_cc (absCore g) := by
  unfold apu_advance_cc absCore
  dsimp only
  rw [and16, UInt16.toNat_add]
  rfl

theorem step_eq (g : Gsr) : absCore g.step = apu_step (absCore g) := by
  have e : g.step = (Gsr.step_square1 { g with cc := (g.cc + 1) &&& 0x7FFF }
      ).step_square2.step_wave.step_noise := rfl
  unfold apu_step
  rw [e, step_noise_eq, step_wave_eq, step_square2_eq, step_square1_eq, advance_cc]

theorem tick_eq (g : Gsr) : absCore g.tick = apu_tick (absCore g) := by
  have ph : absCore { g with dot_phase := !g.dot_phase } = apu_phase (absCore g) := rfl
  have dp : (absCore g).dot_phase = g.dot_phase := rfl
  unfold Gsr.tick apu_tick apu_tick_step
  dsimp only
  rw [dp, ← ph]
  cases hp : g.dot_phase
  · rfl
  · simp only [Bool.not_true, Bool.not_false, if_true]
    have sk : (absCore { g with dot_phase := false }).skip = g.skip.toNat := rfl
    have z : (g.skip != 0) = !Nat.beq g.skip.toNat 0 := by
      unfold bne; rw [u8_beq_toNat]; rfl
    rw [sk, z]
    cases h : Nat.beq g.skip.toNat 0
    · simp only [Bool.not_false, if_true]
      unfold absCore
      dsimp only
      have nz : g.skip.toNat ≠ 0 := by
        intro c; rw [c] at h; exact Bool.noConfusion h
      have one : (1 : UInt8).toNat = 1 := rfl
      have s : (g.skip - 1).toNat = g.skip.toNat - 1 := by
        have := g.skip.toNat_lt
        rw [UInt8.toNat_sub, one]; omega
      rw [s]
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      exact step_eq _

end Ratboy.Apu
