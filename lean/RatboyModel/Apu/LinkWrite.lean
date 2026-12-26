/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Apu.LinkUnit
import RatboyModel.Apu.Theorems
import RatboyModel.Spec.ApuIface
/-! Register writes, NR52 power, the clock operations, reads, levels and construction: the model's
functions are the specification's, up to the `Apu` interface the console calls. -/

namespace Ratboy.Apu

open RatboyModel.Prelude
open RatboyModel.Spec
open RatboyModel.Spec.ApuState
open RatboyModel.Spec.ApuUnits
open RatboyModel.Spec.ApuSquare
open RatboyModel.Spec.ApuChannels
open RatboyModel.Spec.ApuGsr
open RatboyModel.Spec.ApuIface

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-! ## Sweep writes -/

theorem write_nr10_eq (g : Gsr) (v : UInt8) :
    absCore (g.write_nr10 v) = apu_write_nr10 (absCore g) v.toNat := by
  have c : (v &&& 8 == 0) = Nat.beq (Nat.land v.toNat 8) 0 := zero8 v 8
  have n : (absCore g).sweep.neg = g.sweep.neg := rfl
  unfold Gsr.write_nr10 apu_write_nr10
  dsimp only
  rw [n, ← c]
  cases g.sweep.neg && (v &&& 8 == 0) <;> rfl

theorem toInt_shr14 (x : Int32) : (x >>> 14).toInt = x.toInt / 16384 := by
  have k : (14 : Int32).toBitVec.smod 32 = 14#32 := by decide
  show (x.toBitVec.sshiftRight' ((14 : Int32).toBitVec.smod 32)).toInt = _
  rw [k]
  exact toInt_sshr x 14

theorem shl14 (x : Int32) : x <<< 14 = x * 16384 := by
  apply Int32.toBitVec_inj.mp
  show x.toBitVec <<< ((14 : Int32).toBitVec.smod 32) = x.toBitVec * 16384#32
  have k : (14 : Int32).toBitVec.smod 32 = 14#32 := by decide
  rw [k]
  show x.toBitVec <<< 14 = x.toBitVec * 16384#32
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  rfl

theorem trigger_time (cc late period : Int32) (hc : 0 ≤ cc.toInt) (hc' : cc.toInt < 65536)
    (hl : 0 ≤ late.toInt) (hl' : late.toInt ≤ 2) (hp : 0 ≤ period.toInt) (hp' : period.toInt ≤ 8) :
    (((((cc + 2 + late) >>> 14) + period) <<< 14) + 2 - cc).toInt
      = ((cc.toInt + 2 + late.toInt) / 16384 + period.toInt) * 16384 + 2 - cc.toInt := by
  have two : (2 : Int32).toInt = 2 := by decide
  have k : (16384 : Int32).toInt = 16384 := by decide
  have a : (cc + 2 + late).toInt = cc.toInt + 2 + late.toInt := by
    rw [Int32.toInt_add, Int32.toInt_add, two,
      Int.bmod_eq_of_le (n := cc.toInt + 2) (by omega) (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]
  have b : ((cc + 2 + late) >>> 14 + period).toInt
      = (cc.toInt + 2 + late.toInt) / 16384 + period.toInt := by
    rw [Int32.toInt_add, toInt_shr14, a, Int.bmod_eq_of_le (by omega) (by omega)]
  have c : ((((cc + 2 + late) >>> 14) + period) <<< 14).toInt
      = ((cc.toInt + 2 + late.toInt) / 16384 + period.toInt) * 16384 := by
    rw [shl14, Int32.toInt_mul, b, k, Int.bmod_eq_of_le (by omega) (by omega)]
  rw [Int32.toInt_sub, Int32.toInt_add, c, two,
    Int.bmod_eq_of_le (n := ((cc.toInt + 2 + late.toInt) / 16384 + period.toInt) * 16384 + 2)
      (by omega) (by omega),
    Int.bmod_eq_of_le (by omega) (by omega)]

theorem sweep_period_i32 : ∀ p : Fin 8,
    (i32u8 (UInt8.ofNat p.val) == 0) = Nat.beq p.val 0
    ∧ (i32u8 (UInt8.ofNat p.val) != 0) = !Nat.beq p.val 0
    ∧ (if (i32u8 (UInt8.ofNat p.val) == 0) = true then (8 : Int32) else i32u8 (UInt8.ofNat p.val)).toInt
      = (((match Nat.beq p.val 0 with | true => 8 | false => p.val) : Nat) : Int) := by
  decide +kernel

/-- The part of `trigger_sweep` after the shadow register is loaded. -/
def sweep_timed (h : Gsr) : Gsr :=
  let period : Int32 := i32u8 ((h.sweep.nr0 >>> (4 : UInt8)) &&& (7 : UInt8))
  let shift : UInt8 := h.sweep.nr0 &&& 7
  if ((period != 0) || (shift != 0)) = true then
    let period := if (period == 0) = true then 8 else period
    let cc : Int32 := i32u16 h.cc
    let late : Int32 := if h.cgb = true then 2 else 0
    let at_ := ((((cc + 2 + late) >>> 14) + period) <<< 14) + 2
    { h with sweep := { h.sweep with cd := at_ - cc } }
  else { h with sweep := { h.sweep with cd := OFF } }

theorem sweep_timed_eq (h : Gsr) : absCore (sweep_timed h) = apu_trigger_timed (absCore h) := by
  obtain ⟨p, hp, np⟩ := sweep_period h.sweep.nr0
  have P := sweep_period_i32 p
  have nr : (absCore h).sweep.nr0 = h.sweep.nr0.toNat := rfl
  have sh : (h.sweep.nr0 &&& 7 != 0) = !Nat.beq (Nat.land h.sweep.nr0.toNat 7) 0 := bit_of _ 7 7 rfl
  unfold sweep_timed apu_trigger_timed apu_sweep_period
  dsimp only
  rw [hp, nr, np, P.2.1, sh]
  have neg : (!Nat.beq p.val 0 || !Nat.beq (Nat.land h.sweep.nr0.toNat 7) 0)
      = !(Nat.beq p.val 0 && Nat.beq (Nat.land h.sweep.nr0.toNat 7) 0) := by
    cases Nat.beq p.val 0 <;> cases Nat.beq (Nat.land h.sweep.nr0.toNat 7) 0 <;> rfl
  rw [neg]
  cases Nat.beq p.val 0 && Nat.beq (Nat.land h.sweep.nr0.toNat 7) 0
  · simp only [Bool.not_false, if_true]
    rw [sweep_cd]
    apply congrArg (apu_sweep_cd (absCore h))
    unfold apu_trigger_time
    dsimp only
    have lt := h.cc.toNat_lt
    have c : (i32u16 h.cc).toInt = h.cc.toNat := toInt_i32u16 _
    have l : (if h.cgb = true then 2 else 0 : Int32).toInt
        = (((match h.cgb with | true => 2 | false => 0) : Nat) : Int) := by
      cases h.cgb <;> rfl
    have lr : (match h.cgb with | true => 2 | false => 0 : Nat) ≤ 2 := by
      cases h.cgb <;> decide
    have pr : (match Nat.beq p.val 0 with | true => 8 | false => p.val : Nat) ≤ 8 := by
      have := p.isLt
      split <;> omega
    have k : (absCore h).clk = h.cc.toNat := rfl
    have g : (absCore h).cgb = h.cgb := rfl
    rw [trigger_time _ _ _ (by omega) (by omega) (by rw [l]; omega) (by rw [l]; omega)
      (by rw [P.2.2]; omega) (by rw [P.2.2]; omega), c, l, P.2.2, intSub_eq, k, g]
    rfl
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [sweep_cd, off_toInt]

theorem trigger_sweep_eq (g : Gsr) : absCore g.trigger_sweep = apu_trigger_sweep (absCore g) := by
  have loaded : absCore { g with sweep := { g.sweep with neg := false, shadow := g.ch1.freq } }
      = apu_trigger_loaded (absCore g) := by
    have c : (absCore g).ch1.period = g.ch1.period.toNat := rfl
    unfold apu_trigger_loaded
    dsimp only
    rw [c, ← square_freq_eq]
    rfl
  have u : g.trigger_sweep =
      (let h := { g with sweep := { g.sweep with neg := false, shadow := g.ch1.freq } }
       if (h.sweep.nr0 &&& 7 != 0) = true then (sweep_timed h).sweep_frequency.1
       else sweep_timed h) := by
    unfold Gsr.trigger_sweep sweep_timed
    rfl
  have keep : ∀ h : Gsr, (sweep_timed h).sweep.nr0 = h.sweep.nr0 := by
    intro h
    unfold sweep_timed
    dsimp only
    split <;> rfl
  have checked : ∀ h : Gsr, absCore (if (h.sweep.nr0 &&& 7 != 0) = true then
        (sweep_timed h).sweep_frequency.1 else sweep_timed h)
      = apu_trigger_checked (apu_trigger_timed (absCore h)) := by
    intro h
    have c : (h.sweep.nr0 &&& 7 != 0)
        = !Nat.beq (Nat.land (absCore (sweep_timed h)).sweep.nr0 7) 0 := by
      have e : (absCore (sweep_timed h)).sweep.nr0 = h.sweep.nr0.toNat := by
        show (sweep_timed h).sweep.nr0.toNat = _
        rw [keep]
      rw [e]; exact bit_of _ 7 7 rfl
    unfold apu_trigger_checked
    dsimp only
    rw [← sweep_timed_eq, c]
    cases Nat.beq (Nat.land (absCore (sweep_timed h)).sweep.nr0 7) 0
    · simp only [Bool.not_false, if_true]
      exact sweep_checked _
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
  unfold apu_trigger_sweep
  dsimp only
  rw [u, ← loaded]
  exact checked _

/-! ## Pulse register writes -/

theorem set_ch1 (g : Gsr) (s : Square) : absCore { g with ch1 := s } = apu_set_ch1 (absCore g) (absSquare s) :=
  rfl
theorem set_ch2 (g : Gsr) (s : Square) : absCore { g with ch2 := s } = apu_set_ch2 (absCore g) (absSquare s) :=
  rfl

theorem trigger_phase_eq (g : Gsr) : g.trigger_phase.toNat = apu_trigger_phase (absCore g) := by
  have a : (absCore g).double_speed = g.double_speed := rfl
  have b : (absCore g).lu_odd = g.lu_odd := rfl
  unfold Gsr.trigger_phase apu_trigger_phase
  dsimp only
  rw [a, b]
  cases g.double_speed && g.lu_odd <;> rfl

theorem nr14_length (g : Gsr) (v : UInt8) :
    absCore { g with ch1 := g.ch1.write_length_nr4 v g.cc } = apu_nr14_length (absCore g) v.toNat := by
  unfold apu_nr14_length absCore
  dsimp only
  rw [square_write_length_eq]

theorem write_nr14_eq (g : Gsr) (v : UInt8) :
    absCore (g.write_nr14 v) = apu_write_nr14 (absCore g) v.toNat := by
  have duty : ∀ h : Gsr, h.cc = g.cc → h.trigger_phase = g.trigger_phase →
      absCore { h with ch1 := { h.ch1.write_duty_nr4 v g.cc g.trigger_phase h.ch1.master with
          nr4 := v &&& 0x7F } } = apu_nr14_duty (absCore h) v.toNat := by
    intro h c o
    have clk : (absCore h).clk = g.cc.toNat := by rw [← c]; rfl
    have m : (absCore h).ch1.master = h.ch1.master := rfl
    have ph : apu_trigger_phase (absCore h) = g.trigger_phase.toNat := by
      rw [← trigger_phase_eq, o]
    have n : (v &&& 0x7F).toNat = Nat.land v.toNat 127 := and8 _ _
    have c' : (absCore h).ch1 = absSquare h.ch1 := rfl
    unfold apu_nr14_duty
    dsimp only
    rw [clk, m, ph, c', ← square_write_duty_eq, ← n, ← c]
    rfl
  -- Over any trigger result: with `trigger` in the statement the kernel recurses without end.
  have env : ∀ (h : Gsr) (r : Envelope × Bool), h.cc = g.cc →
      absEnvelope r.1 = apu_env_trigger (absEnvelope h.ch1.env) g.cc.toNat →
      r.2 = apu_dac_off (absEnvelope h.ch1.env).nr2 →
      absCore { h with ch1 := { h.ch1 with env := r.1, master := !r.2 } }
        = apu_nr14_env (absCore h) := by
    intro h r hc t1 t2
    have clk : (absCore h).clk = g.cc.toNat := by rw [← hc]; rfl
    have e : (absCore h).ch1.env = absEnvelope h.ch1.env := rfl
    unfold apu_nr14_env
    dsimp only
    rw [clk, e, ← t1, ← t2, ← hc]
    rfl
  have c : (v &&& 0x80 != 0) = !Nat.beq (Nat.land v.toNat 128) 0 := bit_of v 0x80 128 rfl
  unfold apu_write_nr14
  dsimp only
  have h1c : ({ g with ch1 := g.ch1.write_length_nr4 v g.cc } : Gsr).cc = g.cc := rfl
  have h1o : ({ g with ch1 := g.ch1.write_length_nr4 v g.cc } : Gsr).trigger_phase = g.trigger_phase := rfl
  rw [← nr14_length, ← duty _ h1c h1o]
  unfold Gsr.write_nr14
  dsimp only
  rw [c]
  cases Nat.beq (Nat.land v.toNat 128) 0
  · simp only [Bool.not_false, if_true]
    refine (trigger_sweep_eq _).trans ?_
    congr 1
    let k : Gsr := { g with ch1 := { (g.ch1.write_length_nr4 v g.cc).write_duty_nr4 v g.cc
        g.trigger_phase (g.ch1.write_length_nr4 v g.cc).master with nr4 := v &&& 0x7F } }
    exact env k (Envelope.trigger k.ch1.env g.cc) (by rfl) (env_trigger_eq _ _).1 (env_trigger_eq _ _).2
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]

theorem write_nr24_eq (g : Gsr) (v : UInt8) :
    absCore (g.write_nr24 v) = apu_write_nr24 (absCore g) v.toNat := by
  have len : absCore { g with ch2 := { g.ch2.write_length_nr4 v g.cc with nr4 := v &&& 0x7F } }
      = apu_nr24_length (absCore g) v.toNat := by
    have n : (v &&& 0x7F).toNat = Nat.land v.toNat 127 := and8 _ _
    have c : (absCore g).ch2 = absSquare g.ch2 := rfl
    have k : (absCore g).clk = g.cc.toNat := rfl
    unfold apu_nr24_length
    dsimp only
    rw [c, k, ← square_write_length_eq, ← n]
    rfl
  have c : (v &&& 0x80 != 0) = !Nat.beq (Nat.land v.toNat 128) 0 := bit_of v 0x80 128 rfl
  have env : ∀ (h : Gsr) (r : Envelope × Bool), h.cc = g.cc →
      absEnvelope r.1 = apu_env_trigger (absEnvelope h.ch2.env) g.cc.toNat →
      r.2 = apu_dac_off (absEnvelope h.ch2.env).nr2 →
      absCore (if (v &&& 0x80 != 0) = true then
        { h with ch2 := { h.ch2 with env := r.1, master := !r.2 } } else h)
        = apu_nr24_env (absCore h) v.toNat := by
    intro h r hc t1 t2
    have clk : (absCore h).clk = g.cc.toNat := by rw [← hc]; rfl
    have e : (absCore h).ch2.env = absEnvelope h.ch2.env := rfl
    unfold apu_nr24_env
    dsimp only
    rw [clk, e, c, ← t1, ← t2, ← hc]
    cases Nat.beq (Nat.land v.toNat 128) 0 <;> rfl
  have duty : ∀ h : Gsr, h.cc = g.cc → h.trigger_phase = g.trigger_phase →
      absCore { h with ch2 := h.ch2.write_duty_nr4 v g.cc g.trigger_phase h.ch2.master }
        = apu_nr24_duty (absCore h) v.toNat := by
    intro h hc o
    have clk : (absCore h).clk = g.cc.toNat := by rw [← hc]; rfl
    have m : (absCore h).ch2.master = h.ch2.master := rfl
    have ph : apu_trigger_phase (absCore h) = g.trigger_phase.toNat := by rw [← trigger_phase_eq, o]
    have c' : (absCore h).ch2 = absSquare h.ch2 := rfl
    unfold apu_nr24_duty
    dsimp only
    rw [clk, m, ph, c', ← square_write_duty_eq, ← hc]
    rfl
  unfold apu_write_nr24
  dsimp only
  rw [← len, ← env ({ g with ch2 := { g.ch2.write_length_nr4 v g.cc with nr4 := v &&& 0x7F } })
    (Envelope.trigger ({ g with ch2 := { g.ch2.write_length_nr4 v g.cc with
        nr4 := v &&& 0x7F } } : Gsr).ch2.env g.cc) (by rfl) (env_trigger_eq _ _).1 (env_trigger_eq _ _).2]
  have u : g.write_nr24 v =
      (let h := { g with ch2 := { g.ch2.write_length_nr4 v g.cc with nr4 := v &&& 0x7F } }
       let k := if (v &&& 0x80 != 0) = true then
          { h with ch2 := { h.ch2 with env := (h.ch2.env.trigger g.cc).1,
                                        master := !(h.ch2.env.trigger g.cc).2 } } else h
       { k with ch2 := k.ch2.write_duty_nr4 v g.cc g.trigger_phase k.ch2.master }) := rfl
  dsimp only at u
  -- The state after the envelope reload is named, so that nothing has to look inside it.
  obtain ⟨k, hk⟩ : ∃ k : Gsr, k = (if (v &&& 0x80 != 0) = true then
      ({ ({ g with ch2 := { g.ch2.write_length_nr4 v g.cc with nr4 := v &&& 0x7F } } : Gsr) with
          ch2 := { ({ g.ch2.write_length_nr4 v g.cc with nr4 := v &&& 0x7F } : Square) with
            env := (({ g.ch2.write_length_nr4 v g.cc with nr4 := v &&& 0x7F } : Square).env.trigger g.cc).1,
            master := !(({ g.ch2.write_length_nr4 v g.cc with nr4 := v &&& 0x7F } : Square).env.trigger g.cc).2 } }
        : Gsr)
      else { g with ch2 := { g.ch2.write_length_nr4 v g.cc with nr4 := v &&& 0x7F } }) := ⟨_, rfl⟩
  have u' : g.write_nr24 v = { k with ch2 := k.ch2.write_duty_nr4 v g.cc g.trigger_phase k.ch2.master } := by
    rw [hk]; exact u
  have same : k.cc = g.cc ∧ k.trigger_phase = g.trigger_phase := by
    have keep : ∀ (e : Envelope) (m : Bool) (h : Gsr),
        ({ h with ch2 := { h.ch2 with env := e, master := m } } : Gsr).cc = h.cc
        ∧ ({ h with ch2 := { h.ch2 with env := e, master := m } } : Gsr).trigger_phase = h.trigger_phase :=
      fun _ _ _ => ⟨rfl, rfl⟩
    rw [hk]
    split
    · exact keep _ _ _
    · exact ⟨rfl, rfl⟩
  rw [u', ← hk]
  exact duty k same.1 same.2

theorem write_square_eq (g : Gsr) (reg : Nat) (v : UInt8) :
    absCore (g.write_square reg v) = apu_write_square (absCore g) reg v.toNat := by
  have c1 : (absCore g).ch1 = absSquare g.ch1 := rfl
  have c2 : (absCore g).ch2 = absSquare g.ch2 := rfl
  have k : (absCore g).clk = g.cc.toNat := rfl
  unfold Gsr.write_square apu_write_square
  dsimp only
  match reg with
  | 0 => exact write_nr10_eq g v
  | 1 =>
    show absCore { g with ch1 := g.ch1.write_nr1 v g.cc } = apu_set_ch1 (absCore g) _
    rw [set_ch1, square_write_nr1_eq, c1, k]
  | 2 =>
    show absCore { g with ch1 := g.ch1.write_nr2 v } = apu_set_ch1 (absCore g) _
    rw [set_ch1, square_write_nr2_eq, c1]
  | 3 =>
    show absCore { g with ch1 := g.ch1.write_nr3 v } = apu_set_ch1 (absCore g) _
    rw [set_ch1, square_write_nr3_eq, c1]
  | 4 => exact write_nr14_eq g v
  | 5 => rfl
  | 6 =>
    show absCore { g with ch2 := g.ch2.write_nr1 v g.cc } = apu_set_ch2 (absCore g) _
    rw [set_ch2, square_write_nr1_eq, c2, k]
  | 7 =>
    show absCore { g with ch2 := g.ch2.write_nr2 v } = apu_set_ch2 (absCore g) _
    rw [set_ch2, square_write_nr2_eq, c2]
  | 8 =>
    show absCore { g with ch2 := g.ch2.write_nr3 v } = apu_set_ch2 (absCore g) _
    rw [set_ch2, square_write_nr3_eq, c2]
  | 9 => exact write_nr24_eq g v
  | n + 10 => rfl

/-! ## Wave register writes -/

theorem copy_reg (g : Gsr) (dst src : Nat) (h : src < 48) :
    absCore { g with regs := g.regs.set! dst g.regs[src]! } = apu_copy_reg (absCore g) dst src := by
  unfold apu_copy_reg
  dsimp only
  rw [reg_abs g src h, set_abs]

theorem corrupt_eq (g : Gsr) : absCore g.corrupt_wave_ram = apu_corrupt (absCore g) := by
  have at_ : (((g.ch3.pos + 1) >>> (1 : UInt8)) &&& (0x0F : UInt8)).toNat = apu_corrupt_at (absCore g) := by
    have a : (1 : UInt8).toNat % 8 = 1 := rfl
    have s : ((g.ch3.pos + 1) >>> (1 : UInt8)).toNat = (g.ch3.pos.toNat + 1) % 256 / 2 := by
      rw [UInt8.toNat_shiftRight, a, Nat.shiftRight_eq_div_pow, UInt8.toNat_add]; rfl
    unfold apu_corrupt_at
    dsimp only
    rw [and8, s]
    rfl
  have lt : apu_corrupt_at (absCore g) < 16 := by
    rw [← at_, UInt8.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  unfold Gsr.corrupt_wave_ram apu_corrupt
  dsimp only
  rw [at_]
  generalize apu_corrupt_at (absCore g) = a at lt ⊢
  have c : (decide (a < 4)) = Nat.blt a 4 := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]
  change _ = (match Nat.blt a 4 with | true => _ | false => _)
  rw [← c]
  by_cases h : a < 4
  · rw [if_pos h, decide_eq_true h]
    exact copy_reg g _ _ (by unfold WAVE_RAM; omega)
  · rw [if_neg h, decide_eq_false h]
    have b : Nat.land a 12 ≤ 12 := Nat.and_le_right
    have e : a &&& 12 = Nat.land a 12 := rfl
    simp only [Id.run, List.forIn_cons, List.forIn_nil, e]
    unfold apu_corrupt_block
    dsimp only
    generalize Nat.land a 12 = block at b ⊢
    have w : WAVE_RAM = 32 := rfl
    simp only [w]
    have step : ∀ (h : Gsr) (k : Nat), k < 4 →
        absCore { h with regs := h.regs.set! (32 + k) h.regs[32 + block + k]! }
          = apu_copy_reg (absCore h) (32 + k) (32 + k + block) := by
      intro h k hk
      rw [copy_reg h _ _ (by omega)]
      have e : 32 + block + k = 32 + k + block := by omega
      rw [e]
    exact (step _ 3 (by omega)).trans (congrArg (fun c => apu_copy_reg c 35 (35 + block))
      ((step _ 2 (by omega)).trans (congrArg (fun c => apu_copy_reg c 34 (34 + block))
        ((step _ 1 (by omega)).trans (congrArg (fun c => apu_copy_reg c 33 (33 + block))
          (step g 0 (by omega)))))))

theorem set_ch3 (g : Gsr) (w : Wave) : absCore { g with ch3 := w } = apu_set_ch3 (absCore g) (absWave w) :=
  rfl

theorem wave_nr4 (w : Wave) (v : UInt8) (clk : UInt16) :
    absWave { (if (w.length.write_nr4 w.nr4 v 0xFF clk).2 = true then
          ({ w with length := (w.length.write_nr4 w.nr4 v 0xFF clk).1 } : Wave).stop
        else { w with length := (w.length.write_nr4 w.nr4 v 0xFF clk).1 }) with nr4 := v &&& 0x7F }
      = apu_wave_nr4 (absWave w) v.toNat clk.toNat := by
  have l := len_write_nr4_eq w.length w.nr4 v 0xFF clk (by decide)
  have m : (0xFF : UInt16).toNat = 255 := rfl
  rw [m] at l
  have le : (absWave w).length = absLength w.length := rfl
  have nr : (absWave w).nr4 = w.nr4.toNat := rfl
  have n : (v &&& 0x7F).toNat = Nat.land v.toNat 127 := and8 _ _
  unfold apu_wave_nr4
  dsimp only
  rw [le, nr, ← l.1, ← l.2, ← n]
  generalize w.length.write_nr4 w.nr4 v 255 clk = r
  obtain ⟨len, expired⟩ := r
  cases expired
  · rfl
  · simp only [if_true]
    unfold Wave.stop apu_wave_stop absWave
    dsimp only
    rw [off_toInt]

theorem write_nr34_eq (g : Gsr) (v : UInt8) :
    absCore (g.write_nr34 v) = apu_write_nr34 (absCore g) v.toNat := by
  have c3 : (absCore g).ch3 = absWave g.ch3 := rfl
  have k : (absCore g).clk = g.cc.toNat := rfl
  have c : (v &&& 0x80 == 0) = Nat.beq (Nat.land v.toNat 128) 0 := zero8 v 0x80
  have on : ∀ h : Gsr, absCore (if ((v &&& 0x80 == 0) || !h.ch3.dac) = true then h else
        let h := if (!h.cgb && (h.ch3.cd == 1)) = true then h.corrupt_wave_ram else h
        { h with ch3 := { h.ch3 with master := true, pos := 0, cd := h.ch3.period + 3 } })
      = apu_write_nr34_on (absCore h) v.toNat := by
    intro h
    have d : (absCore h).ch3.dac = h.ch3.dac := rfl
    have cg : (absCore h).cgb = h.cgb := rfl
    have cd : intEqb (absCore h).ch3.cd (Int.ofNat 1) = (h.ch3.cd == 1) := by
      show intEqb h.ch3.cd.toInt (Int.ofNat 1) = _
      have one : (1 : Int32).toInt = Int.ofNat 1 := by decide
      rw [intEqb_eq, ← one]
      by_cases e : h.ch3.cd = 1
      · rw [e]
        exact (decide_eq_true rfl).trans (decide_eq_true rfl).symm
      · exact (decide_eq_false (fun x => e (Int32.toInt_inj.mp x))).trans (decide_eq_false e).symm
    have start : ∀ j : Gsr, absCore
        { j with ch3 := { j.ch3 with master := true, pos := 0, cd := j.ch3.period + 3 } }
          = apu_wave_start (absCore j) v.toNat := by
      intro j
      have p : apu_wave_period (absCore j).ch3 = j.ch3.period.toInt := (wave_period_eq j.ch3).symm
      have three : Int.ofNat 3 = (3 : Int32).toInt := by decide
      unfold apu_wave_start
      dsimp only
      rw [p, intAdd_eq, three, wrap32_add]
      rfl
    unfold apu_write_nr34_on apu_wave_trigger
    dsimp only
    rw [d, cg, cd, ← c]
    cases (v &&& 0x80 == 0) || !h.ch3.dac
    · simp only [Bool.false_eq_true, if_false]
      rw [start]
      congr 1
      cases !h.cgb && (h.ch3.cd == 1)
      · rfl
      · simp only [if_true]
        exact corrupt_eq h
    · rfl
  unfold apu_write_nr34
  dsimp only
  rw [c3, k, ← wave_nr4, ← set_ch3, ← on]
  rfl

theorem write_wave_eq (g : Gsr) (reg : Nat) (v : UInt8) :
    absCore (g.write_wave reg v) = apu_write_wave (absCore g) reg v.toNat := by
  have c3 : (absCore g).ch3 = absWave g.ch3 := rfl
  have k : (absCore g).clk = g.cc.toNat := rfl
  unfold Gsr.write_wave apu_write_wave
  dsimp only
  match reg with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | 10 =>
    show absCore { g with ch3 := if (!(v &&& 0x80 != 0)) = true then
        ({ g.ch3 with dac := v &&& 0x80 != 0 } : Wave).stop
          else { g.ch3 with dac := v &&& 0x80 != 0 } } = apu_set_ch3 (absCore g) (apu_wave_dac _ _)
    have c : (v &&& 0x80 != 0) = !Nat.beq (Nat.land v.toNat 128) 0 := bit_of v 0x80 128 rfl
    rw [set_ch3]
    congr 1
    unfold apu_wave_dac
    dsimp only
    rw [c, c3]
    cases Nat.beq (Nat.land v.toNat 128) 0
    · rfl
    · simp only [Bool.not_true, Bool.not_false, if_true]
      exact wave_stop_eq _
  | 11 =>
    show absCore { g with ch3 := { g.ch3 with
        length := g.ch3.length.write_nr1 v 0xFF g.ch3.nr4 g.cc } } = apu_set_ch3 (absCore g) _
    have l := len_write_nr1_eq g.ch3.length v 0xFF g.ch3.nr4 g.cc (by decide)
    have m : (0xFF : UInt16).toNat = 255 := rfl
    have nr : (absCore g).ch3.nr4 = g.ch3.nr4.toNat := rfl
    rw [set_ch3, nr, k, ← m, ← l]
    rfl
  | 12 =>
    show absCore { g with ch3 := { g.ch3 with
        shift := if (((v >>> (5 : UInt8)) &&& (3 : UInt8)) == 0) = true then 4
          else ((v >>> (5 : UInt8)) &&& (3 : UInt8)) - 1 } } = apu_set_ch3 (absCore g) _
    have code : ((v >>> (5 : UInt8)) &&& (3 : UInt8)).toNat = Nat.land (v.toNat / 32) 3 := by
      have a : (5 : UInt8).toNat % 8 = 5 := rfl
      rw [and8, UInt8.toNat_shiftRight, a, Nat.shiftRight_eq_div_pow]
      rfl
    have sh : ∀ x : UInt8, (if (x == 0) = true then 4 else x - 1 : UInt8).toNat = apu_wave_shift x.toNat := by
      intro x
      have z : (x == 0) = Nat.beq x.toNat 0 := Ratboy.beq8 x 0
      unfold apu_wave_shift
      dsimp only
      rw [z]
      cases h : Nat.beq x.toNat 0
      · simp only [Bool.false_eq_true, if_false]
        have nz : x.toNat ≠ 0 := by intro c; rw [c] at h; exact Bool.noConfusion h
        have one : (1 : UInt8).toNat = 1 := rfl
        have := x.toNat_lt
        rw [UInt8.toNat_sub, one]; omega
      · rfl
    rw [set_ch3, ← code, ← sh, c3]
    rfl
  | 13 => rfl
  | 14 => exact write_nr34_eq g v
  | n + 15 => rfl

/-! ## Noise register writes -/

theorem set_ch4 (g : Gsr) (n : Noise) : absCore { g with ch4 := n } = apu_set_ch4 (absCore g) (absNoise n) :=
  rfl

theorem noise_nr4 (n : Noise) (v : UInt8) (clk : UInt16) :
    absNoise { (if (n.length.write_nr4 n.nr4 v 0x3F clk).2 = true then
          ({ n with length := (n.length.write_nr4 n.nr4 v 0x3F clk).1 } : Noise).stop
        else { n with length := (n.length.write_nr4 n.nr4 v 0x3F clk).1 }) with nr4 := v &&& 0x7F }
      = apu_noise_nr4 (absNoise n) v.toNat clk.toNat := by
  have l := len_write_nr4_eq n.length n.nr4 v 0x3F clk (by decide)
  have m : (0x3F : UInt16).toNat = 63 := rfl
  rw [m] at l
  have le : (absNoise n).length = absLength n.length := rfl
  have nr : (absNoise n).nr4 = n.nr4.toNat := rfl
  have b : (v &&& 0x7F).toNat = Nat.land v.toNat 127 := and8 _ _
  unfold apu_noise_nr4
  dsimp only
  rw [le, nr, ← l.1, ← l.2, ← b]
  generalize n.length.write_nr4 n.nr4 v 63 clk = r
  obtain ⟨len, expired⟩ := r
  cases expired <;> rfl

theorem noise_trigger (n : Noise) (clk : UInt16) :
    absNoise (let m := { n with env := (n.env.trigger clk).1, master := !(n.env.trigger clk).2 }
        (if m.master = true then { m with reg := 0x7FFF, cd := prescale m.nr3 + 4 } else m).quieten)
      = apu_noise_trigger (absNoise n) clk.toNat := by
  have t := env_trigger_eq n.env clk
  have en : apu_noise_enveloped (absNoise n) clk.toNat
      = absNoise { n with env := (n.env.trigger clk).1, master := !(n.env.trigger clk).2 } := by
    have e : (absNoise n).env = absEnvelope n.env := rfl
    unfold apu_noise_enveloped
    dsimp only
    rw [e, ← t.1, ← t.2]
    rfl
  have restart : ∀ m : Noise, apu_noise_restart (absNoise m)
      = absNoise (if m.master = true then { m with reg := 0x7FFF, cd := prescale m.nr3 + 4 } else m) := by
    intro m
    have ms : (absNoise m).master = m.master := rfl
    have four : Int.ofNat 4 = (4 : Int32).toInt := by decide
    have p : apu_noise_prescale (absNoise m).nr3 = (prescale m.nr3).toInt := (noise_prescale_eq _).symm
    unfold apu_noise_restart
    dsimp only
    rw [ms, p, intAdd_eq, four, wrap32_add]
    cases m.master <;> rfl
  unfold apu_noise_trigger
  dsimp only
  rw [en, restart, ← noise_quieten_eq]

theorem write_nr44_eq (g : Gsr) (v : UInt8) :
    absCore (g.write_nr44 v) = apu_write_nr44 (absCore g) v.toNat := by
  have c4 : (absCore g).ch4 = absNoise g.ch4 := rfl
  have k : (absCore g).clk = g.cc.toNat := rfl
  have c : (v &&& 0x80 == 0) = Nat.beq (Nat.land v.toNat 128) 0 := zero8 v 0x80
  have u : g.write_nr44 v =
      (let m := { (if (g.ch4.length.write_nr4 g.ch4.nr4 v 0x3F g.cc).2 = true then
          ({ g.ch4 with length := (g.ch4.length.write_nr4 g.ch4.nr4 v 0x3F g.cc).1 } : Noise).stop
        else { g.ch4 with length := (g.ch4.length.write_nr4 g.ch4.nr4 v 0x3F g.cc).1 }) with
          nr4 := v &&& 0x7F }
       if (v &&& 0x80 == 0) = true then { g with ch4 := m }
       else
         { g with ch4 :=
            (let j := { m with env := (m.env.trigger g.cc).1, master := !(m.env.trigger g.cc).2 }
             (if j.master = true then { j with reg := 0x7FFF, cd := prescale j.nr3 + 4 } else j).quieten) }) := rfl
  unfold apu_write_nr44
  dsimp only
  rw [u, c4, k, ← noise_nr4]
  dsimp only
  rw [c]
  cases Nat.beq (Nat.land v.toNat 128) 0
  · simp only [Bool.false_eq_true, if_false]
    rw [← noise_trigger]
    rfl
  · simp only [if_true]
    rw [set_ch4]

theorem write_noise_eq (g : Gsr) (reg : Nat) (v : UInt8) :
    absCore (g.write_noise reg v) = apu_write_noise (absCore g) reg v.toNat := by
  have c4 : (absCore g).ch4 = absNoise g.ch4 := rfl
  have k : (absCore g).clk = g.cc.toNat := rfl
  unfold Gsr.write_noise apu_write_noise
  dsimp only
  match reg with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
  | 16 =>
    show absCore { g with ch4 := { g.ch4 with
        length := g.ch4.length.write_nr1 v 0x3F g.ch4.nr4 g.cc } } = apu_set_ch4 (absCore g) _
    have l := len_write_nr1_eq g.ch4.length v 0x3F g.ch4.nr4 g.cc (by decide)
    have m : (0x3F : UInt16).toNat = 63 := rfl
    have nr : (absCore g).ch4.nr4 = g.ch4.nr4.toNat := rfl
    rw [set_ch4, nr, k, ← m, ← l]
    rfl
  | 17 =>
    show absCore { g with ch4 := if (g.ch4.env.write_nr2 v).2 = true then
        ({ g.ch4 with env := (g.ch4.env.write_nr2 v).1 } : Noise).stop
      else ({ g.ch4 with env := (g.ch4.env.write_nr2 v).1 } : Noise).quieten }
        = apu_set_ch4 (absCore g) (apu_noise_nr2 _ _)
    rw [set_ch4]
    congr 1
    have w := env_write_nr2_eq g.ch4.env v
    have e : (absCore g).ch4.env = absEnvelope g.ch4.env := rfl
    unfold apu_noise_nr2
    dsimp only
    rw [e, ← w.1, ← w.2, c4]
    generalize g.ch4.env.write_nr2 v = r
    obtain ⟨env, off⟩ := r
    cases off
    · exact noise_quieten_eq _
    · rfl
  | 18 =>
    show absCore { g with ch4 :=
        if (!tap g.ch4.counter g.ch4.nr3 && tap g.ch4.counter v && (g.ch4.master || g.ch4.live)) = true
        then ({ g.ch4 with nr3 := v } : Noise).shift else { g.ch4 with nr3 := v } }
      = apu_set_ch4 (absCore g) (apu_noise_nr3 (absCore g).ch4 v.toNat)
    rw [set_ch4]
    congr 1
    have t : tap g.ch4.counter g.ch4.nr3
        = apu_noise_tap (absCore g).ch4.counter (absCore g).ch4.nr3 := tap_eq _ _
    have n : ({ (absCore g).ch4 with nr3 := v.toNat } : ApuNoise) = absNoise { g.ch4 with nr3 := v } := rfl
    unfold apu_noise_nr3
    dsimp only
    rw [← t, n, ← noise_clocked_eq]
  | 19 => exact write_nr44_eq g v
  | n + 20 => rfl

/-! ## The CPU's writes and NR52 -/

theorem write_on_eq (g : Gsr) (reg : Nat) (v : UInt8) :
    absCore (g.write_on reg v) = apu_write_on (absCore g) reg v.toNat := by
  have lt : ∀ n : Nat, (decide (reg < n)) = Nat.blt reg n := by
    intro n
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]
  have ch : absCore (if reg < 0x0A then g.write_square reg v
        else if reg < 0x0F then g.write_wave reg v else g.write_noise reg v)
      = apu_write_channel (absCore g) reg v.toNat := by
    unfold apu_write_channel
    dsimp only
    rw [← lt 10, ← lt 15]
    by_cases a : reg < 10
    · rw [if_pos a, decide_eq_true a]
      exact write_square_eq g reg v
    · rw [if_neg a, decide_eq_false a]
      by_cases b : reg < 15
      · rw [if_pos b, decide_eq_true b]
        exact write_wave_eq g reg v
      · rw [if_neg b, decide_eq_false b]
        exact write_noise_eq g reg v
  unfold Gsr.write_on apu_write_on
  dsimp only
  rw [← ch, set_abs]

theorem write_off_eq (g : Gsr) (reg : Nat) (v : UInt8) :
    absCore (g.write_off reg v) = apu_write_off (absCore g) reg v.toNat := by
  have c : (absCore g).cgb = g.cgb := rfl
  unfold Gsr.write_off apu_write_off
  dsimp only
  rw [c]
  cases g.cgb
  · simp only [Bool.false_eq_true, if_false]
    have m : (v &&& 0x3F).toNat = Nat.land v.toNat 63 := and8 _ _
    have len : ∀ r : Nat, absCore { g.write_square r (v &&& 0x3F) with
          regs := (g.write_square r (v &&& 0x3F)).regs.set! r (v &&& 0x3F) }
        = apu_set_reg (apu_write_square (absCore g) r (Nat.land v.toNat 63)) r (Nat.land v.toNat 63) := by
      intro r
      rw [← m, ← write_square_eq, set_abs]
    match reg with
    | 0 => rfl
    | 1 => exact len 1
    | 2 | 3 | 4 | 5 => rfl
    | 6 => exact len 6
    | 7 | 8 | 9 | 10 => rfl
    | 11 => exact write_wave_eq g 11 v
    | 12 | 13 | 14 | 15 => rfl
    | 16 => exact write_noise_eq g 16 v
    | n + 17 => rfl
  · rfl

theorem write_zeros_eq (g : Gsr) : absCore (g.write_zeros 0 NR52) = apu_write_zeros (absCore g) := by
  have z : (0 : UInt8).toNat = 0 := rfl
  have w : ∀ (h : Gsr) (r : Nat), absCore (h.write_on r 0) = apu_write_on (absCore h) r 0 := by
    intro h r
    rw [write_on_eq, z]
  have e : g.write_zeros 0 NR52
      = ((((((((((((((((((((((g.write_on 0 0).write_on 1 0).write_on 2 0).write_on 3 0).write_on 4 0
        ).write_on 5 0).write_on 6 0).write_on 7 0).write_on 8 0).write_on 9 0).write_on 10 0
        ).write_on 11 0).write_on 12 0).write_on 13 0).write_on 14 0).write_on 15 0).write_on 16 0
        ).write_on 17 0).write_on 18 0).write_on 19 0).write_on 20 0).write_on 21 0) := rfl
  unfold apu_write_zeros apu_zeros_3 apu_zeros_2 apu_zeros_1 apu_zeros_0
  dsimp only
  rw [e]
  simp only [w]

theorem power_off_eq (g : Gsr) : absCore g.power_off = apu_power_off (absCore g) := by
  have z := write_zeros_eq g
  have c : (g.write_zeros 0 NR52).cgb = g.cgb := Gsr.write_zeros_cgb NR52 g 0 (by decide)
  have cg : (absCore g).cgb = g.cgb := rfl
  have r : ∀ l : Length, apu_len_running (absLength l) (absCore g).clk = (l.remaining g.cc).toNat :=
    fun l => (remaining_eq l g.cc).symm
  have l1 : (absCore g).ch1.length = absLength g.ch1.length := rfl
  have l2 : (absCore g).ch2.length = absLength g.ch2.length := rfl
  have l3 : (absCore g).ch3.length = absLength g.ch3.length := rfl
  have l4 : (absCore g).ch4.length = absLength g.ch4.length := rfl
  unfold Gsr.power_off apu_power_off apu_keep_lengths apu_kept apu_zero_lengths apu_no_count
  dsimp only
  rw [cg, ← z, l1, l2, l3, l4, r, r, r, r]
  generalize g.ch1.length.remaining g.cc = a
  generalize g.ch2.length.remaining g.cc = b
  generalize g.ch3.length.remaining g.cc = d
  generalize g.ch4.length.remaining g.cc = e
  generalize g.write_zeros 0 NR52 = y at c ⊢
  obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := y
  dsimp only at c
  subst c
  cases g.cgb <;> rfl

theorem reset_eq (g : Gsr) : absCore g.reset = apu_reset (absCore g) := by
  have late : (if (g.double_speed && g.lu_odd) = true then 1 else 0 : UInt16).toNat
      = apu_late (absCore g) := by
    have a : (absCore g).double_speed = g.double_speed := rfl
    have b : (absCore g).lu_odd = g.lu_odd := rfl
    unfold apu_late
    dsimp only
    rw [a, b]
    cases g.double_speed && g.lu_odd <;> rfl
  have slow : (if g.double_speed = true then 0 else 1 : UInt16).toNat
      = (match g.double_speed with | true => 0 | false => 1) := by
    cases g.double_speed <;> rfl
  have at_ : (g.cc + (if (g.double_speed && g.lu_odd) = true then 1 else 0)).toNat
      = (g.cc.toNat + apu_late (absCore g)) % 65536 := by
    rw [UInt16.toNat_add, late]
  have cc : ∀ x : UInt16, ((x &&& 0xFFF) + 2 * (~~~(x + (1 + (if g.double_speed = true then 0 else 1)))
        &&& 0x800)).toNat = apu_reset_cc (absCore g) x.toNat := by
    intro x
    have ds : (absCore g).double_speed = g.double_speed := rfl
    have inner : (x + (1 + (if g.double_speed = true then 0 else 1) : UInt16)).toNat
        = (x.toNat + 1 + (match g.double_speed with | true => 0 | false => 1)) % 65536 := by
      have one : (1 : UInt16).toNat = 1 := rfl
      rw [UInt16.toNat_add, UInt16.toNat_add, one, slow]
      have := x.toNat_lt
      cases g.double_speed
      · show (x.toNat + (1 + 1) % 65536) % 65536 = (x.toNat + 1 + 1) % 65536
        omega
      · show (x.toNat + (1 + 0) % 65536) % 65536 = (x.toNat + 1 + 0) % 65536
        omega
    have inv : ∀ y : UInt16, (~~~y).toNat = 65535 - y.toNat := Ratboy.Timer.not16
    have low : (x &&& 0xFFF).toNat = Nat.land x.toNat 4095 := and16 _ _
    have hl : Nat.land x.toNat 4095 ≤ 4095 := Nat.and_le_right
    have hm : ∀ n, Nat.land n 2048 ≤ 2048 := fun n => Nat.and_le_right
    have two : (2 : UInt16).toNat = 2 := rfl
    have h800 : (0x800 : UInt16).toNat = 2048 := rfl
    have mid : (~~~(x + (1 + (if g.double_speed = true then 0 else 1) : UInt16)) &&& 0x800).toNat
        = Nat.land (65535 - (x.toNat + 1 + (match g.double_speed with | true => 0 | false => 1)) % 65536) 2048 := by
      rw [and16, inv, inner, h800]
    unfold apu_reset_cc
    dsimp only
    rw [ds, UInt16.toNat_add, UInt16.toNat_mul, two, mid, low]
    cases g.double_speed <;> dsimp only
    · have := hm (65535 - (x.toNat + 1 + 1) % 65536)
      show _ = (Nat.land x.toNat 4095 + 2 * Nat.land (65535 - (x.toNat + 1 + 1) % 65536) 2048) % 65536
      omega
    · have := hm (65535 - (x.toNat + 1 + 0) % 65536)
      show _ = (Nat.land x.toNat 4095 + 2 * Nat.land (65535 - (x.toNat + 1 + 0) % 65536) 2048) % 65536
      omega
  have clk : (absCore g).clk = g.cc.toNat := rfl
  have ds : (absCore g).double_speed = g.double_speed := rfl
  unfold Gsr.reset apu_reset
  dsimp only
  rw [clk, ds, ← at_, ← cc]
  have c1 : (absCore g).ch1 = absSquare g.ch1 := rfl
  have c2 : (absCore g).ch2 = absSquare g.ch2 := rfl
  have c4 : (absCore g).ch4 = absNoise g.ch4 := rfl
  have o : apu_off = OFF.toInt := off_toInt
  rw [c1, c2, c4, ← square_reset_eq, ← square_reset_eq, ← noise_reset_eq, o]
  rfl

theorem write_power_eq (g : Gsr) (on : Bool) :
    absCore (g.write_power on) = apu_write_power (absCore g) on := by
  have e : (absCore g).enabled = g.enabled := rfl
  unfold Gsr.write_power
  cases on
  · show _ = (match (absCore g).enabled with
      | true => apu_powered (apu_power_off (absCore g)) false | false => absCore g)
    rw [e]
    cases h : g.enabled
    · rfl
    · show absCore { g.power_off with enabled := false } = _
      rw [← power_off_eq]
      rfl
  · show _ = (match (absCore g).enabled with
      | true => absCore g | false => apu_powered (apu_reset (absCore g)) true)
    rw [e]
    cases h : g.enabled
    · show absCore { g.reset with enabled := true } = _
      rw [← reset_eq]
      rfl
    · rfl

theorem wave_at_eq (g : Gsr) (offset : Nat) : g.wave_ram_index offset = apu_wave_at (absCore g) offset := by
  have m : (absCore g).ch3.master = g.ch3.master := rfl
  have c : (absCore g).cgb = g.cgb := rfl
  have ag : (absCore g).agb = g.agb := rfl
  have j : (absCore g).ch3.just_read = g.ch3.just_read := rfl
  have p : (absCore g).ch3.pos = g.ch3.pos.toNat := rfl
  have half : ((g.ch3.pos >>> (1 : UInt8)) &&& (0x0F : UInt8)).toNat = Nat.land (g.ch3.pos.toNat / 2) 15 := by
    have a : (1 : UInt8).toNat % 8 = 1 := rfl
    rw [and8, UInt8.toNat_shiftRight, a, Nat.shiftRight_eq_div_pow]
    rfl
  have off : offset &&& 0x0F = Nat.land offset 15 := rfl
  unfold Gsr.wave_ram_index apu_wave_at
  dsimp only
  rw [m, c, ag, j, p, half, off]
  cases g.ch3.master <;> cases g.agb <;> cases g.cgb <;> cases g.ch3.just_read <;> rfl

theorem write_eq (g : Gsr) (addr : UInt16) (v : UInt8) :
    absCore (g.write addr v) = apu_write (absCore g) addr.toNat v.toNat := by
  have range : ((decide (addr < 0xFF10) || decide (addr > 0xFF3F)) : Bool)
      = (Nat.blt addr.toNat 65296 || Nat.blt 65343 addr.toNat) := by
    have a : decide (addr < 0xFF10) = Nat.blt addr.toNat 65296 := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]; exact UInt16.lt_iff_toNat_lt
    have b : decide (addr > 0xFF3F) = Nat.blt 65343 addr.toNat := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]; exact UInt16.lt_iff_toNat_lt
    rw [a, b]
  unfold Gsr.write apu_write
  dsimp only
  rw [range]
  cases h : Nat.blt addr.toNat 65296 || Nat.blt 65343 addr.toNat
  case true => rfl
  simp only [Bool.false_eq_true, if_false]
  rw [Bool.or_eq_false_iff] at h
  have lo : 65296 ≤ addr.toNat := by
    have := h.1
    rw [Bool.eq_false_iff, Ne, Nat.blt_eq] at this
    omega
  have reg : (addr - 0xFF10).toNat = addr.toNat - 65296 := by
    have a : (0xFF10 : UInt16).toNat = 65296 := rfl
    have := addr.toNat_lt
    rw [UInt16.toNat_sub, a]; omega
  rw [← reg]
  generalize (addr - 0xFF10).toNat = r
  unfold apu_write_register
  dsimp only
  have le : decide (r ≥ WAVE_RAM) = Nat.ble 32 r := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]; exact Iff.rfl
  rw [← le]
  by_cases a : r ≥ WAVE_RAM
  · rw [if_pos a, decide_eq_true a]
    show _ = apu_write_wave_at (absCore g) (apu_wave_at (absCore g) (r - 32)) v.toNat
    have w : r - WAVE_RAM = r - 32 := rfl
    rw [w, ← wave_at_eq]
    generalize g.wave_ram_index (r - 32) = x
    cases x with
    | none => rfl
    | some at_ => exact (set_abs g at_ v).symm
  · rw [if_neg a, decide_eq_false a]
    dsimp only
    have n52 : (r == NR52) = Nat.beq r 22 := by
      rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq]; exact Iff.rfl
    have e : (absCore g).enabled = g.enabled := rfl
    have on : (v &&& 0x80 != 0) = !Nat.beq (Nat.land v.toNat 128) 0 := bit_of v 0x80 128 rfl
    rw [n52, e]
    cases Nat.beq r 22
    · simp only [Bool.false_eq_true, if_false]
      cases g.enabled
      · exact write_off_eq g r v
      · exact write_on_eq g r v
    · simp only [if_true]
      rw [on]
      exact write_power_eq g _

/-! ## The clock: DIV resets and speed switches -/

theorem shifted_eq (cd delta : Int32) : (shifted cd delta).toInt = apu_shifted cd.toInt delta.toInt := by
  unfold shifted apu_shifted
  dsimp only
  rw [eqb_off, intSub_eq, wrap32_sub]
  cases cd == OFF
  · rfl
  · show OFF.toInt = apu_off
    rw [off_toInt]

theorem move_clock_eq (g : Gsr) (delta : Int32) :
    absCore (g.move_clock delta) = apu_move_clock (absCore g) delta.toInt := by
  have cc : ((g.cc + delta.toInt16.toUInt16) &&& 0x7FFF).toNat
      = Nat.land ((g.cc.toNat + intModulo delta.toInt 65536) % 65536) 32767 := by
    rw [and16, UInt16.toNat_add, trunc16]
    rfl
  unfold Gsr.move_clock apu_move_clock apu_move_square absCore absSquare absEnvelope absLength absWave
    absNoise absSweep
  dsimp only
  simp only [shifted_eq, cc, absLength, absEnvelope]

theorem div_reset_eq (g : Gsr) : absCore g.div_reset = apu_div_reset (absCore g) := by
  have c := g.cc.toNat_lt
  have late : (if (g.double_speed && g.lu_odd) = true then 1 else 0 : UInt32).toNat
      = apu_late (absCore g) := by
    have a : (absCore g).double_speed = g.double_speed := rfl
    have b : (absCore g).lu_odd = g.lu_odd := rfl
    unfold apu_late
    dsimp only
    rw [a, b]
    cases g.double_speed && g.lu_odd <;> rfl
  have l1 : apu_late (absCore g) ≤ 1 := by
    rw [← late]; split <;> decide
  have k : (absCore g).clk = g.cc.toNat := rfl
  have off : (if (g.double_speed && g.lu_odd) = true then 1 else 0 : UInt32).toInt32.toInt
      = apu_late (absCore g) := by
    rw [← late]; split <;> rfl
  have at_ : (g.cc.toUInt32 + (if (g.double_speed && g.lu_odd) = true then 1 else 0)).toNat
      = g.cc.toNat + apu_late (absCore g) := by
    rw [UInt32.toNat_add, UInt16.toNat_toUInt32, late]
    omega
  have new : ∀ x : UInt32, x.toNat ≤ 65536 → ∀ o : Int32, 0 ≤ o.toInt → o.toInt ≤ 1 →
      (((x &&& 0xFFFFF000) + 2 * (x &&& 0x800)).toInt32 - o).toInt
        = (((Nat.land x.toNat 4294963200 + 2 * Nat.land x.toNat 2048 : Nat)) : Int) - o.toInt := by
    intro x hx o o0 o1
    have a : (x &&& 0xFFFFF000).toNat = Nat.land x.toNat 4294963200 := by
      rw [UInt32.toNat_and]; rfl
    have b : (x &&& 0x800).toNat = Nat.land x.toNat 2048 := by
      rw [UInt32.toNat_and]; rfl
    have ha : Nat.land x.toNat 4294963200 ≤ 65536 := Nat.le_trans Nat.and_le_left hx
    have hb : Nat.land x.toNat 2048 ≤ 2048 := Nat.and_le_right
    have two : (2 : UInt32).toNat = 2 := rfl
    have s : ((x &&& 0xFFFFF000) + 2 * (x &&& 0x800)).toNat
        = Nat.land x.toNat 4294963200 + 2 * Nat.land x.toNat 2048 := by
      rw [UInt32.toNat_add, UInt32.toNat_mul, two, a, b]
      omega
    have i : ((x &&& 0xFFFFF000) + 2 * (x &&& 0x800)).toInt32.toInt
        = (((Nat.land x.toNat 4294963200 + 2 * Nat.land x.toNat 2048 : Nat)) : Int) := by
      generalize (x &&& 0xFFFFF000) + 2 * (x &&& 0x800) = y at s ⊢
      have e : y.toInt32.toInt = y.toBitVec.toInt := rfl
      have v : y.toBitVec.toNat = y.toNat := rfl
      rw [e, BitVec.toInt_eq_toNat_cond, v, s, if_pos (by omega)]
    rw [Int32.toInt_sub, i]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold Gsr.div_reset apu_div_reset apu_div_target
  dsimp only
  rw [move_clock_eq]
  congr 1
  have lt : (g.cc.toUInt32 + (if (g.double_speed && g.lu_odd) = true then 1 else 0)).toNat ≤ 65536 := by
    rw [at_]; omega
  have n := new _ lt _ (by rw [off]; omega) (by rw [off]; omega)
  have ci : (i32u16 g.cc).toInt = g.cc.toNat := toInt_i32u16 _
  have hb : Nat.land (g.cc.toNat + apu_late (absCore g)) 2048 ≤ 2048 := Nat.and_le_right
  have ha : Nat.land (g.cc.toNat + apu_late (absCore g)) 4294963200 ≤ 65536 :=
    Nat.le_trans Nat.and_le_left (by omega)
  rw [at_] at n
  rw [Int32.toInt_sub, n, ci, off, intSub_eq, intSub_eq, k]
  show _ = ((Nat.land (g.cc.toNat + apu_late (absCore g)) 4294963200
      + 2 * Nat.land (g.cc.toNat + apu_late (absCore g)) 2048 : Nat) : Int)
    - (apu_late (absCore g) : Int) - (g.cc.toNat : Int)
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem give_back_table : ∀ n : Fin 4096, ∀ o : Bool,
    (-((i32u16 (UInt16.ofNat n.val)) / 2) - (if o = true then 1 else 0 : Int32)).toInt
      = -(((n.val / 2 : Nat)) : Int) - (((match o with | true => 1 | false => 0 : Nat)) : Int) := by
  decide +kernel

theorem set_double_speed_eq (g : Gsr) (ds : Bool) :
    absCore (g.set_double_speed ds) = apu_set_double_speed (absCore g) ds := by
  have d : (absCore g).double_speed = g.double_speed := rfl
  have four : absCore g.step.step.step.step = apu_four_steps (absCore g) := by
    unfold apu_four_steps
    dsimp only
    rw [step_eq, step_eq, step_eq, step_eq]
  -- The states after the steps are kept opaque: unfolding them is very slow.
  have doubled : ∀ s : Gsr, absCore s = apu_four_steps (absCore g) →
      absCore { (({ s with skip := 2 } : Gsr).move_clock
          (-((i32u16 (s.cc &&& 0xFFF)) / 2) - (if s.lu_odd = true then 1 else 0)))
          with double_speed := true }
        = apu_doubled (absCore g) := by
    intro s hs
    have sk : absCore { s with skip := 2 } = apu_skipping (apu_four_steps (absCore g)) := by
      unfold apu_skipping
      dsimp only
      rw [← hs]
      rfl
    have gb : ∀ h : Gsr, absCore (h.move_clock (-((i32u16 (h.cc &&& 0xFFF)) / 2)
          - (if h.lu_odd = true then 1 else 0))) = apu_give_back (absCore h) := by
      intro h
      have low : (h.cc &&& 0xFFF).toNat = Nat.land h.cc.toNat 4095 := and16 _ _
      have lt : (h.cc &&& 0xFFF).toNat < 4096 := by
        rw [UInt16.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have t := give_back_table ⟨(h.cc &&& 0xFFF).toNat, lt⟩ h.lu_odd
      dsimp only at t
      rw [UInt16.ofNat_toNat] at t
      unfold apu_give_back
      dsimp only
      rw [move_clock_eq, t, low]
      have k : (absCore h).clk = h.cc.toNat := rfl
      have o : (absCore h).lu_odd = h.lu_odd := rfl
      rw [k, o, intSub_eq, intNeg_eq]
      rfl
    unfold apu_doubled
    dsimp only
    rw [← sk]
    exact congrArg (fun c => { c with double_speed := true }) (gb { s with skip := 2 })
  have halved : ∀ s : Gsr, absCore s = apu_odd_step (absCore g) →
      absCore { s with lu_odd := !s.lu_odd, double_speed := false } = apu_halved (absCore g) := by
    intro s hs
    unfold apu_halved
    dsimp only
    rw [← hs]
    rfl
  have odd : absCore (if g.lu_odd = true then g.step else g) = apu_odd_step (absCore g) := by
    have o : (absCore g).lu_odd = g.lu_odd := rfl
    unfold apu_odd_step
    dsimp only
    rw [o]
    cases g.lu_odd
    · rfl
    · simp only [if_true]; exact step_eq g
  unfold Gsr.set_double_speed apu_set_double_speed
  dsimp only
  cases ds
  · show _ = (match (absCore g).double_speed with | true => apu_halved (absCore g) | false => absCore g)
    rw [d]
    cases h : g.double_speed
    · rfl
    · exact halved _ odd
  · show _ = (match (absCore g).double_speed with | true => absCore g | false => apu_doubled (absCore g))
    rw [d]
    cases h : g.double_speed
    · exact doubled _ four
    · rfl

/-! ## Reads, levels, construction -/

theorem channel_on_eq (g : Gsr) (i : Nat) : g.channel_on i = apu_channel_on (absCore g) i := by
  match i with
  | 0 | 1 | 2 => rfl
  | n + 3 => rfl

theorem read_nr52_eq (g : Gsr) : g.read_nr52.toNat = apu_read_nr52 (absCore g) := by
  have e : (absCore g).enabled = g.enabled := rfl
  unfold Gsr.read_nr52 apu_read_nr52 apu_status apu_status_bit
  dsimp only
  rw [e, ← channel_on_eq, ← channel_on_eq, ← channel_on_eq, ← channel_on_eq]
  generalize g.channel_on 0 = a
  generalize g.channel_on 1 = b
  generalize g.channel_on 2 = c
  generalize g.channel_on 3 = d
  cases g.enabled <;> cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem mask_table : ∀ i : Fin 32, READ_MASK[i.val]!.toNat = apu_byte (listGetElem? apu_read_mask i.val) := by
  decide +kernel

theorem read_eq (g : Gsr) (addr : UInt16) : (g.read addr).toNat = apu_read (absCore g) addr.toNat := by
  have range : ((decide (addr < 0xFF10) || decide (addr > 0xFF3F)) : Bool)
      = (Nat.blt addr.toNat 65296 || Nat.blt 65343 addr.toNat) := by
    have a : decide (addr < 0xFF10) = Nat.blt addr.toNat 65296 := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]; exact UInt16.lt_iff_toNat_lt
    have b : decide (addr > 0xFF3F) = Nat.blt 65343 addr.toNat := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]; exact UInt16.lt_iff_toNat_lt
    rw [a, b]
  unfold Gsr.read apu_read
  dsimp only
  rw [range]
  cases h : Nat.blt addr.toNat 65296 || Nat.blt 65343 addr.toNat
  case true => rfl
  simp only [Bool.false_eq_true, if_false]
  rw [Bool.or_eq_false_iff] at h
  have lo : 65296 ≤ addr.toNat := by
    have := h.1
    rw [Bool.eq_false_iff, Ne, Nat.blt_eq] at this
    omega
  have hi : addr.toNat ≤ 65343 := by
    have := h.2
    rw [Bool.eq_false_iff, Ne, Nat.blt_eq] at this
    omega
  have reg : (addr - 0xFF10).toNat = addr.toNat - 65296 := by
    have a : (0xFF10 : UInt16).toNat = 65296 := rfl
    rw [UInt16.toNat_sub, a]; omega
  have r48 : addr.toNat - 65296 < 48 := by omega
  rw [← reg]
  rw [← reg] at r48
  generalize (addr - 0xFF10).toNat = r at r48 ⊢
  unfold apu_read_register
  dsimp only
  have le : decide (r ≥ WAVE_RAM) = Nat.ble 32 r := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]; exact Iff.rfl
  rw [← le]
  by_cases a : r ≥ WAVE_RAM
  · rw [if_pos a, decide_eq_true a]
    show _ = apu_read_wave (absCore g) (apu_wave_at (absCore g) (r - 32))
    have w : r - WAVE_RAM = r - 32 := rfl
    rw [w, ← wave_at_eq]
    have inr : ∀ x, g.wave_ram_index (r - 32) = some x → x < 48 := by
      intro x hx
      unfold Gsr.wave_ram_index at hx
      have h15 : (r - 32) &&& 0x0F ≤ 15 := Nat.and_le_right
      have hp : (g.ch3.pos >>> (1 : UInt8) &&& (0x0F : UInt8)).toNat ≤ 15 := by
        rw [UInt8.toNat_and]; exact Nat.and_le_right
      have w32 : WAVE_RAM = 32 := rfl
      split at hx
      · injection hx with hx; omega
      split at hx
      · exact nomatch hx
      · injection hx with hx; omega
    generalize hx : g.wave_ram_index (r - 32) = x
    cases x with
    | none => rfl
    | some at_ => exact (reg_abs g at_ (inr at_ hx)).symm
  · rw [if_neg a, decide_eq_false a]
    dsimp only
    have a32 : r < 32 := by unfold WAVE_RAM at a; omega
    have n52 : (r == NR52) = Nat.beq r 22 := by
      rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq]; exact Iff.rfl
    rw [n52]
    cases Nat.beq r 22
    · simp only [Bool.false_eq_true, if_false]
      rw [or8, reg_abs g r r48, mask_table ⟨r, a32⟩]
    · simp only [if_true]
      exact read_nr52_eq g

theorem pcm12_eq (g : Gsr) : g.pcm12.toNat = apu_pcm12 (absCore g) := by
  have c1 : (absCore g).ch1 = absSquare g.ch1 := rfl
  have c2 : (absCore g).ch2 = absSquare g.ch2 := rfl
  have a : (4 : UInt8).toNat % 8 = 4 := rfl
  unfold Gsr.pcm12 apu_pcm12
  dsimp only
  rw [c1, c2, ← square_pcm_eq, ← square_pcm_eq, or8, UInt8.toNat_shiftLeft, a, Nat.shiftLeft_eq]

theorem pcm34_eq (g : Gsr) : g.pcm34.toNat = apu_pcm34 (absCore g) := by
  have c3 : (absCore g).ch3 = absWave g.ch3 := rfl
  have c4 : (absCore g).ch4 = absNoise g.ch4 := rfl
  have a : (4 : UInt8).toNat % 8 = 4 := rfl
  unfold Gsr.pcm34 apu_pcm34
  dsimp only
  rw [c3, c4, ← wave_output_eq, ← noise_output_eq, or8, UInt8.toNat_shiftLeft, a, Nat.shiftLeft_eq]

def absLevels (l : Levels) : ApuLevels :=
  { ch := l.ch.toList.map UInt8.toNat, nr50 := l.nr50.toNat, nr51 := l.nr51.toNat,
    dacs := l.dacs.toNat }

theorem levels_eq (g : Gsr) : absLevels g.levels = apu_levels (absCore g) := by
  have r50 : apu_reg (absCore g) 20 = g.regs[NR50]!.toNat := reg_abs g 20 (by decide)
  have r51 : apu_reg (absCore g) 21 = g.regs[NR51]!.toNat := reg_abs g 21 (by decide)
  have d1 : apu_dac_on (absCore g).ch1.env.nr2 = g.ch1.env.dac_on := (dac_on_eq _).symm
  have d2 : apu_dac_on (absCore g).ch2.env.nr2 = g.ch2.env.dac_on := (dac_on_eq _).symm
  have d3 : (absCore g).ch3.dac = g.ch3.dac := rfl
  have d4 : apu_dac_on (absCore g).ch4.env.nr2 = g.ch4.env.dac_on := (dac_on_eq _).symm
  have o1 : apu_square_output (absCore g).ch1 = g.ch1.output.toNat := (square_output_eq _).symm
  have o2 : apu_square_output (absCore g).ch2 = g.ch2.output.toNat := (square_output_eq _).symm
  have o3 : apu_wave_output (absCore g).ch3 = g.ch3.output.toNat := (wave_output_eq _).symm
  have o4 : apu_noise_output (absCore g).ch4 = g.ch4.output.toNat := (noise_output_eq _).symm
  unfold apu_levels
  dsimp only
  rw [r50, r51, d1, d2, d3, d4, o1, o2, o3, o4]
  unfold Gsr.levels
  generalize g.ch1.output = v1
  generalize g.ch2.output = v2
  generalize g.ch3.output = v3
  generalize g.ch4.output = v4
  generalize g.ch1.env.dac_on = e1
  generalize g.ch2.env.dac_on = e2
  generalize g.ch3.dac = e3
  generalize g.ch4.env.dac_on = e4
  cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> rfl

theorem power_regs (l : List Nat) (h : l.length = 16) :
    apu_power_regs l = List.replicate 32 0 ++ l := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ => rfl

def absWaveRam (w : Vector UInt8 16) : List Nat := w.toList.map UInt8.toNat

theorem power_on_eq (cgb agb : Bool) (w : Vector UInt8 16) :
    absCore (Gsr.power_on cgb agb w) = apu_power_on cgb agb (absWaveRam w) := by
  have len : (absWaveRam w).length = 16 := by simp [absWaveRam]
  have regs : (Vector.replicate 32 (0 : UInt8) ++ w).toList.map UInt8.toNat
      = apu_power_regs (absWaveRam w) := by
    rw [power_regs _ len, Vector.toList_append, List.map_append, Vector.toList_replicate,
      List.map_replicate]
    rfl
  unfold apu_power_on
  dsimp only
  rw [← regs]
  unfold Gsr.power_on absCore absSquare absEnvelope absLength absWave absNoise absSweep
  have o : apu_off = OFF.toInt := off_toInt
  unfold apu_square_new apu_env_new apu_len_new apu_sweep_new apu_wave_new apu_noise_new
  dsimp only
  rw [o]
  rfl

theorem wave_ram_eq (cgb : Bool) : absWaveRam (Gsr.default_wave_ram cgb) = apu_wave_ram cgb := by
  cases cgb <;> rfl

theorem handover_eq (g : Gsr) : absCore g.boot_handover = apu_handover (absCore g) := by
  have writes : absCore (((((((g.write 0xFF26 0x80).write 0xFF11 0x80).write 0xFF12 0xF3
        ).write 0xFF25 0xF3).write 0xFF24 0x77).write 0xFF13 0xC1).write 0xFF14 0x87)
      = apu_boot_writes (absCore g) := by
    unfold apu_boot_writes
    dsimp only
    rw [write_eq, write_eq, write_eq, write_eq, write_eq, write_eq, write_eq]
    rfl
  have o : apu_off = OFF.toInt := off_toInt
  unfold Gsr.boot_handover apu_handover
  dsimp only
  rw [← writes]
  generalize ((((((g.write 0xFF26 0x80).write 0xFF11 0x80).write 0xFF12 0xF3).write 0xFF25 0xF3
    ).write 0xFF24 0x77).write 0xFF13 0xC1).write 0xFF14 0x87 = x
  have faded : apu_boot_faded (absCore x)
      = absCore { x with ch1 := { x.ch1 with env := { x.ch1.env with cd := OFF, volume := 0 },
                                              reloaded := true },
                          ch4 := { x.ch4 with cd := 2, counter := if x.cgb = true then 1930 else 2786 } } := by
    have k : (absCore x).cgb = x.cgb := rfl
    unfold apu_boot_faded
    dsimp only
    rw [o, k]
    cases x.cgb <;> rfl
  rw [faded]
  unfold apu_boot_late
  have c : (absCore { x with ch1 := { x.ch1 with env := { x.ch1.env with cd := OFF, volume := 0 },
                                                  reloaded := true },
                              ch4 := { x.ch4 with cd := 2,
                                                  counter := if x.cgb = true then 1930 else 2786 } }).cgb
      = x.cgb := rfl
  dsimp only
  rw [c]
  cases h : x.cgb
  · simp only [Bool.false_eq_true, if_false]
    rfl
  · simp only [if_true]
    have wave : ∀ y : Gsr, absCore y.boot_wave = apu_boot_wave (absCore y) := by
      intro y
      have z : (0x00 : UInt8).toNat = 0 := rfl
      have f : (0xFF : UInt8).toNat = 255 := rfl
      have s : ∀ (h : Gsr) (i : Nat) (v : UInt8),
          apu_set_reg (absCore h) i v.toNat = absCore { h with regs := h.regs.set! i v } := set_abs
      unfold apu_boot_wave Gsr.boot_wave
      dsimp only
      rw [← z, ← f]
      simp only [s]
    rw [wave]
    rfl

theorem ticks_eq (n : Nat) (g : Gsr) : absCore (g.ticks n) = apu_ticks n (absCore g) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    show absCore (g.tick.ticks n) = apu_ticks n (apu_tick (absCore g))
    rw [ih, tick_eq]

theorem handover_after_eq (g : Gsr) (extra chime : UInt32) :
    absCore (g.boot_handover_after extra chime)
      = apu_handover_after (absCore g) extra.toNat chime.toNat := by
  unfold Gsr.boot_handover_after apu_handover_after
  dsimp only
  rw [← handover_eq, ← ticks_eq, ← ticks_eq]
  rfl

theorem post_boot_eq (cgb : Bool) : absCore (Gsr.post_boot cgb) = apu_post_boot cgb := by
  unfold Gsr.post_boot apu_post_boot
  dsimp only
  rw [handover_eq, power_on_eq, wave_ram_eq]

/-! ## The `Apu` the console calls (`crates/apu/specs/ApuAbs.antt`, `apu`) -/

def absApu : Apu → ApuCore
  | .Gambatte g => absCore g

theorem apu_tick_eq (a : Apu) : absApu a.tick = apu_tick (absApu a) := by
  cases a; exact tick_eq _
theorem apu_div_reset_eq (a : Apu) : absApu a.div_reset = apu_div_reset (absApu a) := by
  cases a; exact div_reset_eq _
theorem apu_set_double_speed_eq (a : Apu) (ds : Bool) :
    absApu (a.set_double_speed ds) = apu_set_double_speed (absApu a) ds := by
  cases a; exact set_double_speed_eq _ _
theorem apu_read_eq (a : Apu) (addr : UInt16) : (a.read addr).toNat = apu_read (absApu a) addr.toNat := by
  cases a; exact read_eq _ _
theorem apu_write_eq (a : Apu) (addr : UInt16) (v : UInt8) :
    absApu (a.write addr v) = apu_write (absApu a) addr.toNat v.toNat := by
  cases a; exact write_eq _ _ _
theorem apu_pcm12_eq (a : Apu) : a.pcm12.toNat = apu_pcm12 (absApu a) := by
  cases a; exact pcm12_eq _
theorem apu_pcm34_eq (a : Apu) : a.pcm34.toNat = apu_pcm34 (absApu a) := by
  cases a; exact pcm34_eq _
theorem apu_levels_eq (a : Apu) : absLevels a.levels = apu_levels (absApu a) := by
  cases a; exact levels_eq _
theorem apu_boot_handover_eq (a : Apu) : absApu a.boot_handover = apu_handover (absApu a) := by
  cases a; exact handover_eq _
theorem apu_boot_handover_after_eq (a : Apu) (e c : UInt32) :
    absApu (a.boot_handover_after e c) = apu_handover_after (absApu a) e.toNat c.toNat := by
  cases a; exact handover_after_eq _ _ _
theorem apu_post_boot_eq (cgb : Bool) : absApu (Apu.post_boot cgb) = apu_post_boot cgb :=
  post_boot_eq cgb
theorem apu_power_on_eq (cgb : Bool) :
    absApu (Apu.power_on cgb) = apu_power_on cgb false (apu_wave_ram cgb) := by
  show absCore (Gsr.power_on cgb false (Gsr.default_wave_ram cgb)) = _
  rw [power_on_eq, wave_ram_eq]
theorem apu_with_model_eq (m : ApuModel) (w : Vector UInt8 16) :
    absApu (Apu.with_model m w) = apu_power_on m.is_cgb m.is_agb (absWaveRam w) :=
  power_on_eq _ _ _

end Ratboy.Apu
