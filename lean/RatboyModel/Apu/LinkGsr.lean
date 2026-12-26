/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Apu.LinkUnits
import RatboyModel.Spec.ApuIface
/-! The channels and the whole unit: the model's functions are the specification's. -/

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

/-! ## Pulse channels -/

theorem square_reset_eq (s : Square) : absSquare s.reset = apu_square_reset (absSquare s) := by
  unfold Square.reset apu_square_reset absSquare absEnvelope
  dsimp only
  rw [off_toInt]
  rfl

theorem square_fresh_eq (s : Square) (steps : Int32) :
    s.fresh steps = apu_fresh (absSquare s) steps.toInt := by
  unfold Square.fresh apu_fresh absSquare
  dsimp only
  have p : (Int.ofNat s.period.toNat) = (i32u16 s.period).toInt := (toInt_i32u16 _).symm
  rw [intLtb_eq, intSub_eq, p, wrap32_sub]
  congr 1
  exact decide_eq_decide.mpr Int32.lt_iff_toInt_lt

theorem square_keep (s t : Square) (cd : Int32) (h : cd = i32u16 t.period - (i32u16 s.period - s.cd)) :
    absSquare { t with cd := cd, reloaded := true } = apu_keep_age (absSquare s) (absSquare t) := by
  have p : ∀ x : UInt16, (Int.ofNat x.toNat) = (i32u16 x).toInt := fun x => (toInt_i32u16 _).symm
  unfold apu_keep_age absSquare
  dsimp only
  rw [intSub_eq, intSub_eq, p, p, wrap32_sub, wrap32_sub, h]

theorem square_write_freq_eq (s : Square) (f : UInt16) :
    absSquare (s.write_freq f) = apu_square_write_freq (absSquare s) f.toNat := by
  have fr := square_fresh_eq s 3
  have three : (3 : Int32).toInt = Int.ofNat 3 := by decide
  rw [three] at fr
  unfold Square.write_freq apu_square_write_freq
  dsimp only
  rw [← fr, ← square_set_freq_eq]
  cases s.fresh 3
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    exact square_keep s (s.set_freq f) _ rfl

theorem low3b (x : UInt8) : ∃ p : Fin 4, x &&& 3 = UInt8.ofNat p.val ∧ Nat.land x.toNat 3 = p.val := by
  have h : (x &&& 3).toNat = Nat.land x.toNat 3 := and8 x 3
  have lt : (x &&& 3).toNat < 4 := by
    rw [UInt8.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact ⟨⟨(x &&& 3).toNat, lt⟩, (UInt8.ofNat_toNat).symm, h.symm⟩

theorem pos_low (x : UInt8) : ∃ p : Fin 8, (x + 1) &&& 7 = UInt8.ofNat p.val
    ∧ Nat.land ((x.toNat + 1) % 256) 7 = p.val := by
  have h : ((x + 1) &&& 7).toNat = Nat.land ((x.toNat + 1) % 256) 7 := by
    rw [and8, UInt8.toNat_add]; rfl
  have lt : ((x + 1) &&& 7).toNat < 8 := by
    rw [UInt8.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  exact ⟨⟨((x + 1) &&& 7).toNat, lt⟩, (UInt8.ofNat_toNat).symm, h.symm⟩

theorem duty_table : ∀ d : Fin 4, ∀ p : Fin 8,
    ((DUTIES >>> ((UInt8.ofNat d.val).toUInt32 * 8 + (UInt8.ofNat p.val).toUInt32)) &&& 1 != 0)
      = !Nat.beq (Nat.land (2128707968 / 2 ^ (d.val * 8 + p.val)) 1) 0 := by decide +kernel

theorem square_advance_eq (s : Square) : absSquare s.advance = apu_square_advance (absSquare s) := by
  obtain ⟨d, hd, nd⟩ := low3b s.duty
  obtain ⟨p, hp, np⟩ := pos_low s.pos
  have pn : (UInt8.ofNat p.val).toNat = p.val := by
    rw [UInt8.toNat_ofNat']; omega
  unfold Square.advance apu_square_advance apu_position absSquare
  dsimp only
  rw [hd, hp, nd, np, pn, duty_table d p]

theorem square_step_duty_eq (s : Square) :
    absSquare s.step_duty = apu_square_step_duty (absSquare s) := by
  have d := due_eq s.cd
  have cd : (absSquare s).cd = s.cd.toInt := rfl
  have per : (absSquare s).period = s.period.toNat := rfl
  unfold Square.step_duty apu_square_step_duty
  dsimp only
  rw [cd, per, ← d.2, ← d.1]
  generalize due s.cd = r
  obtain ⟨cd', fired⟩ := r
  dsimp only
  cases fired
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [square_advance_eq]
    congr 1
    have p : (Int.ofNat s.period.toNat) = (i32u16 s.period).toInt := (toInt_i32u16 _).symm
    have w := add_wrap cd' (i32u16 s.period) (Int.ofNat s.period.toNat) p.symm
    unfold absSquare
    dsimp only
    rw [w]

theorem square_step_units_eq (s : Square) :
    absSquare s.step_envelope_and_length = apu_square_step_units (absSquare s) := by
  have e := env_step_eq s.env
  have l := len_step_eq s.length
  have le : (absSquare s).length = absLength s.length := rfl
  have en : (absSquare s).env = absEnvelope s.env := rfl
  unfold Square.step_envelope_and_length apu_square_step_units
  dsimp only
  rw [le, en, ← e, ← l.1, ← l.2]
  generalize s.length.step = r
  obtain ⟨len, expired⟩ := r
  cases expired <;> rfl

theorem square_write_nr1_eq (s : Square) (v : UInt8) (clk : UInt16) :
    absSquare (s.write_nr1 v clk) = apu_square_write_nr1 (absSquare s) v.toNat clk.toNat := by
  have l := len_write_nr1_eq s.length v 0x3F s.nr4 clk (by decide)
  have m : (0x3F : UInt16).toNat = 63 := rfl
  rw [m] at l
  have duty : (v >>> 6).toNat = v.toNat / 64 := by
    have a : (6 : UInt8).toNat % 8 = 6 := rfl
    rw [UInt8.toNat_shiftRight, a, Nat.shiftRight_eq_div_pow]
  unfold Square.write_nr1 apu_square_write_nr1 absSquare
  dsimp only
  rw [l, duty]

theorem square_write_nr2_eq (s : Square) (v : UInt8) :
    absSquare (s.write_nr2 v) = apu_square_write_nr2 (absSquare s) v.toNat := by
  have w := env_write_nr2_eq s.env v
  have en : (absSquare s).env = absEnvelope s.env := rfl
  unfold Square.write_nr2 apu_square_write_nr2
  dsimp only
  rw [en, ← w.1, ← w.2]
  generalize s.env.write_nr2 v = r
  obtain ⟨env, off⟩ := r
  cases off <;> rfl

theorem square_write_nr3_eq (s : Square) (v : UInt8) :
    absSquare (s.write_nr3 v) = apu_square_write_nr3 (absSquare s) v.toNat := by
  unfold Square.write_nr3 apu_square_write_nr3
  dsimp only
  rw [square_write_freq_eq]
  have per : (absSquare s).period = s.period.toNat := rfl
  rw [per, ← square_freq_eq, or16, and16, UInt8.toNat_toUInt16]
  rfl

theorem square_write_length_eq (s : Square) (v : UInt8) (clk : UInt16) :
    absSquare (s.write_length_nr4 v clk) = apu_square_write_length (absSquare s) v.toNat clk.toNat := by
  have l := len_write_nr4_eq s.length s.nr4 v 0x3F clk (by decide)
  have m : (0x3F : UInt16).toNat = 63 := rfl
  rw [m] at l
  have le : (absSquare s).length = absLength s.length := rfl
  have nr : (absSquare s).nr4 = s.nr4.toNat := rfl
  unfold Square.write_length_nr4 apu_square_write_length
  dsimp only
  rw [le, nr, ← l.1, ← l.2]
  generalize s.length.write_nr4 s.nr4 v 63 clk = r
  obtain ⟨len, expired⟩ := r
  cases expired <;> rfl

theorem square_trigger_eq (s : Square) (clk odd : UInt16) (on : Bool) :
    absSquare { s with cd := i32u16 s.period + 4 - (if on = true then 2 else 0)
                          - i32u16 ((clk ^^^ odd) &&& 1), reloaded := false }
      = apu_square_duty_trigger (absSquare s) clk.toNat odd.toNat on := by
  have bit : ((clk ^^^ odd) &&& 1).toNat = Nat.land (Nat.xor clk.toNat odd.toNat) 1 := by
    rw [and16, xor16]; rfl
  have b1 : ((clk ^^^ odd) &&& 1).toNat ≤ 1 := by
    rw [UInt16.toNat_and]; exact Nat.and_le_right
  have p := s.period.toNat_lt
  have cd : (i32u16 s.period + 4 - (if on = true then 2 else 0) - i32u16 ((clk ^^^ odd) &&& 1)).toInt
      = (s.period.toNat : Int) + 4 - (if on = true then 2 else 0)
          - (((clk ^^^ odd) &&& 1).toNat : Int) := by
    have e : (if on = true then 2 else 0 : Int32).toInt = (if on = true then 2 else 0 : Int) := by
      cases on <;> rfl
    have four : (4 : Int32).toInt = 4 := by decide
    have z : (0 : Int) ≤ (if on = true then 2 else 0 : Int) ∧ (if on = true then 2 else 0 : Int) ≤ 2 := by
      cases on <;> decide
    rw [Int32.toInt_sub, Int32.toInt_sub, Int32.toInt_add, toInt_i32u16, toInt_i32u16, e, four]
    rw [Int.bmod_eq_of_le (n := (s.period.toNat : Int) + 4) (by omega) (by omega),
      Int.bmod_eq_of_le (n := (s.period.toNat : Int) + 4 - (if on = true then 2 else 0))
        (by omega) (by omega),
      Int.bmod_eq_of_le (by omega) (by omega)]
  unfold apu_square_duty_trigger absSquare
  dsimp only
  rw [cd, intSub_eq, intSub_eq, intAdd_eq, ← bit]
  cases on <;> rfl

theorem square_write_duty_eq (s : Square) (v : UInt8) (clk odd : UInt16) (on : Bool) :
    absSquare (s.write_duty_nr4 v clk odd on)
      = apu_square_write_duty (absSquare s) v.toNat clk.toNat odd.toNat on := by
  have f : (((v &&& 7).toUInt16 <<< 8) ||| (s.freq &&& 0xFF)).toNat
      = Nat.lor (Nat.land v.toNat 7 * 256) (Nat.land (apu_square_freq s.period.toNat) 255) := by
    have h : (v &&& 7).toNat ≤ 7 := by rw [UInt8.toNat_and]; exact Nat.and_le_right
    have sh : ((v &&& 7).toUInt16 <<< 8).toNat = Nat.land v.toNat 7 * 256 := by
      have a : (8 : UInt16).toNat % 16 = 8 := rfl
      rw [UInt16.toNat_shiftLeft, a, UInt8.toNat_toUInt16, Nat.shiftLeft_eq]
      show _ = Nat.land v.toNat (7 : UInt8).toNat * 256
      rw [← and8]
      exact Nat.mod_eq_of_lt (by omega)
    rw [or16, sh, and16, square_freq_eq]
    rfl
  have c : (v &&& 0x80 != 0) = !Nat.beq (Nat.land v.toNat 128) 0 := bit_of v 0x80 128 rfl
  have per : (absSquare s).period = s.period.toNat := rfl
  unfold Square.write_duty_nr4 apu_square_write_duty
  dsimp only
  rw [per, ← f, ← square_write_freq_eq, c]
  generalize s.write_freq (((v &&& 7).toUInt16 <<< 8) ||| (s.freq &&& 0xFF)) = t
  cases Nat.beq (Nat.land v.toNat 128) 0
  · simp only [Bool.not_false, if_true]
    exact square_trigger_eq t clk odd on
  · rfl

theorem rise_table : ∀ d : Fin 256, (RISE (UInt8.ofNat d.val)).toNat = apu_rise d.val := by
  decide +kernel

theorem square_pcm_eq (s : Square) : s.pcm.toNat = apu_square_pcm (absSquare s) := by
  have fr := square_fresh_eq s 2
  have two : (2 : Int32).toInt = Int.ofNat 2 := by decide
  rw [two] at fr
  have r : (RISE s.duty).toNat = apu_rise s.duty.toNat := by
    have := rise_table ⟨s.duty.toNat, s.duty.toNat_lt⟩
    simpa only [UInt8.ofNat_toNat] using this
  have c : (s.pos == RISE s.duty) = Nat.beq s.pos.toNat (apu_rise s.duty.toNat) := by
    rw [Ratboy.beq8, r]
  have po : (absSquare s).pos = s.pos.toNat := rfl
  have du : (absSquare s).duty = s.duty.toNat := rfl
  unfold Square.pcm apu_square_pcm
  dsimp only
  rw [← fr, po, du, ← c, ← square_output_eq]
  cases s.fresh 2 && (s.pos == RISE s.duty) <;> rfl

/-! ## Wave and noise channels -/

theorem wave_period_table : ∀ h : Fin 8, ∀ l : Fin 256,
    ((0x800 : Int32) - ((i32u8 (UInt8.ofNat h.val) <<< 8) ||| i32u8 (UInt8.ofNat l.val))).toInt
      = ((2048 : Nat) : Int) - ((Nat.lor (h.val * 256) l.val : Nat) : Int) := by decide +kernel

theorem wave_period_eq (w : Wave) : w.period.toInt = apu_wave_period (absWave w) := by
  obtain ⟨p, hp, np⟩ := low3 w.nr4
  have t := wave_period_table p ⟨w.nr3.toNat, w.nr3.toNat_lt⟩
  dsimp only at t
  rw [UInt8.ofNat_toNat] at t
  unfold Wave.period apu_wave_period absWave
  dsimp only
  rw [hp, np, intSub_eq, t]
  rfl

theorem wave_stop_eq (w : Wave) : absWave w.stop = apu_wave_stop (absWave w) := by
  unfold Wave.stop apu_wave_stop absWave
  dsimp only
  rw [off_toInt]

theorem noise_prescale_table : ∀ n : Fin 256,
    (prescale (UInt8.ofNat n.val)).toInt = apu_noise_prescale n.val := by decide +kernel

theorem noise_prescale_eq (nr3 : UInt8) : (prescale nr3).toInt = apu_noise_prescale nr3.toNat := by
  have := noise_prescale_table ⟨nr3.toNat, nr3.toNat_lt⟩
  simpa only [UInt8.ofNat_toNat] using this

theorem tap_eq (c : UInt16) (nr3 : UInt8) : tap c nr3 = apu_noise_tap c.toNat nr3.toNat := by
  have h := nr3.toNat_lt
  have s : Nat.land (nr3.toNat / 16) 15 = nr3.toNat / 16 := by
    have f : (15 : Nat) = 2 ^ 4 - 1 := rfl
    show nr3.toNat / 16 &&& 15 = _
    rw [f, and_mask]; omega
  have m : ∀ x : Nat, Nat.land x 1 = x % 2 := by
    intro x
    have one : (1 : Nat) = 2 ^ 1 - 1 := rfl
    show x &&& 1 = _
    rw [one, and_mask]
  have le : decide (nr3.toNat / 16 < 14) = Nat.ble (nr3.toNat / 16) 13 := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]; exact Nat.lt_succ_iff
  have bit : ∀ b : Nat, decide (b % 2 = 1) = !Nat.beq (b % 2) 0 := by
    intro b
    rcases Nat.mod_two_eq_zero_or_one b with e | e <;> rw [e] <;> rfl
  unfold apu_noise_tap
  dsimp only
  rw [tap_toNat, s, m, le, bit]

theorem noise_reset_eq (n : Noise) : absNoise n.reset = apu_noise_reset (absNoise n) := by
  have o : apu_off = OFF.toInt := off_toInt
  unfold Noise.reset Noise.stop apu_noise_reset absNoise absEnvelope
  dsimp only
  rw [o]
  rfl

theorem noise_shift_eq (n : Noise) : absNoise n.shift = apu_noise_shift (absNoise n) := by
  have r := n.reg.toNat_lt
  have c : (decide (n.nr3 ≥ 0xE0)) = Nat.ble 224 n.nr3.toNat := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]
    exact UInt8.le_iff_toNat_le
  have half : (n.reg >>> 1).toNat = n.reg.toNat / 2 := by
    have a : (1 : UInt16).toNat % 16 = 1 := rfl
    rw [UInt16.toNat_shiftRight, a, Nat.shiftRight_eq_div_pow]
  have fb : ((n.reg ^^^ (n.reg >>> 1)) &&& 1).toNat = apu_noise_feedback n.reg.toNat := by
    unfold apu_noise_feedback
    dsimp only
    rw [and16, xor16, half]
    rfl
  have fb1 : apu_noise_feedback n.reg.toNat ≤ 1 := Nat.and_le_right
  have sh : ∀ (k : UInt16) (m : Nat), k.toNat % 16 = m →
      (((n.reg ^^^ (n.reg >>> 1)) &&& 1) <<< k).toNat
        = (apu_noise_feedback n.reg.toNat * 2 ^ m) % 65536 := by
    intro k m h
    rw [UInt16.toNat_shiftLeft, h, fb, Nat.shiftLeft_eq]
  have long : ((n.reg >>> 1) ||| (((n.reg ^^^ (n.reg >>> 1)) &&& 1) <<< 14)).toNat
      = apu_noise_long n.reg.toNat := by
    unfold apu_noise_long
    dsimp only
    rw [or16, half, sh 14 14 rfl]
  have short : ((((n.reg >>> 1) ||| (((n.reg ^^^ (n.reg >>> 1)) &&& 1) <<< 14)) &&& ~~~(0x40 : UInt16))
        ||| (((n.reg ^^^ (n.reg >>> 1)) &&& 1) <<< 6)).toNat = apu_noise_short n.reg.toNat := by
    unfold apu_noise_short
    dsimp only
    have m : (~~~(0x40 : UInt16)).toNat = 65471 := by decide
    rw [or16, and16, long, m, sh 6 6 rfl]
  have nr : (absNoise n).nr3 = n.nr3.toNat := rfl
  unfold Noise.shift apu_noise_shift
  dsimp only
  rw [nr]
  change _ = (match Nat.ble 224 n.nr3.toNat with | true => _ | false => _)
  rw [← c]
  by_cases h : n.nr3 ≥ 0xE0
  · rw [if_pos h, decide_eq_true h]
  · rw [if_neg h, decide_eq_false h]
    have t : (n.nr3 &&& 8 != 0) = !Nat.beq (Nat.land n.nr3.toNat 8) 0 := bit_of _ 8 8 rfl
    have rg : (absNoise n).reg = n.reg.toNat := rfl
    rw [t, rg]
    cases Nat.beq (Nat.land n.nr3.toNat 8) 0
    · simp only [Bool.not_false, if_true]
      unfold absNoise
      dsimp only
      rw [short]
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      unfold absNoise
      dsimp only
      rw [long]

end Ratboy.Apu
