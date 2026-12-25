/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Apu.RunTheorems
import RatboyModel.Spec.ApuChannels
/-! The sound model is the specification, for the functions listed here. `crates/apu` proves its
functions equal to `crates/apu/specs/*.antt` (exported to `RatboyModel.Spec.Apu*`); the theorems
here prove the model's functions equal to the same. `abs*` are the Lean twins of
`specs/ApuAbs.antt`. -/

namespace Ratboy.Apu

open RatboyModel.Spec
open RatboyModel.Spec.ApuState

def absEnvelope (e : Envelope) : ApuEnvelope :=
  { cd := e.cd.toInt, nr2 := e.nr2.toNat, volume := e.volume.toNat }

def absLength (l : Length) : ApuLength := { cd := l.cd.toInt, count := l.count.toNat }

def absSquare (s : Square) : ApuSquare :=
  { cd := s.cd.toInt, period := s.period.toNat, pos := s.pos.toNat, duty := s.duty.toNat,
    high := s.high, env := absEnvelope s.env, length := absLength s.length, nr4 := s.nr4.toNat,
    master := s.master, reloaded := s.reloaded }

def absWave (w : Wave) : ApuWave :=
  { dac := w.dac, nr3 := w.nr3.toNat, nr4 := w.nr4.toNat, length := absLength w.length,
    cd := w.cd.toInt, just_read := w.just_read, pos := w.pos.toNat, shift := w.shift.toNat,
    buf := w.buf.toNat, master := w.master }

def absNoise (n : Noise) : ApuNoise :=
  { env := absEnvelope n.env, length := absLength n.length, nr3 := n.nr3.toNat,
    counter := n.counter.toNat, reg := n.reg.toNat,
    cd := n.cd.toInt, live := n.live, nr4 := n.nr4.toNat, master := n.master }

/-- `u8 == 0` and `u8 != 0` on the numbers. -/
theorem u8_beq_toNat (x y : UInt8) : (x == y) = Nat.beq x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, UInt8.toNat_inj]

theorem u16_beq_toNat (x y : UInt16) : (x == y) = Nat.beq x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, UInt16.toNat_inj]

theorem dac_on_eq (e : Envelope) : e.dac_on = ApuChannels.apu_dac_on e.nr2.toNat := by
  unfold Envelope.dac_on ApuChannels.apu_dac_on bne
  rw [u8_beq_toNat, UInt8.toNat_and]
  rfl

theorem square_output_eq (s : Square) :
    s.output.toNat = ApuChannels.apu_square_output (absSquare s) := by
  unfold Square.output ApuChannels.apu_square_output absSquare absEnvelope
  dsimp only
  cases s.master <;> cases s.high <;> rfl

theorem square_freq_eq (s : Square) : s.freq.toNat = ApuChannels.apu_square_freq s.period.toNat := by
  unfold Square.freq ApuChannels.apu_square_freq
  have h := s.period.toNat_lt
  have a : (2048 : UInt16).toNat = 2048 := rfl
  have b : (1 : UInt16).toNat % 16 = 1 := rfl
  rw [UInt16.toNat_sub, UInt16.toNat_shiftRight, a, b, Nat.shiftRight_eq_div_pow]
  show _ = (2048 + 65536 - s.period.toNat / 2) % 65536
  omega

theorem square_set_freq_eq (s : Square) (f : UInt16) :
    absSquare (s.set_freq f) = ApuChannels.apu_square_set_freq (absSquare s) f.toNat := by
  have h := f.toNat_lt
  have a : (2048 : UInt16).toNat = 2048 := rfl
  have b : (2 : UInt16).toNat = 2 := rfl
  have p : ((2048 - f) * 2 : UInt16).toNat = ApuChannels.apu_square_period f.toNat := by
    show _ = (((2048 + 65536 - f.toNat) % 65536) * 2) % 65536
    rw [UInt16.toNat_mul, UInt16.toNat_sub, a, b]
    omega
  unfold Square.set_freq ApuChannels.apu_square_set_freq absSquare
  dsimp only
  rw [p]

theorem wave_output_eq (w : Wave) : w.output.toNat = ApuChannels.apu_wave_output (absWave w) := by
  have nib : (if (w.pos &&& 1 != 0) = true then w.buf &&& 0x0F else w.buf >>> 4).toNat
      = ApuChannels.apu_wave_sample (absWave w) := by
    have c : (w.pos &&& 1 == 0) = Nat.beq (Nat.land w.pos.toNat 1) 0 := by
      rw [u8_beq_toNat, UInt8.toNat_and]; rfl
    unfold ApuChannels.apu_wave_sample absWave bne
    dsimp only
    rw [c]
    cases Nat.beq (Nat.land w.pos.toNat 1) 0
    · show (w.buf &&& 0x0F).toNat = Nat.land w.buf.toNat 15
      rw [UInt8.toNat_and]; rfl
    · show (w.buf >>> 4).toNat = w.buf.toNat / 16
      have e : (4 : UInt8).toNat % 8 = 4 := rfl
      rw [UInt8.toNat_shiftRight, e, Nat.shiftRight_eq_div_pow]
  unfold Wave.output
  show _ = (match w.master with
    | true => ApuChannels.apu_wave_sample (absWave w) / 2 ^ Nat.land w.shift.toNat 7
    | false => 0)
  rw [← nib]
  cases w.master
  · rfl
  · dsimp only
    have s : (w.shift &&& 7).toNat % 8 = Nat.land w.shift.toNat 7 := by
      rw [UInt8.toNat_and]
      exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_right (by decide))
    show (_ >>> (w.shift &&& 7)).toNat = _
    rw [UInt8.toNat_shiftRight, s, Nat.shiftRight_eq_div_pow]

theorem noise_output_eq (n : Noise) : n.output.toNat = ApuChannels.apu_noise_output (absNoise n) := by
  have c : (n.reg &&& 1 == 0) = Nat.beq (Nat.land n.reg.toNat 1) 0 := by
    rw [u16_beq_toNat, UInt16.toNat_and]; rfl
  unfold Noise.output ApuChannels.apu_noise_output absNoise absEnvelope
  dsimp only
  rw [c]
  cases Nat.beq (Nat.land n.reg.toNat 1) 0 <;> rfl

theorem noise_stop_eq (n : Noise) : absNoise n.stop = ApuChannels.apu_noise_stop (absNoise n) := rfl

theorem noise_quieten_eq (n : Noise) :
    absNoise n.quieten = ApuChannels.apu_noise_quieten (absNoise n) := by
  have m : (absNoise n).master = n.master := rfl
  unfold Noise.quieten ApuChannels.apu_noise_quieten
  cases h : n.master <;> rw [h] at m <;> simp only [m, Bool.not_false, Bool.not_true, if_true,
    Bool.false_eq_true, if_false]
  unfold absNoise
  dsimp only

end Ratboy.Apu
