/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Apu.RunTheorems
/-! Register reads, NR52 power, the length counters and the period of the frame sequencer. The last
section carries `Gsr.WF`, the hypothesis of `run_eq_ticks`, to every state the console can reach. -/

namespace Ratboy.Apu

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-! ## Read masks -/

theorem or_and_self (x m : UInt8) : (x ||| m) &&& m = m := by
  apply UInt8.toBitVec_inj.mp
  ext i hi
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
  cases x.toBitVec[i] <;> cases m.toBitVec[i] <;> rfl

theorem reg_of_index : ∀ i : Fin 48,
    ((0xFF10 + UInt16.ofNat i.val : UInt16) < 0xFF10 ∨ (0xFF10 + UInt16.ofNat i.val : UInt16) > 0xFF3F → False)
      ∧ ((0xFF10 + UInt16.ofNat i.val : UInt16) - 0xFF10).toNat = i.val := by decide +kernel

theorem Gsr.read_reg (g : Gsr) (i : Fin 48) :
    g.read (0xFF10 + UInt16.ofNat i.val) =
      if i.val ≥ WAVE_RAM then
        match g.wave_ram_index (i.val - WAVE_RAM) with
        | some at_ => g.regs[at_]!
        | none => 0xFF
      else if i.val == NR52 then g.read_nr52
      else g.regs[i.val]! ||| READ_MASK[i.val]! := by
  have h := reg_of_index i
  have c : ((decide ((0xFF10 + UInt16.ofNat i.val : UInt16) < 0xFF10)
      || decide ((0xFF10 + UInt16.ofNat i.val : UInt16) > 0xFF3F)) = true) = False := by
    apply eq_false
    intro e
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at e
    exact h.1 e
  unfold Gsr.read
  simp only [c, if_false, h.2]
  rfl

theorem Gsr.read_nr52_mask (g : Gsr) : g.read_nr52 &&& 0x70 = 0x70 := by
  unfold Gsr.read_nr52
  generalize g.channel_on 0 = a
  generalize g.channel_on 1 = b
  generalize g.channel_on 2 = c
  generalize g.channel_on 3 = d
  generalize g.enabled = e
  revert a b c d e
  decide

/-- Every bit of `READ_MASK` reads as 1, in every state: $FF10-$FF2F. -/
theorem Gsr.read_mask (g : Gsr) (i : Fin 32) :
    g.read (0xFF10 + UInt16.ofNat i.val) &&& READ_MASK[i.val]! = READ_MASK[i.val]! := by
  have r := g.read_reg ⟨i.val, by omega⟩
  dsimp only at r
  have n : ¬ i.val ≥ WAVE_RAM := by unfold WAVE_RAM; omega
  rw [r, if_neg n]
  split
  · rename_i h
    have : i.val = 22 := by simpa [NR52] using h
    rw [this]
    exact g.read_nr52_mask
  · exact or_and_self _ _

/-- A write-only register reads $FF whatever it holds. -/
theorem Gsr.read_write_only (g : Gsr) (i : Fin 32) (h : READ_MASK[i.val]! = 0xFF) :
    g.read (0xFF10 + UInt16.ofNat i.val) = 0xFF := by
  have m := g.read_mask i
  rw [h] at m
  have all : ∀ x : UInt8, x &&& 0xFF = x := by
    intro x
    apply UInt8.toNat_inj.mp
    have e : (0xFF : UInt8).toNat = 2 ^ 8 - 1 := rfl
    rw [UInt8.toNat_and, e, and_mask]
    exact Nat.mod_eq_of_lt x.toNat_lt
  rwa [all] at m

/-! ## NR52 power-off -/

/-! ### What one write of 0 does -/

theorem Gsr.write_on_zero_cc (g : Gsr) (r : Nat) (hr : r < 22) : (g.write_on r 0).cc = g.cc := by
  obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := g
  match r, hr with
  | 0, _ => obtain ⟨scd, shadow, nr0, neg⟩ := sw; cases neg <;> rfl
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ => rfl
  | n + 22, h => exact absurd h (by omega)

theorem Gsr.write_on_zero_regs (g : Gsr) (r : Nat) (hr : r < 22) :
    (g.write_on r 0).regs = g.regs.set! r 0 := by
  obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := g
  match r, hr with
  | 0, _ => obtain ⟨scd, shadow, nr0, neg⟩ := sw; cases neg <;> rfl
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ => rfl
  | n + 22, h => exact absurd h (by omega)

/-- Channel 1 after a write of 0 to register `r`. -/
def zero1 (g : Gsr) (r : Nat) : Square :=
  match r with
  | 0 => (g.write_nr10 0).ch1
  | 1 => g.ch1.write_nr1 0 g.cc
  | 2 => g.ch1.write_nr2 0
  | 3 => g.ch1.write_nr3 0
  | 4 => (g.write_nr14 0).ch1
  | _ => g.ch1

def zero2 (g : Gsr) (r : Nat) : Square :=
  match r with
  | 6 => g.ch2.write_nr1 0 g.cc
  | 7 => g.ch2.write_nr2 0
  | 8 => g.ch2.write_nr3 0
  | 9 => (g.write_nr24 0).ch2
  | _ => g.ch2

def zero3 (g : Gsr) (r : Nat) : Wave :=
  if 10 ≤ r ∧ r < 15 then (g.write_wave r 0).ch3 else g.ch3

def zero4 (g : Gsr) (r : Nat) : Noise :=
  if 15 ≤ r then (g.write_noise r 0).ch4 else g.ch4

theorem Gsr.write_on_zero_channels (g : Gsr) (r : Nat) (hr : r < 22) :
    (g.write_on r 0).ch1 = zero1 g r ∧ (g.write_on r 0).ch2 = zero2 g r
      ∧ (g.write_on r 0).ch3 = zero3 g r ∧ (g.write_on r 0).ch4 = zero4 g r := by
  obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := g
  match r, hr with
  | 0, _ =>
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      (obtain ⟨scd, shadow, nr0, neg⟩ := sw; cases neg <;> rfl)
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | n + 22, h => exact absurd h (by omega)

/-! ### Channel by channel -/

theorem Length.write_nr4_zero (l : Length) (old : UInt8) (mask cc : UInt16) :
    l.write_nr4 old 0 mask cc =
      ({ cd := OFF,
         count := if l.cd != OFF then ((l.cd + i32u16 (cc &&& 0x1FFF)) >>> 13).toInt16.toUInt16
                  else l.count }, false) := by
  have a : ((0 : UInt8) &&& 0x40 != 0) = false := by decide
  have b : ((0 : UInt8) &&& 0x80 != 0) = false := by decide
  unfold Length.write_nr4
  simp [a, b]

/-- NRx1 = 0 and then NRx4 = 0 leave a counter full, whatever it held. -/
theorem Length.filled (l : Length) (nr4 old : UInt8) (mask cc : UInt16)
    (h : mask = 0x3F ∨ mask = 0xFF) :
    ((l.write_nr1 0 mask nr4 cc).write_nr4 old 0 mask cc).1 = { cd := OFF, count := mask + 1 } := by
  have hc : ((~~~((0 : UInt8).toUInt16) &&& mask) + 1 : UInt16) = mask + 1 := by
    rcases h with h | h <;> subst h <;> decide
  have back : ∀ a b : Int32, a - b + b = a := by
    intro a b
    apply Int32.toBitVec_inj.mp
    rw [Int32.toBitVec_add, Int32.toBitVec_sub, BitVec.sub_add_cancel]
  rw [Length.write_nr4_zero]
  unfold Length.write_nr1
  simp only [hc]
  congr 1
  congr 1
  split
  · split
    · unfold Length.until_
      rw [back]
      rcases h with h | h <;> subst h <;> decide
    · rfl
  · rename_i c
    rfl

theorem Square.write_length_nr4_zero (s : Square) (cc : UInt16) :
    s.write_length_nr4 0 cc = { s with length := (s.length.write_nr4 s.nr4 0 0x3F cc).1 } := by
  unfold Square.write_length_nr4
  rw [Length.write_nr4_zero]
  rfl

theorem Square.write_freq_keeps (s : Square) (f : UInt16) :
    (s.write_freq f).master = s.master ∧ (s.write_freq f).length = s.length
      ∧ (s.write_freq f).env = s.env := by
  unfold Square.write_freq
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem Square.write_duty_nr4_keeps (s : Square) (v : UInt8) (cc odd : UInt16) (on : Bool) :
    (s.write_duty_nr4 v cc odd on).master = s.master
      ∧ (s.write_duty_nr4 v cc odd on).length = s.length
      ∧ (s.write_duty_nr4 v cc odd on).env = s.env := by
  unfold Square.write_duty_nr4
  dsimp only
  split <;> exact Square.write_freq_keeps _ _

theorem Gsr.write_nr14_zero (g : Gsr) :
    (g.write_nr14 0).ch1.master = g.ch1.master
      ∧ (g.write_nr14 0).ch1.env = g.ch1.env
      ∧ (g.write_nr14 0).ch1.length = (g.ch1.length.write_nr4 g.ch1.nr4 0 0x3F g.cc).1 := by
  have b : ((0 : UInt8) &&& 0x80 != 0) = false := by decide
  have k := Square.write_duty_nr4_keeps (g.ch1.write_length_nr4 0 g.cc) 0 g.cc g.trigger_phase
    (g.ch1.write_length_nr4 0 g.cc).master
  unfold Gsr.write_nr14
  simp only [b, Bool.false_eq_true, if_false]
  rw [k.1, k.2.1, k.2.2, Square.write_length_nr4_zero]
  exact ⟨rfl, rfl, rfl⟩

theorem Gsr.write_nr24_zero (g : Gsr) :
    (g.write_nr24 0).ch2.master = g.ch2.master
      ∧ (g.write_nr24 0).ch2.env = g.ch2.env
      ∧ (g.write_nr24 0).ch2.length = (g.ch2.length.write_nr4 g.ch2.nr4 0 0x3F g.cc).1 := by
  have b : ((0 : UInt8) &&& 0x80 != 0) = false := by decide
  have k := fun (s : Square) on => Square.write_duty_nr4_keeps s 0 g.cc g.trigger_phase on
  unfold Gsr.write_nr24
  simp only [b, Bool.false_eq_true, if_false]
  rw [(k _ _).1, (k _ _).2.1, (k _ _).2.2, Square.write_length_nr4_zero]
  exact ⟨rfl, rfl, rfl⟩

/-- NRx2 = 0 turns the DAC off and with it the channel. -/
theorem Envelope.write_nr2_zero (e : Envelope) :
    (e.write_nr2 0).2 = true ∧ (e.write_nr2 0).1.nr2 = 0 := by
  simp [Envelope.write_nr2, Envelope.dac_on]

theorem Square.write_nr2_zero (s : Square) :
    (s.write_nr2 0).master = false ∧ (s.write_nr2 0).env.nr2 = 0 ∧ (s.write_nr2 0).length = s.length := by
  unfold Square.write_nr2
  refine ⟨?_, (Envelope.write_nr2_zero _).2, rfl⟩
  simp [(Envelope.write_nr2_zero s.env).1]

/-- What a powered-off pulse channel looks like. -/
def Square.Silent (s : Square) : Prop :=
  s.master = false ∧ s.env.nr2 = 0 ∧ s.length = { cd := OFF, count := 64 }

def Wave.Silent (w : Wave) : Prop :=
  w.master = false ∧ w.dac = false ∧ w.length = { cd := OFF, count := 256 }

def Noise.Silent (n : Noise) : Prop :=
  n.master = false ∧ n.env.nr2 = 0 ∧ n.length = { cd := OFF, count := 64 }

/-- The registers after the loop of `write_power`. -/
theorem Gsr.write_zeros_regs (n : Nat) : ∀ (g : Gsr) (a i : Nat) (hi : i < 0x30), a + n ≤ 22 →
    (g.write_zeros a n).regs[i] = if a ≤ i ∧ i < a + n then (0 : UInt8) else g.regs[i] := by
  induction n with
  | zero =>
    intro g a i hi _
    have c : ¬ (a ≤ i ∧ i < a + 0) := fun ⟨c1, c2⟩ => Nat.lt_irrefl i (Nat.lt_of_lt_of_le c2 c1)
    rw [if_neg c]
    rfl
  | succ n ih =>
    intro g a i hi h
    have one : (g.write_on a 0).regs[i] = if a = i then (0 : UInt8) else g.regs[i] := by
      simp only [Gsr.write_on_zero_regs g a (by omega), Vector.set!, Vector.getElem_mk,
        Array.set!_eq_setIfInBounds]
      show (g.regs.toArray.setIfInBounds a 0)[i]'(by simpa using hi) = _
      rw [Array.getElem_setIfInBounds]
      rfl
    show ((g.write_on a 0).write_zeros (a + 1) n).regs[i] = _
    rw [ih _ (a + 1) i hi (by omega), one]
    by_cases c : a = i
    · subst c
      have c1 : ¬ (a + 1 ≤ a ∧ a < a + 1 + n) := fun ⟨x, _⟩ => Nat.not_succ_le_self a x
      rw [if_neg c1, if_pos rfl, if_pos ⟨Nat.le_refl a, by omega⟩]
    · by_cases d : a + 1 ≤ i ∧ i < a + 1 + n
      · rw [if_pos d, if_pos ⟨by have := d.1; omega, by have := d.2; omega⟩]
      · have e : ¬ (a ≤ i ∧ i < a + (n + 1)) := by
          intro ⟨x, y⟩
          exact d ⟨Nat.lt_of_le_of_ne x c, by rw [Nat.add_right_comm]; exact y⟩
        rw [if_neg d, if_neg c, if_neg e]

/-- NR52 = 0 on a powered unit: the writes of 0 to NR10-NR51. -/
theorem Gsr.write_zeros_spec (g : Gsr) :
    let g' := g.write_zeros 0 NR52
    g'.ch1.Silent ∧ g'.ch2.Silent ∧ g'.ch3.Silent ∧ g'.ch4.Silent
      ∧ ∀ i, (hi : i < 0x30) → g'.regs[i] = if i < 0x16 then (0 : UInt8) else g.regs[i] := by
  -- The states after each of the 22 writes.
  have e : g.write_zeros 0 NR52
      = ((((((((((((((((((((((g.write_on 0 0).write_on 1 0).write_on 2 0).write_on 3 0).write_on 4 0
        ).write_on 5 0).write_on 6 0).write_on 7 0).write_on 8 0).write_on 9 0).write_on 10 0
        ).write_on 11 0).write_on 12 0).write_on 13 0).write_on 14 0).write_on 15 0).write_on 16 0
        ).write_on 17 0).write_on 18 0).write_on 19 0).write_on 20 0).write_on 21 0) := rfl
  have c := fun (h : Gsr) (r : Nat) (hr : r < 22) => Gsr.write_on_zero_channels h r hr
  have cc := fun (h : Gsr) (r : Nat) (hr : r < 22) => Gsr.write_on_zero_cc h r hr
  have rg := fun (h : Gsr) (r : Nat) (hr : r < 22) => Gsr.write_on_zero_regs h r hr
  -- channel 1
  have s1 : (g.write_zeros 0 NR52).ch1.Silent := by
    have later : ∀ (h : Gsr) (r : Nat) (hr : r < 22), 5 ≤ r → (h.write_on r 0).ch1 = h.ch1 := by
      intro h r hr h5
      rw [(c h r hr).1]
      match r, hr, h5 with
      | n + 5, _, _ => rfl
    rw [e, later _ 21 (by decide) (by decide), later _ 20 (by decide) (by decide), later _ 19 (by decide) (by decide),
      later _ 18 (by decide) (by decide), later _ 17 (by decide) (by decide), later _ 16 (by decide) (by decide), later _ 15 (by decide) (by decide),
      later _ 14 (by decide) (by decide), later _ 13 (by decide) (by decide), later _ 12 (by decide) (by decide), later _ 11 (by decide) (by decide),
      later _ 10 (by decide) (by decide), later _ 9 (by decide) (by decide), later _ 8 (by decide) (by decide), later _ 7 (by decide) (by decide),
      later _ 6 (by decide) (by decide), later _ 5 (by decide) (by decide)]
    generalize h1 : g.write_on 0 0 = g1
    generalize h2 : g1.write_on 1 0 = g2
    generalize h3 : g2.write_on 2 0 = g3
    generalize h4 : g3.write_on 3 0 = g4
    have a2 : g2.ch1 = g1.ch1.write_nr1 0 g1.cc := by rw [← h2]; exact (c g1 1 (by decide)).1
    have a3 : g3.ch1 = g2.ch1.write_nr2 0 := by rw [← h3]; exact (c g2 2 (by decide)).1
    have a4 : g4.ch1 = g3.ch1.write_nr3 0 := by rw [← h4]; exact (c g3 3 (by decide)).1
    have c2 : g2.cc = g1.cc := by rw [← h2]; exact cc g1 1 (by decide)
    have c3 : g3.cc = g1.cc := by rw [← h3, ← c2]; exact cc g2 2 (by decide)
    have c4 : g4.cc = g1.cc := by rw [← h4, ← c3]; exact cc g3 3 (by decide)
    have a5 : (g4.write_on 4 0).ch1 = (g4.write_nr14 0).ch1 := (c g4 4 (by decide)).1
    have n := Gsr.write_nr14_zero g4
    have w2 := Square.write_nr2_zero g2.ch1
    have w3 := Square.write_freq_keeps g3.ch1 ((g3.ch1.freq &&& 0x700) ||| (0 : UInt8).toUInt16)
    have l4 : g4.ch1.length = g1.ch1.length.write_nr1 0 0x3F g1.ch1.nr4 g1.cc := by
      rw [a4]
      refine w3.2.1.trans ?_
      rw [a3, w2.2.2, a2]
      rfl
    have m4 : g4.ch1.master = false := by
      rw [a4]
      refine w3.1.trans ?_
      rw [a3]; exact w2.1
    have n4 : g4.ch1.env.nr2 = 0 := by
      rw [a4]
      refine (congrArg Envelope.nr2 w3.2.2).trans ?_
      rw [a3]; exact w2.2.1
    rw [a5]
    refine ⟨n.1.trans m4, (congrArg Envelope.nr2 n.2.1).trans n4, ?_⟩
    rw [n.2.2, l4, c4]
    exact Length.filled _ _ _ _ _ (Or.inl rfl)
  -- channel 2
  have s2 : (g.write_zeros 0 NR52).ch2.Silent := by
    have other : ∀ (h : Gsr) (r : Nat) (hr : r < 22), r < 6 ∨ 10 ≤ r → (h.write_on r 0).ch2 = h.ch2 := by
      intro h r hr o
      rw [(c h r hr).2.1]
      match r, hr, o with
      | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ => rfl
      | 6, _, o | 7, _, o | 8, _, o | 9, _, o => exact absurd o (by omega)
      | n + 10, _, _ => rfl
    rw [e, other _ 21 (by decide) (by decide), other _ 20 (by decide) (by decide), other _ 19 (by decide) (by decide),
      other _ 18 (by decide) (by decide), other _ 17 (by decide) (by decide), other _ 16 (by decide) (by decide),
      other _ 15 (by decide) (by decide), other _ 14 (by decide) (by decide), other _ 13 (by decide) (by decide),
      other _ 12 (by decide) (by decide), other _ 11 (by decide) (by decide), other _ 10 (by decide) (by decide)]
    generalize (((((g.write_on 0 0).write_on 1 0).write_on 2 0).write_on 3 0).write_on 4 0).write_on 5 0 = g1
    generalize h2 : g1.write_on 6 0 = g2
    generalize h3 : g2.write_on 7 0 = g3
    generalize h4 : g3.write_on 8 0 = g4
    have a2 : g2.ch2 = g1.ch2.write_nr1 0 g1.cc := by rw [← h2]; exact (c g1 6 (by decide)).2.1
    have a3 : g3.ch2 = g2.ch2.write_nr2 0 := by rw [← h3]; exact (c g2 7 (by decide)).2.1
    have a4 : g4.ch2 = g3.ch2.write_nr3 0 := by rw [← h4]; exact (c g3 8 (by decide)).2.1
    have c2 : g2.cc = g1.cc := by rw [← h2]; exact cc g1 6 (by decide)
    have c3 : g3.cc = g1.cc := by rw [← h3, ← c2]; exact cc g2 7 (by decide)
    have c4 : g4.cc = g1.cc := by rw [← h4, ← c3]; exact cc g3 8 (by decide)
    have a5 : (g4.write_on 9 0).ch2 = (g4.write_nr24 0).ch2 := (c g4 9 (by decide)).2.1
    have n := Gsr.write_nr24_zero g4
    have w2 := Square.write_nr2_zero g2.ch2
    have w3 := Square.write_freq_keeps g3.ch2 ((g3.ch2.freq &&& 0x700) ||| (0 : UInt8).toUInt16)
    have l4 : g4.ch2.length = g1.ch2.length.write_nr1 0 0x3F g1.ch2.nr4 g1.cc := by
      rw [a4]
      refine w3.2.1.trans ?_
      rw [a3, w2.2.2, a2]
      rfl
    have m4 : g4.ch2.master = false := by
      rw [a4]
      refine w3.1.trans ?_
      rw [a3]; exact w2.1
    have n4 : g4.ch2.env.nr2 = 0 := by
      rw [a4]
      refine (congrArg Envelope.nr2 w3.2.2).trans ?_
      rw [a3]; exact w2.2.1
    rw [a5]
    refine ⟨n.1.trans m4, (congrArg Envelope.nr2 n.2.1).trans n4, ?_⟩
    rw [n.2.2, l4, c4]
    exact Length.filled _ _ _ _ _ (Or.inl rfl)
  -- channel 3
  have s3 : (g.write_zeros 0 NR52).ch3.Silent := by
    have other : ∀ (h : Gsr) (r : Nat) (hr : r < 22), r < 10 ∨ 15 ≤ r → (h.write_on r 0).ch3 = h.ch3 := by
      intro h r hr o
      rw [(c h r hr).2.2.1]
      unfold zero3
      rw [if_neg (by omega)]
    rw [e, other _ 21 (by decide) (by decide), other _ 20 (by decide) (by decide), other _ 19 (by decide) (by decide),
      other _ 18 (by decide) (by decide), other _ 17 (by decide) (by decide), other _ 16 (by decide) (by decide),
      other _ 15 (by decide) (by decide)]
    generalize (((((((((g.write_on 0 0).write_on 1 0).write_on 2 0).write_on 3 0).write_on 4 0
      ).write_on 5 0).write_on 6 0).write_on 7 0).write_on 8 0).write_on 9 0 = g1
    generalize h2 : g1.write_on 10 0 = g2
    generalize h3 : g2.write_on 11 0 = g3
    generalize h4 : g3.write_on 12 0 = g4
    generalize h5 : g4.write_on 13 0 = g5
    have z : ((0 : UInt8) &&& 0x80 != 0) = false := by decide
    have z' : ((0 : UInt8) &&& 0x80 == 0) = true := by decide
    have a2 : g2.ch3 = ({ g1.ch3 with dac := false } : Wave).stop := by
      rw [← h2]; refine (c g1 10 (by decide)).2.2.1.trans ?_; rfl
    have a3 : g3.ch3 = { g2.ch3 with length := g2.ch3.length.write_nr1 0 0xFF g2.ch3.nr4 g2.cc } := by
      rw [← h3]; exact (c g2 11 (by decide)).2.2.1
    have a4 : g4.ch3.master = g3.ch3.master ∧ g4.ch3.dac = g3.ch3.dac
        ∧ g4.ch3.length = g3.ch3.length ∧ g4.ch3.nr4 = g3.ch3.nr4 := by
      rw [← h4, (c g3 12 (by decide)).2.2.1]; exact ⟨rfl, rfl, rfl, rfl⟩
    have a5 : g5.ch3.master = g4.ch3.master ∧ g5.ch3.dac = g4.ch3.dac
        ∧ g5.ch3.length = g4.ch3.length ∧ g5.ch3.nr4 = g4.ch3.nr4 := by
      rw [← h5, (c g4 13 (by decide)).2.2.1]; exact ⟨rfl, rfl, rfl, rfl⟩
    have c2 : g2.cc = g1.cc := by rw [← h2]; exact cc g1 10 (by decide)
    have c3 : g3.cc = g1.cc := by rw [← h3, ← c2]; exact cc g2 11 (by decide)
    have c4 : g4.cc = g1.cc := by rw [← h4, ← c3]; exact cc g3 12 (by decide)
    have c5 : g5.cc = g1.cc := by rw [← h5, ← c4]; exact cc g4 13 (by decide)
    have a6 : (g5.write_on 14 0).ch3
        = { g5.ch3 with length := (g5.ch3.length.write_nr4 g5.ch3.nr4 0 0xFF g5.cc).1,
                        nr4 := 0 } := by
      refine (c g5 14 (by decide)).2.2.1.trans ?_
      show (g5.write_nr34 0).ch3 = _
      have z7 : ((0 : UInt8) &&& 0x7F) = 0 := by decide
      unfold Gsr.write_nr34
      rw [Length.write_nr4_zero]
      simp only [z', z7, Bool.true_or, if_true, Bool.false_eq_true, if_false]
    rw [a6]
    refine ⟨?_, ?_, ?_⟩
    · show g5.ch3.master = false
      rw [a5.1, a4.1, a3, a2]; rfl
    · show g5.ch3.dac = false
      rw [a5.2.1, a4.2.1, a3, a2]; rfl
    · show (g5.ch3.length.write_nr4 g5.ch3.nr4 0 0xFF g5.cc).1 = { cd := OFF, count := 256 }
      have l : g5.ch3.length = g2.ch3.length.write_nr1 0 0xFF g2.ch3.nr4 g1.cc := by
        rw [a5.2.2.1, a4.2.2.1, a3, c2]
      rw [l, c5]
      exact Length.filled _ _ _ _ _ (Or.inr rfl)
  -- channel 4
  have s4 : (g.write_zeros 0 NR52).ch4.Silent := by
    have other : ∀ (h : Gsr) (r : Nat) (hr : r < 22), r < 16 ∨ 20 ≤ r → (h.write_on r 0).ch4 = h.ch4 := by
      intro h r hr o
      rw [(c h r hr).2.2.2]
      match r, hr, o with
      | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _
      | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ => rfl
      | 16, _, o | 17, _, o | 18, _, o | 19, _, o => exact absurd o (by omega)
      | 20, _, _ | 21, _, _ => rfl
      | n + 22, hr, _ => exact absurd hr (by omega)
    rw [e, other _ 21 (by decide) (by decide), other _ 20 (by decide) (by decide)]
    generalize (((((((((((((((g.write_on 0 0).write_on 1 0).write_on 2 0).write_on 3 0).write_on 4 0
      ).write_on 5 0).write_on 6 0).write_on 7 0).write_on 8 0).write_on 9 0).write_on 10 0
      ).write_on 11 0).write_on 12 0).write_on 13 0).write_on 14 0).write_on 15 0 = g1
    generalize h2 : g1.write_on 16 0 = g2
    generalize h3 : g2.write_on 17 0 = g3
    generalize h4 : g3.write_on 18 0 = g4
    have z' : ((0 : UInt8) &&& 0x80 == 0) = true := by decide
    have a2 : g2.ch4 = { g1.ch4 with length := g1.ch4.length.write_nr1 0 0x3F g1.ch4.nr4 g1.cc } := by
      rw [← h2]; exact (c g1 16 (by decide)).2.2.2
    have a3 : g3.ch4.master = false ∧ g3.ch4.env.nr2 = 0 ∧ g3.ch4.length = g2.ch4.length
        ∧ g3.ch4.nr4 = g2.ch4.nr4 := by
      have o := Envelope.write_nr2_zero g2.ch4.env
      have a : g3.ch4 = ({ g2.ch4 with env := (g2.ch4.env.write_nr2 0).1 } : Noise).stop := by
        rw [← h3]
        refine (c g2 17 (by decide)).2.2.2.trans ?_
        show (g2.write_noise 17 0).ch4 = _
        unfold Gsr.write_noise
        simp only [o.1, if_true]
      rw [a]
      exact ⟨rfl, o.2, rfl, rfl⟩
    have a4 : g4.ch4.master = g3.ch4.master ∧ g4.ch4.env = g3.ch4.env
        ∧ g4.ch4.length = g3.ch4.length ∧ g4.ch4.nr4 = g3.ch4.nr4 := by
      rw [← h4, (c g3 18 (by decide)).2.2.2]
      show (g3.write_noise 18 0).ch4.master = _ ∧ (g3.write_noise 18 0).ch4.env = _
        ∧ (g3.write_noise 18 0).ch4.length = _ ∧ (g3.write_noise 18 0).ch4.nr4 = _
      have keep : ∀ x : Noise, x.shift.master = x.master ∧ x.shift.env = x.env
          ∧ x.shift.length = x.length ∧ x.shift.nr4 = x.nr4 := by
        intro x
        unfold Noise.shift
        split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      unfold Gsr.write_noise
      dsimp only
      split
      · exact ⟨(keep _).1, (keep _).2.1, (keep _).2.2.1, (keep _).2.2.2⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
    have c2 : g2.cc = g1.cc := by rw [← h2]; exact cc g1 16 (by decide)
    have c3 : g3.cc = g1.cc := by rw [← h3, ← c2]; exact cc g2 17 (by decide)
    have c4 : g4.cc = g1.cc := by rw [← h4, ← c3]; exact cc g3 18 (by decide)
    have a5 : (g4.write_on 19 0).ch4
        = { g4.ch4 with length := (g4.ch4.length.write_nr4 g4.ch4.nr4 0 0x3F g4.cc).1, nr4 := 0 } := by
      refine (c g4 19 (by decide)).2.2.2.trans ?_
      show (g4.write_nr44 0).ch4 = _
      have z7 : ((0 : UInt8) &&& 0x7F) = 0 := by decide
      unfold Gsr.write_nr44
      rw [Length.write_nr4_zero]
      simp only [z', z7, if_true, Bool.false_eq_true, if_false]
    rw [a5]
    refine ⟨?_, ?_, ?_⟩
    · show g4.ch4.master = false
      rw [a4.1]; exact a3.1
    · show g4.ch4.env.nr2 = 0
      rw [a4.2.1]; exact a3.2.1
    · show (g4.ch4.length.write_nr4 g4.ch4.nr4 0 0x3F g4.cc).1 = { cd := OFF, count := 64 }
      have l : g4.ch4.length = g1.ch4.length.write_nr1 0 0x3F g1.ch4.nr4 g1.cc := by
        rw [a4.2.2.1, a3.2.2.1, a2]
      rw [l, c4]
      exact Length.filled _ _ _ _ _ (Or.inl rfl)
  refine ⟨s1, s2, s3, s4, fun i hi => ?_⟩
  have h := Gsr.write_zeros_regs NR52 g 0 i hi (by decide)
  rw [h]
  have n : NR52 = 22 := rfl
  rw [n]
  by_cases c : i < 22
  · rw [if_pos ⟨by omega, by omega⟩, if_pos c]
  · have e : ¬ (0 ≤ i ∧ i < 0 + 22) := fun ⟨_, y⟩ => c (by omega)
    rw [if_neg e, if_neg c]

theorem Gsr.write_on_zero_cgb (g : Gsr) (r : Nat) (hr : r < 22) : (g.write_on r 0).cgb = g.cgb := by
  obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := g
  match r, hr with
  | 0, _ => obtain ⟨scd, shadow, nr0, neg⟩ := sw; cases neg <;> rfl
  | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ => rfl
  | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ => rfl
  | n + 22, h => exact absurd h (by omega)

theorem Gsr.write_zeros_cgb (n : Nat) : ∀ (g : Gsr) (a : Nat), a + n ≤ 22 →
    (g.write_zeros a n).cgb = g.cgb := by
  induction n with
  | zero => intro g a _; rfl
  | succ n ih =>
    intro g a h
    show ((g.write_on a 0).write_zeros (a + 1) n).cgb = _
    rw [ih _ (a + 1) (by omega), Gsr.write_on_zero_cgb g a (by omega)]

/-- A silenced channel's counter after `power_off`: 0 on a CGB, what it held on a DMG. -/
def kept (cgb : Bool) (now : UInt16) : Length := { cd := OFF, count := if cgb then 0 else now }

theorem Gsr.power_off_spec (g : Gsr) :
    let g' := g.power_off
    (g'.ch1.master = false ∧ g'.ch1.env.nr2 = 0
        ∧ g'.ch1.length = kept g.cgb (g.ch1.length.remaining g.cc))
      ∧ (g'.ch2.master = false ∧ g'.ch2.env.nr2 = 0
        ∧ g'.ch2.length = kept g.cgb (g.ch2.length.remaining g.cc))
      ∧ (g'.ch3.master = false ∧ g'.ch3.dac = false
        ∧ g'.ch3.length = kept g.cgb (g.ch3.length.remaining g.cc))
      ∧ (g'.ch4.master = false ∧ g'.ch4.env.nr2 = 0
        ∧ g'.ch4.length = kept g.cgb (g.ch4.length.remaining g.cc))
      ∧ g'.regs = (g.write_zeros 0 NR52).regs := by
  have s := g.write_zeros_spec
  have c : (g.write_zeros 0 NR52).cgb = g.cgb := Gsr.write_zeros_cgb NR52 g 0 (by decide)
  dsimp only at s ⊢
  unfold Gsr.power_off kept
  dsimp only
  generalize g.ch1.length.remaining g.cc = l1
  generalize g.ch2.length.remaining g.cc = l2
  generalize g.ch3.length.remaining g.cc = l3
  generalize g.ch4.length.remaining g.cc = l4
  generalize g.write_zeros 0 NR52 = z at s c ⊢
  obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ⟨cd1, p1, po1, du1, hi1, e1, ⟨lc1, ln1⟩, n41, m1, r1⟩,
    ⟨cd2, p2, po2, du2, hi2, e2, ⟨lc2, ln2⟩, n42, m2, r2⟩, sw,
    ⟨d3, n33, n43, ⟨lc3, ln3⟩, cd3, j3, po3, sh3, b3, m3⟩,
    ⟨e4, ⟨lc4, ln4⟩, n34, rg4, cd4, lv4, n44, m4⟩⟩ := z
  obtain ⟨⟨a1, b1, c1⟩, ⟨a2, b2, c2⟩, ⟨a3, b3', c3⟩, ⟨a4, b4, c4⟩, _⟩ := s
  dsimp only at c a1 b1 c1 a2 b2 c2 a3 b3' c3 a4 b4 c4
  injection c1 with x1 y1
  injection c2 with x2 y2
  injection c3 with x3 y3
  injection c4 with x4 y4
  subst c x1 y1 x2 y2 x3 y3 x4 y4
  cases hc : g.cgb
  · exact ⟨⟨a1, b1, rfl⟩, ⟨a2, b2, rfl⟩, ⟨a3, b3', rfl⟩, ⟨a4, b4, rfl⟩, rfl⟩
  · exact ⟨⟨a1, b1, rfl⟩, ⟨a2, b2, rfl⟩, ⟨a3, b3', rfl⟩, ⟨a4, b4, rfl⟩, rfl⟩

/-- **NR52 power-off.** Every channel stops with its DAC off, NR10-NR51 are 0, NR52 reads $70 and
wave RAM is untouched. A CGB's length counters are 0; a DMG's keep their values (gbdev wiki,
"Gameboy sound hardware", "Differences"; Pan Docs, NR52). -/
theorem Gsr.power_off_reg (g : Gsr) (v : UInt8) (hv : v &&& 0x80 = 0) (on : g.enabled = true) :
    let g' := g.write 0xFF26 v
    g'.enabled = false ∧ g'.read 0xFF26 = 0x70
      ∧ (g'.ch1.master = false ∧ g'.ch1.env.nr2 = 0
        ∧ g'.ch1.length = kept g.cgb (g.ch1.length.remaining g.cc))
      ∧ (g'.ch2.master = false ∧ g'.ch2.env.nr2 = 0
        ∧ g'.ch2.length = kept g.cgb (g.ch2.length.remaining g.cc))
      ∧ (g'.ch3.master = false ∧ g'.ch3.dac = false
        ∧ g'.ch3.length = kept g.cgb (g.ch3.length.remaining g.cc))
      ∧ (g'.ch4.master = false ∧ g'.ch4.env.nr2 = 0
        ∧ g'.ch4.length = kept g.cgb (g.ch4.length.remaining g.cc))
      ∧ ∀ i, (hi : i < 0x30) → g'.regs[i] = if i < 0x16 then (0 : UInt8) else g.regs[i] := by
  have w : g.write 0xFF26 v = { g.power_off with enabled := false } := by
    have c : ((decide ((0xFF26 : UInt16) < 0xFF10) || decide ((0xFF26 : UInt16) > 0xFF3F)) = true)
        = False := by apply eq_false; decide
    have r : ((0xFF26 : UInt16) - 0xFF10).toNat = 22 := by decide
    unfold Gsr.write
    simp only [c, if_false, r]
    have n : ¬ 22 ≥ WAVE_RAM := by decide
    have m : (22 == NR52) = true := by decide
    have z : (v &&& 0x80 != 0) = false := by simp [hv]
    simp only [n, if_false, m, if_true, z]
    unfold Gsr.write_power
    have ne : (false == g.enabled) = false := by rw [on]; rfl
    simp only [ne, Bool.false_eq_true, if_false]
  intro g'
  have s := g.power_off_spec
  have rg : ∀ i, (hi : i < 0x30) → (g.write_zeros 0 NR52).regs[i]
      = if i < 0x16 then (0 : UInt8) else g.regs[i] := (g.write_zeros_spec).2.2.2.2
  have e : g' = { g.power_off with enabled := false } := w
  dsimp only at s
  generalize g.power_off = z at e s
  obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en', regs, ch1, ch2, sw, ch3, ch4⟩ := z
  have q : ∀ h : Gsr, h.enabled = false → h.read 0xFF26 = 0x70 := by
    intro h he
    have a : (0xFF26 : UInt16) = 0xFF10 + UInt16.ofNat (⟨22, by decide⟩ : Fin 48).val := by decide
    rw [a, h.read_reg]
    have n : ¬ 22 ≥ WAVE_RAM := by decide
    rw [if_neg n, if_pos (by decide)]
    unfold Gsr.read_nr52
    simp [he]
  rw [e]
  refine ⟨rfl, q _ rfl, s.1, s.2.1, s.2.2.1, s.2.2.2.1, fun i hi => ?_⟩
  rw [← rg i hi]
  exact congrArg (fun (v : Vector UInt8 0x30) => v[i]) s.2.2.2.2

/-- A DMG counter that is not running comes through a power-off unchanged. -/
theorem Length.remaining_stopped (l : Length) (cc : UInt16) (h : l.cd = OFF) :
    l.remaining cc = l.count := by
  unfold Length.remaining
  have o : (l.cd != OFF) = false := by rw [h]; decide
  simp only [o, Bool.false_eq_true, if_false]

/-- NR52 power-on leaves the length counters as they are, so what a DMG was told while off stays. -/
theorem Gsr.power_on_keeps_lengths (g : Gsr) :
    g.reset.ch1.length = g.ch1.length ∧ g.reset.ch2.length = g.ch2.length
      ∧ g.reset.ch3.length = g.ch3.length ∧ g.reset.ch4.length = g.ch4.length :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Powered off, a CGB ignores every register write. -/
theorem Gsr.write_off_cgb (g : Gsr) (h : g.cgb = true) (reg : Nat) (v : UInt8) :
    g.write_off reg v = g := by
  unfold Gsr.write_off; simp [h]

/-! ## Length counters -/

/-- While enabled, a counter holding `count` is this far from expiry: at the `count`-th multiple of
$2000 of the APU clock. -/
theorem Length.until_toInt (count cc : UInt16) (h : count.toNat ≤ 256) :
    (Length.until_ count cc).toInt = count.toNat * 8192 - (cc.toNat % 8192 : Nat) := by
  have m : (cc &&& 0x1FFF).toNat = cc.toNat % 8192 := by
    have a : (0x1FFF : UInt16).toNat = 2 ^ 13 - 1 := rfl
    rw [UInt16.toNat_and, a, and_mask]
  have s : ∀ n : Fin 257, (Int32.ofNat n.val <<< 13).toInt = n.val * 8192 := by decide +kernel
  have s' := s ⟨count.toNat, by omega⟩
  dsimp only at s'
  unfold Length.until_
  rw [Int32.toInt_sub, toInt_i32u16, m]
  have e : i32u16 count <<< 13 = Int32.ofNat count.toNat <<< 13 := rfl
  rw [e, s']
  exact Int.bmod_eq_of_le (by omega) (by omega)

def Square.ticked (s : Square) : Square := s.step_duty.step_envelope_and_length

/-- `n` steps of a countdown that is `d` from expiry. -/
theorem Length.step_cases (l : Length) (d : Nat) (h : l.cd.toInt = d) (hd : 0 < d)
    (ho : d < 2147483647) :
    (d = 1 → l.step = ({ cd := OFF, count := 0 }, true)) ∧
    (1 < d → l.step = ({ l with cd := l.cd - 1 }, false) ∧ (l.cd - 1).toInt = (d - 1 : Nat)) := by
  have ne : l.cd ≠ OFF := by apply ne_OFF_of_toInt_lt; omega
  have a : (l.cd == OFF) = false := by simpa using ne
  have p : (l.cd - 1).toInt = l.cd.toInt - 1 := toInt_pred (by omega)
  constructor
  · intro e
    have b : decide (l.cd - 1 ≤ 0) = true := by
      apply decide_eq_true; rw [le_zero_iff, p]; omega
    unfold Length.step due
    simp [a, b]
  · intro e
    have b : decide (l.cd - 1 ≤ 0) = false := by
      apply decide_eq_false; rw [le_zero_iff, p]; omega
    unfold Length.step due
    refine ⟨by simp [a, b], by omega⟩

/-- A channel's flag and length counter under `n` steps, when only the length unit can clear the
flag. `get` reads them; each step runs the unit once. -/
theorem expiry {S : Type} (f : S → S) (len : S → Length) (on : S → Bool)
    (hl : ∀ s, len (f s) = (len s).step.1)
    (ho : ∀ s, on (f s) = if (len s).step.2 then false else on s) (n : Nat) :
    ∀ (s : S) (d : Nat), (len s).cd.toInt = d → 0 < d → d < 2147483647 →
      on (Nat.repeat f n s) = (on s && decide (n < d)) ∧
      (d ≤ n → len (Nat.repeat f n s) = { cd := OFF, count := 0 }) := by
  have shift : ∀ n s, Nat.repeat f (n + 1) s = Nat.repeat f n (f s) := by
    intro n
    induction n with
    | zero => intro s; rfl
    | succ n ih => intro s; show f (Nat.repeat f (n + 1) s) = f (Nat.repeat f n (f s)); rw [ih]
  have idle : ∀ n s, len s = { cd := OFF, count := 0 } →
      on (Nat.repeat f n s) = on s ∧ len (Nat.repeat f n s) = { cd := OFF, count := 0 } := by
    intro n
    induction n with
    | zero => intro s h; exact ⟨rfl, h⟩
    | succ n ih =>
      intro s h
      have st : (len s).step = ({ cd := OFF, count := 0 }, false) := by rw [h]; rfl
      have h' : len (f s) = { cd := OFF, count := 0 } := by rw [hl, st]
      have o : on (f s) = on s := by rw [ho, st]; rfl
      rw [shift]
      exact ⟨(ih _ h').1.trans o, (ih _ h').2⟩
  induction n with
  | zero =>
    intro s d _ hd _
    refine ⟨?_, fun h => absurd h (Nat.not_le_of_gt (by assumption))⟩
    show on s = (on s && decide (0 < d))
    simp [hd]
  | succ n ih =>
    intro s d h hd hm
    have c := Length.step_cases (len s) d h hd hm
    rw [shift]
    by_cases one : d = 1
    · have st := c.1 one
      have h' : len (f s) = { cd := OFF, count := 0 } := by rw [hl, st]
      have o : on (f s) = false := by rw [ho, st]; rfl
      have i := idle n _ h'
      refine ⟨?_, fun _ => i.2⟩
      rw [i.1, o]
      have : ¬ n + 1 < d := by omega
      simp [this]
    · have st := c.2 (by omega)
      have h' : (len (f s)).cd.toInt = (d - 1 : Nat) := by rw [hl, st.1]; exact st.2
      have o : on (f s) = on s := by rw [ho, st.1]; rfl
      have i := ih (f s) (d - 1) h' (by omega) (by omega)
      refine ⟨?_, fun hn => i.2 (Nat.sub_le_iff_le_add.mpr hn)⟩
      rw [i.1, o]
      have : (n < d - 1) = (n + 1 < d) := propext Nat.lt_sub_iff_add_lt
      simp only [this]

theorem Gsr.step_square1_others (g : Gsr) :
    g.step_square1.ch2 = g.ch2 ∧ g.step_square1.ch3 = g.ch3 ∧ g.step_square1.ch4 = g.ch4
      ∧ g.step_square1.regs = g.regs ∧ g.step_square1.cc = g.cc := by
  have f : ∀ h : Gsr, h.sweep_frequency.1.ch2 = h.ch2 ∧ h.sweep_frequency.1.ch3 = h.ch3
      ∧ h.sweep_frequency.1.ch4 = h.ch4 ∧ h.sweep_frequency.1.regs = h.regs
      ∧ h.sweep_frequency.1.cc = h.cc := by
    intro h
    unfold Gsr.sweep_frequency
    dsimp only
    split <;> split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have s : ∀ h : Gsr, h.step_sweep.ch2 = h.ch2 ∧ h.step_sweep.ch3 = h.ch3
      ∧ h.step_sweep.ch4 = h.ch4 ∧ h.step_sweep.regs = h.regs ∧ h.step_sweep.cc = h.cc := by
    intro h
    obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := h
    unfold Gsr.step_sweep
    dsimp only
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    dsimp only
    split
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact (f _).1.trans (f _).1
      · exact (f _).2.1.trans (f _).2.1
      · exact (f _).2.2.1.trans (f _).2.2.1
      · exact (f _).2.2.2.1.trans (f _).2.2.2.1
      · exact (f _).2.2.2.2.trans (f _).2.2.2.2
    · exact f _
  unfold Gsr.step_square1
  exact s _

/-- `step_square2` on any state: channel 2 ticks, the rest stays. -/
theorem Gsr.step_square2_fields (h : Gsr) :
    h.step_square2.ch2 = h.ch2.ticked ∧ h.step_square2.ch3 = h.ch3 ∧ h.step_square2.ch4 = h.ch4
      ∧ h.step_square2.regs = h.regs ∧ h.step_square2.cc = h.cc :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `step_wave` on channel 3 alone. -/
def Wave.ticked (regs : Vector UInt8 0x30) (w : Wave) : Wave :=
  let t := w.gen1 regs
  let r := t.length.step
  if r.2 then ({ t with length := r.1 } : Wave).stop else { t with length := r.1 }

def Noise.ticked (n : Noise) : Noise :=
  let t := n.gen1
  let t := { t with env := t.env.step }
  let r := t.length.step
  if r.2 then ({ t with length := r.1 } : Noise).stop else { t with length := r.1 }

theorem Gsr.step_wave_fields (h : Gsr) :
    h.step_wave.ch2 = h.ch2 ∧ h.step_wave.ch3 = h.ch3.ticked h.regs ∧ h.step_wave.ch4 = h.ch4
      ∧ h.step_wave.regs = h.regs ∧ h.step_wave.cc = h.cc :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Gsr.step_noise_fields (h : Gsr) :
    h.step_noise.ch2 = h.ch2 ∧ h.step_noise.ch3 = h.ch3 ∧ h.step_noise.ch4 = h.ch4.ticked
      ∧ h.step_noise.regs = h.regs ∧ h.step_noise.cc = h.cc :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Gsr.step_fields (g : Gsr) :
    g.step.ch2 = g.ch2.ticked ∧ g.step.ch3 = g.ch3.ticked g.regs ∧ g.step.ch4 = g.ch4.ticked
      ∧ g.step.regs = g.regs ∧ g.step.cc = (g.cc + 1) &&& 0x7FFF := by
  have e : g.step = (Gsr.step_square1 { g with cc := (g.cc + 1) &&& 0x7FFF }
      ).step_square2.step_wave.step_noise := rfl
  have h := Gsr.step_square1_others { g with cc := (g.cc + 1) &&& 0x7FFF }
  rw [e]
  generalize Gsr.step_square1 { g with cc := (g.cc + 1) &&& 0x7FFF } = a at h ⊢
  have s2 := a.step_square2_fields
  generalize a.step_square2 = b at s2 ⊢
  have s3 := b.step_wave_fields
  generalize b.step_wave = c at s3 ⊢
  have s4 := c.step_noise_fields
  generalize c.step_noise = d at s4 ⊢
  dsimp only at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [s4.1, s3.1, s2.1, h.1]
  · rw [s4.2.1, s3.2.1, s2.2.1, s2.2.2.2.1, h.2.1, h.2.2.2.1]
  · rw [s4.2.2.1, s3.2.2.1, s2.2.2.1, h.2.2.1]
  · rw [s4.2.2.2.1, s3.2.2.2.1, s2.2.2.2.1, h.2.2.2.1]
  · rw [s4.2.2.2.2, s3.2.2.2.2, s2.2.2.2.2, h.2.2.2.2]

theorem Gsr.step_ch2 (g : Gsr) : g.step.ch2 = g.ch2.ticked := g.step_fields.1

theorem Gsr.step_others (g : Gsr) :
    g.step.ch3 = g.ch3.ticked g.regs ∧ g.step.ch4 = g.ch4.ticked ∧ g.step.regs = g.regs
      ∧ g.step.cc = (g.cc + 1) &&& 0x7FFF := g.step_fields.2

theorem Gsr.steps_succ' (n : Nat) (g : Gsr) : g.steps (n + 1) = (g.steps n).step := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => exact ih g.step

theorem Gsr.steps_ch2 (n : Nat) (g : Gsr) : (g.steps n).ch2 = Nat.repeat Square.ticked n g.ch2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Gsr.steps_succ', Gsr.step_ch2, ih]; rfl

theorem Gsr.steps_ch34 (n : Nat) (g : Gsr) :
    (g.steps n).ch3 = Nat.repeat (Wave.ticked g.regs) n g.ch3
      ∧ (g.steps n).ch4 = Nat.repeat Noise.ticked n g.ch4 ∧ (g.steps n).regs = g.regs := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    rw [Gsr.steps_succ']
    have h := (g.steps n).step_others
    refine ⟨?_, ?_, h.2.2.1.trans ih.2.2⟩
    · rw [h.1, ih.1, ih.2.2]; rfl
    · rw [h.2.1, ih.2.1]; rfl

/-- **The length counter stops channel 2 exactly when it expires**: with the counter `d` steps from
expiry and no register write, after `n` steps the channel is on iff it was and `n < d`. -/
theorem Gsr.length_ch2 (g : Gsr) (n d : Nat) (h : g.ch2.length.cd.toInt = d) (hd : 0 < d)
    (ho : d < 2147483647) :
    (g.steps n).ch2.master = (g.ch2.master && decide (n < d))
      ∧ (d ≤ n → (g.steps n).ch2.length = { cd := OFF, count := 0 }) := by
  rw [Gsr.steps_ch2]
  refine expiry Square.ticked Square.length Square.master (fun s => ?_) (fun s => ?_) n g.ch2 d h hd ho
  · unfold Square.ticked
    have k := (Square.step_duty_keeps s).2.1
    show s.step_duty.length.step.1 = _
    rw [k]
  · unfold Square.ticked
    have k := Square.step_duty_keeps s
    show (if s.step_duty.length.step.2 then false else s.step_duty.master) = _
    rw [k.2.1, k.2.2]

theorem Gsr.length_ch3 (g : Gsr) (n d : Nat) (h : g.ch3.length.cd.toInt = d) (hd : 0 < d)
    (ho : d < 2147483647) :
    (g.steps n).ch3.master = (g.ch3.master && decide (n < d))
      ∧ (d ≤ n → (g.steps n).ch3.length = { cd := OFF, count := 0 }) := by
  rw [(g.steps_ch34 n).1]
  have l : ∀ w : Wave, (w.ticked g.regs).length = w.length.step.1 ∧
      (w.ticked g.regs).master = if w.length.step.2 then false else w.master := by
    intro w
    have k := Wave.gen1_length w g.regs
    have m : (w.gen1 g.regs).master = w.master := by
      unfold Wave.gen1; dsimp only; split <;> rfl
    unfold Wave.ticked
    dsimp only
    rw [k]
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, m⟩
  exact expiry (Wave.ticked g.regs) Wave.length Wave.master (fun w => (l w).1) (fun w => (l w).2)
    n g.ch3 d h hd ho

theorem Gsr.length_ch4 (g : Gsr) (n d : Nat) (h : g.ch4.length.cd.toInt = d) (hd : 0 < d)
    (ho : d < 2147483647) :
    (g.steps n).ch4.master = (g.ch4.master && decide (n < d))
      ∧ (d ≤ n → (g.steps n).ch4.length = { cd := OFF, count := 0 }) := by
  rw [(g.steps_ch34 n).2.1]
  have l : ∀ s : Noise, s.ticked.length = s.length.step.1 ∧
      s.ticked.master = if s.length.step.2 then false else s.master := by
    intro s
    have k := (Noise.gen1_keeps s).2.1
    have m := (Noise.gen1_keeps s).2.2
    unfold Noise.ticked
    dsimp only
    rw [k]
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, m⟩
  exact expiry Noise.ticked Noise.length Noise.master (fun s => (l s).1) (fun s => (l s).2)
    n g.ch4 d h hd ho

/-- The NRx4 write's extra clock turns the channel off exactly when it takes the counter to 0. -/
theorem Length.write_nr4_expired (l : Length) (old new : UInt8) (mask cc : UInt16) :
    (l.write_nr4 old new mask cc).2 = true →
      (new &&& 0x40 != 0) = true ∧ (old &&& 0x40 == 0) = true := by
  unfold Length.write_nr4
  dsimp only
  intro h
  have a := (Bool.and_eq_true_iff.mp h).1
  have b := (Bool.and_eq_true_iff.mp a).1
  exact Bool.and_eq_true_iff.mp b

/-! ## The frame sequencer

r717 has none that DIV steps: bits 12-14 of `cc` are the position, and `cc` advances by one each
APU step (two dots) modulo $8000. -/

theorem Gsr.step_cc (g : Gsr) : g.step.cc.toNat = (g.cc.toNat + 1) % 0x8000 := by
  rw [g.step_others.2.2.2, cc_step, UInt16.toNat_ofNat']
  omega

theorem Gsr.steps_cc (n : Nat) (g : Gsr) (h : g.cc.toNat < 0x8000) :
    (g.steps n).cc.toNat = (g.cc.toNat + n) % 0x8000 := by
  induction n with
  | zero => show g.cc.toNat = _; omega
  | succ n ih => rw [Gsr.steps_succ', Gsr.step_cc, ih]; omega

/-- Two dots are one step, whichever half the unit is in. -/
theorem Gsr.ticks_two (g : Gsr) (hs : g.skip = 0) :
    g.tick.tick = { g.step with dot_phase := g.dot_phase } := by
  cases hp : g.dot_phase
  · have t : g.tick = { g with dot_phase := true } := by
      unfold Gsr.tick; simp [hp]
    have u : ({ g with dot_phase := true } : Gsr).tick
        = ({ g with dot_phase := false, skip := g.skip } : Gsr).step := by
      unfold Gsr.tick; simp [hs]
    rw [t, u, Gsr.step_dots]
    have k := (Gsr.step_keeps_dots g).2
    generalize g.step = x at k ⊢
    obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := x
    dsimp only at k ⊢
    rw [k]
  · rw [Gsr.tick_tick g hp hs]
    have k := (Gsr.step_keeps_dots g).1
    generalize g.step = x at k ⊢
    obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := x
    dsimp only at k ⊢
    rw [k, hp]

theorem Gsr.ticks_steps (n : Nat) (g : Gsr) (hs : g.skip = 0) :
    g.ticks (2 * n) = { g.steps n with dot_phase := g.dot_phase } := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have e : g.ticks (2 * (n + 1)) = g.tick.tick.ticks (2 * n) := rfl
    have e2 : g.steps (n + 1) = g.step.steps n := rfl
    have s := (Gsr.step_keeps_dots g).2
    rw [e, Gsr.ticks_two g hs, e2]
    generalize g.step = y at s ⊢
    have d : ∀ (m : Nat) (x : Gsr) (p : Bool),
        ({ x with dot_phase := p } : Gsr).steps m = { x.steps m with dot_phase := p } := by
      intro m
      induction m with
      | zero => intro x p; rfl
      | succ m ih2 =>
        intro x p
        have q : ({ x with dot_phase := p } : Gsr).step = { x.step with dot_phase := p } := by
          have r := Gsr.step_dots x p x.skip
          have r' : ({ x with dot_phase := p, skip := x.skip } : Gsr) = { x with dot_phase := p } := rfl
          rw [r'] at r
          rw [r]
          have k := (Gsr.step_keeps_dots x).2
          generalize x.step = y at k ⊢
          obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := y
          dsimp only at k ⊢
          rw [k]
        show ({ x with dot_phase := p } : Gsr).step.steps m = { x.step.steps m with dot_phase := p }
        rw [q, ih2]
    rw [ih { y with dot_phase := g.dot_phase } (s.trans hs), d]

/-- **The frame sequencer's period** is $10000 dots ($8000 APU steps, 1/64 s): after that many
ticks with no write the clock is back, and after fewer steps it is not. -/
theorem Gsr.sequencer_period (g : Gsr) (hs : g.skip = 0) (h : g.cc.toNat < 0x8000) :
    (g.ticks 0x10000).cc = g.cc ∧ ∀ n, 0 < n → n < 0x8000 → (g.ticks (2 * n)).cc ≠ g.cc := by
  have at_ : ∀ n, (g.ticks (2 * n)).cc = (g.steps n).cc := by
    intro n; rw [Gsr.ticks_steps n g hs]
  constructor
  · apply UInt16.toNat_inj.mp
    have e : (0x10000 : Nat) = 2 * 0x8000 := by decide
    rw [e, at_, Gsr.steps_cc _ _ h]
    omega
  · intro n h0 h1 e
    have c := congrArg UInt16.toNat e
    rw [at_, Gsr.steps_cc _ _ h] at c
    omega

/-! ## `WF` holds in every state the console can reach -/

theorem Gsr.WF_move_clock {g : Gsr} (w : g.WF) (d : Int32) : (g.move_clock d).WF := w

theorem Gsr.WF_div_reset {g : Gsr} (w : g.WF) : g.div_reset.WF := w

theorem Gsr.WF_set_double_speed {g : Gsr} (w : g.WF) (ds : Bool) : (g.set_double_speed ds).WF := by
  unfold Gsr.set_double_speed
  split
  · exact w
  dsimp only
  split
  · have a := Gsr.WF_step (Gsr.WF_step (Gsr.WF_step (Gsr.WF_step w)))
    generalize g.step.step.step.step = x at a ⊢
    exact ⟨a.1, a.2⟩
  · have a := Gsr.WF_step w
    split
    · generalize g.step = x at a ⊢
      exact ⟨a.1, a.2⟩
    · exact ⟨w.1, w.2⟩

theorem Gsr.WF_reset {g : Gsr} (w : g.WF) : g.reset.WF := w

theorem Gsr.WF_trigger_sweep {g : Gsr} (w : g.WF) : g.trigger_sweep.WF := by
  obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := g
  unfold Gsr.trigger_sweep
  dsimp only
  split
  · refine Gsr.WF_of_same Gsr.WF_sweep_frequency ?_
    split <;> exact ⟨by simpa [Gsr.WF] using w.1, w.2⟩
  · split <;> exact ⟨w.1, w.2⟩

theorem Gsr.WF_of_pos (h : Gsr) (a : 0 < h.ch1.period.toNat) (b : 0 < h.ch2.period.toNat) : h.WF := ⟨a, b⟩

theorem Gsr.WF_write_nr10 {g : Gsr} (w : g.WF) (v : UInt8) : (g.write_nr10 v).WF := by
  unfold Gsr.write_nr10
  dsimp only
  split
  · exact Gsr.WF_of_pos _ w.1 w.2
  · exact Gsr.WF_of_pos _ w.1 w.2

theorem Gsr.WF_write_nr14 {g : Gsr} (w : g.WF) (v : UInt8) : (g.write_nr14 v).WF := by
  have w2 := w.2
  have k := Square.write_duty_nr4_pos (g.ch1.write_length_nr4 v g.cc) v g.cc g.trigger_phase
    (g.ch1.write_length_nr4 v g.cc).master
  unfold Gsr.write_nr14
  dsimp only
  generalize Square.write_duty_nr4 (g.ch1.write_length_nr4 v g.cc) v g.cc g.trigger_phase
    (g.ch1.write_length_nr4 v g.cc).master = t at k ⊢
  split
  · apply Gsr.WF_trigger_sweep
    generalize (Envelope.trigger t.env g.cc) = r
    obtain ⟨e, off⟩ := r
    exact ⟨k, w2⟩
  · exact ⟨k, w2⟩

theorem Gsr.WF_write_nr24 {g : Gsr} (w : g.WF) (v : UInt8) : (g.write_nr24 v).WF := by
  have w1 := w.1
  unfold Gsr.write_nr24
  dsimp only
  have k := fun (s : Square) on => Square.write_duty_nr4_pos s v g.cc g.trigger_phase on
  split
  · generalize (Envelope.trigger _ g.cc) = r
    obtain ⟨e, off⟩ := r
    exact ⟨w1, k _ _⟩
  · exact ⟨w1, k _ _⟩

theorem Gsr.WF_write_square {g : Gsr} (w : g.WF) (reg : Nat) (v : UInt8) : (g.write_square reg v).WF := by
  unfold Gsr.write_square
  dsimp only
  split
  · exact Gsr.WF_write_nr10 w _
  · exact Gsr.WF_of_pos _ w.1 w.2
  · exact Gsr.WF_of_pos _ w.1 w.2
  · exact Gsr.WF_of_pos _ (Square.write_nr3_pos _ _) w.2
  · exact Gsr.WF_write_nr14 w _
  · exact Gsr.WF_of_pos _ w.1 w.2
  · exact Gsr.WF_of_pos _ w.1 w.2
  · exact Gsr.WF_of_pos _ w.1 (Square.write_nr3_pos _ _)
  · exact Gsr.WF_write_nr24 w _
  · exact w

theorem Gsr.same_write_wave (g : Gsr) (reg : Nat) (v : UInt8) : g.SamePeriods (g.write_wave reg v) := by
  have cor : ∀ h : Gsr, h.corrupt_wave_ram.ch1 = h.ch1 ∧ h.corrupt_wave_ram.ch2 = h.ch2 := by
    intro h
    unfold Gsr.corrupt_wave_ram
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · simp [Id.run]
      exact ⟨rfl, rfl⟩
  have nr34 : g.SamePeriods (g.write_nr34 v) := by
    unfold Gsr.write_nr34 Gsr.SamePeriods
    dsimp only
    repeat' split
    all_goals first
      | exact ⟨rfl, rfl⟩
      | exact ⟨by rw [(cor _).1], by rw [(cor _).2]⟩
  unfold Gsr.write_wave
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact nr34
  · exact ⟨rfl, rfl⟩

theorem Gsr.same_write_noise (g : Gsr) (reg : Nat) (v : UInt8) : g.SamePeriods (g.write_noise reg v) := by
  obtain ⟨cgb, agb, ds, lu, dp, sk, cc, en, regs, ch1, ch2, sw, ch3, ch4⟩ := g
  unfold Gsr.write_noise
  split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · unfold Gsr.write_nr44
    dsimp only
    split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

theorem Gsr.WF_write_on {g : Gsr} (w : g.WF) (reg : Nat) (v : UInt8) : (g.write_on reg v).WF := by
  unfold Gsr.write_on
  dsimp only
  split
  · have a := Gsr.WF_write_square w reg v
    generalize g.write_square reg v = x at a ⊢
    exact ⟨a.1, a.2⟩
  split
  · have a := Gsr.WF_of_same (g.same_write_wave reg v) w
    generalize g.write_wave reg v = x at a ⊢
    exact ⟨a.1, a.2⟩
  · have a := Gsr.WF_of_same (g.same_write_noise reg v) w
    generalize g.write_noise reg v = x at a ⊢
    exact ⟨a.1, a.2⟩

theorem Gsr.WF_write_off {g : Gsr} (w : g.WF) (reg : Nat) (v : UInt8) : (g.write_off reg v).WF := by
  have sq : ∀ r, (({ g.write_square r (v &&& 0x3F) with
      regs := (g.write_square r (v &&& 0x3F)).regs.set! r (v &&& 0x3F) }) : Gsr).WF := by
    intro r
    have a := Gsr.WF_write_square w r (v &&& 0x3F)
    generalize g.write_square r (v &&& 0x3F) = x at a ⊢
    exact ⟨a.1, a.2⟩
  unfold Gsr.write_off
  split
  · exact w
  split
  · exact sq _
  · exact sq _
  · exact Gsr.WF_of_same (g.same_write_wave _ _) w
  · exact Gsr.WF_of_same (g.same_write_noise _ _) w
  · exact w

theorem Gsr.WF_write_zeros (n : Nat) : ∀ (g : Gsr) (reg : Nat), g.WF → (g.write_zeros reg n).WF := by
  induction n with
  | zero => intro g reg w; exact w
  | succ n ih => intro g reg w; exact ih _ _ (Gsr.WF_write_on w reg 0)

theorem Gsr.WF_power_off {g : Gsr} (w : g.WF) : g.power_off.WF := by
  have a := Gsr.WF_write_zeros NR52 g 0 w
  unfold Gsr.power_off
  dsimp only
  generalize g.ch1.length.remaining g.cc = l1
  generalize g.ch2.length.remaining g.cc = l2
  generalize g.ch3.length.remaining g.cc = l3
  generalize g.ch4.length.remaining g.cc = l4
  generalize g.write_zeros 0 NR52 = x at a ⊢
  split <;> exact ⟨a.1, a.2⟩

theorem Gsr.WF_write {g : Gsr} (w : g.WF) (addr : UInt16) (v : UInt8) : (g.write addr v).WF := by
  unfold Gsr.write
  split
  · exact w
  dsimp only
  split
  · split <;> exact ⟨w.1, w.2⟩
  split
  · unfold Gsr.write_power
    split
    · exact w
    · dsimp only
      split
      · exact ⟨w.1, w.2⟩
      · have a := Gsr.WF_power_off w
        generalize g.power_off = x at a ⊢
        exact ⟨a.1, a.2⟩
  split
  · exact Gsr.WF_write_on w _ _
  · exact Gsr.WF_write_off w _ _

theorem Gsr.WF_power_on (cgb agb : Bool) (wave : Vector UInt8 16) : (Gsr.power_on cgb agb wave).WF := by
  have a : 0 < Square.power_on.period.toNat := by decide
  exact ⟨a, a⟩

theorem Gsr.WF_boot_handover {g : Gsr} (w : g.WF) : g.boot_handover.WF := by
  have a := Gsr.WF_write (Gsr.WF_write (Gsr.WF_write (Gsr.WF_write (Gsr.WF_write (Gsr.WF_write
    (Gsr.WF_write w 0xFF26 0x80) 0xFF11 0x80) 0xFF12 0xF3) 0xFF25 0xF3) 0xFF24 0x77) 0xFF13 0xC1)
    0xFF14 0x87
  unfold Gsr.boot_handover
  dsimp only
  generalize ((((((g.write 0xFF26 0x80).write 0xFF11 0x80).write 0xFF12 0xF3).write 0xFF25 0xF3
    ).write 0xFF24 0x77).write 0xFF13 0xC1).write 0xFF14 0x87 = x at a ⊢
  split
  · exact ⟨a.1, a.2⟩
  · exact ⟨a.1, a.2⟩

theorem Gsr.WF_post_boot (cgb : Bool) : (Gsr.post_boot cgb).WF :=
  Gsr.WF_boot_handover (Gsr.WF_power_on _ _ _)

/-- **Channel 1 is silent at the boot ROM's hand-over**: still on, with volume 0. -/
theorem Gsr.handover_silent (g : Gsr) :
    g.boot_handover.ch1.env.volume = 0 ∧ g.boot_handover.ch1.env.cd = OFF := by
  unfold Gsr.boot_handover
  dsimp only
  generalize ((((((g.write 0xFF26 0x80).write 0xFF11 0x80).write 0xFF12 0xF3).write 0xFF25 0xF3
    ).write 0xFF24 0x77).write 0xFF13 0xC1).write 0xFF14 0x87 = x
  split <;> exact ⟨rfl, rfl⟩

/-- What the console does to the unit. -/
inductive Op where
  | tick
  | run (dots : Nat)
  | write (addr : UInt16) (value : UInt8)
  | div_reset
  | set_double_speed (ds : Bool)

def Gsr.apply (g : Gsr) : Op → Gsr
  | .tick => g.tick
  | .run n => g.run n
  | .write a v => g.write a v
  | .div_reset => g.div_reset
  | .set_double_speed d => g.set_double_speed d

theorem Gsr.WF_apply {g : Gsr} (w : g.WF) (op : Op) : (g.apply op).WF := by
  cases op with
  | tick => exact Gsr.WF_tick w
  | run n => rw [Gsr.apply, Gsr.run_eq_ticks n g w]; exact Gsr.WF_ticks n w
  | write a v => exact Gsr.WF_write w a v
  | div_reset => exact Gsr.WF_div_reset w
  | set_double_speed d => exact Gsr.WF_set_double_speed w d

theorem Gsr.WF_applies (ops : List Op) : ∀ {g : Gsr}, g.WF → (ops.foldl Gsr.apply g).WF := by
  induction ops with
  | nil => intro g w; exact w
  | cons op ops ih => intro g w; exact ih (Gsr.WF_apply w op)

/-- **`Apu.run n` is `n` ticks**, after any history from power-on. -/
theorem Gsr.run_eq_ticks_reachable (cgb agb : Bool) (wave : Vector UInt8 16) (ops : List Op) (n : Nat) :
    let g := ops.foldl Gsr.apply (Gsr.power_on cgb agb wave)
    g.run n = g.ticks n :=
  Gsr.run_eq_ticks n _ (Gsr.WF_applies ops (Gsr.WF_power_on cgb agb wave))

/-! ## The Game Boy Advance family: wave RAM while channel 3 plays -/

/-- On the Game Boy Advance family, every wave RAM access while channel 3 plays misses wave RAM
(Pan Docs "Audio Registers": "On AGB, reads return $FF, and writes are ignored"). -/
theorem Gsr.agb_wave_index (g : Gsr) (offset : Nat) (a : g.agb = true) (m : g.ch3.master = true) :
    g.wave_ram_index offset = none := by
  unfold Gsr.wave_ram_index
  rw [a, m]
  rfl

theorem Gsr.wave_reg (addr : UInt16) (h1 : 0xFF30 ≤ addr) (h2 : addr ≤ 0xFF3F) :
    (addr < 0xFF10 || addr > 0xFF3F) = false ∧ (addr - 0xFF10).toNat ≥ WAVE_RAM := by
  rw [UInt16.le_iff_toNat_le] at h1 h2
  have a : (0xFF30 : UInt16).toNat = 65328 := rfl
  have b : (0xFF3F : UInt16).toNat = 65343 := rfl
  have c : (0xFF10 : UInt16).toNat = 65296 := rfl
  have w : WAVE_RAM = 32 := rfl
  refine ⟨?_, ?_⟩
  · have x : (addr < 0xFF10) = False :=
      eq_false (fun y => by rw [UInt16.lt_iff_toNat_lt] at y; omega)
    have y : (addr > 0xFF3F) = False :=
      eq_false (fun y => by
        have y' : (0xFF3F : UInt16) < addr := y
        rw [UInt16.lt_iff_toNat_lt] at y'; omega)
    simp only [x, y, decide_false, Bool.or_false]
  · have le : (0xFF10 : UInt16) ≤ addr := by rw [UInt16.le_iff_toNat_le]; omega
    rw [UInt16.toNat_sub_of_le _ _ le, w]
    omega

/-- **AGB wave RAM lockout, reads**: $FF30-$FF3F read $FF while channel 3 plays. -/
theorem Gsr.agb_wave_read (g : Gsr) (addr : UInt16) (h1 : 0xFF30 ≤ addr) (h2 : addr ≤ 0xFF3F)
    (a : g.agb = true) (m : g.ch3.master = true) : g.read addr = 0xFF := by
  have r := Gsr.wave_reg addr h1 h2
  unfold Gsr.read
  rw [r.1, if_neg (by decide)]
  dsimp only
  rw [if_pos r.2, Gsr.agb_wave_index g _ a m]

/-- **AGB wave RAM lockout, writes**: writes to $FF30-$FF3F change nothing while channel 3 plays. -/
theorem Gsr.agb_wave_write (g : Gsr) (addr : UInt16) (v : UInt8) (h1 : 0xFF30 ≤ addr)
    (h2 : addr ≤ 0xFF3F) (a : g.agb = true) (m : g.ch3.master = true) : g.write addr v = g := by
  have r := Gsr.wave_reg addr h1 h2
  unfold Gsr.write
  rw [r.1, if_neg (by decide)]
  dsimp only
  rw [if_pos r.2, Gsr.agb_wave_index g _ a m]

end Ratboy.Apu
