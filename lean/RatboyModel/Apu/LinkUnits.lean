/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Apu.LinkBase
import RatboyModel.Timer.Link
/-! The envelope, length and channel functions of the model are the specification's. -/

namespace Ratboy.Apu

open RatboyModel.Prelude
open RatboyModel.Spec
open RatboyModel.Spec.ApuState
open RatboyModel.Spec.ApuUnits
open RatboyModel.Spec.ApuSquare

set_option maxRecDepth 8000
set_option maxHeartbeats 400000

/-! ## Envelope and length units -/

theorem due_eq (cd : Int32) :
    (due cd).1.toInt = apu_due_cd cd.toInt ∧ (due cd).2 = apu_due cd.toInt := by
  have w : apu_wrap32 (intSub cd.toInt (Int.ofNat 1)) = (cd - 1).toInt := by
    rw [intSub_eq]
    have one : Int.ofNat 1 = (1 : Int32).toInt := by decide
    rw [one, wrap32_sub]
  unfold due apu_due_cd apu_due
  dsimp only
  rw [eqb_off, w]
  cases cd == OFF
  · refine ⟨rfl, ?_⟩
    show decide (cd - 1 ≤ 0) = intLeb (cd - 1).toInt (Int.ofNat 0)
    rw [intLeb_eq]
    have z : Int.ofNat 0 = (0 : Int32).toInt := by decide
    rw [z]
    exact decide_eq_decide.mpr Int32.le_iff_toInt_le
  · exact ⟨rfl, rfl⟩

theorem add_wrap (cd p : Int32) (n : Int) (h : p.toInt = n) :
    apu_wrap32 (intAdd cd.toInt n) = (cd + p).toInt := by
  rw [intAdd_eq, ← h, wrap32_add]

theorem env_next (e : Envelope) :
    (if (e.nr2 &&& 8 != 0) = true then e.volume + 1 else e.volume - 1).toNat
      = apu_env_next_volume (absEnvelope e) := by
  have h := e.volume.toNat_lt
  unfold apu_env_next_volume absEnvelope
  dsimp only
  have c := some8 e.nr2 8
  have e8 : (8 : UInt8).toNat = 8 := rfl
  rw [e8] at c
  rw [c]
  cases Nat.beq (Nat.land e.nr2.toNat 8) 0
  · show (e.volume + 1).toNat = _
    rw [UInt8.toNat_add]; rfl
  · show (e.volume - 1).toNat = (e.volume.toNat + 255) % 256
    have one : (1 : UInt8).toNat = 1 := rfl
    rw [UInt8.toNat_sub, one]; omega

theorem period15 : ∀ p : Fin 8, ((i32u8 (UInt8.ofNat p.val)) <<< 15).toInt = ((p.val * 32768 : Nat) : Int)
    ∧ (i32u8 (UInt8.ofNat p.val) == 0) = Nat.beq p.val 0 := by decide +kernel

theorem low3 (x : UInt8) : ∃ p : Fin 8, x &&& 7 = UInt8.ofNat p.val ∧ Nat.land x.toNat 7 = p.val := by
  have h : (x &&& 7).toNat = Nat.land x.toNat 7 := and8 x 7
  have lt : (x &&& 7).toNat < 8 := by
    rw [UInt8.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  refine ⟨⟨(x &&& 7).toNat, lt⟩, (UInt8.ofNat_toNat).symm, h.symm⟩

theorem env_step_eq (e : Envelope) : absEnvelope e.step = apu_env_step (absEnvelope e) := by
  have d := due_eq e.cd
  have cd : (absEnvelope e).cd = e.cd.toInt := rfl
  have nr : (absEnvelope e).nr2 = e.nr2.toNat := rfl
  unfold Envelope.step apu_env_step
  dsimp only
  rw [cd, nr, ← d.2, ← d.1]
  generalize due e.cd = r
  obtain ⟨cd', fired⟩ := r
  dsimp only
  cases fired
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  obtain ⟨p, hp, hn⟩ := low3 e.nr2
  have P := period15 p
  rw [hn]
  unfold apu_env_after
  dsimp only
  rw [hp, P.2]
  cases Nat.beq p.val 0
  · simp only [Bool.false_eq_true, if_false]
    have nv := env_next e
    have nv' : apu_env_next_volume { absEnvelope e with } = apu_env_next_volume (absEnvelope e) := rfl
    generalize (if (e.nr2 &&& 8 != 0) = true then e.volume + 1 else e.volume - 1) = next at nv ⊢
    rw [← nv]
    have lt : decide (next < 0x10) = Nat.blt next.toNat 16 := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq]
      exact UInt8.lt_iff_toNat_lt
    cases h : Nat.blt next.toNat 16
    · rw [h, decide_eq_false_iff_not] at lt
      rw [if_neg lt]
      unfold absEnvelope
      dsimp only
      rw [off_toInt]
    · rw [h, decide_eq_true_iff] at lt
      rw [if_pos lt]
      unfold absEnvelope
      dsimp only
      rw [add_wrap cd' (i32u8 (UInt8.ofNat p.val) <<< 15) (Int.ofNat (p.val * 32768)) P.1]
  · simp only [if_true]
    unfold absEnvelope
    dsimp only
    have k : ((8 : Int32) <<< 15).toInt = Int.ofNat 262144 := by decide
    rw [add_wrap cd' ((8 : Int32) <<< 15) _ k]

theorem dac_off_eq (v : UInt8) : (!(v &&& 0xF8 != 0)) = apu_dac_off v.toNat := by
  unfold apu_dac_off ApuChannels.apu_dac_on
  rw [some8]
  rfl

theorem flipped_lt (x : UInt8) : (0x10 - x).toNat = (272 - x.toNat) % 256 := by
  have h := x.toNat_lt
  have s : (0x10 : UInt8).toNat = 16 := rfl
  rw [UInt8.toNat_sub, s]; omega

theorem env_write_nr2_eq (e : Envelope) (v : UInt8) :
    absEnvelope (e.write_nr2 v).1 = apu_env_write_nr2 (absEnvelope e) v.toNat
      ∧ (e.write_nr2 v).2 = apu_dac_off v.toNat := by
  refine ⟨?_, dac_off_eq v⟩
  have h := e.volume.toNat_lt
  have c1 : ((e.nr2 &&& 7 == 0) && (e.cd != OFF))
      = ((Nat.beq (Nat.land (absEnvelope e).nr2 7) 0) && !intEqb (absEnvelope e).cd apu_off) := by
    rw [zero8]
    show _ = (_ && !intEqb e.cd.toInt apu_off)
    rw [bne_off]
    rfl
  have c2 : (e.nr2 &&& 8 == 0) = Nat.beq (Nat.land (absEnvelope e).nr2 8) 0 := zero8 _ _
  have c3 : ((e.nr2 ^^^ v) &&& 8 != 0)
      = !Nat.beq (Nat.land (Nat.xor (absEnvelope e).nr2 v.toNat) 8) 0 := by
    rw [some8, xor8]; rfl
  -- The volume after the increments.
  have b : (if ((e.nr2 &&& 7 == 0) && (e.cd != OFF)) = true then e.volume + 1
        else if (e.nr2 &&& 8 == 0) = true then e.volume + 2 else e.volume).toNat
      = apu_nr2_bumped (absEnvelope e) := by
    unfold apu_nr2_bumped
    dsimp only
    rw [← c1, ← c2]
    cases ((e.nr2 &&& 7 == 0) && (e.cd != OFF))
    · cases (e.nr2 &&& 8 == 0)
      · rfl
      · show (e.volume + 2).toNat = (e.volume.toNat + 2) % 256
        rw [UInt8.toNat_add]; rfl
    · show (e.volume + 1).toNat = (e.volume.toNat + 1) % 256
      rw [UInt8.toNat_add]; rfl
  unfold Envelope.write_nr2 apu_env_write_nr2
  dsimp only
  generalize (if ((e.nr2 &&& 7 == 0) && (e.cd != OFF)) = true then e.volume + 1
        else if (e.nr2 &&& 8 == 0) = true then e.volume + 2 else e.volume) = x at b ⊢
  rw [← b]
  have f : (if ((e.nr2 ^^^ v) &&& 8 != 0) = true then 0x10 - x else x).toNat
      = apu_nr2_flipped (absEnvelope e) v.toNat x.toNat := by
    unfold apu_nr2_flipped
    dsimp only
    rw [← c3]
    cases ((e.nr2 ^^^ v) &&& 8 != 0)
    · rfl
    · exact flipped_lt x
  generalize (if ((e.nr2 ^^^ v) &&& 8 != 0) = true then 0x10 - x else x) = y at f ⊢
  rw [← f]
  unfold absEnvelope
  dsimp only
  rw [and8]
  rfl

theorem len_until_eq (count clk : UInt16) :
    (Length.until_ count clk).toInt = apu_len_until count.toNat clk.toNat := by
  have h := count.toNat_lt
  have m : (clk &&& 0x1FFF).toNat = Nat.land clk.toNat 8191 := and16 _ _
  have ml : Nat.land clk.toNat 8191 < 8192 :=
    Nat.lt_of_le_of_lt (Nat.and_le_right (n := clk.toNat) (m := 8191)) (by decide)
  have s : (i32u16 count <<< 13).toInt = apu_wrap32 (Int.ofNat (count.toNat * 8192)) := by
    rw [wrap32_eq]
    have e : i32u16 count <<< 13 = Int32.ofNat count.toNat * 8192 := by
      apply Int32.toBitVec_inj.mp
      show (Int32.ofNat count.toNat).toBitVec <<< 13 = (Int32.ofNat count.toNat).toBitVec * 8192#32
      rw [BitVec.shiftLeft_eq_mul_twoPow]
      rfl
    have o : (Int32.ofNat count.toNat).toInt = count.toNat := toInt_i32u16 count
    rw [e, Int32.toInt_mul, o]
    rfl
  unfold Length.until_ apu_len_until
  dsimp only
  rw [intSub_eq, ← s, Int32.toInt_sub, toInt_i32u16, m]
  have b := int32_bounds (i32u16 count <<< 13)
  have low : 0 ≤ (i32u16 count <<< 13).toInt ∧ (i32u16 count <<< 13).toInt ≤ 65535 * 8192 := by
    rw [s, wrap32_id _ (by show _ ≤ ((count.toNat * 8192 : Nat) : Int); omega)
      (by show ((count.toNat * 8192 : Nat) : Int) < _; omega)]
    show 0 ≤ ((count.toNat * 8192 : Nat) : Int) ∧ ((count.toNat * 8192 : Nat) : Int) ≤ _
    constructor <;> omega
  show _ = _ - ((Nat.land clk.toNat 8191 : Nat) : Int)
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem len_step_eq (l : Length) :
    absLength l.step.1 = apu_len_step (absLength l) ∧ l.step.2 = apu_due (absLength l).cd := by
  have d := due_eq l.cd
  have cd : (absLength l).cd = l.cd.toInt := rfl
  unfold Length.step apu_len_step
  dsimp only
  rw [cd, ← d.2, ← d.1]
  generalize due l.cd = r
  obtain ⟨cd', fired⟩ := r
  dsimp only
  cases fired
  · exact ⟨rfl, rfl⟩
  refine ⟨?_, rfl⟩
  unfold absLength
  dsimp only
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  rw [off_toInt]
  rfl

/-- The NRx4 bit tests of the model on numbers. -/
theorem bit_of (x m : UInt8) (n : Nat) (h : m.toNat = n) :
    (x &&& m != 0) = !Nat.beq (Nat.land x.toNat n) 0 := by rw [some8, h]

theorem len_write_nr1_eq (l : Length) (v : UInt8) (mask : UInt16) (nr4 : UInt8) (clk : UInt16)
    (hm : mask.toNat ≤ 255) :
    absLength (l.write_nr1 v mask nr4 clk)
      = apu_len_write_nr1 v.toNat mask.toNat nr4.toNat clk.toNat := by
  have hv := v.toNat_lt
  have c : ((~~~(v.toUInt16) &&& mask) + 1 : UInt16).toNat = apu_len_loaded v.toNat mask.toNat := by
    unfold apu_len_loaded
    have n : (~~~(v.toUInt16)).toNat = 65535 - v.toNat := by
      rw [Ratboy.Timer.not16, UInt8.toNat_toUInt16]
    have a : (~~~(v.toUInt16) &&& mask).toNat = Nat.land (65535 - v.toNat) mask.toNat := by
      rw [and16, n]
    have lt : Nat.land (65535 - v.toNat) mask.toNat ≤ 255 :=
      Nat.le_trans (Nat.and_le_right (n := 65535 - v.toNat) (m := mask.toNat)) hm
    have one : (1 : UInt16).toNat = 1 := rfl
    rw [UInt16.toNat_add, a, one]
    show _ = Nat.land (65535 - v.toNat) mask.toNat + 1
    omega
  unfold Length.write_nr1 apu_len_write_nr1 absLength
  dsimp only
  rw [bit_of nr4 0x40 64 rfl, ← c]
  cases Nat.beq (Nat.land nr4.toNat 64) 0
  · simp only [Bool.not_false, if_true]
    rw [len_until_eq]
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [off_toInt]

/-- What `trigger` computes, with the model's own terms. -/
theorem trigger_fields (e : Envelope) (clk : UInt16) :
    (e.trigger clk).1.cd =
      (if ((clk + 2) &&& 0x7000 == 0) = true then
          (if (i32u8 (e.nr2 &&& 7) == 0) = true then (8 : Int32) else i32u8 (e.nr2 &&& 7)) + 1
        else if (i32u8 (e.nr2 &&& 7) == 0) = true then (8 : Int32) else i32u8 (e.nr2 &&& 7)) * 0x8000
        - i32u16 ((clk - 0x1000) &&& 0x7FFF)
    ∧ (e.trigger clk).1.nr2 = e.nr2 ∧ (e.trigger clk).1.volume = e.nr2 >>> 4 := by
  -- With `e` a variable the kernel recurses without end; with its fields it does not.
  obtain ⟨cd, nr2, volume⟩ := e
  exact ⟨rfl, rfl, rfl⟩

theorem env_trigger_eq (e : Envelope) (clk : UInt16) :
    absEnvelope (e.trigger clk).1 = apu_env_trigger (absEnvelope e) clk.toNat
      ∧ (e.trigger clk).2 = apu_dac_off (absEnvelope e).nr2 := by
  obtain ⟨cd0, nr0, volume0⟩ := e
  generalize he : ({ cd := cd0, nr2 := nr0, volume := volume0 } : Envelope) = e
  have flag : (e.trigger clk).2 = apu_dac_off (absEnvelope e).nr2 := by
    subst he; exact dac_off_eq nr0
  refine ⟨?_, flag⟩
  have hc := clk.toNat_lt
  have near : ((clk + 2) &&& 0x7000 == 0)
      = Nat.beq (Nat.land ((clk.toNat + 2) % 65536) 28672) 0 := by
    have two : (2 : UInt16).toNat = 2 := rfl
    have m7 : (0x7000 : UInt16).toNat = 28672 := rfl
    have p16 : (2 : Nat) ^ 16 = 65536 := rfl
    rw [zero16, UInt16.toNat_add, two, m7, p16]
  have phase : ((clk - 0x1000) &&& 0x7FFF).toNat = Nat.land ((clk.toNat + 61440) % 65536) 32767 := by
    have a : (0x1000 : UInt16).toNat = 4096 := rfl
    have b : (0x7FFF : UInt16).toNat = 32767 := rfl
    have s : (clk - 0x1000).toNat = (clk.toNat + 61440) % 65536 := by
      rw [UInt16.toNat_sub, a]; omega
    rw [and16, s, b]
  have per : ∀ p : Fin 8, ∀ t : Bool,
      let base : Int32 := if (i32u8 (UInt8.ofNat p.val) == 0) = true then 8 else i32u8 (UInt8.ofNat p.val)
      let full : Int32 := if t = true then base + 1 else base
      (full * 0x8000).toInt = (((match t with
        | true => (match Nat.beq p.val 0 with | true => 8 | false => p.val) + 1
        | false => (match Nat.beq p.val 0 with | true => 8 | false => p.val)) * 32768 : Nat) : Int)
      ∧ 0 ≤ (full * 0x8000).toInt ∧ (full * 0x8000).toInt ≤ 294912 := by decide +kernel
  obtain ⟨p, hp, hn⟩ := low3 e.nr2
  have P := per p ((clk + 2) &&& 0x7000 == 0)
  dsimp only at P
  have vol : (e.nr2 >>> 4).toNat = e.nr2.toNat / 16 := by
    have a : (4 : UInt8).toNat % 8 = 4 := rfl
    rw [UInt8.toNat_shiftRight, a, Nat.shiftRight_eq_div_pow]
  have target : ∀ (n k L : Nat) (t : Bool),
      apu_env_trigger { cd := e.cd.toInt, nr2 := n, volume := e.volume.toNat } k
        = { cd := intSub (Int.ofNat (apu_env_period n k * 32768))
                (Int.ofNat (Nat.land ((k + 61440) % 65536) 32767)),
            nr2 := n, volume := n / 16 } := fun _ _ _ _ => rfl
  have per_eq : apu_env_period e.nr2.toNat clk.toNat
      = (match ((clk + 2) &&& 0x7000 == 0) with
        | true => (match Nat.beq p.val 0 with | true => 8 | false => p.val) + 1
        | false => (match Nat.beq p.val 0 with | true => 8 | false => p.val)) := by
    unfold apu_env_period apu_env_base
    dsimp only
    rw [hn, ← near]
    cases ((clk + 2) &&& 0x7000 == 0) <;> cases Nat.beq p.val 0 <;> rfl
  have abs : absEnvelope e = { cd := e.cd.toInt, nr2 := e.nr2.toNat, volume := e.volume.toNat } := rfl
  rw [abs, target e.nr2.toNat clk.toNat 0 false, per_eq]
  have key : ∀ x : Envelope, absEnvelope x
      = { cd := x.cd.toInt, nr2 := x.nr2.toNat, volume := x.volume.toNat } := fun _ => rfl
  have f := trigger_fields e clk
  rw [key (e.trigger clk).1, f.1, f.2.1, f.2.2, hp, vol]
  generalize ((clk + 2) &&& 0x7000 == 0) = t at P ⊢
  generalize (if t = true then
      (if (i32u8 (UInt8.ofNat p.val) == 0) = true then (8 : Int32) else i32u8 (UInt8.ofNat p.val)) + 1
    else if (i32u8 (UInt8.ofNat p.val) == 0) = true then (8 : Int32) else i32u8 (UInt8.ofNat p.val))
    = full at P ⊢
  have low : ((clk - 0x1000) &&& 0x7FFF).toNat < 32768 := by
    rw [UInt16.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [intSub_eq, ← phase]
  congr 1
  rw [Int32.toInt_sub, toInt_i32u16]
  have r := P.1
  generalize (full * 0x8000).toInt = q at r P ⊢
  generalize ((clk - 0x1000) &&& 0x7FFF).toNat = L at low ⊢
  rw [Int.bmod_eq_of_le (by omega) (by omega), r]
  rfl

theorem remaining_eq (l : Length) (clk : UInt16) :
    (l.remaining clk).toNat = apu_len_running (absLength l) clk.toNat := by
  unfold Length.remaining
  have cd : (absLength l).cd = l.cd.toInt := rfl
  unfold apu_len_running
  dsimp only
  rw [cd, eqb_off]
  unfold bne
  cases l.cd == OFF
  · show (((l.cd + i32u16 (clk &&& 0x1FFF)) >>> 13).toInt16.toUInt16).toNat = _
    have m : (i32u16 (clk &&& 0x1FFF)).toInt = ((Nat.land clk.toNat 8191 : Nat) : Int) := by
      rw [toInt_i32u16, and16]; rfl
    have w : apu_wrap32 (intAdd l.cd.toInt (Int.ofNat (Nat.land clk.toNat 8191)))
        = (l.cd + i32u16 (clk &&& 0x1FFF)).toInt := add_wrap _ _ _ m
    rw [w]
    generalize l.cd + i32u16 (clk &&& 0x1FFF) = x
    have sh : (x >>> 13).toInt = x.toInt / 8192 := by
      have k : (13 : Int32).toBitVec.smod 32 = 13#32 := by decide
      show (x.toBitVec.sshiftRight' ((13 : Int32).toBitVec.smod 32)).toInt = _
      rw [k]
      exact toInt_sshr x 13
    have fd : ∀ a : Int, intFloorDiv a 8192 = a / 8192 := by
      intro a
      cases a with
      | ofNat n => exact Int.natCast_ediv n 8192
      | negSucc n =>
        show Int.negSucc (n / 8192) = Int.negSucc n / 8192
        rw [Int.negSucc_eq, Int.negSucc_eq, Int.natCast_ediv]
        omega
    rw [fd]
    show _ = intModulo (x.toInt / 8192) 65536
    have md := intModulo_eq (x.toInt / 8192) 65536 (by decide)
    rw [← sh]
    exact trunc16 _
  · rfl

theorem len_write_nr4_eq (l : Length) (old new : UInt8) (mask clk : UInt16)
    (hm : mask.toNat ≤ 255) :
    absLength (l.write_nr4 old new mask clk).1
        = apu_len_write_nr4 (absLength l) old.toNat new.toNat mask.toNat clk.toNat
      ∧ (l.write_nr4 old new mask clk).2
        = apu_len_expired (absLength l) old.toNat new.toNat clk.toNat := by
  have hc := clk.toNat_lt
  -- The counter's value now.
  have run : (if (l.cd != OFF) = true then
          ((l.cd + i32u16 (clk &&& 0x1FFF)) >>> 13).toInt16.toUInt16 else l.count).toNat
      = apu_len_running (absLength l) clk.toNat := remaining_eq l clk
  have dec : (if (new &&& 0x40 != 0) = true then (~~~clk >>> 12) &&& 1 else 0 : UInt16).toNat
      = apu_len_dec new.toNat clk.toNat := by
    unfold apu_len_dec
    dsimp only
    rw [bit_of new 0x40 64 rfl]
    cases Nat.beq (Nat.land new.toNat 64) 0
    · show ((~~~clk >>> 12) &&& 1).toNat = Nat.land ((65535 - clk.toNat) / 4096) 1
      have n : (~~~clk).toNat = 65535 - clk.toNat := Ratboy.Timer.not16 clk
      have a : (12 : UInt16).toNat % 16 = 12 := rfl
      rw [and16, UInt16.toNat_shiftRight, n, a, Nat.shiftRight_eq_div_pow]
      rfl
    · rfl
  have dl : apu_len_dec new.toNat clk.toNat ≤ 1 := by
    unfold apu_len_dec
    dsimp only
    split
    · omega
    · exact Nat.and_le_right
  -- Whether the extra clock happens, and the counter after it.
  have first : ((new &&& 0x40 != 0) && (old &&& 0x40 == 0) && (
        (if (l.cd != OFF) = true then
          ((l.cd + i32u16 (clk &&& 0x1FFF)) >>> 13).toInt16.toUInt16 else l.count) != 0))
      = apu_len_first (absLength l) old.toNat new.toNat clk.toNat := by
    unfold apu_len_first
    dsimp only
    rw [← run, bit_of new 0x40 64 rfl,
      show (old &&& 0x40 == 0) = Nat.beq (Nat.land old.toNat 64) 0 from zero8 old 0x40]
    unfold bne
    rw [Ratboy.beq16 (y := 0)]
    rfl
  have set : ∀ m2 : UInt16,
      absLength
        { cd := if ((new &&& 0x40 != 0) && (m2 != 0)) = true then Length.until_ m2 clk else OFF,
          count := m2 } = apu_len_set m2.toNat new.toNat clk.toNat := by
    intro m2
    have nz : (m2 != 0) = !Nat.beq m2.toNat 0 := by
      unfold bne; rw [Ratboy.beq16 (y := 0)]; rfl
    unfold apu_len_set
    dsimp only
    rw [bit_of new 0x40 64 rfl, nz]
    cases (!Nat.beq (Nat.land new.toNat 64) 0) && !Nat.beq m2.toNat 0
    · show ({ cd := OFF.toInt, count := m2.toNat } : ApuLength) = _
      rw [off_toInt]
    · show ({ cd := (Length.until_ m2 clk).toInt, count := m2.toNat } : ApuLength) = _
      rw [len_until_eq]
  unfold Length.write_nr4 apu_len_write_nr4 apu_len_expired
  dsimp only
  rw [← first]
  have clocked : ∀ f : Bool,
      f = apu_len_first (absLength l) old.toNat new.toNat clk.toNat →
      (if f = true then
          (if (l.cd != OFF) = true then
            ((l.cd + i32u16 (clk &&& 0x1FFF)) >>> 13).toInt16.toUInt16 else l.count)
            - (if (new &&& 0x40 != 0) = true then (~~~clk >>> 12) &&& 1 else 0)
        else (if (l.cd != OFF) = true then
            ((l.cd + i32u16 (clk &&& 0x1FFF)) >>> 13).toInt16.toUInt16 else l.count)).toNat
        = apu_len_clocked (absLength l) old.toNat new.toNat clk.toNat := by
    intro f hf
    unfold apu_len_clocked
    dsimp only
    rw [← hf, ← run, ← dec]
    generalize (if (l.cd != OFF) = true then
      ((l.cd + i32u16 (clk &&& 0x1FFF)) >>> 13).toInt16.toUInt16 else l.count) = n0
    have d1 : (if (new &&& 0x40 != 0) = true then (~~~clk >>> 12) &&& 1 else 0 : UInt16).toNat ≤ 1 := by
      rw [dec]; exact dl
    generalize (if (new &&& 0x40 != 0) = true then (~~~clk >>> 12) &&& 1 else 0 : UInt16) = d at d1 ⊢
    have := n0.toNat_lt
    cases f
    · rfl
    · show (n0 - d).toNat = (n0.toNat + 65536 - d.toNat) % 65536
      rw [UInt16.toNat_sub]; omega
  have c := clocked _ first
  have d1 : (if (new &&& 0x40 != 0) = true then (~~~clk >>> 12) &&& 1 else 0 : UInt16).toNat ≤ 1 := by
    rw [dec]; exact dl
  generalize (if (l.cd != OFF) = true then
      ((l.cd + i32u16 (clk &&& 0x1FFF)) >>> 13).toInt16.toUInt16 else l.count) = n0 at c ⊢
  generalize (if (new &&& 0x40 != 0) = true then (~~~clk >>> 12) &&& 1 else 0 : UInt16) = d
    at c d1 dec ⊢
  generalize ((new &&& 0x40 != 0) && (old &&& 0x40 == 0) && (n0 != 0)) = f at c ⊢
  generalize (if f = true then n0 - d else n0) = m1 at c ⊢
  have z : (m1 == 0) = Nat.beq m1.toNat 0 := Ratboy.beq16 m1 0
  refine ⟨?_, by rw [← c, z]⟩
  have reload : (if ((new &&& 0x80 != 0) && (m1 == 0)) = true then mask + 1 - d else m1).toNat
      = apu_len_reload m1.toNat new.toNat mask.toNat clk.toNat := by
    unfold apu_len_reload
    dsimp only
    rw [bit_of new 0x80 128 rfl, z, ← dec]
    cases (!Nat.beq (Nat.land new.toNat 128) 0) && Nat.beq m1.toNat 0
    · rfl
    · show (mask + 1 - d).toNat = mask.toNat + 1 - d.toNat
      have one : (1 : UInt16).toNat = 1 := rfl
      rw [UInt16.toNat_sub, UInt16.toNat_add, one]; omega
  rw [← c, ← reload]
  exact set _

end Ratboy.Apu
