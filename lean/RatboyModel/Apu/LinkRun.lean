/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Apu.LinkWrite
import RatboyModel.Apu.RunTheorems
import RatboyModel.Spec.ApuRun
/-! `run`: the model's bulk path is the specification's (which mirrors `gsr/run.rt`), for every
`u64` count of dots. With `Gsr.run_eq_ticks` this gives "`run n` = `n` ticks". -/

namespace Ratboy.Apu

open RatboyModel.Prelude
open RatboyModel.Spec
open RatboyModel.Spec.ApuState
open RatboyModel.Spec.ApuUnits
open RatboyModel.Spec.ApuSquare
open RatboyModel.Spec.ApuGsr
open RatboyModel.Spec.ApuRun
open RatboyModel.Spec.ApuIface

set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

/-- A countdown the closed form covers: none pending, or at least one step away. -/
def Ahead (cd : Int32) : Prop := cd = OFF ∨ 1 ≤ cd.toInt

theorem u64_eq (cd : Int32) (h : 0 ≤ cd.toInt) : apu_u64 cd.toInt = cd.toInt.toNat := by
  have b := (int32_bounds cd).2
  have m := intModulo_eq cd.toInt 18446744073709551616 (by decide)
  dsimp +zetaHave only [apu_u64]
  omega

/-! ## `quiet_steps` -/

theorem lt_one (cd : Int32) : intLtb cd.toInt (Int.ofNat 1) = decide (cd < 1) := by
  rw [intLtb_eq]
  exact decide_eq_decide.mpr (Int32.lt_iff_toInt_lt (x := cd) (y := 1)).symm

theorem until_eq (cd : Int32) : apu_until cd.toInt = until_ cd := by
  dsimp +zetaHave only [apu_until]
  unfold until_
  rw [eqb_off, lt_one]
  cases hb : cd == OFF
  · cases h : decide (cd < 1)
    · have h1 : ¬ cd < 1 := of_decide_eq_false h
      have h2 : 0 ≤ cd.toInt := by
        have : ¬ cd.toInt < (1 : Int32).toInt := fun x => h1 (Int32.lt_iff_toInt_lt.mpr x)
        have e : (1 : Int32).toInt = 1 := by decide
        omega
      show apu_u64 cd.toInt = if cd < 1 then 1 else cd.toInt.toNat
      rw [if_neg h1, u64_eq cd h2]
    · show 1 = if cd < 1 then 1 else cd.toInt.toNat
      rw [if_pos (of_decide_eq_true h)]
  · rfl

theorem lower_eq (first : Nat) (cd : Int32) :
    apu_lower first cd.toInt = if until_ cd < first then until_ cd else first := by
  dsimp +zetaHave only [apu_lower]
  rw [until_eq]
  by_cases h : until_ cd < first
  · rw [if_pos h, show Nat.blt (until_ cd) first = true from Nat.ble_eq.mpr h]
  · have f : Nat.blt (until_ cd) first = false := by
      cases e : Nat.blt (until_ cd) first
      · rfl
      · exact absurd (Nat.ble_eq.mp e) h
    rw [if_neg h, f]

theorem rare_eq (g : Gsr) :
    apu_rare_first (absCore g)
      = g.rare.foldl (fun first cd => if until_ cd < first then until_ cd else first)
          (until_ g.ch1.env.cd) := by
  have e : apu_rare_first (absCore g)
      = apu_lower (apu_lower (apu_lower (apu_lower (apu_lower (apu_lower (apu_lower
          (apu_until g.ch1.env.cd.toInt) g.ch1.length.cd.toInt) g.sweep.cd.toInt)
          g.ch2.env.cd.toInt) g.ch2.length.cd.toInt) g.ch3.length.cd.toInt)
          g.ch4.env.cd.toInt) g.ch4.length.cd.toInt := rfl
  have s : ¬ until_ g.ch1.env.cd < until_ g.ch1.env.cd := Nat.lt_irrefl _
  rw [e]
  unfold Gsr.rare
  simp only [List.foldl_cons, List.foldl_nil, lower_eq, until_eq]
  rw [if_neg s]

theorem stuck_eq (cd : Int32) : apu_stuck cd.toInt = (cd != OFF && decide (cd < 1)) := by
  dsimp +zetaHave only [apu_stuck]
  rw [bne_off, lt_one]

theorem quiet_steps_eq (g : Gsr) (most : Nat) :
    apu_quiet_steps (absCore g) most = g.quiet_steps most := by
  have c1 : (absCore g).ch1.cd = g.ch1.cd.toInt := rfl
  have c2 : (absCore g).ch2.cd = g.ch2.cd.toInt := rfl
  have c3 : (absCore g).ch3.cd = g.ch3.cd.toInt := rfl
  have c4 : (absCore g).ch4.cd = g.ch4.cd.toInt := rfl
  dsimp +zetaHave only [apu_quiet_steps, apu_quiet_cap]
  unfold Gsr.quiet_steps
  rw [c1, c2, c3, c4, stuck_eq, stuck_eq, stuck_eq, lt_one, rare_eq]
  generalize g.rare.foldl (fun first cd => if until_ cd < first then until_ cd else first)
    (until_ g.ch1.env.cd) = first
  cases (g.ch1.cd != OFF && decide (g.ch1.cd < 1)) || (g.ch2.cd != OFF && decide (g.ch2.cd < 1))
  · cases (g.ch3.cd != OFF && decide (g.ch3.cd < 1)) || decide (g.ch4.cd < 1)
    · show (match Nat.blt (first - 1) most with | true => first - 1 | false => most)
          = if first - 1 < most then first - 1 else most
      by_cases h : first - 1 < most
      · rw [if_pos h, show Nat.blt (first - 1) most = true from Nat.ble_eq.mpr h]
      · have f : Nat.blt (first - 1) most = false := by
          cases e : Nat.blt (first - 1) most
          · rfl
          · exact absurd (Nat.ble_eq.mp e) h
        rw [if_neg h, f]
    · rfl
  · rfl

/-! ## `events` -/

theorem ofNat_wrap (n : Nat) : apu_wrap32 (Int.ofNat n) = (Int32.ofNat n).toInt := by
  rw [wrap32_eq]
  show (n : Int).bmod 4294967296 = (BitVec.ofNat 32 n).toInt
  rw [BitVec.toInt_eq_toNat_bmod, BitVec.toNat_ofNat, Int.natCast_emod]
  exact (Int.emod_bmod _ _).symm

theorem blt_false {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false := by
  cases e : Nat.blt a b
  · rfl
  · exact absurd (Nat.ble_eq.mp e) h

theorem blt_true {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.ble_eq.mpr h

theorem divisor_eq (p : Int32) (h : 0 ≤ p.toInt) :
    apu_divisor p.toInt = (if p == 0 then 1 else p.toInt.toNat) ∧ 0 < apu_divisor p.toInt
      ∧ apu_divisor p.toInt ≤ 2147483648 := by
  have b := (int32_bounds p).2
  have z : intEqb p.toInt (Int.ofNat 0) = (p == 0) := by
    rw [intEqb_eq]
    cases e : p == 0
    · have n : p ≠ 0 := by
        intro x
        rw [x] at e
        exact absurd e (by decide)
      exact decide_eq_false (fun x => n (Int32.toInt_inj.mp (x.trans (by decide))))
    · rw [show p = 0 from eq_of_beq e]
      decide
  dsimp +zetaHave only [apu_divisor]
  rw [z]
  cases e : p == 0
  · have n : p.toInt ≠ 0 := by
      intro x
      have : p = 0 := Int32.toInt_inj.mp (x.trans (by decide))
      rw [this] at e
      exact absurd e (by decide)
    show apu_u64 p.toInt = p.toInt.toNat ∧ 0 < apu_u64 p.toInt ∧ apu_u64 p.toInt ≤ 2147483648
    rw [u64_eq p h]
    refine ⟨rfl, ?_, ?_⟩
    · omega
    · omega
  · exact ⟨rfl, Nat.succ_pos 0, Nat.succ_le_succ (Nat.zero_le _)⟩

theorem events_eq (cd p : Int32) (k : Nat) (hc : 1 ≤ cd.toInt) (hp : 0 ≤ p.toInt)
    (hk : k < 9223372036854775808) :
    apu_events_count cd.toInt p.toInt k = (events cd p k).1
      ∧ apu_events_cd cd.toInt p.toInt k = (events cd p k).2.1.toInt
      ∧ apu_events_last cd.toInt p.toInt k = (events cd p k).2.2
      ∧ (events cd p k).1 ≤ k + 1 := by
  have b := (int32_bounds cd).2
  have u : apu_u64 cd.toInt = cd.toInt.toNat := u64_eq cd (by omega)
  obtain ⟨d, d0, d1⟩ := divisor_eq p hp
  dsimp +zetaHave only [apu_events_cd, apu_events_last, apu_events_rest, apu_events_count]
  unfold events
  rw [u]
  dsimp only
  rw [← d]
  generalize apu_divisor p.toInt = q at d0 d1 ⊢
  have c1 : 1 ≤ cd.toInt.toNat := by omega
  have c2 : cd.toInt.toNat < 2147483648 := by omega
  generalize cd.toInt.toNat = c at c1 c2 ⊢
  by_cases h : k < c
  · rw [if_pos h, blt_true h]
    exact ⟨rfl, ofNat_wrap _, rfl, Nat.zero_le _⟩
  · rw [if_neg h, blt_false h]
    have dm := Nat.div_add_mod (k - c) q
    have ml := Nat.mod_lt (k - c) d0
    have dl : (k - c) / q ≤ k - c := Nat.div_le_self _ _
    have e : ((k - c) / q + 1) % 18446744073709551616 = 1 + (k - c) / q := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]
    have mul : (1 + (k - c) / q) * q = q + q * ((k - c) / q) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    have rest : ((c + ((1 + (k - c) / q) * q) % 18446744073709551616) % 18446744073709551616
          + (18446744073709551616 - k)) % 18446744073709551616
        = c + (1 + (k - c) / q) * q - k := by
      rw [mul]
      generalize q * ((k - c) / q) = m at dm
      omega
    have lst : Nat.beq ((k - c) % q) 0 = ((k - c) % q == 0) := by
      cases (k - c) % q <;> rfl
    refine ⟨e, ?_, lst, ?_⟩
    · show apu_wrap32 (Int.ofNat _) = _
      rw [e, rest]
      exact ofNat_wrap _
    · show 1 + (k - c) / q ≤ k + 1
      omega

/-! ## The generators -/

theorem square_skip_eq (s : Square) (k : Nat) (h : Ahead s.cd) (hk : k < 9223372036854775808) :
    absSquare (skip_duty s k) = apu_skip_duty (absSquare s) k := by
  have c : (absSquare s).cd = s.cd.toInt := rfl
  have per : (i32u16 s.period).toInt = Int.ofNat s.period.toNat := by
    show (Int32.ofNat s.period.toNat).toInt = (s.period.toNat : Int)
    have := s.period.toNat_lt
    exact Int32.toInt_ofNat_of_lt (by omega)
  dsimp +zetaHave only [apu_skip_duty]
  unfold skip_duty
  rw [c, eqb_off]
  cases hb : s.cd == OFF
  · have hc : 1 ≤ s.cd.toInt := by
      cases h with
      | inl x => rw [x] at hb; exact absurd hb (by decide)
      | inr x => exact x
    have ev := events_eq s.cd (i32u16 s.period) k hc
      (by rw [per]; exact Int.ofNat_nonneg _) hk
    obtain ⟨e1, e2, -, e4⟩ := ev
    have pp : (Int.ofNat (absSquare s).period) = (i32u16 s.period).toInt := per.symm
    show absSquare _ = apu_skip_counted (absSquare s)
      { absSquare s with cd := apu_events_cd s.cd.toInt (Int.ofNat (absSquare s).period) k }
      (apu_events_count s.cd.toInt (Int.ofNat (absSquare s).period) k)
    rw [pp, e1, e2]
    generalize events s.cd (i32u16 s.period) k = ev at e1 e2 e4 ⊢
    obtain ⟨count, cd, last⟩ := ev
    dsimp only at e4 ⊢
    dsimp +zetaHave only [apu_skip_counted]
    cases hn : count with
    | zero => rfl
    | succ n =>
      rw [if_pos (Nat.succ_pos n)]
      show absSquare _ = apu_skip_moved _ (n + 1)
      dsimp +zetaHave only [apu_skip_moved]
      have p8 := s.pos.toNat_lt
      have ps : apu_skip_pos s.pos.toNat (n + 1)
          = (UInt8.ofNat ((s.pos.toNat + (n + 1) - 1) % 8)).toNat := by
        rw [toNat_pos8]
        dsimp +zetaHave only [apu_skip_pos]
        have big : n + 1 ≤ 9223372036854775808 := by omega
        have m : ((s.pos.toNat + (n + 1)) % 18446744073709551616 + 18446744073709551615)
            % 18446744073709551616 = s.pos.toNat + (n + 1) - 1 := by omega
        rw [m]
        exact and_mask (s.pos.toNat + (n + 1) - 1) 3
      have a := square_advance_eq
        { s with cd := cd, pos := UInt8.ofNat ((s.pos.toNat + (n + 1) - 1) % 8) }
      have q : absSquare { s with cd := cd, pos := UInt8.ofNat ((s.pos.toNat + (n + 1) - 1) % 8) }
          = { { absSquare s with cd := cd.toInt } with
              pos := apu_skip_pos s.pos.toNat (n + 1) } := by
        rw [ps]; rfl
      rw [q] at a
      show absSquare { Square.advance _ with reloaded := true } = _
      exact congrArg (fun x : ApuSquare => { x with reloaded := true }) a
  · rfl

theorem wave_period_nonneg (w : Wave) : 0 ≤ w.period.toInt := by
  rw [wave_period_eq]
  dsimp +zetaHave only [apu_wave_period, absWave]
  have h : Nat.land w.nr4.toNat 7 ≤ 7 := Nat.and_le_right
  have l := w.nr3.toNat_lt
  have o : Nat.lor (Nat.land w.nr4.toNat 7 * 256) w.nr3.toNat < 2 ^ 11 :=
    Nat.or_lt_two_pow (by omega) (by omega)
  have e : ∀ n : Nat, n < 2 ^ 11 → (0 : Int) ≤ Int.ofNat 2048 - Int.ofNat n := by
    intro n hn
    show (0 : Int) ≤ (2048 : Int) - (n : Int)
    omega
  rw [intSub_eq]
  exact e _ o

theorem wave_skip_eq (g : Gsr) (k : Nat) (h : Ahead g.ch3.cd) (hk : k < 9223372036854775808) :
    absCore (g.skip_wave k) = apu_skip_wave (absCore g) k := by
  have c : (absCore g).ch3.cd = g.ch3.cd.toInt := rfl
  have per : apu_wave_period (absCore g).ch3 = g.ch3.period.toInt := (wave_period_eq g.ch3).symm
  dsimp +zetaHave only [apu_skip_wave]
  unfold Gsr.skip_wave
  rw [c, eqb_off]
  cases hb : g.ch3.cd == OFF
  · have hc : 1 ≤ g.ch3.cd.toInt := by
      cases h with
      | inl x => rw [x] at hb; exact absurd hb (by decide)
      | inr x => exact x
    obtain ⟨e1, e2, e3, e4⟩ :=
      events_eq g.ch3.cd g.ch3.period k hc (wave_period_nonneg g.ch3) hk
    show absCore _ = apu_skip_wave_moved (absCore g)
      (apu_events_count g.ch3.cd.toInt (apu_wave_period (absCore g).ch3) k)
      (apu_events_cd g.ch3.cd.toInt (apu_wave_period (absCore g).ch3) k)
      (apu_events_last g.ch3.cd.toInt (apu_wave_period (absCore g).ch3) k)
    rw [per, e1, e2, e3]
    generalize events g.ch3.cd g.ch3.period k = ev at e1 e2 e3 e4 ⊢
    obtain ⟨count, cd, last⟩ := ev
    dsimp only at e4 ⊢
    dsimp +zetaHave only [apu_skip_wave_moved]
    cases hn : count with
    | zero => rfl
    | succ n =>
      rw [if_pos (Nat.succ_pos n)]
      have p8 := g.ch3.pos.toNat_lt
      have p32 : (g.ch3.pos.toNat + (n + 1)) % 32 < 256 := by omega
      have tn : (UInt8.ofNat ((g.ch3.pos.toNat + (n + 1)) % 32)).toNat
          = (g.ch3.pos.toNat + (n + 1)) % 32 := by
        rw [UInt8.toNat_ofNat']; exact Nat.mod_eq_of_lt p32
      have wp : apu_wave_pos g.ch3.pos.toNat (n + 1)
          = (g.ch3.pos.toNat + (n + 1)) % 32 := by
        dsimp +zetaHave only [apu_wave_pos]
        have m : (g.ch3.pos.toNat + (n + 1)) % 18446744073709551616 = g.ch3.pos.toNat + (n + 1) := by
          omega
        rw [m]
        exact and_mask (g.ch3.pos.toNat + (n + 1)) 5
      have half : (UInt8.ofNat ((g.ch3.pos.toNat + (n + 1)) % 32) >>> (1 : UInt8)).toNat
          = (g.ch3.pos.toNat + (n + 1)) % 32 / 2 := by
        rw [UInt8.toNat_shiftRight, tn, show (1 : UInt8).toNat % 8 = 1 from rfl,
          Nat.shiftRight_eq_div_pow]
      have at_ : 32 + (g.ch3.pos.toNat + (n + 1)) % 32 / 2 < 48 := by omega
      have r := reg_abs g _ at_
      have ps : (absCore g).ch3.pos = g.ch3.pos.toNat := rfl
      show _ = { absCore g with
        ch3 := { (absCore g).ch3 with
          cd := cd.toInt, just_read := last,
          pos := apu_wave_pos g.ch3.pos.toNat (n + 1),
          buf := apu_reg (absCore g) (32 + apu_wave_pos g.ch3.pos.toNat (n + 1) / 2) } }
      rw [wp, r]
      rw [if_neg Bool.false_ne_true]
      unfold absCore absWave
      dsimp only
      rw [tn, half]
      rfl
  · rfl

theorem shifts_eq (k : Nat) (n : Noise) : absNoise (shift_times n k) = apu_shifts k (absNoise n) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    show absNoise (shift_times n.shift k) = apu_shifts k (apu_noise_shift (absNoise n))
    rw [ih, noise_shift_eq]

theorem prescale_nonneg (nr3 : UInt8) : 0 ≤ (prescale nr3).toInt := by
  have t : ∀ n : Fin 256, 0 ≤ (prescale (UInt8.ofNat n.val)).toInt := by decide +kernel
  have := t ⟨nr3.toNat, nr3.toNat_lt⟩
  simpa only [UInt8.ofNat_toNat] using this

theorem noise_skip_eq (g : Gsr) (k : Nat) (h : 1 ≤ g.ch4.cd.toInt) (hk : k < 9223372036854775808) :
    absCore (g.skip_noise k) = apu_skip_noisy (absCore g) k := by
  have key : absNoise (g.skip_noise k).ch4 = apu_skip_noise (absNoise g.ch4) k
      ∧ g.skip_noise k = { g with ch4 := (g.skip_noise k).ch4 } := by
    have c : (absNoise g.ch4).cd = g.ch4.cd.toInt := rfl
    have per : apu_noise_prescale (absNoise g.ch4).nr3 = (prescale g.ch4.nr3).toInt :=
      (noise_prescale_eq g.ch4.nr3).symm
    obtain ⟨e1, e2, -, e4⟩ :=
      events_eq g.ch4.cd (prescale g.ch4.nr3) k h (prescale_nonneg _) hk
    dsimp +zetaHave only [apu_skip_noise]
    unfold Gsr.skip_noise
    rw [c, per, e1, e2]
    generalize events g.ch4.cd (prescale g.ch4.nr3) k = ev at e1 e2 e4 ⊢
    obtain ⟨count, cd, last⟩ := ev
    dsimp only at e4 ⊢
    dsimp +zetaHave only [apu_skip_counter]
    cases hn : count with
    | zero => exact ⟨rfl, rfl⟩
    | succ n =>
      rw [if_neg (Nat.succ_ne_zero n)]
      have old : (g.ch4.counter &&& 0x3FFF).toNat = Nat.land g.ch4.counter.toNat 16383 :=
        and16 _ _
      have ob : Nat.land g.ch4.counter.toNat 16383 ≤ 16383 := Nat.and_le_right
      have cnt : (UInt16.ofNat ((Nat.land g.ch4.counter.toNat 16383 + (n + 1)) % 0x4000)).toNat
          = Nat.land ((Nat.land g.ch4.counter.toNat 16383 + (n + 1)) % 18446744073709551616)
              16383 % 65536 := by
        have m : (Nat.land g.ch4.counter.toNat 16383 + (n + 1)) % 18446744073709551616
            = Nat.land g.ch4.counter.toNat 16383 + (n + 1) := by omega
        have a : Nat.land (Nat.land g.ch4.counter.toNat 16383 + (n + 1)) 16383
            = (Nat.land g.ch4.counter.toNat 16383 + (n + 1)) % 16384 := and_mask _ 14
        rw [m, UInt16.toNat_ofNat', a]
      have sh : (g.ch4.nr3 >>> (4 : UInt8)).toNat = g.ch4.nr3.toNat / 16 := by
        rw [UInt8.toNat_shiftRight, show (4 : UInt8).toNat % 8 = 4 from rfl,
          Nat.shiftRight_eq_div_pow]
      have lt14 : decide (g.ch4.nr3 >>> (4 : UInt8) < (14 : UInt8))
          = Nat.blt (g.ch4.nr3.toNat / 16) 14 := by
        have i : (g.ch4.nr3 >>> (4 : UInt8) < (14 : UInt8)) ↔ g.ch4.nr3.toNat / 16 < 14 := by
          rw [UInt8.lt_iff_toNat_lt, sh]
          exact Iff.rfl
        by_cases x : g.ch4.nr3.toNat / 16 < 14
        · rw [blt_true x, decide_eq_true (i.mpr x)]
        · rw [blt_false x, decide_eq_false (fun y => x (i.mp y))]
      have low : (g.ch4.nr3 >>> (4 : UInt8) &&& (15 : UInt8)).toNat
          = Nat.land (g.ch4.nr3.toNat / 16) 15 := by
        rw [and8, sh]; rfl
      have le15 : Nat.land (g.ch4.nr3.toNat / 16) 15 ≤ 15 := Nat.and_le_right
      let m : Noise :=
        { g.ch4 with
          cd := cd
          counter := UInt16.ofNat ((Nat.land g.ch4.counter.toNat 16383 + (n + 1)) % 0x4000) }
      have am : absNoise m = { absNoise g.ch4 with
          cd := cd.toInt,
          counter := Nat.land ((Nat.land g.ch4.counter.toNat 16383 + (n + 1))
            % 18446744073709551616) 16383 % 65536 } := by
        rw [← cnt]; rfl
      have ab : (absNoise g.ch4).counter = g.ch4.counter.toNat := rfl
      rw [ab, ← am]
      dsimp +zetaHave only [apu_skip_shifts]
      have f1 : (absNoise m).nr3 = g.ch4.nr3.toNat := rfl
      have f2 : (absNoise m).master = g.ch4.master := rfl
      have f3 : (absNoise m).live = g.ch4.live := rfl
      rw [f1, f2, f3, ← lt14, old]
      cases hcond : decide (g.ch4.nr3 >>> (4 : UInt8) < (14 : UInt8)) && (g.ch4.master || g.ch4.live)
      · exact ⟨rfl, rfl⟩
      · refine ⟨?_, rfl⟩
        rw [low]
        have half_le : 2 ^ Nat.land (g.ch4.nr3.toNat / 16) 15 ≤ 32768 :=
          Nat.pow_le_pow_right (by decide) le15
        have half_pos : 0 < 2 ^ Nat.land (g.ch4.nr3.toNat / 16) 15 := Nat.pow_pos (by decide)
        generalize hh : 2 ^ Nat.land (g.ch4.nr3.toNat / 16) 15 = half at half_le half_pos ⊢
        have hm : half % 18446744073709551616 = half := Nat.mod_eq_of_lt (by omega)
        have sm : (half * 2) % 18446744073709551616 = 2 * half := by omega
        have nz : Nat.beq (2 * half) 0 = false := by
          cases e : Nat.beq (2 * half) 0
          · rfl
          · have := Nat.eq_of_beq_eq_true e; omega
        dsimp +zetaHave only [apu_skip_half, apu_skip_span]
        rw [hm, sm, nz]
        have rises : apu_rises (Nat.land g.ch4.counter.toNat 16383) (n + 1) half (2 * half)
            = (Nat.land g.ch4.counter.toNat 16383 + half + (n + 1)) / (2 * half)
              - (Nat.land g.ch4.counter.toNat 16383 + half) / (2 * half) := by
          dsimp +zetaHave only [apu_rises]
          generalize Nat.land g.ch4.counter.toNat 16383 = o at ob ⊢
          have m1 : (o + half) % 18446744073709551616 = o + half := by omega
          have m2 : (o + half + (n + 1)) % 18446744073709551616 = o + half + (n + 1) := by omega
          rw [m1, m2]
          have mono : (o + half) / (2 * half) ≤ (o + half + (n + 1)) / (2 * half) :=
            Nat.div_le_div_right (by omega)
          have top : (o + half + (n + 1)) / (2 * half) ≤ o + half + (n + 1) := Nat.div_le_self _ _
          generalize (o + half + (n + 1)) / (2 * half) = x at mono top ⊢
          generalize (o + half) / (2 * half) = y at mono ⊢
          omega
        show _ = apu_shifts (apu_rises _ _ half (2 * half)) _
        rw [rises]
        exact shifts_eq _ m
  have e : absCore (g.skip_noise k) = { absCore g with ch4 := absNoise (g.skip_noise k).ch4 } := by
    exact (congrArg absCore key.2).trans rfl
  rw [e, key.1]
  rfl

/-! ## `k` steps without a rare event -/

theorem down_eq (cd by_ : Int32) : (down cd by_).toInt = apu_shifted cd.toInt by_.toInt := by
  unfold down
  dsimp +zetaHave only [apu_shifted]
  rw [eqb_off, intSub_eq, wrap32_sub]
  unfold bne
  cases hb : cd == OFF
  · rfl
  · show cd.toInt = apu_off
    rw [off_toInt, show cd = OFF from eq_of_beq hb]

theorem skip_quiet_eq (g : Gsr) (k : Nat) (h1 : Ahead g.ch1.cd) (h2 : Ahead g.ch2.cd)
    (h3 : Ahead g.ch3.cd) (h4 : 1 ≤ g.ch4.cd.toInt) (hk : k < 9223372036854775808) :
    absCore (g.skip_quiet k) = apu_skip_quiet (absCore g) k := by
  have by_eq : apu_by k = (Int32.ofNat (k % 0x80000000)).toInt := by
    have m : Nat.land k 2147483647 = k % 0x80000000 := and_mask k 31
    dsimp +zetaHave only [apu_by]
    rw [m]
    exact ofNat_wrap _
  unfold apu_skip_quiet Gsr.skip_quiet
  dsimp only
  generalize hm : ({ ({ g with
      cc := UInt16.ofNat ((g.cc.toNat + k) % 0x8000)
      ch1 := skip_duty g.ch1 k
      ch2 := skip_duty g.ch2 k } : Gsr) with
    ch1 := { (skip_duty g.ch1 k) with
        env := { (skip_duty g.ch1 k).env with
          cd := down (skip_duty g.ch1 k).env.cd (Int32.ofNat (k % 0x80000000)) },
        length := { (skip_duty g.ch1 k).length with
          cd := down (skip_duty g.ch1 k).length.cd (Int32.ofNat (k % 0x80000000)) } }
    sweep := { g.sweep with cd := down g.sweep.cd (Int32.ofNat (k % 0x80000000)) }
    ch2 := { (skip_duty g.ch2 k) with
        env := { (skip_duty g.ch2 k).env with
          cd := down (skip_duty g.ch2 k).env.cd (Int32.ofNat (k % 0x80000000)) },
        length := { (skip_duty g.ch2 k).length with
          cd := down (skip_duty g.ch2 k).length.cd (Int32.ofNat (k % 0x80000000)) } }
    ch3 := { g.ch3 with
        length := { g.ch3.length with cd := down g.ch3.length.cd (Int32.ofNat (k % 0x80000000)) } }
    ch4 := { g.ch4 with
        env := { g.ch4.env with cd := down g.ch4.env.cd (Int32.ofNat (k % 0x80000000)) },
        length := { g.ch4.length with
          cd := down g.ch4.length.cd (Int32.ofNat (k % 0x80000000)) } } } : Gsr) = m
  have units : absCore m = apu_skip_units (absCore g) k (apu_by k) := by
    subst hm
    have cc : (UInt16.ofNat ((g.cc.toNat + k) % 0x8000)).toNat
        = Nat.land (((absCore g).clk + k) % 18446744073709551616) 32767 := by
      have c : (absCore g).clk = g.cc.toNat := rfl
      have lt := g.cc.toNat_lt
      rw [c, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (show g.cc.toNat + k < 18446744073709551616 by omega)]
      exact (and_mask _ 15).symm
    have s1 := square_skip_eq g.ch1 k h1 hk
    have s2 := square_skip_eq g.ch2 k h2 hk
    dsimp +zetaHave only [apu_skip_units, apu_shift_square]
    have a1 : (absCore g).ch1 = absSquare g.ch1 := rfl
    have a2 : (absCore g).ch2 = absSquare g.ch2 := rfl
    have cc' : (UInt16.ofNat ((g.cc.toNat + k) % 0x8000)).toNat
        = Nat.land (((absCore g).clk + k) % 18446744073709551616) 32767 % 65536 := by
      rw [← cc]
      exact (Nat.mod_eq_of_lt (UInt16.toNat_lt _)).symm
    rw [a1, a2, ← s1, ← s2, ← cc', by_eq]
    unfold absCore absSquare absSweep absWave absNoise absEnvelope absLength
    dsimp only
    simp only [down_eq]
  have m3 : m.ch3.cd = g.ch3.cd := by subst hm; rfl
  have m4 : m.ch4.cd = g.ch4.cd := by subst hm; rfl
  have w := wave_skip_eq m k (m3 ▸ h3) hk
  have m4' : (m.skip_wave k).ch4.cd = g.ch4.cd := by
    rw [← m4]
    unfold Gsr.skip_wave
    split <;> rfl
  have n := noise_skip_eq (m.skip_wave k) k (m4' ▸ h4) hk
  rw [n, w, units]

/-! ## `run` -/

theorem run_go_skip (n : Nat) : ∀ (j : Nat) (c : ApuCore), apu_run_go n j c = apu_run_go (n - j) 0 c := by
  induction n with
  | zero =>
    intro j c
    rw [Nat.zero_sub]
    cases j <;> simp only [apu_run_go]
  | succ n ih =>
    intro j c
    cases j with
    | zero => rfl
    | succ j =>
      rw [Nat.succ_sub_succ]
      simp only [apu_run_go]
      exact ih j c

theorem ahead_of_quiet (g : Gsr) (most : Nat) (h : 0 < g.quiet_steps most) :
    Ahead g.ch1.cd ∧ Ahead g.ch2.cd ∧ Ahead g.ch3.cd ∧ 1 ≤ g.ch4.cd.toInt
      ∧ g.quiet_steps most ≤ most := by
  have one : (1 : Int32).toInt = 1 := by decide
  have ge : ∀ cd : Int32, ¬ cd < 1 → 1 ≤ cd.toInt := by
    intro cd n
    have : ¬ cd.toInt < (1 : Int32).toInt := fun x => n (Int32.lt_iff_toInt_lt.mpr x)
    omega
  have ah : ∀ cd : Int32, (cd != OFF && decide (cd < 1)) = false → Ahead cd := by
    intro cd x
    cases hb : cd == OFF
    · refine Or.inr (ge cd (fun y => ?_))
      unfold bne at x
      rw [hb, decide_eq_true y] at x
      exact absurd x (by decide)
    · exact Or.inl (eq_of_beq hb)
  unfold Gsr.quiet_steps at h ⊢
  cases a : (g.ch1.cd != OFF && decide (g.ch1.cd < 1)) || (g.ch2.cd != OFF && decide (g.ch2.cd < 1))
  · cases b : (g.ch3.cd != OFF && decide (g.ch3.cd < 1)) || decide (g.ch4.cd < 1)
    · rw [Bool.or_eq_false_iff] at a b
      refine ⟨ah _ a.1, ah _ a.2, ah _ b.1, ge _ (of_decide_eq_false b.2), ?_⟩
      rw [if_neg (by decide), if_neg (by decide)]
      dsimp only
      split <;> omega
    · rw [a, b, if_neg (by decide), if_pos rfl] at h
      exact absurd h (Nat.lt_irrefl 0)
  · rw [a, if_pos rfl] at h
    exact absurd h (Nat.lt_irrefl 0)

theorem run_eq (left : Nat) : ∀ g : Gsr, left < 18446744073709551616 →
    absCore (g.run left) = apu_run left (absCore g) := by
  unfold apu_run
  induction left using Nat.strongRecOn with
  | _ left ih =>
    intro g hl
    rw [Gsr.run]
    cases left with
    | zero =>
      rw [dif_neg (Nat.lt_irrefl 0)]
      simp only [apu_run_go]
    | succ n =>
      rw [dif_pos (Nat.succ_pos n)]
      have one : absCore (g.tick.run (n + 1 - 1)) = apu_run_go n 0 (apu_tick (absCore g)) := by
        rw [Nat.add_sub_cancel, ← tick_eq]
        exact ih n (Nat.lt_succ_self n) g.tick (by omega)
      have sk : Nat.beq (absCore g).skip 0 = (g.skip == 0) := by
        show Nat.beq g.skip.toNat 0 = _
        cases e : g.skip == 0
        · cases f : Nat.beq g.skip.toNat 0
          · rfl
          · have z : g.skip = 0 := by
              apply UInt8.toNat_inj.mp
              exact (Nat.eq_of_beq_eq_true f).trans rfl
            rw [z] at e
            exact absurd e (by decide)
        · rw [show g.skip = 0 from eq_of_beq e]
          decide
      have ge4 : Nat.ble 4 (n + 1) = decide (n + 1 ≥ 4) := by
        by_cases x : 4 ≤ n + 1
        · rw [Nat.ble_eq.mpr x, decide_eq_true x]
        · rw [decide_eq_false x]
          cases e : Nat.ble 4 (n + 1)
          · rfl
          · exact absurd (Nat.ble_eq.mp e) x
      have batch : apu_batch (absCore g) (n + 1)
          = if (decide (n + 1 ≥ 4) && g.dot_phase && g.skip == 0) = true
            then g.quiet_steps ((n + 1) / 2) else 0 := by
        have sk' : Nat.beq g.skip.toNat 0 = (g.skip == 0) := sk
        show (match Nat.ble 4 (n + 1) && g.dot_phase && Nat.beq g.skip.toNat 0 with
          | true => apu_quiet_steps (absCore g) ((n + 1) / 2) | false => 0) = _
        rw [sk', ge4, quiet_steps_eq]
        cases decide (n + 1 ≥ 4) && g.dot_phase && g.skip == 0 <;> rfl
      simp only [apu_run_go]
      rw [batch]
      split
      · split
        · rename_i hk
          obtain ⟨a1, a2, a3, a4, le⟩ := ahead_of_quiet g _ hk
          rw [show Nat.beq (g.quiet_steps ((n + 1) / 2)) 0 = false by
            cases e : g.quiet_steps ((n + 1) / 2) with
            | zero => rw [e] at hk; exact absurd hk (Nat.lt_irrefl 0)
            | succ m => rfl]
          show _ = apu_run_go n _ (apu_skip_quiet (absCore g) _)
          have kb : g.quiet_steps ((n + 1) / 2) < 9223372036854775808 := by omega
          rw [← skip_quiet_eq g _ a1 a2 a3 a4 kb, run_go_skip]
          have d : n - (2 * g.quiet_steps ((n + 1) / 2) - 1)
              = n + 1 - 2 * g.quiet_steps ((n + 1) / 2) := by omega
          rw [d]
          exact ih _ (by omega) _ (by omega)
        · rename_i hk
          have z : g.quiet_steps ((n + 1) / 2) = 0 := Nat.eq_zero_of_not_pos hk
          rw [z]
          exact one
      · exact one

theorem apu_run_eq (a : Apu) (dots : Nat) (h : dots < 18446744073709551616) :
    absApu (a.run dots) = apu_run dots (absApu a) := by
  cases a
  exact run_eq dots _ h

/-- The specification's `run` is `n` of its ticks, on every state whose pulse periods are not 0
(every state reachable from power-on: `Theorems`/`RunTheorems`). -/
theorem spec_run_eq_ticks (g : Gsr) (w : g.WF) (n : Nat) (h : n < 18446744073709551616) :
    apu_run n (absCore g) = apu_ticks n (absCore g) := by
  rw [← run_eq n g h, Gsr.run_eq_ticks n g w, ticks_eq]

end Ratboy.Apu
