/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Apu.State
import RatboyModel.Apu.LinkWrite
import RatboyModel.Spec.ApuFlat
/-! The model's state encoding (`State.lean`) is the specification's (`Spec/ApuFlat.lean`, which
`crates/apu/src/state.rt` carries as contracts): `save_state`, `load_state` and `key`. Bytes are
their numbers. -/

namespace Ratboy.Apu

open RatboyModel.Prelude
open RatboyModel.Spec.ApuFlat

abbrev nats (l : List UInt8) : List Nat := l.map UInt8.toNat

/-! ## Writing -/

theorem put8_eq (out : List UInt8) (v : UInt8) : nats (out ++ [v]) = apu_put8 (nats out) v.toNat := by
  simp [apu_put8, nats]

theorem put16_eq (out : List UInt8) (v : UInt16) :
    nats (u16_ out v) = apu_put16 (nats out) v.toNat := by
  have a : v.toUInt8.toNat = v.toNat % 256 := by simp
  have b : (v >>> 8).toUInt8.toNat = v.toNat / 256 % 256 := by
    have e : (8 : UInt16).toNat % 16 = 8 := rfl
    simp only [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, e, Nat.shiftRight_eq_div_pow]
  simp [u16_, apu_put16, apu_put8, nats, a, b]

theorem intModulo_i32 (v : Int32) : intModulo v.toInt 4294967296 = v.toUInt32.toNat := by
  have h : ∀ n : Int, (intModulo n 4294967296 : Int) = n % 4294967296 := by
    intro n
    cases n with
    | ofNat m => show ((m % 4294967296 : Nat) : Int) = (m : Int) % 4294967296; omega
    | negSucc m =>
      show ((4294967296 - Nat.succ (m % 4294967296) : Nat) : Int) = _
      rw [Int.negSucc_eq]; omega
  have e : v.toInt % 4294967296 = (v.toUInt32.toNat : Int) := by
    have t : v.toInt = v.toUInt32.toBitVec.toInt := rfl
    have u : v.toUInt32.toNat = v.toUInt32.toBitVec.toNat := rfl
    have lt := v.toUInt32.toBitVec.isLt
    rw [t, u, BitVec.toInt_eq_toNat_cond]
    split <;> omega
  have := h v.toInt
  omega

theorem put32_eq (out : List UInt8) (v : Int32) :
    nats (i32_ out v) = apu_put32 (nats out) v.toInt := by
  have a : v.toUInt32.toUInt16.toNat = v.toUInt32.toNat % 65536 := by simp
  have b : (v.toUInt32 >>> 16).toUInt16.toNat = v.toUInt32.toNat / 65536 % 65536 := by
    have e : (16 : UInt32).toNat % 32 = 16 := rfl
    simp only [UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, e, Nat.shiftRight_eq_div_pow]
  simp only [i32_, apu_put32, put16_eq, intModulo_i32, a, b]

theorem putb_eq (out : List UInt8) (v : Bool) : nats (b_ out v) = apu_putb (nats out) v := by
  cases v <;> simp [b_, apu_putb, apu_put8, nats]

theorem listGet_eq {A : Type} (l : List A) (i : Nat) : listGetElem? l i = l[i]? :=
  listGetElem?_eq l i

theorem put_regs_eq (k i : Nat) (regs out : List Nat) (h : i + k ≤ regs.length) :
    apu_put_regs k i regs out = out ++ (regs.drop i).take k := by
  induction k generalizing i out with
  | zero => simp [apu_put_regs]
  | succ k ih =>
    have lt : i < regs.length := by omega
    rw [apu_put_regs, ih _ _ (by omega), listGet_eq, List.getElem?_eq_getElem lt,
      List.drop_eq_getElem_cons lt, List.take_succ_cons]
    simp [apu_put8, RatboyModel.Spec.ApuGsr.apu_byte]

theorem put_env_link (out : List UInt8) (e : Envelope) :
    nats (put_env out e) = apu_put_env (nats out) (absEnvelope e) := by
  simp only [put_env, apu_put_env, put8_eq, put32_eq, absEnvelope]

theorem put_len_link (out : List UInt8) (l : Length) :
    nats (put_len out l) = apu_put_len (nats out) (absLength l) := by
  simp only [put_len, apu_put_len, put16_eq, put32_eq, absLength]

theorem put_square_link (out : List UInt8) (s : Square) :
    nats (put_square out s) = apu_put_square (nats out) (absSquare s) := by
  simp only [put_square, apu_put_square, put8_eq, put16_eq, put32_eq, putb_eq, put_env_link,
    put_len_link, absSquare]

theorem put_sweep_link (out : List UInt8) (s : Sweep) :
    nats (put_sweep out s) = apu_put_sweep (nats out) (absSweep s) := by
  simp only [put_sweep, apu_put_sweep, put8_eq, put16_eq, put32_eq, putb_eq, absSweep]

theorem put_wave_link (out : List UInt8) (w : Wave) :
    nats (put_wave out w) = apu_put_wave (nats out) (absWave w) := by
  simp only [put_wave, apu_put_wave, put8_eq, put32_eq, putb_eq, put_len_link, absWave]

theorem put_noise_link (out : List UInt8) (n : Noise) :
    nats (put_noise out n) = apu_put_noise (nats out) (absNoise n) := by
  simp only [put_noise, apu_put_noise, put8_eq, put16_eq, put32_eq, putb_eq, put_env_link,
    put_len_link, absNoise]

theorem put_gsr_link (out : List UInt8) (g : Gsr) :
    nats (put_gsr out g) = apu_put_core (nats out) (absCore g) := by
  have r : ∀ o : List UInt8, nats (o ++ g.regs.toList)
      = apu_put_regs 48 0 (g.regs.toList.map UInt8.toNat) (nats o) := by
    intro o
    have l : (g.regs.toList.map UInt8.toNat).length = 48 := by simp
    rw [put_regs_eq _ _ _ _ (by omega), List.drop_zero, List.take_of_length_le (by omega)]
    simp [nats]
  simp only [put_gsr, apu_put_core, apu_put_head, put_noise_link, put_wave_link, put_sweep_link,
    put_square_link, r, putb_eq, put16_eq, put8_eq, absCore]

/-- **`save_state`.** -/
theorem Apu.save_state_link (a : Apu) (out : List UInt8) :
    nats (a.save_state out) = apu_save (absApu a) (nats out) := by
  cases a with
  | Gambatte g =>
    have one : (1 : UInt8).toNat = 1 := rfl
    simp only [Apu.save_state, apu_save, absApu, put_gsr_link, put8_eq, one]

/-- **`key`.** -/
theorem Apu.key_link (a : Apu) (out : List UInt8) :
    nats (a.key out) = apu_save (absApu a) (nats out) :=
  a.save_state_link out

/-! ## Reading -/

/-- A reader of the model and one of the specification agree from every offset inside the input. -/
def Sim {α β : Type} (x : R α) (f : List Nat → Nat → Option (ApuRd β)) (g : α → β) : Prop :=
  ∀ (bytes : List UInt8) (i : Nat), i ≤ bytes.length →
    match x (bytes.drop i) with
    | none => f (nats bytes) i = none
    | some (a, rest) =>
      ∃ j, j ≤ bytes.length ∧ rest = bytes.drop j ∧ f (nats bytes) i = some ⟨g a, j⟩

theorem Sim.pure {α β : Type} (a : α) (g : α → β) :
    Sim (Pure.pure a) (fun _ i => apu_done (g a) i) g :=
  fun _ i h => ⟨i, h, rfl, rfl⟩

theorem Sim.bind {α β γ δ : Type} {x : R α} {f : List Nat → Nat → Option (ApuRd β)} {g : α → β}
    {k : α → R γ} {h : List Nat → ApuRd β → Option (ApuRd δ)} {g' : γ → δ}
    (first : Sim x f g) (next : ∀ a, Sim (k a) (fun b i => h b ⟨g a, i⟩) g') :
    Sim (x >>= k) (fun b i => apu_then (f b i) (h b)) g' := by
  intro bytes i le
  have a := first bytes i le
  have e : (x >>= k) (bytes.drop i)
      = match x (bytes.drop i) with | none => none | some (a, b) => k a b := rfl
  rw [e]
  cases c : x (bytes.drop i) with
  | none =>
    rw [c] at a
    simp only [a, apu_then]
  | some p =>
    obtain ⟨v, rest⟩ := p
    rw [c] at a
    obtain ⟨j, le', rfl, s⟩ := a
    have n := next v bytes j le'
    simp only [s, apu_then]
    exact n

/-- One read of a sequence. -/
local macro "rd" h:term : tactic => `(tactic| (refine Sim.bind $h fun _ => ?_; dsimp only))

theorem sim_u8 : Sim R.u8 apu_rd8 UInt8.toNat := by
  intro bytes i le
  dsimp only [apu_rd8]
  rw [listGet_eq]
  by_cases lt : i < bytes.length
  · rw [List.drop_eq_getElem_cons lt]
    refine ⟨i + 1, lt, rfl, ?_⟩
    simp [nats, List.getElem?_eq_getElem lt, apu_rd_at, apu_done]
  · have d : bytes.drop i = [] := List.drop_eq_nil_of_le (by omega)
    rw [d]
    show apu_rd_at _ _ = none
    rw [List.getElem?_eq_none (by simp [nats]; omega)]
    rfl

theorem sim_u16 : Sim R.u16 apu_rd16 UInt16.toNat := by
  unfold R.u16
  refine Sim.bind sim_u8 fun lo => ?_
  dsimp only
  refine Sim.bind sim_u8 fun hi => ?_
  dsimp only
  have e : (lo.toUInt16 ||| (hi.toUInt16 <<< 8)).toNat
      = Nat.lor lo.toNat (hi.toNat * 256 % 65536) := by
    have s : (8 : UInt16).toNat % 16 = 8 := rfl
    simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, s, UInt8.toNat_toUInt16, Nat.shiftLeft_eq]
    rfl
  rw [← e]
  exact Sim.pure _ _

theorem sim_i32 : Sim R.i32 apu_rd32 Int32.toInt := by
  unfold R.i32
  refine Sim.bind sim_u16 fun lo => ?_
  dsimp only
  refine Sim.bind sim_u16 fun hi => ?_
  dsimp only
  have e : (lo.toUInt32 ||| (hi.toUInt32 <<< 16)).toNat
      = Nat.lor lo.toNat (hi.toNat * 65536 % 4294967296) := by
    have s : (16 : UInt32).toNat % 32 = 16 := rfl
    simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, s, UInt16.toNat_toUInt32, Nat.shiftLeft_eq]
    rfl
  have w : ∀ u : UInt32, RatboyModel.Spec.ApuUnits.apu_wrap32 (Int.ofNat u.toNat) = u.toInt32.toInt := by
    intro u
    rw [wrap32_eq]
    have t : u.toInt32.toInt = u.toBitVec.toInt := rfl
    rw [t, BitVec.toInt_eq_toNat_bmod]
    rfl
  rw [← e, w]
  exact Sim.pure _ _

theorem sim_b : Sim R.b apu_rdb id := by
  intro bytes i le
  have a := sim_u8 bytes i le
  unfold apu_rdb
  cases c : bytes.drop i with
  | nil =>
    rw [c] at a
    have a : apu_rd8 (nats bytes) i = none := a
    show apu_then (apu_rd8 (nats bytes) i) _ = none
    rw [a]; rfl
  | cons v rest =>
    rw [c] at a
    obtain ⟨j, le', d, s⟩ := a
    have z : Nat.beq v.toNat 0 = (v == 0) := (u8_beq_toNat v 0).symm
    have o : Nat.beq v.toNat 1 = (v == 1) := (u8_beq_toNat v 1).symm
    have r : R.b (v :: rest)
        = if v == 0 then some (false, rest) else if v == 1 then some (true, rest) else none := rfl
    rw [r]
    simp only [s, apu_then, apu_bool, z, o]
    cases v == 0
    · cases v == 1
      · rfl
      · exact ⟨j, le', d, rfl⟩
    · exact ⟨j, le', d, rfl⟩

theorem sim_env : Sim get_env apu_get_env absEnvelope := by
  unfold get_env
  rd sim_i32
  rd sim_u8
  rd sim_u8
  exact Sim.pure _ _

theorem sim_len : Sim get_len apu_get_len absLength := by
  unfold get_len
  rd sim_i32
  rd sim_u16
  exact Sim.pure _ _

theorem sim_square : Sim get_square apu_get_square absSquare := by
  unfold get_square
  rd sim_i32
  rd sim_u16
  rd sim_u8
  rd sim_u8
  rd sim_b
  rd sim_env
  rd sim_len
  rd sim_u8
  rd sim_b
  rd sim_b
  exact Sim.pure _ _

theorem sim_sweep : Sim get_sweep apu_get_sweep absSweep := by
  unfold get_sweep
  rd sim_i32
  rd sim_u16
  rd sim_u8
  rd sim_b
  exact Sim.pure _ _

theorem sim_wave : Sim get_wave apu_get_wave absWave := by
  unfold get_wave
  rd sim_b
  rd sim_u8
  rd sim_u8
  rd sim_len
  rd sim_i32
  rd sim_b
  rd sim_u8
  rd sim_u8
  rd sim_u8
  rd sim_b
  exact Sim.pure _ _

theorem sim_noise : Sim get_noise apu_get_noise absNoise := by
  unfold get_noise
  rd sim_env
  rd sim_len
  rd sim_u8
  rd sim_u16
  rd sim_u16
  rd sim_i32
  rd sim_b
  rd sim_u8
  rd sim_b
  exact Sim.pure _ _

theorem get_regs_eq (b : List Nat) (k i at_ : Nat) (regs : List Nat) (h : i + k ≤ regs.length)
    (le : at_ ≤ b.length) :
    apu_get_regs k i b at_ regs
      = if at_ + k ≤ b.length then
          some ⟨regs.take i ++ (b.drop at_).take k ++ regs.drop (i + k), at_ + k⟩
        else none := by
  induction k generalizing i at_ regs with
  | zero => simp [apu_get_regs, apu_done, le]
  | succ k ih =>
    unfold apu_get_regs
    dsimp only [apu_rd8]
    rw [listGet_eq]
    by_cases lt : at_ < b.length
    · have li : i < regs.length := by omega
      rw [List.getElem?_eq_getElem lt]
      simp only [apu_rd_at, apu_done, apu_then]
      rw [ih (i + 1) (at_ + 1) (regs.set i b[at_]) (by simp; omega) (by omega)]
      by_cases fit : at_ + (k + 1) ≤ b.length
      · rw [if_pos (show at_ + 1 + k ≤ b.length by omega), if_pos fit]
        have t : (regs.set i b[at_]).take (i + 1) = regs.take i ++ [b[at_]] := by
          rw [List.take_succ_eq_append_getElem (by simpa using li), List.take_set_of_le (by omega),
            List.getElem_set_self]
        have d : (regs.set i b[at_]).drop (i + 1 + k) = regs.drop (i + (k + 1)) := by
          rw [List.drop_set_of_lt (by omega)]
          congr 1; omega
        rw [t, d, List.drop_eq_getElem_cons lt, List.take_succ_cons]
        have n : at_ + 1 + k = at_ + (k + 1) := by omega
        rw [n, List.append_assoc (List.take i regs)]
        rfl
      · rw [if_neg (show ¬ at_ + 1 + k ≤ b.length by omega), if_neg fit]
    · rw [List.getElem?_eq_none (by omega)]
      simp only [apu_rd_at, apu_then]
      rw [if_neg (by omega)]

theorem sim_regs (regs0 : List Nat) (h : regs0.length = 48) :
    Sim (R.bytes 48) (fun b i => apu_get_regs 48 0 b i regs0) (fun v => v.toList.map UInt8.toNat) := by
  intro bytes i le
  have s : ((bytes.drop i).take 48).toArray.size = min 48 (bytes.length - i) := by simp
  have len : (nats bytes).length = bytes.length := by simp [nats]
  have q := get_regs_eq (nats bytes) 48 0 i regs0 (by omega) (by omega)
  unfold R.bytes
  by_cases fits : i + 48 ≤ bytes.length
  · have e : ((bytes.drop i).take 48).toArray.size = 48 := by rw [s]; omega
    rw [dif_pos e]
    refine ⟨i + 48, fits, List.drop_drop .., ?_⟩
    rw [if_pos (by omega), List.take_zero, List.nil_append,
      List.drop_eq_nil_of_le (as := regs0) (i := 0 + 48) (by omega), List.append_nil] at q
    show apu_get_regs 48 0 (nats bytes) i regs0 = _
    rw [q]
    congr 2
    simp [nats, Vector.toList]
  · have e : ¬ ((bytes.drop i).take 48).toArray.size = 48 := by rw [s]; omega
    rw [dif_neg e]
    show apu_get_regs 48 0 (nats bytes) i regs0 = none
    rw [q, if_neg (by omega)]

theorem sim_gsr (regs0 : List Nat) (h : regs0.length = 48) :
    Sim get_gsr (apu_get_core regs0) absCore := by
  unfold get_gsr
  rd sim_b
  rd sim_b
  rd sim_b
  rd sim_b
  rd sim_b
  rd sim_u8
  rd sim_u16
  rd sim_b
  rd (sim_regs regs0 h)
  rd sim_square
  rd sim_square
  rd sim_sweep
  rd sim_wave
  rd sim_noise
  exact Sim.pure _ _

/-- **`load_state`**: the unit, the offset and the answer are the specification's. -/
theorem Apu.load_state_link (a : Apu) (bytes : List UInt8) (at_ : Nat) :
    apu_load (absApu a) (nats bytes) at_
      = ⟨absApu (a.load_state bytes at_).1, (a.load_state bytes at_).2.1,
          (a.load_state bytes at_).2.2⟩ := by
  obtain ⟨g0⟩ := a
  unfold apu_load Apu.load_state
  by_cases le : at_ ≤ bytes.length
  · have t := sim_u8 bytes at_ le
    cases c : bytes.drop at_ with
    | nil =>
      rw [c] at t
      have t : apu_rd8 (nats bytes) at_ = none := t
      simp only [t, R.u8, apu_load_tag]
    | cons v rest =>
      rw [c] at t
      obtain ⟨j, le', d, s⟩ := t
      have o : Nat.beq v.toNat 1 = (v == 1) := (u8_beq_toNat v 1).symm
      have regs : (absCore g0).regs.length = 48 := by
        simp [absApu, absCore]
      have g := sim_gsr _ regs bytes j le'
      rw [← d] at g
      simp only [s, R.u8, apu_load_tag, o]
      cases v == 1
      · rfl
      · cases k : get_gsr rest with
        | none =>
          rw [k] at g
          have g : apu_get_core (absCore g0).regs (nats bytes) j = none := g
          simp [absApu, g, apu_load_done]
        | some p =>
          obtain ⟨g1, rest1⟩ := p
          rw [k] at g
          obtain ⟨m, lm, dm, sm⟩ := g
          have l : bytes.length - rest1.length = m := by rw [dm, List.length_drop]; omega
          simp [sm, apu_load_done, l, absApu]
  · have d : bytes.drop at_ = [] := List.drop_eq_nil_of_le (by omega)
    have n : apu_rd8 (nats bytes) at_ = none := by
      dsimp only [apu_rd8]
      rw [listGet_eq, List.getElem?_eq_none (by simp [nats]; omega)]
      rfl
    simp only [d, n, R.u8, apu_load_tag]

end Ratboy.Apu
