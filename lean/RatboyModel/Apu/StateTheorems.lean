/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Apu.State
/-! `load_state` reads back what `save_state` wrote. -/

namespace Ratboy.Apu

theorem R.bind_eq {α β : Type} {x : R α} {f : α → R β} {b rest : List UInt8} {a : α}
    (h : x b = some (a, rest)) : (x >>= f) b = f a rest := by
  show (match x b with | none => none | some (a, b) => f a b) = _
  rw [h]

theorem R.pure_eq {α : Type} (a : α) (b : List UInt8) : (pure a : R α) b = some (a, b) := rfl

theorem R.u8_cons (v : UInt8) (rest : List UInt8) : R.u8 (v :: rest) = some (v, rest) := rfl

theorem R.b_cons (v : Bool) (rest : List UInt8) :
    R.b ((if v then 1 else 0) :: rest) = some (v, rest) := by
  cases v <;> rfl

theorem join_nat (lo hi k : Nat) (h : lo < 2 ^ k) : lo ||| hi <<< k = hi * 2 ^ k + lo := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq]

theorem u16_join (v : UInt16) : v.toUInt8.toUInt16 ||| ((v >>> 8).toUInt8.toUInt16 <<< 8) = v := by
  apply UInt16.toNat_inj.mp
  have hv := v.toNat_lt
  have e : (8 : UInt16).toNat % 16 = 8 := rfl
  simp only [UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt16.toNat_shiftRight, e,
    UInt8.toNat_toUInt16, UInt16.toNat_toUInt8, Nat.shiftRight_eq_div_pow]
  have m : ∀ x : Nat, x < 256 → x <<< 8 % 2 ^ 16 = x <<< 8 := by
    intro x hx
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [m _ (by omega), join_nat _ _ 8 (by omega)]
  omega

theorem u32_join (v : UInt32) :
    v.toUInt16.toUInt32 ||| ((v >>> 16).toUInt16.toUInt32 <<< 16) = v := by
  apply UInt32.toNat_inj.mp
  have hv := v.toNat_lt
  have e : (16 : UInt32).toNat % 32 = 16 := rfl
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, e,
    UInt16.toNat_toUInt32, UInt32.toNat_toUInt16, Nat.shiftRight_eq_div_pow]
  have m : ∀ x : Nat, x < 65536 → x <<< 16 % 2 ^ 32 = x <<< 16 := by
    intro x hx
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  rw [m _ (by omega), join_nat _ _ 16 (by omega)]
  omega

def enc16 (v : UInt16) : List UInt8 := [v.toUInt8, (v >>> 8).toUInt8]
def enc32 (v : Int32) : List UInt8 := enc16 v.toUInt32.toUInt16 ++ enc16 (v.toUInt32 >>> 16).toUInt16
def encB (v : Bool) : List UInt8 := [if v then 1 else 0]

theorem u16_eq (out : List UInt8) (v : UInt16) : u16_ out v = out ++ enc16 v := rfl
theorem i32_eq (out : List UInt8) (v : Int32) : i32_ out v = out ++ enc32 v := by
  simp [i32_, u16_, enc32, enc16, List.append_assoc]
theorem b_eq (out : List UInt8) (v : Bool) : b_ out v = out ++ encB v := rfl

theorem get_u16 (v : UInt16) (rest : List UInt8) : R.u16 (enc16 v ++ rest) = some (v, rest) := by
  unfold R.u16
  rw [R.bind_eq (show R.u8 (enc16 v ++ rest) = some (v.toUInt8, (v >>> 8).toUInt8 :: rest) from rfl),
    R.bind_eq (R.u8_cons _ _), R.pure_eq, u16_join]

theorem get_i32 (v : Int32) (rest : List UInt8) : R.i32 (enc32 v ++ rest) = some (v, rest) := by
  unfold R.i32 enc32
  rw [List.append_assoc, R.bind_eq (get_u16 _ _), R.bind_eq (get_u16 _ _), R.pure_eq, u32_join]
  rfl

theorem get_b (v : Bool) (rest : List UInt8) : R.b (encB v ++ rest) = some (v, rest) := R.b_cons v rest

theorem get_u8 (v : UInt8) (rest : List UInt8) : R.u8 ([v] ++ rest) = some (v, rest) := rfl

theorem get_bytes {n : Nat} (v : Vector UInt8 n) (rest : List UInt8) :
    R.bytes n (v.toList ++ rest) = some (v, rest) := by
  have l : v.toList.length = n := by simp
  have t : (v.toList ++ rest).take n = v.toList := List.take_left' l
  have d : (v.toList ++ rest).drop n = rest := List.drop_left' l
  have s : ((v.toList ++ rest).take n).toArray.size = n := by rw [t]; simpa using l
  unfold R.bytes
  rw [dif_pos s, d]
  congr 2
  apply Vector.toArray_inj.mp
  show ((v.toList ++ rest).take n).toArray = v.toArray
  rw [t]
  rfl

/-! Each `put_x` appends `enc_x`, and `get_x` reads it back. -/

def enc_env (e : Envelope) : List UInt8 := enc32 e.cd ++ [e.nr2] ++ [e.volume]
def enc_len (l : Length) : List UInt8 := enc32 l.cd ++ enc16 l.count

theorem put_env_eq (out : List UInt8) (e : Envelope) : put_env out e = out ++ enc_env e := by
  simp [put_env, enc_env, i32_eq, List.append_assoc]

theorem put_len_eq (out : List UInt8) (l : Length) : put_len out l = out ++ enc_len l := by
  simp [put_len, enc_len, i32_eq, u16_eq, List.append_assoc]

/-- One field of a reader: `rw` with the reader of that field. -/
theorem get_env_enc (e : Envelope) (rest : List UInt8) :
    get_env (enc_env e ++ rest) = some (e, rest) := by
  unfold get_env enc_env
  simp only [List.append_assoc]
  rw [R.bind_eq (get_i32 _ _), R.bind_eq (get_u8 _ _), R.bind_eq (get_u8 _ _)]
  rfl

theorem get_len_enc (l : Length) (rest : List UInt8) :
    get_len (enc_len l ++ rest) = some (l, rest) := by
  unfold get_len enc_len
  simp only [List.append_assoc]
  rw [R.bind_eq (get_i32 _ _), R.bind_eq (get_u16 _ _)]
  rfl

def enc_square (s : Square) : List UInt8 :=
  enc32 s.cd ++ enc16 s.period ++ [s.pos] ++ [s.duty] ++ encB s.high ++ enc_env s.env
    ++ enc_len s.length ++ [s.nr4] ++ encB s.master ++ encB s.reloaded

theorem put_square_eq (out : List UInt8) (s : Square) : put_square out s = out ++ enc_square s := by
  simp only [put_square, enc_square, i32_eq, u16_eq, b_eq, put_env_eq, put_len_eq, List.append_assoc]

theorem get_square_enc (s : Square) (rest : List UInt8) :
    get_square (enc_square s ++ rest) = some (s, rest) := by
  unfold get_square enc_square
  simp only [List.append_assoc]
  rw [R.bind_eq (get_i32 _ _), R.bind_eq (get_u16 _ _), R.bind_eq (get_u8 _ _),
    R.bind_eq (get_u8 _ _), R.bind_eq (get_b _ _), R.bind_eq (get_env_enc _ _),
    R.bind_eq (get_len_enc _ _), R.bind_eq (get_u8 _ _), R.bind_eq (get_b _ _),
    R.bind_eq (get_b _ _)]
  rfl

def enc_sweep (s : Sweep) : List UInt8 := enc32 s.cd ++ enc16 s.shadow ++ [s.nr0] ++ encB s.neg

theorem put_sweep_eq (out : List UInt8) (s : Sweep) : put_sweep out s = out ++ enc_sweep s := by
  simp only [put_sweep, enc_sweep, i32_eq, u16_eq, b_eq, List.append_assoc]

theorem get_sweep_enc (s : Sweep) (rest : List UInt8) :
    get_sweep (enc_sweep s ++ rest) = some (s, rest) := by
  unfold get_sweep enc_sweep
  simp only [List.append_assoc]
  rw [R.bind_eq (get_i32 _ _), R.bind_eq (get_u16 _ _), R.bind_eq (get_u8 _ _),
    R.bind_eq (get_b _ _)]
  rfl

def enc_wave (w : Wave) : List UInt8 :=
  encB w.dac ++ [w.nr3] ++ [w.nr4] ++ enc_len w.length ++ enc32 w.cd ++ encB w.just_read
    ++ [w.pos] ++ [w.shift] ++ [w.buf] ++ encB w.master

theorem put_wave_eq (out : List UInt8) (w : Wave) : put_wave out w = out ++ enc_wave w := by
  simp only [put_wave, enc_wave, i32_eq, b_eq, put_len_eq, List.append_assoc]

theorem get_wave_enc (w : Wave) (rest : List UInt8) :
    get_wave (enc_wave w ++ rest) = some (w, rest) := by
  unfold get_wave enc_wave
  simp only [List.append_assoc]
  rw [R.bind_eq (get_b _ _), R.bind_eq (get_u8 _ _), R.bind_eq (get_u8 _ _),
    R.bind_eq (get_len_enc _ _), R.bind_eq (get_i32 _ _), R.bind_eq (get_b _ _),
    R.bind_eq (get_u8 _ _), R.bind_eq (get_u8 _ _), R.bind_eq (get_u8 _ _),
    R.bind_eq (get_b _ _)]
  rfl

def enc_noise (n : Noise) : List UInt8 :=
  enc_env n.env ++ enc_len n.length ++ [n.nr3] ++ enc16 n.counter ++ enc16 n.reg ++ enc32 n.cd
    ++ encB n.live
    ++ [n.nr4] ++ encB n.master

theorem put_noise_eq (out : List UInt8) (n : Noise) : put_noise out n = out ++ enc_noise n := by
  simp only [put_noise, enc_noise, i32_eq, u16_eq, b_eq, put_env_eq, put_len_eq, List.append_assoc]

theorem get_noise_enc (n : Noise) (rest : List UInt8) :
    get_noise (enc_noise n ++ rest) = some (n, rest) := by
  unfold get_noise enc_noise
  simp only [List.append_assoc]
  rw [R.bind_eq (get_env_enc _ _), R.bind_eq (get_len_enc _ _), R.bind_eq (get_u8 _ _),
    R.bind_eq (get_u16 _ _), R.bind_eq (get_u16 _ _), R.bind_eq (get_i32 _ _), R.bind_eq (get_b _ _),
    R.bind_eq (get_u8 _ _), R.bind_eq (get_b _ _)]
  rfl

def enc_gsr (g : Gsr) : List UInt8 :=
  encB g.cgb ++ encB g.agb ++ encB g.double_speed ++ encB g.lu_odd ++ encB g.dot_phase ++ [g.skip]
    ++ enc16 g.cc ++ encB g.enabled ++ g.regs.toList ++ enc_square g.ch1 ++ enc_square g.ch2
    ++ enc_sweep g.sweep ++ enc_wave g.ch3 ++ enc_noise g.ch4

theorem put_gsr_eq (out : List UInt8) (g : Gsr) : put_gsr out g = out ++ enc_gsr g := by
  simp only [put_gsr, enc_gsr, u16_eq, b_eq, put_square_eq, put_sweep_eq, put_wave_eq, put_noise_eq,
    List.append_assoc]

theorem get_gsr_enc (g : Gsr) (rest : List UInt8) : get_gsr (enc_gsr g ++ rest) = some (g, rest) := by
  unfold get_gsr enc_gsr
  simp only [List.append_assoc]
  rw [R.bind_eq (get_b _ _), R.bind_eq (get_b _ _), R.bind_eq (get_b _ _), R.bind_eq (get_b _ _),
    R.bind_eq (get_b _ _), R.bind_eq (get_u8 _ _), R.bind_eq (get_u16 _ _), R.bind_eq (get_b _ _),
    R.bind_eq (get_bytes _ _), R.bind_eq (get_square_enc _ _), R.bind_eq (get_square_enc _ _),
    R.bind_eq (get_sweep_enc _ _), R.bind_eq (get_wave_enc _ _), R.bind_eq (get_noise_enc _ _)]
  rfl

/-- `save_state` appends; it does not look at what `out` holds. -/
theorem Apu.save_state_append (a : Apu) (out : List UInt8) :
    a.save_state out = out ++ a.save_state [] := by
  cases a with
  | Gambatte g => simp [Apu.save_state, put_gsr_eq, List.append_assoc]

/-- **Round trip.** Loading the saved bytes, wherever they lie in the input, gives back the unit
(whatever unit loads them) and the offset just past them. -/
theorem Apu.load_save (a self : Apu) (pre post : List UInt8) :
    self.load_state (pre ++ a.save_state [] ++ post) pre.length
      = (a, pre.length + (a.save_state []).length, true) := by
  cases a with
  | Gambatte g =>
    have s : (Apu.Gambatte g).save_state [] = 1 :: enc_gsr g := by
      simp [Apu.save_state, put_gsr_eq]
    have d : (pre ++ (1 :: enc_gsr g) ++ post).drop pre.length = 1 :: (enc_gsr g ++ post) := by
      rw [List.append_assoc, List.drop_left]; rfl
    rw [s]
    have one : ((1 : UInt8) == 1) = true := by decide
    unfold Apu.load_state
    simp only [d, R.u8_cons, get_gsr_enc, one, if_true]
    have len : (pre ++ (1 :: enc_gsr g) ++ post).length - post.length
        = pre.length + (1 :: enc_gsr g).length := by
      simp only [List.length_append]; omega
    rw [len]

/-- Equal keys, equal units: the key loses nothing. -/
theorem Apu.key_inj (a b : Apu) (h : a.key [] = b.key []) : a = b := by
  have x := Apu.load_save a a [] []
  have y := Apu.load_save b a [] []
  unfold Apu.key at h
  rw [h, y] at x
  exact (congrArg Prod.fst x).symm

end Ratboy.Apu
