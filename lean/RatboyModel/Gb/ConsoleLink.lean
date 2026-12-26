/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Power
import RatboyModel.Gb.SerialTheorems
import RatboyModel.Spec.GbIrq
import RatboyModel.Gb.ConsoleCycle
import RatboyModel.Cpu.KernelRfl
import RatboyModel.Spec.GbConsole
/-! The model of the serial port, the joypad register and the pure parts of the bus decode is the
specification. `crates/gb/src/{serial,joypad,bus}.rt` are proved equal to
`crates/gb/specs/GbConsole.antt` (exported to `RatboyModel.Spec.GbConsole`); the theorems here
prove the model equal to the same. `absSerial` / `absJoypad` are the Lean twins of
`specs/GbConsoleAbs.antt`.

Not linked: the functions of `bus.rt` and `power.rt` that call the PPU, the APU or the cartridge
in their result, and `settle`, `fresh`, `hard_reset`, `off_cycle`, `at_boundary`. -/

namespace Ratboy.Gb

open RatboyModel
open RatboyModel.Spec

def absSerial (s : Serial) : GbConsole.GbSerialCore :=
  { sb := s.sb.toNat, sc := s.sc.toNat, active := s.active, left := s.left.toNat,
    cnt := s.cnt.toNat, fast := s.fast }

def absJoypad (j : Joypad) : GbConsole.GbJoypadCore :=
  { select := j.select.toNat, buttons := j.buttons.toNat, lines := j.lines.toNat }

/-- `Bool.eq_iff_iff` brings in `Classical.choice`. -/
private theorem bool_ext {a b : Bool} (h : a = true ↔ b = true) : a = b := by
  cases a <;> cases b
  · rfl
  · exact absurd (h.mpr rfl) Bool.false_ne_true
  · exact absurd (h.mp rfl) Bool.false_ne_true
  · rfl

private theorem and8 (x y : UInt8) : (x &&& y).toNat = Nat.land x.toNat y.toNat := by
  rw [UInt8.toNat_and]; rfl
private theorem or8 (x y : UInt8) : (x ||| y).toNat = Nat.lor x.toNat y.toNat := by
  rw [UInt8.toNat_or]; rfl
private theorem not8 (x : UInt8) : (~~~x).toNat = 255 - x.toNat := by
  have all : ∀ n : Fin 256, (~~~(UInt8.ofNat n.val)).toNat = 255 - n.val := by
    set_option maxRecDepth 10000 in decide
  have k := all ⟨x.toNat, x.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at k
  exact k
private theorem shr4 (x : UInt8) : (x >>> 4).toNat = x.toNat / 16 := by
  rw [UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
private theorem beq8 (x y : UInt8) : (x == y) = Nat.beq x.toNat y.toNat := by
  refine bool_ext ?_; rw [Nat.beq_eq, beq_iff_eq, UInt8.toNat_inj]

/-! ## Serial -/

theorem serial_idle_eq : absSerial Serial.idle = GbConsole.serial_idle := rfl

theorem period_eq (s : Serial) : s.period.toNat = GbConsole.period (absSerial s) := by
  unfold Serial.period GbConsole.period absSerial
  cases s.fast <;> rfl

/-- The hypothesis holds for every transfer (`left ≤ 4096`); the Rust addition aborts beyond. -/
theorem cnt_for_eq (s : Serial) (left : UInt32) (h : left.toNat + 512 < 4294967296) :
    (s.cnt_for left).toNat = GbConsole.cnt_for (absSerial s) left.toNat := by
  unfold Serial.cnt_for
  change _ = (left.toNat + GbConsole.period (absSerial s) - 1) / GbConsole.period (absSerial s) % 256
  rw [← period_eq]
  unfold Serial.period
  cases s.fast
  · simp only [Bool.false_eq_true, if_false, UInt32.toNat_toUInt8, UInt32.toNat_div,
      UInt32.toNat_sub, UInt32.toNat_add, UInt32.reduceToNat]
    omega
  · simp only [if_true, UInt32.toNat_toUInt8, UInt32.toNat_div, UInt32.toNat_sub,
      UInt32.toNat_add, UInt32.reduceToNat]
    omega

theorem read_sc_eq (s : Serial) (cgb : Bool) :
    (s.read_sc cgb).toNat = GbConsole.read_sc (absSerial s) cgb := by
  unfold Serial.read_sc GbConsole.read_sc absSerial
  cases cgb <;> exact or8 _ _

theorem starts_eq (v : UInt8) : (v &&& 0x81 != 0x81) = !GbConsole.starts v.toNat := by
  show (!(v &&& 0x81 == 0x81)) = _
  rw [beq8, and8]
  rfl

theorem fast_of_eq (v : UInt8) (cgb : Bool) :
    (cgb && v &&& 0x02 != 0) = GbConsole.fast_of v.toNat cgb := by
  show (cgb && !(v &&& 0x02 == 0)) = _
  rw [beq8, and8]
  rfl

theorem write_sc_eq (s : Serial) (v : UInt8) (cgb : Bool) (counter : UInt16) :
    absSerial (s.write_sc v cgb counter).1 =
      GbConsole.write_sc (absSerial s) v.toNat cgb counter.toNat := by
  have stored : (v &&& (if cgb = true then 0x83 else 0x81)).toNat =
      Nat.land v.toNat (match cgb with | true => 131 | false => 129) := by
    cases cgb <;> exact and8 _ _
  have c : counter.toUInt32.toNat = counter.toNat := by simp
  have cl : counter.toNat < 65536 := counter.toNat_lt
  have d : ∀ f : Bool,
      (8 * (if f = true then (16 : UInt32) else 512) -
          counter.toUInt32 % (if f = true then 8 else 256)).toNat =
        GbConsole.duration f counter.toNat := by
    intro f
    unfold GbConsole.duration
    cases f
    · simp only [Bool.false_eq_true, if_false]
      rw [UInt32.toNat_sub_of_le]
      · rw [UInt32.toNat_mod, c]; rfl
      · rw [UInt32.le_iff_toNat_le, UInt32.toNat_mod, c]
        show counter.toNat % 256 ≤ 4096
        omega
    · simp only [if_true]
      rw [UInt32.toNat_sub_of_le]
      · rw [UInt32.toNat_mod, c]; rfl
      · rw [UInt32.le_iff_toNat_le, UInt32.toNat_mod, c]
        show counter.toNat % 8 ≤ 128
        omega
  unfold Serial.write_sc GbConsole.write_sc GbConsole.sc_stored
  dsimp only
  rw [starts_eq]
  cases GbConsole.starts v.toNat
  · simp only [Bool.not_false, if_true, absSerial, stored]
    rfl
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, Serial.period, fast_of_eq,
      absSerial, stored, d]
    rfl

theorem div_reset_eq (s : Serial) : absSerial s.div_reset = GbConsole.div_reset (absSerial s) := by
  have guard : (!s.active || s.left == 0) =
      (Bool.not (absSerial s).active || Nat.beq (absSerial s).left 0) := by
    have : (s.left == 0) = Nat.beq s.left.toNat 0 := by
      refine bool_ext ?_; rw [Nat.beq_eq, beq_iff_eq, ← UInt32.toNat_inj]; rfl
    rw [this]; rfl
  unfold Serial.div_reset
  change _ = (match (Bool.not (absSerial s).active || Nat.beq (absSerial s).left 0) with
    | true => absSerial s
    | false => { absSerial s with left := GbConsole.at_least_one (GbConsole.realigned (absSerial s)) })
  rw [guard]
  cases (Bool.not (absSerial s).active || Nat.beq (absSerial s).left 0)
  case true => simp only [if_true]
  simp only [Bool.false_eq_true, if_false]
  have al : (if s.fast = true then (8 : UInt32) else 256).toNat = GbConsole.align (absSerial s) := by
    unfold GbConsole.align absSerial
    cases s.fast <;> rfl
  generalize ea : (if s.fast = true then (8 : UInt32) else 256) = a at al
  -- no disjunction for `omega` below: it would use `Classical.choice`
  have a2 : 0 < GbConsole.align (absSerial s) ∧ GbConsole.align (absSerial s) ≤ 256 := by
    unfold GbConsole.align absSerial
    cases s.fast
    · exact ⟨Nat.zero_lt_succ _, Nat.le_refl _⟩
    · exact ⟨Nat.zero_lt_succ _, Nat.le_add_left 8 248⟩
  have m : ((a - s.left % a) % a).toNat = GbConsole.off_phase (absSerial s) := by
    have le : s.left % a ≤ a := by
      rw [UInt32.le_iff_toNat_le, UInt32.toNat_mod, al]
      have := Nat.mod_lt s.left.toNat (y := GbConsole.align (absSerial s)) (by omega)
      omega
    rw [UInt32.toNat_mod, UInt32.toNat_sub_of_le _ _ le, UInt32.toNat_mod, al]
    rfl
  generalize em : (a - s.left % a) % a = k at m
  have off : GbConsole.off_phase (absSerial s) < GbConsole.align (absSerial s) := by
    unfold GbConsole.off_phase
    exact Nat.mod_lt _ (by omega)
  have half : (k < a / 2) ↔ ¬ GbConsole.align (absSerial s) / 2 ≤ GbConsole.off_phase (absSerial s) := by
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_div, al, m]
    exact Nat.not_le.symm
  have one : ∀ (x : UInt32) (n : Nat), x.toNat = n →
      (if (x == 0) = true then 1 else x).toNat = GbConsole.at_least_one n := by
    intro x n e
    change _ = (match Nat.beq n 0 with | true => 1 | false => n)
    have : (x == 0) = Nat.beq n 0 := by
      refine bool_ext ?_; rw [Nat.beq_eq, beq_iff_eq, ← UInt32.toNat_inj, e]; rfl
    rw [this]
    cases Nat.beq n 0
    · simp only [Bool.false_eq_true, if_false]; exact e
    · simp only [if_true]; rfl
  have val : ∀ n : Int,
      n = (if k < a / 2 then ((s.left + k).toNat : Int)
        else (s.left.toNat : Int) + k.toNat - a.toNat) →
      (if n < 0 then (0 : UInt32) else UInt32.ofNat n.toNat).toNat =
        GbConsole.realigned (absSerial s) := by
    intro n hn
    change _ = (match Bool.not (Nat.ble (GbConsole.align (absSerial s) / 2)
        (GbConsole.off_phase (absSerial s))) with
      | true => ((absSerial s).left + GbConsole.off_phase (absSerial s)) % 4294967296
      | false => ((absSerial s).left + GbConsole.off_phase (absSerial s) -
          GbConsole.align (absSerial s)) % 4294967296)
    have l : (absSerial s).left = s.left.toNat := rfl
    by_cases c : k < a / 2
    · have c' := half.mp c
      have b : Nat.ble (GbConsole.align (absSerial s) / 2) (GbConsole.off_phase (absSerial s))
          = false := by
        rw [Bool.eq_false_iff, Ne, Nat.ble_eq]; exact c'
      rw [if_pos c] at hn
      rw [b]
      subst hn
      have nn : ¬ ((s.left + k).toNat : Int) < 0 := by omega
      rw [if_neg nn, Int.toNat_natCast, UInt32.ofNat_toNat, UInt32.toNat_add, m, l]
      rfl
    · have c' : GbConsole.align (absSerial s) / 2 ≤ GbConsole.off_phase (absSerial s) :=
        Decidable.byContradiction fun x => c (half.mpr x)
      have b : Nat.ble (GbConsole.align (absSerial s) / 2) (GbConsole.off_phase (absSerial s))
          = true := by rw [Nat.ble_eq]; exact c'
      rw [if_neg c] at hn
      rw [b, m, al] at *
      simp only [Bool.not_true, l]
      have sl := s.left.toNat_lt
      have l2 : (absSerial s).left = s.left.toNat := rfl
      split
      · rename_i neg
        show 0 = (s.left.toNat + GbConsole.off_phase (absSerial s) -
          GbConsole.align (absSerial s)) % 4294967296
        have : n = (s.left.toNat : Int) + GbConsole.off_phase (absSerial s) -
          GbConsole.align (absSerial s) := by
          rw [hn, ← m, ← al]
        omega
      · rename_i pos
        rw [UInt32.toNat_ofNat']
        show n.toNat % 2 ^ 32 = (s.left.toNat + GbConsole.off_phase (absSerial s) -
          GbConsole.align (absSerial s)) % 4294967296
        have : n = (s.left.toNat : Int) + GbConsole.off_phase (absSerial s) -
          GbConsole.align (absSerial s) := by
          rw [hn, ← m, ← al]
        omega
  have v := val _ rfl
  show absSerial _ = _
  unfold absSerial
  simp only [GbConsole.GbSerialCore.mk.injEq, true_and, and_true]
  exact one _ _ v

/-! ## Joypad -/

theorem joypad_power_on_eq : absJoypad Joypad.power_on = GbConsole.joypad_power_on := rfl

theorem lines_now_eq (j : Joypad) : j.lines_now.toNat = GbConsole.lines_now (absJoypad j) := by
  have s1 : (j.select &&& 0x10 == 0) = Nat.beq (Nat.land j.select.toNat 16) 0 := by
    rw [beq8, and8]; rfl
  have s2 : (j.select &&& 0x20 == 0) = Nat.beq (Nat.land j.select.toNat 32) 0 := by
    rw [beq8, and8]; rfl
  unfold Joypad.lines_now GbConsole.lines_now GbConsole.both_low GbConsole.dpad_low absJoypad
  dsimp only
  rw [s1, s2]
  cases Nat.beq (Nat.land j.select.toNat 16) 0 <;>
    cases Nat.beq (Nat.land j.select.toNat 32) 0 <;>
    simp only [Bool.false_eq_true, if_false, if_true, and8, not8, shr4] <;> rfl

theorem joypad_read_eq (j : Joypad) : j.read.toNat = GbConsole.joypad_read (absJoypad j) := by
  unfold Joypad.read GbConsole.joypad_read
  rw [or8, or8, and8, lines_now_eq]
  rfl

/-! ## The bus decode -/

private theorem ge16 (a : UInt16) (n : Nat) (b : UInt16) (h : b.toNat = n) :
    decide (a ≥ b) = Nat.ble n a.toNat := by
  refine bool_ext ?_; rw [decide_eq_true_eq, Nat.ble_eq, ge_iff_le, UInt16.le_iff_toNat_le, h]

private theorem le16 (a : UInt16) (n : Nat) (b : UInt16) (h : b.toNat = n) :
    decide (a ≤ b) = Nat.ble a.toNat n := by
  refine bool_ext ?_; rw [decide_eq_true_eq, Nat.ble_eq, UInt16.le_iff_toNat_le, h]

private theorem lt16 (a : UInt16) (n : Nat) (b : UInt16) (h : b.toNat = n) :
    decide (a < b) = !Nat.ble n a.toNat := by
  cases e : Nat.ble n a.toNat
  · have l : ¬ n ≤ a.toNat := fun x => Bool.false_ne_true (e.symm.trans (Nat.ble_eq.mpr x))
    exact decide_eq_true (UInt16.lt_iff_toNat_lt.mpr (h ▸ Nat.lt_of_not_le l))
  · have l : n ≤ a.toNat := Nat.ble_eq.mp e
    refine decide_eq_false fun x => ?_
    rw [UInt16.lt_iff_toNat_lt, h] at x
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le x l)

private theorem beq16 (a : UInt16) (n : Nat) (b : UInt16) (h : b.toNat = n) :
    (a == b) = Nat.beq a.toNat n := by
  refine bool_ext ?_; rw [Nat.beq_eq, beq_iff_eq, ← h, UInt16.toNat_inj]

theorem is_ppu_register_eq (a : UInt16) : is_ppu_register a = GbConsole.is_ppu_register a.toNat := by
  unfold is_ppu_register GbConsole.is_ppu_register
  rw [ge16 a 65344 0xFF40 rfl, le16 a 65355 0xFF4B rfl, ge16 a 65384 0xFF68 rfl,
    le16 a 65388 0xFF6C rfl, beq16 a 65359 0xFF4F rfl]
  show (_ && _ && !(a == 0xFF46) || _ || _) = _
  rw [beq16 a 65350 0xFF46 rfl]

theorem ppu_owned_eq (a : UInt16) : ppu_owned a = GbConsole.ppu_owned a.toNat := by
  unfold ppu_owned GbConsole.ppu_owned
  rw [ge16 a 32768 0x8000 rfl, lt16 a 40960 0xA000 rfl, ge16 a 65024 0xFE00 rfl,
    lt16 a 65184 0xFEA0 rfl, is_ppu_register_eq]

theorem unusable_index_eq (a : UInt16) :
    unusable_index a = GbConsole.unusable_index a.toNat := by
  unfold unusable_index GbConsole.unusable_index
  rw [UInt16.toNat_and]; rfl

/-! ## `Serial::tick` (`specs/GbIrq.antt`) -/

private theorem shift1_nat (x : UInt8) : (shift1 x).toNat = Nat.lor (x.toNat * 2 % 256) 1 := by
  unfold shift1
  rw [or8, UInt8.toNat_shiftLeft, Nat.shiftLeft_eq]
  rfl

theorem shifted_eq (k : Nat) (x : UInt8) : (shifts k x).toNat = GbIrq.shifted k x.toNat := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    show (shifts k (shift1 x)).toNat = _
    rw [ih, shift1_nat]
    rfl

/-- The shifting loop, for a target on either side of the count. -/
theorem shift_to_abs (s : Serial) (target : UInt8) :
    absSerial (Serial.shift_to target 256 s) =
      GbIrq.serial_shift (absSerial s) target.toNat := by
  have c8 := s.cnt.toNat_lt
  by_cases le : target.toNat ≤ s.cnt.toNat
  · rw [shift_to_spec target 256 s le (by omega)]
    have l : GbIrq.low s.cnt.toNat target.toNat = target.toNat := by
      change (match Nat.ble s.cnt.toNat target.toNat with
        | true => s.cnt.toNat | false => target.toNat) = _
      cases e : Nat.ble s.cnt.toNat target.toNat
      · rfl
      · exact Nat.le_antisymm (Nat.ble_eq.mp e) le
    show _ = { absSerial s with
      sb := GbIrq.shifted (s.cnt.toNat - target.toNat) s.sb.toNat,
      cnt := GbIrq.low s.cnt.toNat target.toNat }
    rw [l, ← shifted_eq]
    rfl
  · have lt : s.cnt.toNat < target.toNat := Nat.lt_of_not_le le
    have e : Serial.shift_to target 256 s = s := by
      unfold Serial.shift_to
      rw [if_neg]
      intro c
      exact Nat.lt_asymm lt (UInt8.lt_iff_toNat_lt.mp c)
    have l : GbIrq.low s.cnt.toNat target.toNat = s.cnt.toNat := by
      change (match Nat.ble s.cnt.toNat target.toNat with
        | true => s.cnt.toNat | false => target.toNat) = _
      rw [Nat.ble_eq.mpr (Nat.le_of_lt lt)]
    have z : s.cnt.toNat - target.toNat = 0 := by omega
    rw [e]
    show _ = { absSerial s with
      sb := GbIrq.shifted (s.cnt.toNat - target.toNat) s.sb.toNat,
      cnt := GbIrq.low s.cnt.toNat target.toNat }
    rw [l, z]
    rfl

/-- The hypothesis holds for every transfer; the Rust subtraction aborts at `left = 0`. -/
theorem serial_tick_eq (s : Serial)
    (h : s.active = true → 0 < s.left.toNat ∧ s.left.toNat < 2147483648) :
    absSerial s.tick.1 = GbIrq.serial_tick (absSerial s) ∧
      s.tick.2 = GbIrq.serial_done (absSerial s) := by
  cases a : s.active
  · have e : s.tick = (s, false) := by unfold Serial.tick; rw [a]; rfl
    rw [e]
    have a' : (absSerial s).active = false := a
    constructor
    · show absSerial s = (match (absSerial s).active with
        | true => GbIrq.serial_finish (GbIrq.serial_step (absSerial s))
        | false => absSerial s)
      rw [a']
    · show false = ((absSerial s).active && Nat.beq ((absSerial s).left - 1) 0)
      rw [a']; rfl
  · obtain ⟨pos, top⟩ := h a
    have dec : (s.left - 1).toNat = s.left.toNat - 1 := by
      rw [UInt32.toNat_sub_of_le]
      · rfl
      · rw [UInt32.le_iff_toNat_le]; exact pos
    have zero : (s.left - 1 == 0) = Nat.beq (s.left.toNat - 1) 0 := by
      rw [← dec]
      refine bool_ext ?_
      rw [Nat.beq_eq, beq_iff_eq, ← UInt32.toNat_inj]; rfl
    have t : s.tick =
        (let s1 := Serial.shift_to
            (Serial.cnt_for { s with left := s.left - 1 } (s.left - 1)) 256
            { s with left := s.left - 1 }
         if (s1.left == 0) = true then ({ s1 with active := false, sc := s1.sc &&& 0x7F }, true)
         else (s1, false)) := by
      unfold Serial.tick
      rw [a]
      rfl
    have c := cnt_for_eq ({ s with left := s.left - 1 }) (s.left - 1) (by omega)
    have sh := shift_to_abs ({ s with left := s.left - 1 })
      (Serial.cnt_for { s with left := s.left - 1 } (s.left - 1))
    have step : absSerial (Serial.shift_to
          (Serial.cnt_for { s with left := s.left - 1 } (s.left - 1)) 256
          { s with left := s.left - 1 }) = GbIrq.serial_step (absSerial s) := by
      rw [sh, c, dec]
      have e : absSerial { s with left := s.left - 1 } =
          { absSerial s with left := s.left.toNat - 1 } := by
        unfold absSerial; rw [← dec]
      rw [e]
      rfl
    generalize Serial.shift_to (Serial.cnt_for { s with left := s.left - 1 } (s.left - 1)) 256
      { s with left := s.left - 1 } = u at t step
    have ul : u.left.toNat = s.left.toNat - 1 := by
      have := congrArg GbConsole.GbSerialCore.left step
      exact this
    have uz : (u.left == 0) = Nat.beq (s.left.toNat - 1) 0 := by
      rw [← ul]
      refine bool_ext ?_
      rw [Nat.beq_eq, beq_iff_eq, ← UInt32.toNat_inj]; rfl
    have done : GbIrq.serial_done (absSerial s) = Nat.beq (s.left.toNat - 1) 0 := by
      unfold GbIrq.serial_done
      show (s.active && _) = _
      rw [a]; rfl
    have fin : GbIrq.serial_tick (absSerial s) =
        GbIrq.serial_finish (GbIrq.serial_step (absSerial s)) := by
      have a' : (absSerial s).active = true := a
      show (match (absSerial s).active with
        | true => GbIrq.serial_finish (GbIrq.serial_step (absSerial s))
        | false => absSerial s) = _
      rw [a']
    rw [t, done, fin, ← step]
    dsimp only
    rw [uz]
    have z : Nat.beq (absSerial u).left 0 = Nat.beq (s.left.toNat - 1) 0 := by
      show Nat.beq u.left.toNat 0 = _
      rw [ul]
    have f : GbIrq.serial_finish (absSerial u) =
        (match Nat.beq (s.left.toNat - 1) 0 with
          | true => { absSerial u with active := false, sc := Nat.land (absSerial u).sc 127 }
          | false => absSerial u) := by
      rw [← z]; rfl
    rw [f]
    cases Nat.beq (s.left.toNat - 1) 0
    · exact ⟨rfl, rfl⟩
    · refine ⟨?_, rfl⟩
      rw [if_pos rfl]
      show _ = { absSerial u with active := false, sc := Nat.land (absSerial u).sc 127 }
      unfold absSerial
      simp only [and8]
      rfl

/-! ## The joypad interrupt, and the latches of the bus decode -/

variable {P A : Type} [PpuPort P]

theorem joypad_update_eq (gb : Gb P A) :
    (joypad_update gb).iflag.toNat = GbConsole.joypad_if gb.iflag.toNat (absJoypad gb.joypad) ∧
      absJoypad (joypad_update gb).joypad = GbConsole.joypad_seen (absJoypad gb.joypad) := by
  have l := lines_now_eq gb.joypad
  have old : (gb.joypad.lines == 0x0F) = Nat.beq (absJoypad gb.joypad).lines 15 := by
    rw [beq8]; rfl
  have new : (gb.joypad.lines_now != 0x0F) =
      !Nat.beq (GbConsole.lines_now (absJoypad gb.joypad)) 15 := by
    show (!(gb.joypad.lines_now == 0x0F)) = _
    rw [beq8, l]; rfl
  constructor
  · unfold joypad_update GbConsole.joypad_if
    dsimp only
    rw [old, new]
    cases (Nat.beq (absJoypad gb.joypad).lines 15 &&
      !Nat.beq (GbConsole.lines_now (absJoypad gb.joypad)) 15)
    · rfl
    · rw [if_pos rfl, or8]; rfl
  · unfold joypad_update GbConsole.joypad_seen
    show absJoypad { gb.joypad with lines := gb.joypad.lines_now } = _
    unfold absJoypad at l ⊢
    dsimp only
    rw [l]

theorem joypad_write_eq (gb : Gb P A) (v : UInt8) :
    (joypad_write gb v).iflag.toNat = GbConsole.joypad_if gb.iflag.toNat
        (GbConsole.joypad_selected (absJoypad gb.joypad) v.toNat) ∧
      absJoypad (joypad_write gb v).joypad = GbConsole.joypad_seen
        (GbConsole.joypad_selected (absJoypad gb.joypad) v.toNat) := by
  have e : absJoypad { gb.joypad with select := v &&& 0x30 } =
      GbConsole.joypad_selected (absJoypad gb.joypad) v.toNat := by
    unfold absJoypad GbConsole.joypad_selected
    dsimp only
    rw [and8]; rfl
  have := joypad_update_eq { gb with joypad := { gb.joypad with select := v &&& 0x30 } }
  rw [e] at this
  exact this

theorem wram_index_eq (gb : Gb P A) (a : UInt16) :
    wram_index gb a = GbConsole.wram_index a.toNat gb.cgb_mode gb.svbk.toNat gb.wram.size := by
  have m : (a &&& 0x1FFF).toNat = Nat.land a.toNat 8191 := by
    rw [UInt16.toNat_and]; rfl
  have bank : (if gb.cgb_mode = true then (gb.svbk &&& 7).toNat else 1) =
      (match gb.cgb_mode with | true => Nat.land gb.svbk.toNat 7 | false => 1) := by
    cases gb.cgb_mode
    · rfl
    · exact and8 _ _
  have one : ∀ n : Nat, (if (n == 0) = true then 1 else n) = GbConsole.at_least_one n := by
    intro n; cases n <;> rfl
  unfold wram_index GbConsole.wram_index GbConsole.wram_bank
  dsimp only
  rw [m, bank, one]
  have low : (Bool.not (Nat.ble 4096 (Nat.land a.toNat 8191))) = true ↔
      Nat.land a.toNat 8191 < 4096 := by
    cases e : Nat.ble 4096 (Nat.land a.toNat 8191)
    · have : ¬ 4096 ≤ Nat.land a.toNat 8191 := fun x =>
        Bool.false_ne_true (e.symm.trans (Nat.ble_eq.mpr x))
      exact ⟨fun _ => Nat.lt_of_not_le this, fun _ => rfl⟩
    · have : 4096 ≤ Nat.land a.toNat 8191 := Nat.ble_eq.mp e
      exact ⟨fun x => absurd x Bool.false_ne_true, fun x => absurd this (Nat.not_le_of_lt x)⟩
  by_cases c : Nat.land a.toNat 8191 < 4096
  · rw [if_pos c, low.mpr c]
  · have c' : Bool.not (Nat.ble 4096 (Nat.land a.toNat 8191)) = false := by
      cases e : Bool.not (Nat.ble 4096 (Nat.land a.toNat 8191))
      · rfl
      · exact absurd (low.mp e) c
    have tail : ∀ x : Nat,
        (if x * 4096 ≥ gb.wram.size then 1 else x) * 4096 + (Nat.land a.toNat 8191 - 4096) =
          (match Nat.ble gb.wram.size (x * 4096) with | true => 1 | false => x) * 4096 +
            (Nat.land a.toNat 8191 - 4096) := by
      intro x
      by_cases d : gb.wram.size ≤ x * 4096
      · rw [if_pos d, Nat.ble_eq.mpr d]
      · have d' : Nat.ble gb.wram.size (x * 4096) = false := by
          cases e : Nat.ble gb.wram.size (x * 4096)
          · rfl
          · exact absurd (Nat.ble_eq.mp e) d
        rw [if_neg d, d']
    rw [if_neg c, c']
    exact tail _

theorem compat_hidden_eq (gb : Gb P A) (a : UInt16) :
    compat_hidden gb a =
      GbConsole.compat_hidden a.toNat gb.config.is_cgb gb.cgb_mode gb.boot_mapped := by
  unfold compat_hidden GbConsole.compat_hidden
  rw [beq16 a 65387 0xFF6B rfl, beq16 a 65388 0xFF6C rfl]

theorem write_ff50_eq (gb : Gb P A) (v : UInt8) :
    (write_ff50 gb v).boot_mapped = GbConsole.ff50_boot gb.boot_mapped v.toNat ∧
      (write_ff50 gb v).cgb_mode = GbConsole.ff50_mode gb.boot_mapped v.toNat gb.config.is_cgb
        gb.key0.toNat gb.cgb_mode := by
  have bit : (v &&& 1 == 0) = Nat.beq (Nat.land v.toNat 1) 0 := by rw [beq8, and8]; rfl
  have key : (gb.key0 &&& 0x04 != 0) = !Nat.beq (Nat.land gb.key0.toNat 4) 0 := by
    show (!(gb.key0 &&& 0x04 == 0)) = _
    rw [beq8, and8]; rfl
  unfold write_ff50 GbConsole.ff50_boot GbConsole.ff50_mode GbConsole.ff50_acts
  rw [bit, key]
  cases b : gb.boot_mapped <;> cases c : Nat.beq (Nat.land v.toNat 1) 0 <;>
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false] <;>
    (try rw [c]) <;> refine ⟨?_, ?_⟩ <;> first | rfl | exact b

/-! ## The registers a boot ROM leaves -/

def absRegs (c : Cpu.Cpu) : GbConsole.GbRegsCore :=
  { a := c.a.toNat, f := c.f.toNat, b := c.b.toNat, c := c.c.toNat, d := c.d.toNat,
    e := c.e.toNat, h := c.h.toNat, l := c.l.toNat, sp := c.sp.toNat, pc := c.pc.toNat,
    ime := c.ime }

/-- `inc_f` is the specification's `inc_flags`, and `+ 1` on a byte is `% 256`, for every byte. -/
theorem inc_flags_all : ∀ n, n < 256 →
    GbConsole.inc_flags n = (inc_f (UInt8.ofNat n)).toNat ∧ (n + 1) % 256 = (UInt8.ofNat n + 1).toNat := by
  decide +kernel

/-- The Game Boy Advance boot ROM's `inc b`. -/
theorem agb_inc_link (r : Cpu.Cpu) (agb : Bool) :
    absRegs (agb_inc r agb) = GbConsole.agb_regs (absRegs r) agb := by
  cases agb
  · rfl
  · have h := inc_flags_all r.b.toNat r.b.toNat_lt
    rw [UInt8.ofNat_toNat] at h
    show absRegs { r with f := inc_f r.b, b := r.b + 1 } = GbConsole.agb_regs (absRegs r) true
    unfold GbConsole.agb_regs absRegs
    dsimp only
    rw [h.1, h.2]

theorem post_boot_regs_eq (model : Model) (agb compat : Bool) (checksum title_b : UInt8) :
    absRegs (post_boot_regs model agb compat checksum title_b) =
      GbConsole.post_boot_regs (model == .Cgb) agb compat checksum.toNat title_b.toNat := by
  have z : Nat.beq checksum.toNat 0 = (checksum == 0) := (beq8 checksum 0).symm
  have t67 : Nat.beq title_b.toNat 67 = (title_b == 0x43) := (beq8 title_b 0x43).symm
  have t88 : Nat.beq title_b.toNat 88 = (title_b == 0x58) := (beq8 title_b 0x58).symm
  cases model
  · unfold post_boot_regs GbConsole.post_boot_regs GbConsole.dmg_regs
    dsimp only [show (Model.Dmg == Model.Cgb) = false from rfl]
    rw [z]
    cases checksum == 0 <;> rfl
  · unfold post_boot_regs GbConsole.post_boot_regs
    dsimp only [show (Model.Cgb == Model.Cgb) = true from rfl]
    rw [agb_inc_link]
    congr 1
    cases compat
    · rfl
    · unfold GbConsole.cgb_regs GbConsole.compat_regs GbConsole.logo_title
      dsimp only
      rw [t67, t88]
      cases title_b == 0x43 <;> cases title_b == 0x58 <;> rfl

/-! ## The I/O registers as they read, the register latches, `at_boundary` and `off_cycle` -/

/-- The registers of $FF00-$FF7F as `specs.consoleabs.io` collects them. -/
def absIo [ApuPort A] (gb : Gb P A) (a : UInt16) : GbConsole.GbIoCore :=
  { cgb_hw := gb.config.is_cgb, cgb_mode := gb.cgb_mode, joyp := gb.joypad.read.toNat,
    sb := gb.serial.sb.toNat, sc := (gb.serial.read_sc gb.cgb_mode).toNat,
    irq_reg := (match (a - 0xFF00).toNat with
      | 0x04 => gb.timer.div | 0x05 => gb.timer.tima | 0x06 => gb.timer.tma
      | 0x07 => gb.timer.read_tac | _ => 0xE0 ||| gb.iflag).toNat,
    dma_reg := gb.dma.reg.toNat, key0 := gb.key0.toNat, key1 := (read_key1 gb).toNat,
    hdma5 := gb.hdma.ff55.toNat, rp := gb.rp.toNat, svbk := gb.svbk.toNat, ff72 := gb.ff72.toNat,
    ff73 := gb.ff73.toNat, ff74 := gb.ff74.toNat, ff75 := gb.ff75.toNat,
    pcm12 := (ApuPort.pcm12 gb.apu).toNat, pcm34 := (ApuPort.pcm34 gb.apu).toNat }

private theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h

private theorem sub16 (a : UInt16) (h : 65280 ≤ a.toNat) :
    a = UInt16.ofNat (65280 + (a - 0xFF00).toNat) := by
  have e : (a - 0xFF00).toNat = a.toNat - 65280 := by
    rw [UInt16.toNat_sub_of_le]
    · rfl
    · rw [UInt16.le_iff_toNat_le]; exact h
  have e2 : 65280 + (a.toNat - 65280) = a.toNat := by omega
  rw [e, e2, UInt16.ofNat_toNat]

/-- `read_high` outside the APU's registers, HRAM and IE, for every APU. -/
theorem read_io_eq [ApuPort A] (gb : Gb P A) (a : UInt16) (lo : 65280 ≤ a.toNat)
    (hi : a.toNat < 65408) :
    (read_io gb a).toNat = GbConsole.read_io (absIo gb a) a.toNat := by
  have ek : (a - 0xFF00).toNat = a.toNat - 65280 := by
    rw [UInt16.toNat_sub_of_le]
    · rfl
    · rw [UInt16.le_iff_toNat_le]; exact lo
  have ea := sub16 a lo
  generalize hk : (a - 0xFF00).toNat = k at ek ea
  have klt : k < 128 := by omega
  have an : a.toNat = 65280 + k := by omega
  have eb : (a - 0xFF00).toNat = k := hk
  unfold read_io absIo
  rw [eb, an]
  by_cases e0 : k = 0
  · subst e0
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e1 : k = 1
  · subst e1
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e2 : k = 2
  · subst e2
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e4 : k = 4
  · subst e4
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e5 : k = 5
  · subst e5
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e6 : k = 6
  · subst e6
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e7 : k = 7
  · subst e7
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e15 : k = 15
  · subst e15
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e70 : k = 70
  · subst e70
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e76 : k = 76
  · subst e76
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e77 : k = 77
  · subst e77
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e85 : k = 85
  · subst e85
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e86 : k = 86
  · subst e86
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e112 : k = 112
  · subst e112
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e114 : k = 114
  · subst e114
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e115 : k = 115
  · subst e115
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e116 : k = 116
  · subst e116
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e117 : k = 117
  · subst e117
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e118 : k = 118
  · subst e118
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  by_cases e119 : k = 119
  · subst e119
    cases hc : gb.cgb_mode <;> cases hh : gb.config.is_cgb <;>
      first
      | rfl
      | exact or8 _ _
      | exact (or8 _ _).trans (congrArg (fun x => Nat.lor x 62) (and8 _ _))
  have b0 : Nat.beq (65280 + k) 65280 = false := nbeq (by omega)
  have b1 : Nat.beq (65280 + k) 65281 = false := nbeq (by omega)
  have b2 : Nat.beq (65280 + k) 65282 = false := nbeq (by omega)
  have b4 : Nat.beq (65280 + k) 65284 = false := nbeq (by omega)
  have b5 : Nat.beq (65280 + k) 65285 = false := nbeq (by omega)
  have b6 : Nat.beq (65280 + k) 65286 = false := nbeq (by omega)
  have b7 : Nat.beq (65280 + k) 65287 = false := nbeq (by omega)
  have b15 : Nat.beq (65280 + k) 65295 = false := nbeq (by omega)
  have b70 : Nat.beq (65280 + k) 65350 = false := nbeq (by omega)
  have b76 : Nat.beq (65280 + k) 65356 = false := nbeq (by omega)
  have b77 : Nat.beq (65280 + k) 65357 = false := nbeq (by omega)
  have b85 : Nat.beq (65280 + k) 65365 = false := nbeq (by omega)
  have b86 : Nat.beq (65280 + k) 65366 = false := nbeq (by omega)
  have b112 : Nat.beq (65280 + k) 65392 = false := nbeq (by omega)
  have b114 : Nat.beq (65280 + k) 65394 = false := nbeq (by omega)
  have b115 : Nat.beq (65280 + k) 65395 = false := nbeq (by omega)
  have b116 : Nat.beq (65280 + k) 65396 = false := nbeq (by omega)
  have b117 : Nat.beq (65280 + k) 65397 = false := nbeq (by omega)
  have b118 : Nat.beq (65280 + k) 65398 = false := nbeq (by omega)
  have b119 : Nat.beq (65280 + k) 65399 = false := nbeq (by omega)
  have d : (match k with
      | 0x00 => gb.joypad.read
      | 0x01 => gb.serial.sb
      | 0x02 => gb.serial.read_sc gb.cgb_mode
      | 0x04 => gb.timer.div
      | 0x05 => gb.timer.tima
      | 0x06 => gb.timer.tma
      | 0x07 => gb.timer.read_tac
      | 0x0F => 0xE0 ||| gb.iflag
      | 0x46 => gb.dma.reg
      | 0x4C => if gb.cgb_mode then gb.key0 else 0xFF
      | 0x4D => if gb.cgb_mode then read_key1 gb else 0xFF
      | 0x55 => if gb.cgb_mode then gb.hdma.ff55 else 0xFF
      | 0x56 => if gb.cgb_mode then (gb.rp &&& 0xC1) ||| 0x3E else 0xFF
      | 0x70 => if gb.cgb_mode then 0xF8 ||| gb.svbk else 0xFF
      | 0x72 => if gb.config.is_cgb then gb.ff72 else 0xFF
      | 0x73 => if gb.config.is_cgb then gb.ff73 else 0xFF
      | 0x74 => if gb.cgb_mode then gb.ff74 else 0xFF
      | 0x75 => if gb.config.is_cgb then 0x8F ||| gb.ff75 else 0xFF
      | 0x76 => if gb.config.is_cgb then ApuPort.pcm12 gb.apu else 0xFF
      | 0x77 => if gb.config.is_cgb then ApuPort.pcm34 gb.apu else 0xFF
      | _ => (0xFF : UInt8)) = 0xFF := by
    split <;> first | rfl | omega
  refine Eq.trans (congrArg UInt8.toNat d) ?_
  simp only [GbConsole.read_io, GbConsole.read_io_cgb, GbConsole.read_io_high,
    GbConsole.irq_address, b0, b1, b2, b4, b5, b6, b7, b15, b70, b76, b77, b85, b86, b112, b114, b115, b116, b117, b118, b119, Bool.or_self]
  rfl

/-- The registers `write_latch` stores. -/
theorem write_latch_eq (h : BusHooks P A) (gb : Gb P A) (a : UInt16) (v : UInt8)
    (ha : a ∈ [0xFF4C, 0xFF4D, 0xFF56, 0xFF70, 0xFF72, 0xFF73, 0xFF74, 0xFF75]) :
    let g := write_io_high h gb a v
    g.key0.toNat = GbConsole.latched_key0 gb.boot_mapped gb.key0.toNat a.toNat v.toNat ∧
      g.speed_armed = GbConsole.latched_armed gb.cgb_mode gb.speed_armed a.toNat v.toNat ∧
      g.rp.toNat = GbConsole.latched_rp gb.cgb_mode gb.rp.toNat a.toNat v.toNat ∧
      g.svbk.toNat = GbConsole.latched_svbk gb.cgb_mode gb.svbk.toNat a.toNat v.toNat ∧
      g.ff72.toNat =
        GbConsole.latched_plain gb.config.is_cgb gb.ff72.toNat 0xFF72 a.toNat v.toNat ∧
      g.ff73.toNat =
        GbConsole.latched_plain gb.config.is_cgb gb.ff73.toNat 0xFF73 a.toNat v.toNat ∧
      g.ff74.toNat = GbConsole.latched_plain gb.cgb_mode gb.ff74.toNat 0xFF74 a.toNat v.toNat ∧
      g.ff75.toNat = GbConsole.latched_ff75 gb.config.is_cgb gb.ff75.toNat a.toNat v.toNat := by
  have armed : (v &&& 1 != 0) = !Nat.beq (Nat.land v.toNat 1) 0 := by
    show (!(v &&& 1 == 0)) = _
    rw [beq8, and8]; rfl
  have rp : (v &&& 0xC1).toNat = Nat.land v.toNat 193 := and8 _ _
  have sv : (v &&& 7).toNat = Nat.land v.toNat 7 := and8 _ _
  have f5 : (v &&& 0x70).toNat = Nat.land v.toNat 112 := and8 _ _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  intro g
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [g]
    unfold write_io_high
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [GbConsole.latched_key0, GbConsole.latched_armed, GbConsole.latched_rp,
      GbConsole.latched_svbk, GbConsole.latched_plain, GbConsole.latched_ff75]
  all_goals
    cases gb.boot_mapped <;> cases gb.cgb_mode <;> cases gb.config.is_cgb <;>
      first | rfl | exact armed | exact rp | exact sv | exact f5

def phaseCode : Cpu.Phase → Nat
  | .fetch => 0 | .exec => 1 | .interrupt => 2 | .halted => 3 | .stopped => 4 | .locked => 5

theorem at_boundary_eq (gb : Gb P A) :
    at_boundary gb = GbConsole.at_boundary gb.stall.toNat gb.ie.toNat gb.iflag.toNat
      (phaseCode gb.cpu.phase) gb.cpu.ime := by
  have st : (gb.stall == 0) = Nat.beq gb.stall.toNat 0 := by
    refine bool_ext ?_
    rw [Nat.beq_eq, beq_iff_eq, ← UInt32.toNat_inj]; rfl
  have gt : decide (gb.stall > 0) = !Nat.ble gb.stall.toNat 0 := by
    cases e : Nat.ble gb.stall.toNat 0
    · have : ¬ gb.stall.toNat ≤ 0 := fun x => Bool.false_ne_true (e.symm.trans (Nat.ble_eq.mpr x))
      exact decide_eq_true (UInt32.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le this))
    · have : gb.stall.toNat ≤ 0 := Nat.ble_eq.mp e
      refine decide_eq_false fun x => ?_
      have y := UInt32.lt_iff_toNat_lt.mp x
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le y this)
  have irq : (gb.ie &&& gb.iflag &&& 0x1F != 0) =
      !Nat.beq (Nat.land (Nat.land gb.ie.toNat gb.iflag.toNat) 31) 0 := by
    show (!(gb.ie &&& gb.iflag &&& 0x1F == 0)) = _
    rw [beq8, and8, and8]; rfl
  unfold at_boundary GbConsole.at_boundary GbConsole.interrupt_due GbConsole.resting
  dsimp only
  rw [st, gt, irq]
  unfold Cpu.at_fetch
  generalize Nat.beq gb.stall.toNat 0 = z
  generalize Nat.beq (Nat.land (Nat.land gb.ie.toNat gb.iflag.toNat) 31) 0 = q
  generalize Nat.ble gb.stall.toNat 0 = l
  cases gb.cpu.phase <;> cases gb.cpu.ime <;> cases z <;> cases q <;> cases l <;> rfl

/-- `power.rt` `off_cycle` runs no loop: among eight ticks the crystal's is one iff the phase
ends below 8. The model's eight `off_tick`s do the same. -/
theorem crystal_eight (p : UInt8) : crystal p 8 = if p + 8 < 8 then 1 else 0 := by
  have all : ∀ n : Fin 256, crystal (UInt8.ofNat n.val) 8 =
      if UInt8.ofNat n.val + 8 < 8 then 1 else 0 := by
    set_option maxRecDepth 20000 in decide
  have k := all ⟨p.toNat, p.toNat_lt⟩
  rw [UInt8.ofNat_toNat] at k
  exact k

theorem off_ticks_eight [ApuPort A] (gb : Gb P A) :
    (off_ticks 8 gb).cart = if gb.tick_phase + 8 < 8 then gb.cart.tick else gb.cart := by
  rw [off_ticks_cart, crystal_eight]
  split <;> rfl

theorem off_ticks_others (n : Nat) (gb : Gb P A) :
    off_ticks n gb = { gb with tick_phase := gb.tick_phase + UInt8.ofNat n,
                               cart := (off_ticks n gb).cart } := by
  induction n generalizing gb with
  | zero => simp [off_ticks]
  | succ n ih =>
    have e : gb.tick_phase + 1 + UInt8.ofNat n = gb.tick_phase + UInt8.ofNat (n + 1) := by
      rw [UInt8.ofNat_add, UInt8.add_assoc, UInt8.add_comm 1]; rfl
    show off_ticks n (off_tick gb) = _
    rw [ih]
    simp only [off_tick, e]
    congr 1

theorem off_cycle_eq (gb : Gb P A) :
    let g := off_cycle gb
    g.tick_phase.toNat = GbConsole.off_tick_phase gb.tick_phase.toNat ∧
      g.lcd_off_dots.toNat = GbConsole.off_dots gb.lcd_off_dots.toNat ∧
      g.counters.ticks.toNat = GbConsole.off_ticks_count gb.counters.ticks.toNat ∧
      g.counters.cycles.toNat = GbConsole.off_cycles gb.counters.cycles.toNat ∧
      g.counters.frames.toNat =
        GbConsole.off_frames gb.lcd_off_dots.toNat gb.counters.frames.toNat := by
  intro g
  have o := off_ticks_others 8 gb
  have sum : (gb.lcd_off_dots + 4).toNat = GbConsole.off_dots_sum gb.lcd_off_dots.toNat := by
    rw [UInt32.toNat_add]; rfl
  have cond : (gb.lcd_off_dots + 4 ≥ FRAME_DOTS) ↔
      70224 ≤ GbConsole.off_dots_sum gb.lcd_off_dots.toNat := by
    rw [ge_iff_le, UInt32.le_iff_toNat_le, sum]; rfl
  simp only [g]
  unfold off_cycle
  rw [o]
  dsimp only
  have ph : (gb.tick_phase + UInt8.ofNat 8).toNat =
      GbConsole.off_tick_phase gb.tick_phase.toNat := by
    rw [UInt8.toNat_add]; rfl
  have tk : (gb.counters.ticks + 8).toNat = GbConsole.off_ticks_count gb.counters.ticks.toNat := by
    rw [UInt64.toNat_add]; rfl
  have cy : (gb.counters.cycles + 1).toNat = GbConsole.off_cycles gb.counters.cycles.toNat := by
    rw [UInt64.toNat_add]; rfl
  by_cases c : gb.lcd_off_dots + 4 ≥ FRAME_DOTS
  · rw [if_pos c]
    have c' : Nat.ble 70224 (GbConsole.off_dots_sum gb.lcd_off_dots.toNat) = true :=
      Nat.ble_eq.mpr (cond.mp c)
    have d : (gb.lcd_off_dots + 4 - FRAME_DOTS).toNat =
        GbConsole.off_dots gb.lcd_off_dots.toNat := by
      simp only [GbConsole.off_dots, c']
      rw [UInt32.toNat_sub_of_le _ _ c, sum]; rfl
    have f : (gb.counters.frames + 1).toNat =
        GbConsole.off_frames gb.lcd_off_dots.toNat gb.counters.frames.toNat := by
      simp only [GbConsole.off_frames, c']
      rw [UInt64.toNat_add]; rfl
    exact ⟨ph, d, tk, cy, f⟩
  · rw [if_neg c]
    have c' : Nat.ble 70224 (GbConsole.off_dots_sum gb.lcd_off_dots.toNat) = false := by
      cases e : Nat.ble 70224 (GbConsole.off_dots_sum gb.lcd_off_dots.toNat)
      · rfl
      · exact absurd (cond.mpr (Nat.ble_eq.mp e)) c
    have d : (gb.lcd_off_dots + 4).toNat = GbConsole.off_dots gb.lcd_off_dots.toNat := by
      simp only [GbConsole.off_dots, c']
      exact sum
    have f : gb.counters.frames.toNat =
        GbConsole.off_frames gb.lcd_off_dots.toNat gb.counters.frames.toNat := by
      simp only [GbConsole.off_frames, c']
    exact ⟨ph, d, tk, cy, f⟩

/-! ## The memory branches of `write_plain` and `read_other` -/

theorem write_plain_wram_eq [ApuPort A] (h : BusHooks P A) (gb : Gb P A) (a : UInt16) (v : UInt8)
    (out : Output) (lo : 49152 ≤ a.toNat) (hi : a.toNat < 65024) :
    write_plain h gb a v out =
      ({ gb with wram := gb.wram.set! (GbConsole.wram_index a.toNat gb.cgb_mode gb.svbk.toNat
          gb.wram.size) v }, out) := by
  have c1 : ¬ a < 0x8000 := by rw [UInt16.lt_iff_toNat_lt]; show ¬ a.toNat < 32768; omega
  have c2 : ¬ a < 0xA000 := by rw [UInt16.lt_iff_toNat_lt]; show ¬ a.toNat < 40960; omega
  have c3 : ¬ a < 0xC000 := by rw [UInt16.lt_iff_toNat_lt]; show ¬ a.toNat < 49152; omega
  have c4 : a < 0xFE00 := by rw [UInt16.lt_iff_toNat_lt]; exact hi
  unfold write_plain
  rw [if_neg c1, if_neg c2, if_neg c3, if_pos c4, wram_index_eq]

theorem write_plain_hram_eq [ApuPort A] (h : BusHooks P A) (gb : Gb P A) (a : UInt16) (v : UInt8)
    (out : Output) (lo : 65408 ≤ a.toNat) (hi : a.toNat < 65535) :
    write_plain h gb a v out =
      ({ gb with hram := gb.hram.set! (a.toNat - 65408) v }, out) := by
  have c1 : ¬ a < 0x8000 := by rw [UInt16.lt_iff_toNat_lt]; show ¬ a.toNat < 32768; omega
  have c2 : ¬ a < 0xA000 := by rw [UInt16.lt_iff_toNat_lt]; show ¬ a.toNat < 40960; omega
  have c3 : ¬ a < 0xC000 := by rw [UInt16.lt_iff_toNat_lt]; show ¬ a.toNat < 49152; omega
  have c4 : ¬ a < 0xFE00 := by rw [UInt16.lt_iff_toNat_lt]; show ¬ a.toNat < 65024; omega
  have c5 : ¬ a < 0xFEA0 := by rw [UInt16.lt_iff_toNat_lt]; show ¬ a.toNat < 65184; omega
  have c6 : ¬ a < 0xFF00 := by rw [UInt16.lt_iff_toNat_lt]; show ¬ a.toNat < 65280; omega
  have d1 : a ≥ 0xFF80 := by rw [ge_iff_le, UInt16.le_iff_toNat_le]; exact lo
  have d2 : a < 0xFFFF := by rw [UInt16.lt_iff_toNat_lt]; exact hi
  have c7 : (decide (a ≥ 0xFF80) && decide (a < 0xFFFF)) = true := by simp [d1, d2]
  have sub : (a - 0xFF80).toNat = a.toNat - 65408 := UInt16.toNat_sub_of_le _ _ d1
  unfold write_plain
  rw [if_neg c1, if_neg c2, if_neg c3, if_neg c4, if_neg c5, if_neg c6, if_pos c7, sub]

theorem read_other_wram_eq [ApuPort A] (gb : Gb P A) (a : UInt16)
    (lo : 49152 ≤ a.toNat) (hi : a.toNat < 65024) :
    read_other gb a =
      gb.wram.get! (GbConsole.wram_index a.toNat gb.cgb_mode gb.svbk.toNat gb.wram.size) := by
  have c1 : ¬ a < 0x8000 := by rw [UInt16.lt_iff_toNat_lt]; show ¬ a.toNat < 32768; omega
  have c3 : ¬ a < 0xC000 := by rw [UInt16.lt_iff_toNat_lt]; show ¬ a.toNat < 49152; omega
  have c4 : a < 0xFE00 := by rw [UInt16.lt_iff_toNat_lt]; exact hi
  unfold read_other
  rw [if_neg c1, if_neg c3, if_pos c4, wram_index_eq]

theorem write_ff50_idle (gb : Gb P A) (v : UInt8)
    (idle : GbConsole.ff50_acts gb.boot_mapped v.toNat = false) : write_ff50 gb v = gb := by
  have bit : (v &&& 1 == 0) = Nat.beq (Nat.land v.toNat 1) 0 := by rw [beq8, and8]; rfl
  unfold write_ff50
  rw [bit]
  unfold GbConsole.ff50_acts at idle
  revert idle
  cases b : gb.boot_mapped <;> cases c : Nat.beq (Nat.land v.toNat 1) 0 <;> simp [c]

end Ratboy.Gb
