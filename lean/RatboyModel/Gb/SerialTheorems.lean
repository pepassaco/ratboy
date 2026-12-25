/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Serial
/-! An internal-clock serial transfer (`Gb/Serial.lean`): it ends after eight clocks of the
serial clock, with the byte shifted out, all ones shifted in, SC bit 7 clear and one interrupt
request. With no partner and no DIV write in between. -/

namespace Ratboy.Gb

def Serial.run : Nat → Serial → Serial
  | 0, s => s
  | n + 1, s => Serial.run n s.tick.1

/-- One bit shifted: in comes a 1. -/
def shift1 (x : UInt8) : UInt8 := (x <<< 1) ||| 1

def shifts : Nat → UInt8 → UInt8
  | 0, x => x
  | n + 1, x => shifts n (shift1 x)

theorem shifts_add (m n : Nat) (x : UInt8) : shifts (m + n) x = shifts n (shifts m x) := by
  induction m generalizing x with
  | zero => simp [shifts]
  | succ m ih => rw [Nat.add_right_comm]; exact ih _

set_option maxRecDepth 10000 in
theorem shifts_eight (x : UInt8) : shifts 8 x = 0xFF := by
  have all : ∀ n : Fin 256, shifts 8 (UInt8.ofNat n.val) = 0xFF := by decide
  have h := all ⟨x.toNat, x.toNat_lt⟩
  simpa using h

/-- T-cycles of one serial clock. -/
def Serial.clocks (s : Serial) : Nat := if s.fast then 16 else 512

theorem shift_to_spec (target : UInt8) (fuel : Nat) (s : Serial)
    (le : target.toNat ≤ s.cnt.toNat) (f : s.cnt.toNat - target.toNat ≤ fuel) :
    Serial.shift_to target fuel s =
      { s with sb := shifts (s.cnt.toNat - target.toNat) s.sb, cnt := target } := by
  induction fuel generalizing s with
  | zero =>
    have e : s.cnt = target := UInt8.toNat_inj.mp (by omega)
    cases s
    subst e
    simp [Serial.shift_to, shifts]
  | succ fuel ih =>
    unfold Serial.shift_to
    split
    · rename_i c
      have gt : target.toNat < s.cnt.toNat := UInt8.lt_iff_toNat_lt.mp c
      have dec : (s.cnt - 1).toNat = s.cnt.toNat - 1 := by
        rw [UInt8.toNat_sub_of_le]
        · rfl
        · rw [UInt8.le_iff_toNat_le]
          show 1 ≤ s.cnt.toNat
          omega
      rw [ih _ (by simp only [dec]; omega) (by simp only [dec]; omega)]
      have e : s.cnt.toNat - target.toNat = (s.cnt.toNat - 1 - target.toNat) + 1 := by omega
      simp only [dec, e, shifts, shift1]
    · rename_i c
      have e : s.cnt = target := by
        refine UInt8.toNat_inj.mp ?_
        have : ¬ target.toNat < s.cnt.toNat := fun x => c (UInt8.lt_iff_toNat_lt.mpr x)
        omega
      cases s
      subst e
      simp [shifts]

theorem cnt_for_toNat (s : Serial) (left : UInt32) (h : left.toNat ≤ 8 * s.clocks) :
    (s.cnt_for left).toNat = (left.toNat + s.clocks - 1) / s.clocks := by
  unfold Serial.clocks at h ⊢
  unfold Serial.cnt_for Serial.period
  cases f : s.fast <;> rw [f] at h
  · simp only [Bool.false_eq_true, if_false] at h ⊢
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_div, UInt32.toNat_sub, UInt32.toNat_add,
      UInt32.reduceToNat]
    omega
  · simp only [if_true] at h ⊢
    simp only [UInt32.toNat_toUInt8, UInt32.toNat_div, UInt32.toNat_sub, UInt32.toNat_add,
      UInt32.reduceToNat]
    omega

/-- A running transfer with `l` T-cycles to go, started with the byte `byte`. -/
structure Running (s0 s : Serial) (byte : UInt8) (l : Nat) : Prop where
  active : s.active = true
  left : s.left.toNat = l
  pos : 0 < l
  bound : l ≤ 8 * s.clocks
  fast : s.fast = s0.fast
  sc : s.sc = s0.sc
  cnt : s.cnt.toNat = (l + s.clocks - 1) / s.clocks
  sb : s.sb = shifts (8 - s.cnt.toNat) byte

theorem tick_running (s0 s : Serial) (byte : UInt8) (l : Nat) (r : Running s0 s byte l) :
    if l = 1 then
      s.tick.2 = true ∧ s.tick.1.active = false ∧ s.tick.1.sb = 0xFF ∧
        s.tick.1.sc = s0.sc &&& 0x7F
    else s.tick.2 = false ∧ Running s0 s.tick.1 byte (l - 1) := by
  have l4 : l ≤ 4096 := by
    have := r.bound
    unfold Serial.clocks at this
    split at this <;> omega
  have dec : (s.left - 1).toNat = l - 1 := by
    have p := r.pos
    rw [UInt32.toNat_sub_of_le]
    · rw [r.left]; rfl
    · rw [UInt32.le_iff_toNat_le, r.left]; exact p
  -- the shifting
  have tn := cnt_for_toNat ({ s with left := s.left - 1 }) (s.left - 1)
    (by show (s.left - 1).toNat ≤ 8 * s.clocks; have := r.bound; omega)
  have cl : ({ s with left := s.left - 1 } : Serial).clocks = s.clocks := rfl
  rw [cl, dec] at tn
  have mono : (l - 1 + s.clocks - 1) / s.clocks ≤ (l + s.clocks - 1) / s.clocks :=
    Nat.div_le_div_right (by omega)
  have top : (l + s.clocks - 1) / s.clocks ≤ 8 := by
    have b := r.bound
    unfold Serial.clocks at b ⊢
    split at b <;> rename_i f <;> simp only [f, Bool.false_eq_true, if_true, if_false] <;> omega
  have le : (Serial.cnt_for { s with left := s.left - 1 } (s.left - 1)).toNat ≤ s.cnt.toNat := by
    rw [tn, r.cnt]; exact mono
  have spec := shift_to_spec _ 256 ({ s with left := s.left - 1 }) le
    (by show s.cnt.toNat - _ ≤ 256; rw [r.cnt]; omega)
  have sbn : shifts (s.cnt.toNat -
        (Serial.cnt_for { s with left := s.left - 1 } (s.left - 1)).toNat) s.sb =
      shifts (8 - (Serial.cnt_for { s with left := s.left - 1 } (s.left - 1)).toNat) byte := by
    have c8 : s.cnt.toNat ≤ 8 := by rw [r.cnt]; exact top
    generalize (Serial.cnt_for { s with left := s.left - 1 } (s.left - 1)).toNat = m at le ⊢
    rw [r.sb, ← shifts_add]
    have e : ∀ c t : Nat, c ≤ 8 → t ≤ c → 8 - c + (c - t) = 8 - t := fun c t _ _ => by omega
    rw [e _ _ c8 le]
  have t : s.tick =
      (let s1 := Serial.shift_to
          (Serial.cnt_for { s with left := s.left - 1 } (s.left - 1)) 256
          { s with left := s.left - 1 }
       if s1.left == 0 then ({ s1 with active := false, sc := s1.sc &&& 0x7F }, true)
       else (s1, false)) := by
    unfold Serial.tick
    rw [r.active]
    rfl
  rw [spec] at t
  dsimp only at t
  by_cases h1 : l = 1
  · rw [if_pos h1]
    have z : s.left - 1 = 0 := UInt32.toNat_inj.mp (by rw [dec, h1]; rfl)
    have c0 : (Serial.cnt_for { s with left := s.left - 1 } (s.left - 1)).toNat = 0 := by
      rw [tn, h1]
      unfold Serial.clocks
      split <;> omega
    rw [if_pos (by rw [z]; rfl)] at t
    rw [t]
    refine ⟨rfl, rfl, ?_, ?_⟩
    · show shifts _ s.sb = 0xFF
      rw [sbn, c0]
      exact shifts_eight _
    · show s.sc &&& 0x7F = _
      rw [r.sc]
  · rw [if_neg h1]
    have nz : ¬ (s.left - 1 == 0) = true := by
      intro e
      have e' : s.left - 1 = 0 := by simpa using e
      rw [e'] at dec
      have p := r.pos
      simp at dec
      omega
    rw [if_neg nz] at t
    rw [t]
    refine ⟨rfl, ?_⟩
    have p := r.pos
    have b := r.bound
    refine ⟨r.active, dec, by omega, ?_, r.fast, r.sc, tn, sbn⟩
    show l - 1 ≤ 8 * s.clocks
    omega

theorem run_succ (n : Nat) (s : Serial) : Serial.run (n + 1) s = (Serial.run n s).tick.1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih _

theorem run_running (s0 : Serial) (byte : UInt8) (l : Nat) (r : Running s0 s0 byte l) (n : Nat)
    (h : n < l) : Running s0 (Serial.run n s0) byte (l - n) := by
  induction n with
  | zero => simpa [Serial.run] using r
  | succ n ih =>
    have k := tick_running _ _ _ _ (ih (by omega))
    rw [if_neg (by omega)] at k
    rw [run_succ]
    exact k.2

/-- Starting a transfer: at most eight serial clocks and more than seven to go. -/
theorem write_sc_running (s : Serial) (v : UInt8) (cgb : Bool) (counter : UInt16)
    (hv : v &&& 0x81 = 0x81) :
    let s1 := (s.write_sc v cgb counter).1
    Running s1 s1 s.sb s1.left.toNat ∧ 7 * s1.clocks < s1.left.toNat ∧
      (s.write_sc v cgb counter).2 = some s.sb := by
  have nv : (v &&& 0x81 != 0x81) = false := by simp [hv]
  have c : counter.toUInt32.toNat = counter.toNat := by simp
  have cl : counter.toNat < 65536 := counter.toNat_lt
  unfold Serial.write_sc
  rw [nv, if_neg Bool.false_ne_true]
  dsimp only
  cases f : cgb && v &&& 0x02 != 0
  · simp only [Serial.period, Bool.false_eq_true, if_false]
    have l : (8 * 512 - counter.toUInt32 % 256 : UInt32).toNat = 4096 - counter.toNat % 256 := by
      rw [UInt32.toNat_sub_of_le]
      · rw [UInt32.toNat_mod, c]; rfl
      · rw [UInt32.le_iff_toNat_le, UInt32.toNat_mod, c]
        show counter.toNat % 256 ≤ 4096
        omega
    refine ⟨⟨rfl, rfl, by rw [l]; omega, ?_, rfl, rfl, ?_, ?_⟩, ?_, trivial⟩
    · rw [l]; show _ ≤ 8 * 512; omega
    · rw [l]; show 8 = (4096 - counter.toNat % 256 + 512 - 1) / 512; omega
    · rfl
    · rw [l]; show 7 * 512 < _; omega
  · simp only [Serial.period, if_true]
    have l : (8 * 16 - counter.toUInt32 % 8 : UInt32).toNat = 128 - counter.toNat % 8 := by
      rw [UInt32.toNat_sub_of_le]
      · rw [UInt32.toNat_mod, c]; rfl
      · rw [UInt32.le_iff_toNat_le, UInt32.toNat_mod, c]
        show counter.toNat % 8 ≤ 128
        omega
    refine ⟨⟨rfl, rfl, by rw [l]; omega, ?_, rfl, rfl, ?_, ?_⟩, ?_, trivial⟩
    · rw [l]; show _ ≤ 8 * 16; omega
    · rw [l]; show 8 = (128 - counter.toNat % 8 + 16 - 1) / 16; omega
    · rfl
    · rw [l]; show 7 * 16 < _; omega

/-- **An internal-clock transfer completes after eight clocks.** After a write of SC with bits 7
and 0 set, the transfer lasts `left` T-cycles, more than seven and at most eight serial clocks
(the first is cut by the phase of the system counter). No T-cycle before the last requests the
interrupt; the last one does, and leaves SB = $FF, SC bit 7 clear and the port idle. -/
theorem serial_transfer (s : Serial) (v : UInt8) (cgb : Bool) (counter : UInt16)
    (hv : v &&& 0x81 = 0x81) :
    let s1 := (s.write_sc v cgb counter).1
    let l := s1.left.toNat
    7 * s1.clocks < l ∧ l ≤ 8 * s1.clocks ∧
      (∀ n, n + 1 < l → (Serial.run n s1).tick.2 = false) ∧
      (Serial.run (l - 1) s1).tick.2 = true ∧
      (Serial.run l s1).active = false ∧ (Serial.run l s1).sb = 0xFF ∧
      (Serial.run l s1).sc = s1.sc &&& 0x7F := by
  intro s1 l
  obtain ⟨r, lo, _⟩ := write_sc_running s v cgb counter hv
  change Running s1 s1 s.sb l at r
  change 7 * s1.clocks < l at lo
  clear_value l s1
  have pos : 0 < l := r.pos
  have last := tick_running _ _ _ _ (run_running _ _ _ r (l - 1) (by omega))
  rw [if_pos (by omega)] at last
  have e : Serial.run l s1 = (Serial.run (l - 1) s1).tick.1 := by
    have : l = l - 1 + 1 := by omega
    exact (congrArg (fun k => Serial.run k s1) this).trans (run_succ _ _)
  refine ⟨lo, r.bound, fun n hn => ?_, last.1, e ▸ last.2.1, e ▸ last.2.2.1, e ▸ last.2.2.2⟩
  have k := tick_running _ _ _ _ (run_running _ _ _ r n (by omega))
  rw [if_neg (by omega)] at k
  exact k.1

end Ratboy.Gb
