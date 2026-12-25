/-
STAT, LY, the CPU's reads and writes and the speed switch of lcd.rt: the model (`Ppu/Lcd.lean`)
computes the functions of `Spec/PpuLcd.lean`. As in `LinkLcdOps.lean`, the runs of the LCD a
function makes are hypotheses (`CatchL`), collected per function in the `…L` predicates.
SPDX-License-Identifier: GPL-2.0-only.
-/
import RatboyModel.Ppu.LinkLcdOps
import RatboyModel.Ppu.LinkPalette
import RatboyModel.Ppu.LinkSprites
import RatboyModel.Spec.PpuRender

namespace Ratboy.Ppu.LinkLcdRegs

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Lcd
open RatboyModel.Spec
open RatboyModel.Prelude
open Ratboy.Ppu.LinkLcd (nblt nble nbeq intLeb_eq intLtb_eq intAdd_eq intSub_eq)
open Ratboy.Ppu.LinkCore (w64_add)
open Ratboy.Ppu.LinkLcdOps
open Ratboy.Ppu.LinkLcdEvents (set_ev_link predict_ly predict_ev_link disabled_link bne_disabled)

/-- The catch-ups a mode-0 question at `cc` needs: the one to `cc`, and the one its refresh of the
prediction makes. -/
def M0L (p : Core) (cc : UInt64) : Prop :=
  CatchL p cc ∧ ((Lcd.update p cc).next_m0_time ≤ cc → CatchL (Lcd.update p cc) cc)

theorem all_u8 {P : UInt8 → Prop} (h : ∀ n : Fin 256, P (UInt8.ofNat n.val)) (x : UInt8) : P x := by
  have := h ⟨x.toNat, x.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

theorem u8_and_eq (a m : UInt8) : (a &&& m == 0) = Nat.beq (a.toNat &&& m.toNat) 0 :=
  Ratboy.Ppu.LinkCore.bit_eq a m

theorem u8_and_ne (a m : UInt8) : (a &&& m != 0) = !(Nat.beq (a.toNat &&& m.toNat) 0) :=
  Ratboy.Ppu.LinkCore.bit_ne a m

/-! ## `Int64` (local copies, so that this file does not wait for the renderer's links) -/

theorem i64_range (x : Int64) :
    -9223372036854775808 ≤ x.toInt ∧ x.toInt < 9223372036854775808 := by
  have h : x.toInt = x.toBitVec.toInt := rfl
  have l := x.toBitVec.isLt
  rw [h, BitVec.toInt_eq_toNat_cond]
  generalize x.toBitVec.toNat = n at l ⊢
  by_cases c : 2 * n < 2 ^ 64
  · rw [if_pos c]; exact ⟨by omega, by omega⟩
  · rw [if_neg c]; exact ⟨by omega, by omega⟩

theorem u64_i64 (x : UInt64) : (UInt64.toInt64 x).toInt = PpuRender.signed64 x.toNat := by
  have h : (UInt64.toInt64 x).toInt = x.toBitVec.toInt := rfl
  have e : x.toBitVec.toNat = x.toNat := rfl
  have l := x.toNat_lt
  rw [h, BitVec.toInt_eq_toNat_cond, e]
  unfold PpuRender.signed64
  dsimp only
  rw [nblt]
  generalize x.toNat = n at l ⊢
  by_cases c : n < 9223372036854775808
  · rw [if_pos (by omega), decide_eq_true c]; rfl
  · rw [if_neg (by omega), decide_eq_false c]
    show _ = intDifference n 18446744073709551616
    unfold intDifference
    have : Nat.ble 18446744073709551616 n = false := by
      rw [nble]; exact decide_eq_false (by omega)
    rw [this]
    show _ = Int.negSucc (18446744073709551616 - Nat.succ n)
    rw [Int.negSucc_eq]; omega

theorem half_link (d : Int64) : (d >>> (1 : Int64)).toInt = intFloorDiv d.toInt 2 := by
  have f : ∀ n : Int, intFloorDiv n 2 = n / 2 := by
    intro n
    cases n with
    | ofNat k =>
      show (((k / 2 : Nat)) : Int) = (k : Int) / 2
      omega
    | negSucc k =>
      show Int.negSucc (k / 2) = Int.negSucc k / 2
      rw [Int.negSucc_eq, Int.negSucc_eq]; omega
  have e : (d >>> (1 : Int64)).toInt = (d.toBitVec.sshiftRight 1).toInt := by
    have : (d >>> (1 : Int64)).toBitVec = d.toBitVec.sshiftRight 1 := by
      rw [Int64.toBitVec_shiftRight]
      rfl
    rw [← this]
    rfl
  have g : d.toInt = d.toBitVec.toInt := rfl
  have h : d.toBitVec.sshiftRight 1 = BitVec.ofInt 64 (d.toBitVec.toInt >>> 1) := rfl
  have r := i64_range d
  rw [g] at r
  have s : d.toBitVec.toInt >>> 1 = d.toBitVec.toInt / 2 := by
    rw [Int.shiftRight_eq_div_pow]; rfl
  rw [f, e, h, g, BitVec.toInt_ofInt, s]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-! ## STAT -/

theorem stat_lyc_link (q : Core) (s lyc : UInt8) (cc : UInt64) :
    (absCore q, (if (lyc == (lyc_cmp_ly q cc).1 && decide ((lyc_cmp_ly q cc).2 > 2)) = true
        then s ||| 0x04 else s).toNat) =
      PpuLcd.stat_lyc (absCore q, s.toNat) lyc.toNat cc.toNat := by
  have e := Ratboy.Ppu.LinkLcd.lyc_cmp_ly_link q cc
  unfold PpuLcd.stat_lyc
  try dsimp only
  try dsimp only
  rw [← e]
  try dsimp only
  have c : (lyc == (lyc_cmp_ly q cc).1 && decide ((lyc_cmp_ly q cc).2 > 2)) =
      (Nat.beq lyc.toNat (lyc_cmp_ly q cc).1.toNat &&
        intLtb (Int.ofNat 2) (lyc_cmp_ly q cc).2.toInt) := by
    rw [Ratboy.Ppu.LinkCore.u8_beq, intLtb_eq]
    exact congrArg (_ && ·) (decide_eq_decide.mpr Int64.lt_iff_toInt_lt)
  rw [c]
  cases (Nat.beq lyc.toNat (lyc_cmp_ly q cc).1.toNat &&
    intLtb (Int.ofNat 2) (lyc_cmp_ly q cc).2.toInt)
  · rfl
  · simp only [if_true]
    rw [UInt8.toNat_or]; rfl

theorem line_link (q : Core) (cc : UInt64) :
    ((456 : Int64) - (if q.ds then time_to_next_ly q cc >>> (1 : Int64)
        else time_to_next_ly q cc)).toInt = PpuLcd.stat_line (absCore q) cc.toNat ∧
    -3000000000 ≤ PpuLcd.stat_line (absCore q) cc.toNat ∧
    PpuLcd.stat_line (absCore q) cc.toNat ≤ 3000000000 := by
  have t := Ratboy.Ppu.LinkLcd.time_to_next_ly_link q cc
  have b := Ratboy.Ppu.LinkLcd.time_bounds q cc
  have s : PpuLcd.stat_line (absCore q) cc.toNat =
      456 - (if q.ds then time_to_next_ly q cc >>> (1 : Int64) else time_to_next_ly q cc).toInt := by
    unfold PpuLcd.stat_line
    try dsimp only
    try dsimp only
    rw [intSub_eq, ← t]
    have d : (absCore q).ds = q.ds := rfl
    rw [d]
    cases q.ds
    · rfl
    · simp only [if_true]
      rw [half_link]; rfl
  have h : -2147483648 ≤ (if q.ds then time_to_next_ly q cc >>> (1 : Int64)
        else time_to_next_ly q cc).toInt ∧
      (if q.ds then time_to_next_ly q cc >>> (1 : Int64) else time_to_next_ly q cc).toInt
        < 2147483648 := by
    split
    · rw [half_link]
      have e : ∀ n : Int, intFloorDiv n 2 = n / 2 := by
        intro n
        cases n with
        | ofNat k =>
          show (((k / 2 : Nat)) : Int) = (k : Int) / 2
          omega
        | negSucc k =>
          show Int.negSucc (k / 2) = Int.negSucc k / 2
          rw [Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [e]
      exact ⟨by omega, by omega⟩
    · exact b
  have k : (456 : Int64).toInt = 456 := by decide
  rw [s, Ratboy.Ppu.LinkLcd.isub _ _ (by omega) (by omega), k]
  exact ⟨rfl, by omega, by omega⟩

theorem frame_link (ly : UInt8) (line : Int64) (h : -3000000000 ≤ line.toInt)
    (h' : line.toInt ≤ 3000000000) :
    (ly.toUInt64.toInt64 * 456 + line).toInt = ((ly.toNat * 456 : Nat) : Int) + line.toInt := by
  have a := ly.toNat_lt
  have e : ly.toUInt64.toInt64.toInt = (ly.toNat : Int) := by
    rw [u64_i64]
    unfold PpuRender.signed64
    try dsimp only
    have c : ly.toUInt64.toNat = ly.toNat := rfl
    have b : Nat.blt ly.toNat 9223372036854775808 = true := by rw [Nat.blt_eq]; omega
    rw [c, b]; rfl
  have k : (456 : Int64).toInt = 456 := by decide
  have m : (ly.toUInt64.toInt64 * 456).toInt = ((ly.toNat * 456 : Nat) : Int) := by
    rw [Int64.toInt_mul, e, k]
    rw [show (ly.toNat : Int) * 456 = ((ly.toNat * 456 : Nat) : Int) by omega]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  rw [Ratboy.Ppu.LinkLcd.iadd _ _ (by omega) (by omega), m]

theorem i_le (a b : Int64) (x y : Int) (ha : a.toInt = x) (hb : b.toInt = y) :
    decide (a ≤ b) = intLeb x y := by
  rw [intLeb_eq, ← ha, ← hb]; exact decide_eq_decide.mpr Int64.le_iff_toInt_le

theorem i_lt (a b : Int64) (x y : Int) (ha : a.toInt = x) (hb : b.toInt = y) :
    decide (a < b) = intLtb x y := by
  rw [intLtb_eq, ← ha, ← hb]; exact decide_eq_decide.mpr Int64.lt_iff_toInt_lt

theorem stat_inactive (q : Core) (cc : UInt64) :
    Sprites.inactive_after_enable q (cc + 1) =
      PpuLcd.inactive (absCore q) (PpuLycnt.w64 (cc.toNat + 1)) := by
  have e : (cc + 1).toNat = PpuLycnt.w64 (cc.toNat + 1) := w64_add cc 1
  rw [← e]; exact inactive_link q (cc + 1)

/-- `get_stat`. -/
theorem get_stat_link (p : Core) (lyc : UInt8) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : M0L p cc) :
    (absCore (get_stat p lyc cc).1, (get_stat p lyc cc).2.toNat) =
      PpuLcd.get_stat (absCore p) lyc.toNat cc.toNat := by
  unfold Lcd.get_stat PpuLcd.get_stat
  try dsimp only
  rw [lcd_off_link]
  cases o : p.lcdc &&& 0x80 == 0
  case true =>
    rfl
  simp only [Bool.false_eq_true, if_false]
  have hq := catch_ly p cc hl
  have u' := u.2
  rw [← u.1]
  generalize Lcd.update p cc = q at hq u' ⊢
  have L := line_link q cc
  unfold PpuLcd.get_stat_at
  try dsimp only
  try dsimp only
  generalize (456 : Int64) - (if q.ds then time_to_next_ly q cc >>> (1 : Int64)
    else time_to_next_ly q cc) = line at L ⊢
  obtain ⟨l1, l2, l3⟩ := L
  rw [← l1] at l2 l3 ⊢
  have F := frame_link q.ly line l2 l3
  have fr : intAdd (Int.ofNat ((absCore q).ly * 456)) line.toInt =
      (q.ly.toUInt64.toInt64 * 456 + line).toInt := by
    rw [intAdd_eq, F]; rfl
  rw [fr]
  generalize q.ly.toUInt64.toInt64 * 456 + line = frame
  have k1 : ((VRES * 456).toInt64 - 3).toInt = Int.ofNat 65661 := by decide
  have k2 : (FRAME_CYCLES.toInt64 - 3).toInt = Int.ofNat 70221 := by decide
  have k3 : ((VRES * 456).toInt64 - 2).toInt = Int.ofNat 65662 := by decide
  have k4 : (77 : Int64).toInt = Int.ofNat 77 := by decide
  have k5 : ((456 : Int64) - 3).toInt = Int.ofNat 453 := by decide
  have k6 : (FRAME_CYCLES.toInt64 - 4 + (dsu q).toInt64).toInt =
      Int.ofNat (70220 + PpuLcd.dsu (absCore q)) := by
    have d := Ratboy.Ppu.LinkLcd.dsu_int q
    have a : (FRAME_CYCLES.toInt64 - 4).toInt = 70220 := by decide
    rw [Ratboy.Ppu.LinkLcd.iadd _ _ (by omega) (by omega), a, d.1]; rfl
  have vb : (decide (frame ≥ (VRES * 456).toInt64 - 3) &&
        decide (frame < FRAME_CYCLES.toInt64 - 3)) =
      (intLeb (Int.ofNat 65661) frame.toInt && intLtb frame.toInt (Int.ofNat 70221)) := by
    rw [← i_le _ _ _ _ k1 rfl, ← i_lt _ _ _ _ rfl k2]
  have m2 : (decide (line < 77) || decide (line ≥ 456 - 3)) =
      (intLtb line.toInt (Int.ofNat 77) || intLeb (Int.ofNat 453) line.toInt) := by
    rw [← i_lt _ _ _ _ rfl k4, ← i_le _ _ _ _ k5 rfl]
  have v2 : (decide (frame ≥ (VRES * 456).toInt64 - 2) &&
        decide (frame < FRAME_CYCLES.toInt64 - 4 + (dsu q).toInt64)) =
      (intLeb (Int.ofNat 65662) frame.toInt &&
        intLtb frame.toInt (Int.ofNat (70220 + PpuLcd.dsu (absCore q)))) := by
    rw [← i_le _ _ _ _ k3 rfl, ← i_lt _ _ _ _ rfl k6]
  unfold PpuLcd.stat_mode_at
  try dsimp only
  rw [vb, m2]
  cases c1 : (intLeb (Int.ofNat 65661) frame.toInt && intLtb frame.toInt (Int.ofNat 70221))
  case true =>
    simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, if_false, if_true]
    rw [stat_lyc_link]
    unfold PpuLcd.stat_vblank
    try dsimp only
    rw [v2]
    cases (intLeb (Int.ofNat 65662) frame.toInt &&
      intLtb frame.toInt (Int.ofNat (70220 + PpuLcd.dsu (absCore q)))) <;> rfl
  cases c2 : (intLtb line.toInt (Int.ofNat 77) || intLeb (Int.ofNat 453) line.toInt)
  case true =>
    simp only [Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_eq_true, if_false, if_true]
    rw [stat_lyc_link]
    unfold PpuLcd.stat_oam
    try dsimp only
    rw [← stat_inactive]
    cases Sprites.inactive_after_enable q (cc + 1) <;> rfl
  simp only [Bool.not_false, Bool.and_self, Bool.false_eq_true, if_false, if_true]
  rw [stat_lyc_link, ← m0_time_link q cc hq u']
  generalize m0_time_of_current_line q cc = r
  unfold PpuLcd.stat_draw
  try dsimp only
  try dsimp only
  have e : (cc + 2).toNat = PpuLycnt.w64 (cc.toNat + 2) := w64_add cc 2
  have c : decide (cc + 2 < r.2) = Nat.blt (PpuLycnt.w64 (cc.toNat + 2)) r.2.toNat := by
    rw [nblt, ← e]; exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt
  rw [← c, ← stat_inactive]
  cases (decide (cc + 2 < r.2) && !Sprites.inactive_after_enable r.1 (cc + 1)) <;> rfl

theorem get_stat_ly (p : Core) (lyc : UInt8) (cc : UInt64) (h : p.ly.toNat ≤ 153) :
    (get_stat p lyc cc).1.ly.toNat ≤ 153 := by
  have hq := catch_ly p cc h
  unfold Lcd.get_stat
  split
  · exact h
  try dsimp only
  generalize Lcd.update p cc = q at hq ⊢
  split <;> split
  all_goals first | exact m0_ly q cc hq | exact hq

/-! ## LY -/

/-- `get_ly_reg`. -/
theorem get_ly_reg_link (p : Core) (cc : UInt64) (u : p.ly_time ≤ cc → CatchL p cc) :
    (absCore (get_ly_reg p cc).1, (get_ly_reg p cc).2.toNat) =
      PpuLcd.get_ly_reg (absCore p) cc.toNat := by
  unfold Lcd.get_ly_reg PpuLcd.get_ly_reg
  try dsimp only
  rw [lcd_off_link]
  cases o : p.lcdc &&& 0x80 == 0
  case true =>
    rfl
  simp only [Bool.false_eq_true, if_false]
  have c : Nat.ble (absCore p).ly_time cc.toNat = decide (p.ly_time ≤ cc) := by
    rw [nble]; exact decide_eq_decide.mpr UInt64.le_iff_toNat_le.symm
  have r : absCore (if cc ≥ p.ly_time then Lcd.update p cc else p) =
      PpuLcd.ly_refresh (absCore p) cc.toNat := by
    unfold PpuLcd.ly_refresh
    try dsimp only
    rw [c]
    by_cases h : p.ly_time ≤ cc
    · have h' : cc ≥ p.ly_time := h
      rw [if_pos h', decide_eq_true h]; exact u h
    · have h' : ¬ cc ≥ p.ly_time := h
      rw [if_neg h', decide_eq_false h]
  unfold PpuLcd.ly_read
  try dsimp only
  try dsimp only
  rw [← r, ← Ratboy.Ppu.LinkLcd.ly_value_link]

theorem get_ly_ly (p : Core) (cc : UInt64) (h : p.ly.toNat ≤ 153) :
    (get_ly_reg p cc).1.ly.toNat ≤ 153 := by
  unfold Lcd.get_ly_reg
  split
  · exact h
  try dsimp only
  split
  · exact catch_ly p cc h
  · exact h

/-! ## The reads -/

/-- `read_color`. -/
theorem read_color_link (p : Core) (bg : Bool) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : p.cgb = true → M0L p cc) :
    (absCore (read_color p bg cc).1, (read_color p bg cc).2.toNat) =
      PpuLcd.read_color (absCore p) bg cc.toNat := by
  have g : (absCore p).cgb = p.cgb := rfl
  unfold Lcd.read_color PpuLcd.read_color
  try dsimp only
  rw [g]
  cases o : p.cgb
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  rw [← cgbp_accessible_link p cc hl (u o).1 (u o).2]
  generalize cgbp_accessible p cc = r
  unfold PpuLcd.color_at
  try dsimp only
  try dsimp only
  cases r.2
  · rfl
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  have a : (absCore r.1).bg_pal = PortLink.bytes r.1.bg_pal := rfl
  have b : (absCore r.1).obj_pal = PortLink.bytes r.1.obj_pal := rfl
  have c : (absCore r.1).io_bcps = r.1.io_bcps.toNat := rfl
  have d : (absCore r.1).io_ocps = r.1.io_ocps.toNat := rfl
  cases bg
  · simp only [Bool.false_eq_true, if_false]
    rw [b, d, Ratboy.Ppu.LinkPalette.at_bytes, UInt8.toNat_and]; rfl
  · simp only [if_true]
    rw [a, c, Ratboy.Ppu.LinkPalette.at_bytes, UInt8.toNat_and]; rfl

/-- The catch-ups a register read at `cc` needs. -/
def RegReadL (p : Core) (addr : UInt16) (cc : UInt64) : Prop :=
  (addr = 0xFF41 → M0L p cc) ∧ (addr = 0xFF44 → p.ly_time ≤ cc → CatchL p cc) ∧
  ((addr = 0xFF69 ∨ addr = 0xFF6B) → p.cgb = true → M0L p cc)

theorem u16_nbeq (a k : UInt16) (n : Nat) (h : k.toNat = n) (ne : a ≠ k) :
    Nat.beq a.toNat n = false := by
  rw [nbeq]
  exact decide_eq_false (fun e => ne (UInt16.toNat_inj.mp (e.trans h.symm)))

section
attribute [local irreducible] Lcd.get_stat Lcd.get_ly_reg Lcd.read_color PpuLcd.get_stat
  PpuLcd.get_ly_reg PpuLcd.read_color

/-- `read_reg`. -/
theorem read_reg_link (p : Core) (addr : UInt16) (cc : UInt64) (hl : p.ly.toNat ≤ 153)
    (u : RegReadL p addr cc) :
    (absCore (read_reg p addr cc).1, (read_reg p addr cc).2.toNat) =
      PpuLcd.read_reg (absCore p) addr.toNat cc.toNat := by
  by_cases h41 : addr = 0xFF41
  · subst h41
    have g := get_stat_link p p.io_lyc cc hl (u.1 rfl)
    show (absCore (get_stat p p.io_lyc cc).1, (p.io_stat ||| (get_stat p p.io_lyc cc).2).toNat) =
      PpuLcd.stat_reg_read (PpuLcd.get_stat (absCore p) p.io_lyc.toNat cc.toNat) p.io_stat.toNat
    rw [← g]
    unfold PpuLcd.stat_reg_read
    try dsimp only
    try dsimp only
    rw [UInt8.toNat_or]; rfl
  by_cases h44 : addr = 0xFF44
  · subst h44
    exact get_ly_reg_link p cc (u.2.1 rfl)
  by_cases h69 : addr = 0xFF69
  · subst h69
    exact read_color_link p true cc hl (u.2.2 (Or.inl rfl))
  by_cases h6b : addr = 0xFF6B
  · subst h6b
    exact read_color_link p false cc hl (u.2.2 (Or.inr rfl))
  have s : PpuLcd.read_reg (absCore p) addr.toNat cc.toNat =
      (absCore p, PpuLcd.io_value (absCore p) addr.toNat) := by
    unfold PpuLcd.read_reg
    try dsimp only
    rw [u16_nbeq addr 0xFF41 65345 rfl h41, u16_nbeq addr 0xFF44 65348 rfl h44,
      u16_nbeq addr 0xFF69 65385 rfl h69, u16_nbeq addr 0xFF6B 65387 rfl h6b]
  rw [s]
  by_cases h40 : addr = 0xFF40
  · subst h40; rfl
  by_cases h42 : addr = 0xFF42
  · subst h42; rfl
  by_cases h43 : addr = 0xFF43
  · subst h43; rfl
  by_cases h45 : addr = 0xFF45
  · subst h45; rfl
  by_cases h46 : addr = 0xFF46
  · subst h46; rfl
  by_cases h47 : addr = 0xFF47
  · subst h47; rfl
  by_cases h48 : addr = 0xFF48
  · subst h48; rfl
  by_cases h49 : addr = 0xFF49
  · subst h49; rfl
  by_cases h4A : addr = 0xFF4A
  · subst h4A; rfl
  by_cases h4B : addr = 0xFF4B
  · subst h4B; rfl
  by_cases h4F : addr = 0xFF4F
  · subst h4F; rfl
  by_cases h68 : addr = 0xFF68
  · subst h68; rfl
  by_cases h6A : addr = 0xFF6A
  · subst h6A; rfl
  by_cases h6C : addr = 0xFF6C
  · subst h6C; rfl
  have d : Lcd.read_reg p addr cc = (p, 0xFF) := by
    delta Lcd.read_reg Lcd.read_reg.match_1
    dsimp only
    rw [dif_neg h40,
      dif_neg h41,
      dif_neg h42,
      dif_neg h43,
      dif_neg h44,
      dif_neg h45,
      dif_neg h46,
      dif_neg h47,
      dif_neg h48,
      dif_neg h49,
      dif_neg h4A,
      dif_neg h4B,
      dif_neg h4F,
      dif_neg h68,
      dif_neg h6A,
      dif_neg h69,
      dif_neg h6b,
      dif_neg h6C]
  have v : PpuLcd.io_value (absCore p) addr.toNat = 255 := by
    unfold PpuLcd.io_value
    dsimp only
    rw [u16_nbeq addr 0xFF40 65344 rfl h40,
      u16_nbeq addr 0xFF42 65346 rfl h42,
      u16_nbeq addr 0xFF43 65347 rfl h43,
      u16_nbeq addr 0xFF45 65349 rfl h45,
      u16_nbeq addr 0xFF46 65350 rfl h46,
      u16_nbeq addr 0xFF47 65351 rfl h47,
      u16_nbeq addr 0xFF48 65352 rfl h48,
      u16_nbeq addr 0xFF49 65353 rfl h49,
      u16_nbeq addr 0xFF4A 65354 rfl h4A,
      u16_nbeq addr 0xFF4B 65355 rfl h4B,
      u16_nbeq addr 0xFF4F 65359 rfl h4F,
      u16_nbeq addr 0xFF68 65384 rfl h68,
      u16_nbeq addr 0xFF6A 65386 rfl h6A,
      u16_nbeq addr 0xFF6C 65388 rfl h6C]
  rw [d, v]; rfl

end

theorem u16_range (a lo hi : UInt16) (l h : Nat) (el : lo.toNat = l) (eh : hi.toNat = h) :
    (decide (a ≥ lo) && decide (a ≤ hi)) = (Nat.ble l a.toNat && Nat.ble a.toNat h) := by
  rw [nble, nble, ← el, ← eh]
  exact congr (congrArg _ (decide_eq_decide.mpr UInt16.le_iff_toNat_le))
    (decide_eq_decide.mpr UInt16.le_iff_toNat_le)

/-- The catch-ups a CPU read needs. -/
def ReadL (p : Core) (addr : UInt16) : Prop :=
  if (decide (addr ≥ 0x8000) && decide (addr ≤ 0x9FFF)) = true then M0L p p.cc
  else if (decide (addr ≥ 0xFE00) && decide (addr ≤ 0xFEFF)) = true then M0L p p.cc
  else RegReadL p addr p.cc

/-- `cpu_read`. -/
theorem cpu_read_link (p : Core) (addr : UInt16) (hl : p.ly.toNat ≤ 153) (u : ReadL p addr) :
    (absCore (cpu_read p addr).1, (cpu_read p addr).2.toNat) =
      PpuLcd.cpu_read (absCore p) addr.toNat := by
  have ec : (absCore p).cc = p.cc.toNat := rfl
  unfold Lcd.cpu_read PpuLcd.cpu_read
  try dsimp only
  rw [← u16_range addr 0x8000 0x9FFF 32768 40959 rfl rfl,
    ← u16_range addr 0xFE00 0xFEFF 65024 65279 rfl rfl, ec]
  unfold ReadL at u
  try dsimp only
  cases c1 : (decide (addr ≥ 0x8000) && decide (addr ≤ 0x9FFF))
  case true =>
    rw [if_pos c1] at u
    simp only [if_true]
    rw [← vram_readable_link p p.cc hl u.1 u.2]
    generalize vram_readable p p.cc = r
    unfold PpuLcd.vram_read
    try dsimp only
    try dsimp only
    cases r.2
    · rfl
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    have a : (absCore r.1).vram = PortLink.bytes r.1.vram := rfl
    rw [a, ← Ratboy.Ppu.LinkLcd.vram_index_link, Ratboy.Ppu.LinkPalette.at_bytes]
  rw [if_neg (Bool.eq_false_iff.mp c1)] at u
  simp only [Bool.false_eq_true, if_false]
  cases c2 : (decide (addr ≥ 0xFE00) && decide (addr ≤ 0xFEFF))
  case true =>
    rw [if_pos c2] at u
    simp only [if_true]
    rw [← oam_readable_link p p.cc hl u.1 u.2]
    generalize oam_readable p p.cc = r
    unfold PpuLcd.oam_read
    try dsimp only
    try dsimp only
    have d : (absCore r.1).oam_dma = r.1.oam_dma := rfl
    rw [d]
    cases c3 : (!r.2 || r.1.oam_dma)
    case true =>
      rfl
    simp only [Bool.false_eq_true, if_false]
    refine Prod.ext rfl ?_
    show (if (addr &&& 0xFF).toNat < 160 then r.1.oam.get! (addr &&& 0xFF).toNat
      else r.1.extra_oam.get! ((addr &&& 0xFF).toNat - 160)).toNat = _
    have e : (addr &&& 0xFF).toNat = Nat.land addr.toNat 255 := by rw [UInt16.toNat_and]; rfl
    unfold PpuLcd.oam_byte
    try dsimp only
    rw [← e, nblt]
    have a : (absCore r.1).oam = PortLink.bytes r.1.oam := rfl
    have b : (absCore r.1).extra_oam = PortLink.bytes r.1.extra_oam := rfl
    by_cases h : (addr &&& 0xFF).toNat < 160
    · rw [if_pos h, decide_eq_true h, a, Ratboy.Ppu.LinkPalette.at_bytes]
    · rw [if_neg h, decide_eq_false h, b, Ratboy.Ppu.LinkPalette.at_bytes]
  rw [if_neg (Bool.eq_false_iff.mp c2)] at u
  simp only [Bool.false_eq_true, if_false]
  exact read_reg_link p addr p.cc hl u

/-! ## The speed switch -/

/-- The state `speed_change` reschedules from: caught up, the reader moved, the speed flipped. -/
def speed_mid (q : Core) : Core :=
  let now0 := q.now
  let p := { q with now := now0 - dsu q }
  let p := Sprites.reader_update p now0
  let p := { p with oam_lu := p.oam_lu - (now0 - p.now) }
  { p with ds := !p.ds }

def speed_vc (q : Core) : UInt64 :=
  if q.lcdc &&& 0x80 != 0 then Lycnt.frame_cycles q q.now else 0

theorem speed_scan_link (q : Core) : absCore (speed_mid q) = PpuLcd.speed_scan (absCore q) := by
  have a : absCore { q with now := q.now - dsu q } =
      { absCore q with now := PpuLycnt.sub64 (absCore q).now (PpuLcd.dsu (absCore q)) } := by
    rw [← dsu_nat]
    have e : PpuLycnt.sub64 (absCore q).now (dsu q).toNat = (q.now - dsu q).toNat :=
      Ratboy.Ppu.LinkLcd.sub64_toNat _ _
    rw [e]; rfl
  have r := Ratboy.Ppu.LinkSprites.reader_update_link { q with now := q.now - dsu q } q.now
  rw [a] at r
  have n : (absCore q).now = q.now.toNat := rfl
  unfold speed_mid PpuLcd.speed_scan
  try dsimp only
  try dsimp only
  rw [n] at r ⊢
  rw [← r]
  generalize Sprites.reader_update { q with now := q.now - dsu q } q.now = s
  have o : PpuLycnt.sub64 (absCore s).oam_lu (PpuLycnt.sub64 q.now.toNat (absCore s).now) =
      (s.oam_lu - (q.now - s.now)).toNat := by
    have x : (absCore s).oam_lu = s.oam_lu.toNat := rfl
    have y : (absCore s).now = s.now.toNat := rfl
    rw [x, y, Ratboy.Ppu.LinkLcd.sub64_toNat, Ratboy.Ppu.LinkLcd.sub64_toNat]
  rw [o]; rfl

section
attribute [local irreducible] Lcd.schedule_all

/-- `speed_change`. The LY counter is restarted from the position in the frame, which is within a
frame for a counter that is at its time. -/
theorem speed_change_link (p : Core) (cc : UInt64) (u : CatchL p cc)
    (hv : (speed_vc (Lcd.update p cc)).toNat < 70224) :
    absCore (Lcd.speed_change p cc) = PpuLcd.speed_change (absCore p) cc.toNat := by
  unfold PpuLcd.speed_change
  try dsimp only
  rw [← u]
  have m : Lcd.speed_change p cc =
      (let q := Lcd.update p cc
       let r := Lycnt.reset (speed_mid q) (speed_vc q) (speed_mid q).now
       if r.lcdc &&& 0x80 != 0 then schedule_all r r.now true else r) := by
    with_unfolding_all rfl
  rw [m]
  generalize Lcd.update p cc = q at hv ⊢
  have v : (speed_vc q).toNat = PpuLcd.speed_vc (absCore q) := by
    unfold speed_vc PpuLcd.speed_vc
    try dsimp only
    rw [lcd_off_link]
    have b : (q.lcdc &&& 0x80 != 0) = !(q.lcdc &&& 0x80 == 0) := rfl
    have n : (absCore q).now = q.now.toNat := rfl
    rw [b, n]
    cases (q.lcdc &&& 0x80 == 0)
    · exact Ratboy.Ppu.LinkCore.frame_cycles_link q q.now
    · rfl
  unfold PpuLcd.speed_switched PpuLcd.speed_reset
  try dsimp only
  try dsimp only
  rw [← speed_scan_link, ← v]
  have n : (absCore (speed_mid q)).now = (speed_mid q).now.toNat := rfl
  rw [n, ← Ratboy.Ppu.LinkCore.reset_link]
  have ly : (Lycnt.reset (speed_mid q) (speed_vc q) (speed_mid q).now).ly.toNat ≤ 153 := by
    show (speed_vc q / 456).toUInt8.toNat ≤ 153
    have e : (speed_vc q / 456).toNat = (speed_vc q).toNat / 456 := by
      rw [UInt64.toNat_div]; rfl
    rw [UInt64.toNat_toUInt8, e]; omega
  generalize Lycnt.reset (speed_mid q) (speed_vc q) (speed_mid q).now = r at ly ⊢
  unfold PpuLcd.speed_again
  try dsimp only
  rw [lcd_off_link]
  have b : (r.lcdc &&& 0x80 != 0) = !(r.lcdc &&& 0x80 == 0) := rfl
  rw [b]
  cases (r.lcdc &&& 0x80 == 0)
  · exact Ratboy.Ppu.LinkLcdEvents.schedule_all_link r r.now true ly
  · rfl

end

end Ratboy.Ppu.LinkLcdRegs
