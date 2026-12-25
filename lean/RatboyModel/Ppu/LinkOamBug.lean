/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.OamBug
import RatboyModel.Ppu.LinkCore
import RatboyModel.Ppu.LinkPalette
import RatboyModel.Spec.PpuOamBug
import RatboyModel.Ppu.Lcd
/-! The formal link of `crates/ppu/src/oam_bug.rt` (see LinkCore.lean): every function of the
model is the specification of `specs/PpuOamBug.antt`. -/

namespace Ratboy.Ppu.LinkOamBug

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.LinkCore
open Ratboy.Ppu.LinkPalette hiding word
open Ratboy.Ppu.OamBug
open RatboyModel.Spec

theorem blt_t {a b : Nat} (h : a < b) : Nat.blt a b = true := by
  unfold Nat.blt; exact Nat.ble_eq.mpr h

theorem blt_f {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false := by
  unfold Nat.blt
  exact Bool.eq_false_iff.mpr (fun c => h (Nat.ble_eq.mp c))

theorem ble_t {a b : Nat} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq.mpr h

theorem ble_f {a b : Nat} (h : ¬ a ≤ b) : Nat.ble a b = false :=
  Bool.eq_false_iff.mpr (fun c => h (Nat.ble_eq.mp c))

theorem beq_t {a b : Nat} (h : a = b) : Nat.beq a b = true := by subst h; exact Nat.beq_refl a

theorem beq_f {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases c : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true c) h

theorem u8_beq (r c : UInt8) : (r == c) = Nat.beq r.toNat c.toNat := by
  by_cases h : r = c
  · rw [beq_t (b := c.toNat) (by rw [h])]; exact beq_iff_eq.mpr h
  · rw [beq_f (b := c.toNat) (fun e => h (UInt8.toNat_inj.mp e))]
    exact beq_eq_false_iff_ne.mpr h

/-! ## Bytes and words -/

theorem byte_at_link (p : Core) (i : Nat) :
    (byte_at p i).toNat = PpuOamBug.byte_at (absCore p) i := by
  unfold byte_at PpuOamBug.byte_at
  try dsimp only
  by_cases h : i < 160
  · rw [if_pos h, blt_t h]; exact (at_bytes p.oam i).symm
  · rw [if_neg h, blt_f h]
    by_cases h' : i - 160 < 96
    · rw [if_pos h', blt_t h']; exact (at_bytes p.extra_oam _).symm
    · rw [if_neg h', blt_f h']; rfl

theorem set_byte_link (p : Core) (i : Nat) (v : UInt8) :
    absCore (set_byte p i v) = PpuOamBug.set_byte (absCore p) i v.toNat := by
  unfold set_byte PpuOamBug.set_byte
  try dsimp only
  by_cases h : i < 160
  · rw [if_pos h, blt_t h]
    show { absCore p with oam := PortLink.bytes (p.oam.set! i v) } = _
    rw [bytes_set!]; rfl
  · rw [if_neg h, blt_f h]
    by_cases h' : i - 160 < 96
    · rw [if_pos h', blt_t h']
      show { absCore p with extra_oam := PortLink.bytes (p.extra_oam.set! (i - 160) v) } = _
      rw [bytes_set!]; rfl
    · rw [if_neg h', blt_f h']

theorem word_link (p : Core) (i : Nat) : (word p i).toNat = PpuOamBug.word (absCore p) i := by
  unfold word PpuOamBug.word
  try dsimp only
  rw [← byte_at_link, ← byte_at_link, UInt16.toNat_or, UInt16.toNat_shiftLeft,
    UInt8.toNat_toUInt16, UInt8.toNat_toUInt16, Nat.shiftLeft_eq]
  rfl

theorem set_word_link (p : Core) (i : Nat) (v : UInt16) :
    absCore (set_word p i v) = PpuOamBug.set_word (absCore p) i v.toNat := by
  unfold set_word PpuOamBug.set_word
  try dsimp only
  rw [set_byte_link, set_byte_link]
  have e1 : (v &&& 0xFF).toUInt8.toNat = Nat.land v.toNat 255 % 256 := by
    rw [UInt16.toNat_toUInt8, UInt16.toNat_and]; rfl
  have e2 : (v >>> 8).toUInt8.toNat = v.toNat / 256 % 256 := by
    rw [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  rw [e1, e2]

/-! ## The formulas -/

theorem glitch_link (a b c : UInt16) :
    (glitch a b c).toNat = PpuOamBug.glitch a.toNat b.toNat c.toNat := by
  simp only [glitch, PpuOamBug.glitch, UInt16.toNat_xor, UInt16.toNat_and]; rfl

theorem glitch_read_link (a b c : UInt16) :
    (glitch_read a b c).toNat = PpuOamBug.glitch_read a.toNat b.toNat c.toNat := by
  simp only [glitch_read, PpuOamBug.glitch_read, UInt16.toNat_or, UInt16.toNat_and]; rfl

theorem glitch_read_secondary_link (a b c d : UInt16) :
    (glitch_read_secondary a b c d).toNat
      = PpuOamBug.glitch_read_secondary a.toNat b.toNat c.toNat d.toNat := by
  simp only [glitch_read_secondary, PpuOamBug.glitch_read_secondary, UInt16.toNat_or,
    UInt16.toNat_and]; rfl

theorem glitch_tertiary_link (w : UInt8) (a b c d e : UInt16) :
    (glitch_tertiary w a b c d e).toNat
      = PpuOamBug.glitch_tertiary w.toNat a.toNat b.toNat c.toNat d.toNat e.toNat := by
  unfold glitch_tertiary PpuOamBug.glitch_tertiary
  try dsimp only
  split
  · simp only [UInt16.toNat_or, UInt16.toNat_and]; rfl
  · simp only [UInt16.toNat_or, UInt16.toNat_and]; rfl
  · rename_i h1 h2
    have n1 : w.toNat ≠ 1 := fun h => h1 (UInt8.toNat_inj.mp h)
    have n2 : w.toNat ≠ 2 := fun h => h2 (UInt8.toNat_inj.mp h)
    rw [beq_f n1, beq_f n2]
    simp only [UInt16.toNat_or, UInt16.toNat_and]; rfl

/-- `x ^^^ (2^n - 1)` is the complement in `n` bits. (Core's `toNat_not` needs choice.) -/
theorem xor_ones : ∀ (n x : Nat), x < 2^n → x ^^^ (2^n - 1) = 2^n - 1 - x
  | 0, x, h => by
    have : x = 0 := by simp only [Nat.pow_zero] at h; omega
    subst this; rfl
  | n+1, x, h => by
    have hp : 2^(n+1) = 2 * 2^n := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 0 < 2^n := Nat.two_pow_pos n
    have ih := xor_ones n (x/2) (by omega)
    have d : (x ^^^ (2^(n+1) - 1)) / 2 = 2^n - 1 - x/2 := by
      rw [Nat.xor_div_two]
      have : (2^(n+1) - 1) / 2 = 2^n - 1 := by omega
      rw [this, ih]
    have m : (x ^^^ (2^(n+1) - 1)) % 2 = 1 - x % 2 := by
      have o : (2^(n+1) - 1) % 2 = 1 := by omega
      have l := Nat.mod_lt (x ^^^ (2^(n+1) - 1)) (show 0 < 2 by decide)
      by_cases h2 : x % 2 = 1
      · have : ¬ ((x ^^^ (2^(n+1) - 1)) % 2 = 1) := fun c =>
          (Nat.xor_mod_two_eq_one.mp c) ⟨fun _ => o, fun _ => h2⟩
        omega
      · have : (x ^^^ (2^(n+1) - 1)) % 2 = 1 :=
          Nat.xor_mod_two_eq_one.mpr (fun c => h2 (c.mpr o))
        omega
    omega

theorem u16_not (d : UInt16) : (~~~d).toNat = 65535 - d.toNat := by
  show (BitVec.allOnes 16 ^^^ d.toBitVec).toNat = _
  rw [BitVec.toNat_xor, BitVec.toNat_allOnes, Nat.xor_comm]
  exact xor_ones 16 d.toNat d.toNat_lt

theorem glitch_quaternary_link (b c d e f g h : UInt16) :
    (glitch_quaternary b c d e f g h).toNat
      = PpuOamBug.glitch_quaternary b.toNat c.toNat d.toNat e.toNat f.toNat g.toNat h.toNat := by
  simp only [glitch_quaternary, PpuOamBug.glitch_quaternary, UInt16.toNat_or, UInt16.toNat_and,
    u16_not]; rfl

/-! ## The scanned row -/

theorem row_link (line : UInt64) (pos : UInt32) :
    (if (decide (line ≥ VRES) || decide (pos ≥ 80)) = true then (255 : UInt8)
      else (pos / 4 * 8).toUInt8).toNat = PpuOamBug.row_of line.toNat pos.toNat := by
  unfold PpuOamBug.row_of
  try dsimp only
  have h1 : decide (line ≥ VRES) = Nat.ble 144 line.toNat := by
    by_cases h : 144 ≤ line.toNat
    · rw [ble_t h]; exact decide_eq_true (UInt64.le_iff_toNat_le.mpr h)
    · rw [ble_f h]; exact decide_eq_false (fun c => h (UInt64.le_iff_toNat_le.mp c))
  have h2 : decide (pos ≥ 80) = Nat.ble 80 pos.toNat := by
    by_cases h : 80 ≤ pos.toNat
    · rw [ble_t h]; exact decide_eq_true (UInt32.le_iff_toNat_le.mpr h)
    · rw [ble_f h]; exact decide_eq_false (fun c => h (UInt32.le_iff_toNat_le.mp c))
  rw [h1, h2]
  cases hb : Nat.ble 144 line.toNat || Nat.ble 80 pos.toNat
  · have hp : pos.toNat < 80 := by
      rw [Bool.or_eq_false_iff] at hb
      exact Nat.lt_of_not_le (fun c => by rw [ble_t c] at hb; exact Bool.noConfusion hb.2)
    simp only [Bool.false_eq_true, if_false, UInt32.toNat_toUInt8, UInt32.toNat_mul,
      UInt32.toNat_div, UInt32.reduceToNat]
    omega
  · rfl

theorem accessed_row_link (p : Core) :
    (accessed_row p).toNat = PpuOamBug.accessed_row (absCore p) := by
  have c : Nat.beq (Nat.land (absCore p).lcdc 128) 0 = (p.lcdc &&& 0x80 == 0) := by
    rw [u8_beq, UInt8.toNat_and]; rfl
  unfold accessed_row PpuOamBug.accessed_row
  dsimp only
  rw [c]
  cases p.lcdc &&& 0x80 == 0
  case true => rfl
  have hx : PpuLycnt.line_cycles (absCore p) (absCore p).cc = (Lycnt.line_cycles p p.cc).toNat :=
    (line_cycles_link p p.cc).symm
  have e : ((Lycnt.line_cycles p p.cc).toNat + 4) % 4294967296
      = (Lycnt.line_cycles p p.cc + 4).toNat := by
    rw [UInt32.toNat_add]; rfl
  have ly : (absCore p).ly = p.ly.toNat := rfl
  rw [hx, e, ly]
  generalize Lycnt.line_cycles p p.cc + 4 = pos
  show (if (decide ((if pos ≥ 456 then
              if p.ly.toUInt64 + 1 ≥ LINES_PER_FRAME then 0 else p.ly.toUInt64 + 1
            else p.ly.toUInt64) ≥ VRES)
          || decide ((if pos ≥ 456 then pos - 456 else pos) ≥ 80)) = true then (255 : UInt8)
        else ((if pos ≥ 456 then pos - 456 else pos) / 4 * 8).toUInt8).toNat
      = (match Nat.ble 456 pos.toNat with
        | true => PpuOamBug.row_of
            (match Nat.ble 154 (p.ly.toNat + 1) with | true => 0 | false => p.ly.toNat + 1)
            (pos.toNat - 456)
        | false => PpuOamBug.row_of p.ly.toNat pos.toNat)
  by_cases w : pos ≥ 456
  · have w' : 456 ≤ pos.toNat := UInt32.le_iff_toNat_le.mp w
    have hly := p.ly.toNat_lt
    have l1 : (p.ly.toUInt64 + 1).toNat = p.ly.toNat + 1 := by
      rw [UInt64.toNat_add, UInt8.toNat_toUInt64]
      exact Nat.mod_eq_of_lt (by simp; omega)
    have pm : (pos - 456).toNat = pos.toNat - 456 := UInt32.toNat_sub_of_le _ _ w
    simp only [if_pos w, ble_t w']
    rw [row_link, pm]
    by_cases f : p.ly.toUInt64 + 1 ≥ LINES_PER_FRAME
    · have f' : 154 ≤ p.ly.toNat + 1 := l1 ▸ UInt64.le_iff_toNat_le.mp f
      rw [if_pos f, ble_t f']; rfl
    · have f' : ¬ 154 ≤ p.ly.toNat + 1 := fun c =>
        f (UInt64.le_iff_toNat_le.mpr (l1.symm ▸ c))
      rw [if_neg f, ble_f f', l1]
  · have w' : ¬ 456 ≤ pos.toNat := fun c => w (UInt32.le_iff_toNat_le.mpr c)
    simp only [if_neg w, ble_f w']
    rw [row_link, UInt8.toNat_toUInt64]

theorem scan_row_link (p : Core) : scan_row p = PpuOamBug.scan_row (absCore p) := by
  unfold scan_row PpuOamBug.scan_row
  try dsimp only
  have e : (absCore p).accessed_oam_row = p.accessed_oam_row.toNat := rfl
  rw [e]
  try dsimp only
  have e1 : (p.accessed_oam_row == 255) = Nat.beq p.accessed_oam_row.toNat 255 := u8_beq _ _
  have e2 : decide (p.accessed_oam_row < 8) = Nat.blt p.accessed_oam_row.toNat 8 := by
    by_cases h : p.accessed_oam_row.toNat < 8
    · rw [blt_t h]; exact decide_eq_true (UInt8.lt_iff_toNat_lt.mpr h)
    · rw [blt_f h]; exact decide_eq_false (fun c => h (UInt8.lt_iff_toNat_lt.mp c))
  rw [e1, e2]
  cases Nat.beq p.accessed_oam_row.toNat 255 || Nat.blt p.accessed_oam_row.toNat 8 <;> rfl

/-! ## The loops -/

theorem write_corruption_go_link (row n i : Nat) (p : Core) :
    absCore (write_corruption_go row n i p)
      = PpuOamBug.copy_run n (row - 8 + i) (row + i) (absCore p) := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    rw [write_corruption_go, PpuOamBug.copy_run, ih, set_byte_link, byte_at_link]; rfl

theorem copy_row_go_link (s d n i : Nat) (p : Core) :
    absCore (copy_row_go s d n i p) = PpuOamBug.copy_run n (s + i) (d + i) (absCore p) := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih => rw [copy_row_go, PpuOamBug.copy_run, ih, set_byte_link, byte_at_link]; rfl

theorem copy_row_link (p : Core) (s d : Nat) :
    absCore (copy_row p s d) = PpuOamBug.copy_row (absCore p) s d :=
  copy_row_go_link s d 8 0 p

theorem edge_read_go_link (b n i : Nat) (p : Core) :
    absCore (edge_read_go b n i p) = PpuOamBug.copy_run n (b + i) i (absCore p) := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih => rw [edge_read_go, PpuOamBug.copy_run, ih, set_byte_link, byte_at_link]; rfl

/-! ## The corruptions -/

theorem write_corruption_link (p : Core) :
    absCore (write_corruption p) = PpuOamBug.write_corruption (absCore p) := by
  unfold write_corruption PpuOamBug.write_corruption
  try dsimp only
  rw [← scan_row_link]
  cases scan_row p with
  | none => rfl
  | some row =>
    simp only [PpuOamBug.write_at, PpuOamBug.write_row]
    rw [write_corruption_go_link, set_word_link, glitch_link, word_link, word_link, word_link]

theorem secondary_link (p : Core) (row : Nat) :
    absCore (secondary p row) = PpuOamBug.secondary (absCore p) row := by
  unfold secondary PpuOamBug.secondary
  try dsimp only
  by_cases h : row ≥ 0x98
  · rw [if_pos h, ble_t h]
  · rw [if_neg h, ble_f h]
    simp only [copy_row_link, set_word_link, glitch_read_secondary_link, word_link]

theorem tertiary_link (p : Core) (row : Nat) (w : UInt8) :
    absCore (tertiary p row w) = PpuOamBug.tertiary (absCore p) row w.toNat := by
  unfold tertiary PpuOamBug.tertiary
  try dsimp only
  by_cases h : row ≥ 0x98
  · rw [if_pos h, ble_t h]
  · rw [if_neg h, ble_f h]
    simp only [copy_row_link, set_word_link, glitch_tertiary_link, word_link]

theorem quaternary_link (p : Core) (row : Nat) :
    absCore (quaternary p row) = PpuOamBug.quaternary (absCore p) row := by
  unfold quaternary PpuOamBug.quaternary
  try dsimp only
  by_cases h : row ≥ 0x98
  · rw [if_pos h, ble_t h]
  · rw [if_neg h, ble_f h]
    simp only [copy_row_link, set_word_link, glitch_quaternary_link, word_link]

/-- The word mixing of `read_corruption`, before the row copies. -/
def pattern (p : Core) (row : Nat) : Core :=
  if row &&& 0x18 == 0x10 then secondary p row
  else if row &&& 0x18 == 0x00 then
    if row == 0x40 then quaternary p row
    else if row == 0x20 then tertiary p row 2
    else if row == 0x60 then tertiary p row 3
    else tertiary p row 1
  else
    let v := glitch_read (word p row) (word p (row - 8)) (word p (row - 4))
    set_word (set_word p (row - 8) v) row v

theorem pattern_link (p : Core) (row : Nat) :
    absCore (pattern p row) = PpuOamBug.read_pattern (absCore p) row := by
  unfold pattern PpuOamBug.read_pattern
  try dsimp only
  have e : Nat.land row 24 = row &&& 0x18 := rfl
  rw [e]
  by_cases h1 : row &&& 0x18 = 0x10
  · rw [if_pos (beq_iff_eq.mpr h1), beq_t h1]; exact secondary_link p row
  · rw [if_neg (mt beq_iff_eq.mp h1), beq_f h1]
    by_cases h2 : row &&& 0x18 = 0x00
    · rw [if_pos (beq_iff_eq.mpr h2), beq_t h2]
      dsimp only
      by_cases a : row = 0x40
      · rw [if_pos (beq_iff_eq.mpr a), beq_t a]; exact quaternary_link p row
      rw [if_neg (mt beq_iff_eq.mp a), beq_f a]
      by_cases b : row = 0x20
      · rw [if_pos (beq_iff_eq.mpr b), beq_t b]; exact tertiary_link p row 2
      rw [if_neg (mt beq_iff_eq.mp b), beq_f b]
      by_cases c : row = 0x60
      · rw [if_pos (beq_iff_eq.mpr c), beq_t c]; exact tertiary_link p row 3
      rw [if_neg (mt beq_iff_eq.mp c), beq_f c]; exact tertiary_link p row 1
    · rw [if_neg (mt beq_iff_eq.mp h2), beq_f h2]
      simp only [PpuOamBug.read_first, set_word_link, glitch_read_link, word_link]

theorem read_corruption_link (p : Core) :
    absCore (read_corruption p) = PpuOamBug.read_corruption (absCore p) := by
  unfold read_corruption PpuOamBug.read_corruption
  try dsimp only
  rw [← scan_row_link]
  cases scan_row p with
  | none => rfl
  | some row =>
    simp only [PpuOamBug.read_at, PpuOamBug.read_row, ← pattern_link, ← copy_row_link]
    change absCore (if row == 0x80 then copy_row (copy_row (pattern p row) (row - 8) row) row 0
      else copy_row (pattern p row) (row - 8) row) = _
    by_cases h : row = 0x80
    · rw [if_pos (beq_iff_eq.mpr h), beq_t h]
    · rw [if_neg (mt beq_iff_eq.mp h), beq_f h]

/-- The word `edge_read_last` writes, before the row copy. -/
def lastWord (p : Core) (a : Nat) : Core :=
  let target := (a &&& 7) ||| 0x98
  let wa := word p 0x9C
  let wb := word p (target &&& 0xFE)
  let wc := word p (a &&& 0xF8)
  match a &&& 7 with
  | 0 | 1 => set_word p (target &&& 0xFE) ((wa &&& wb) ||| (wa &&& wc) ||| (wb &&& wc))
  | 2 | 3 =>
    let wc2 := word p (a &&& 0xFE)
    set_word p (target &&& 0xFE) ((wa &&& wb) ||| (wa &&& wc2) ||| (wb &&& wc2))
  | 4 | 5 => p
  | _ => set_word p (target &&& 0xFE) (glitch_read wa wb wc)

theorem lastWord_link (p : Core) (a : Nat) :
    absCore (lastWord p a)
      = PpuOamBug.last_word (absCore p) a (Nat.lor (Nat.land a 7) 152) := by
  have e1 : Nat.land a 7 = a &&& 7 := rfl
  have e2 : ∀ x, Nat.land x 254 = x &&& 0xFE := fun _ => rfl
  have e3 : ∀ x, Nat.land x 248 = x &&& 0xF8 := fun _ => rfl
  have e4 : ∀ x, Nat.lor x 152 = x ||| 0x98 := fun _ => rfl
  unfold lastWord PpuOamBug.last_word
  try dsimp only
  simp only [e1, e2, e3, e4]
  have hk : a &&& 7 < 8 := Nat.lt_succ_of_le Nat.and_le_right
  generalize a &&& 7 = k at hk ⊢
  match k, hk with
  | 0, _ | 1, _ =>
    simp only [set_word_link, UInt16.toNat_or, UInt16.toNat_and, word_link]; rfl
  | 2, _ | 3, _ =>
    simp only [set_word_link, UInt16.toNat_or, UInt16.toNat_and, word_link]; rfl
  | 4, _ | 5, _ => rfl
  | 6, _ | 7, _ =>
    simp only [set_word_link, glitch_read_link, word_link]; rfl
  | k + 8, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 8 k))

theorem edge_read_last_link (p : Core) (a : Nat) :
    absCore (edge_read_last p a) = PpuOamBug.edge_read_last (absCore p) a := by
  change absCore (copy_row (lastWord p a) 0x98 (a &&& 0xF8)) = _
  rw [copy_row_link, lastWord_link]; rfl

theorem edge_read_link (p : Core) (addr : UInt16) :
    absCore (edge_read p addr) = PpuOamBug.edge_read (absCore p) addr.toNat := by
  unfold edge_read PpuOamBug.edge_read
  try dsimp only
  have e : (addr &&& 0xFF).toNat = Nat.land addr.toNat 255 := by rw [UInt16.toNat_and]; rfl
  have er : (absCore p).accessed_oam_row = p.accessed_oam_row.toNat := rfl
  rw [e, er]
  try dsimp only
  generalize Nat.land addr.toNat 255 = a
  by_cases h : a ≥ 0xA0
  · rw [if_pos h, ble_t h]
  rw [if_neg h, ble_f h]
  try dsimp only
  by_cases h0 : p.accessed_oam_row = 0
  · rw [if_pos (beq_iff_eq.mpr h0), beq_t (b := 0) (by rw [h0]; rfl)]
    dsimp only
    rw [edge_read_go_link, set_word_link, set_word_link, glitch_read_link, word_link, word_link,
      word_link]
    rfl
  rw [if_neg (mt beq_iff_eq.mp h0), beq_f (b := 0) (fun c => h0 (UInt8.toNat_inj.mp c))]
  try dsimp only
  by_cases h1 : p.accessed_oam_row = 0xA0
  · rw [if_pos (beq_iff_eq.mpr h1), beq_t (b := 160) (by rw [h1]; rfl)]; exact edge_read_last_link p a
  rw [if_neg (mt beq_iff_eq.mp h1), beq_f (b := 160) (fun c => h1 (UInt8.toNat_inj.mp c))]

/-! ## `dmg_edge_write` -/

theorem absCore_oam (p : Core) (i : Nat) (v : UInt8) :
    absCore { p with oam := p.oam.set! i v }
      = { absCore p with oam := (absCore p).oam.set i v.toNat } := by
  show { absCore p with oam := PortLink.bytes (p.oam.set! i v) } = _
  rw [bytes_set!]; rfl

theorem at_oam (p : Core) (i : Nat) :
    PpuPalette.at (absCore p).oam i = (p.oam.get! i).toNat := at_bytes p.oam i

theorem glitch_byte (a b c : UInt8) :
    (glitch a.toUInt16 b.toUInt16 c.toUInt16 &&& 0xFF).toUInt8.toNat
      = Nat.land (PpuOamBug.glitch a.toNat b.toNat c.toNat) 255 % 256 := by
  rw [UInt16.toNat_toUInt8, UInt16.toNat_and, glitch_link, UInt8.toNat_toUInt16,
    UInt8.toNat_toUInt16, UInt8.toNat_toUInt16]
  rfl

theorem go1_link (ai n i : Nat) (p : Core) :
    absCore (dmg_edge_write_go1 ai n i p) = PpuOamBug.edge_run n ai i (absCore p) := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    rw [dmg_edge_write_go1, PpuOamBug.edge_run, ih, absCore_oam]
    congr 1
    have e : Nat.land ai 248 = ai &&& 0xF8 := rfl
    have e' : PpuOamBug.edge_byte (absCore p) ai i
        = (if (i &&& 6) != (ai &&& 6) then p.oam.get! (0x98 + i)
          else (glitch (p.oam.get! ((ai &&& 0xF8) + i)).toUInt16 (p.oam.get! 0x9C).toUInt16
            (p.oam.get! (0x98 + i)).toUInt16 &&& 0xFF).toUInt8).toNat := by
      unfold PpuOamBug.edge_byte
      have e6 : ∀ x, Nat.land x 6 = x &&& 6 := fun _ => rfl
      simp only [e, e6, at_oam]
      by_cases h : i &&& 6 = ai &&& 6
      · rw [beq_t h, if_neg (by simp [h]), glitch_byte]
      · rw [beq_f h, if_pos (by simp [h])]
    rw [e', e]

theorem go2_link (b n i : Nat) (p : Core) :
    absCore (dmg_edge_write_go2 b n i p) = PpuOamBug.oam_run n b i (absCore p) := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih => rw [dmg_edge_write_go2, PpuOamBug.oam_run, ih, absCore_oam, at_oam]

/-- The row-0 part of `dmg_edge_write`. -/
def row0 (p : Core) (ai : Nat) : Core :=
  let b := ai &&& 0xF8
  let g0 := glitch (p.oam.get! 0).toUInt16 (p.oam.get! b).toUInt16 (p.oam.get! (ai &&& 0xFE)).toUInt16
  let p := { p with oam := p.oam.set! 0 (g0 &&& 0xFF).toUInt8 }
  let g1 := glitch (p.oam.get! 1).toUInt16 (p.oam.get! (b + 1)).toUInt16
    (p.oam.get! ((ai &&& 0xFE) ||| 1)).toUInt16
  let p := { p with oam := p.oam.set! 1 (g1 &&& 0xFF).toUInt8 }
  dmg_edge_write_go2 b 6 2 p

theorem row0_link (p : Core) (ai : Nat) :
    absCore (row0 p ai) = PpuOamBug.write_row0 (absCore p) ai := by
  let g0 := glitch (p.oam.get! 0).toUInt16 (p.oam.get! (ai &&& 0xF8)).toUInt16
    (p.oam.get! (ai &&& 0xFE)).toUInt16
  let p1 : Core := { p with oam := p.oam.set! 0 (g0 &&& 0xFF).toUInt8 }
  let g1 := glitch (p1.oam.get! 1).toUInt16 (p1.oam.get! ((ai &&& 0xF8) + 1)).toUInt16
    (p1.oam.get! ((ai &&& 0xFE) ||| 1)).toUInt16
  let p2 : Core := { p1 with oam := p1.oam.set! 1 (g1 &&& 0xFF).toUInt8 }
  have m : row0 p ai = dmg_edge_write_go2 (ai &&& 0xF8) 6 2 p2 := rfl
  have h1 : PpuOamBug.set_oam (absCore p) 0 (Nat.land (PpuOamBug.glitch
        (PpuPalette.at (absCore p).oam 0) (PpuPalette.at (absCore p).oam (ai &&& 0xF8))
        (PpuPalette.at (absCore p).oam (ai &&& 0xFE))) 255 % 256) = absCore p1 := by
    rw [at_oam, at_oam, at_oam, ← glitch_byte]
    exact (absCore_oam p 0 _).symm
  have h2 : PpuOamBug.set_oam (absCore p1) 1 (Nat.land (PpuOamBug.glitch
        (PpuPalette.at (absCore p1).oam 1) (PpuPalette.at (absCore p1).oam ((ai &&& 0xF8) + 1))
        (PpuPalette.at (absCore p1).oam ((ai &&& 0xFE) ||| 1))) 255 % 256) = absCore p2 := by
    rw [at_oam, at_oam, at_oam, ← glitch_byte]
    exact (absCore_oam p1 1 _).symm
  rw [m, go2_link]
  show _ = PpuOamBug.oam_run 6 (ai &&& 0xF8) 2
    (PpuOamBug.set_oam (PpuOamBug.set_oam (absCore p) 0 (Nat.land (PpuOamBug.glitch
        (PpuPalette.at (absCore p).oam 0) (PpuPalette.at (absCore p).oam (ai &&& 0xF8))
        (PpuPalette.at (absCore p).oam (ai &&& 0xFE))) 255 % 256)) 1 (Nat.land (PpuOamBug.glitch
        (PpuPalette.at (PpuOamBug.set_oam (absCore p) 0 (Nat.land (PpuOamBug.glitch
          (PpuPalette.at (absCore p).oam 0) (PpuPalette.at (absCore p).oam (ai &&& 0xF8))
          (PpuPalette.at (absCore p).oam (ai &&& 0xFE))) 255 % 256)).oam 1)
        (PpuPalette.at (PpuOamBug.set_oam (absCore p) 0 (Nat.land (PpuOamBug.glitch
          (PpuPalette.at (absCore p).oam 0) (PpuPalette.at (absCore p).oam (ai &&& 0xF8))
          (PpuPalette.at (absCore p).oam (ai &&& 0xFE))) 255 % 256)).oam ((ai &&& 0xF8) + 1))
        (PpuPalette.at (PpuOamBug.set_oam (absCore p) 0 (Nat.land (PpuOamBug.glitch
          (PpuPalette.at (absCore p).oam 0) (PpuPalette.at (absCore p).oam (ai &&& 0xF8))
          (PpuPalette.at (absCore p).oam (ai &&& 0xFE))) 255 % 256)).oam ((ai &&& 0xFE) ||| 1)))
        255 % 256))
  rw [h1, h2]

/-- `dmg_edge_write` below OAM's end: the row 0xA0 glitch, the write, the row 0 glitch. -/
def glitched (p : Core) (ai : Nat) : Core :=
  if p.accessed_oam_row == 0xA0 then dmg_edge_write_go1 ai 8 0 p else p

def finish (r : Core) (ai : Nat) : Core :=
  if r.accessed_oam_row == 0 then row0 r ai else r

def low (p : Core) (ai : Nat) (v : UInt8) : Core :=
  finish { glitched p ai with oam := (glitched p ai).oam.set! ai v } ai

theorem beq_row (p : Core) (c : UInt8) :
    Nat.beq (absCore p).accessed_oam_row c.toNat = (p.accessed_oam_row == c) :=
  (u8_beq p.accessed_oam_row c).symm

theorem low_link (p : Core) (ai : Nat) (v : UInt8) :
    absCore (low p ai v) = PpuOamBug.write_low (absCore p) ai v.toNat := by
  have eq : (match Nat.beq (absCore p).accessed_oam_row 160 with
        | true => PpuOamBug.edge_run 8 ai 0 (absCore p) | false => absCore p)
      = absCore (glitched p ai) := by
    have z : Nat.beq (absCore p).accessed_oam_row 160 = (p.accessed_oam_row == 0xA0) :=
      beq_row p 160
    rw [z]
    unfold glitched
    cases p.accessed_oam_row == 0xA0
    · rfl
    · exact (go1_link ai 8 0 p).symm
  have hr : PpuOamBug.set_oam (absCore (glitched p ai)) ai v.toNat
      = absCore { glitched p ai with oam := (glitched p ai).oam.set! ai v } :=
    (absCore_oam _ ai v).symm
  show _ = (match Nat.beq (PpuOamBug.set_oam (match Nat.beq (absCore p).accessed_oam_row 160 with
      | true => PpuOamBug.edge_run 8 ai 0 (absCore p) | false => absCore p) ai v.toNat).accessed_oam_row 0 with
    | true => PpuOamBug.write_row0 (PpuOamBug.set_oam (match Nat.beq (absCore p).accessed_oam_row 160 with
      | true => PpuOamBug.edge_run 8 ai 0 (absCore p) | false => absCore p) ai v.toNat) ai
    | false => PpuOamBug.set_oam (match Nat.beq (absCore p).accessed_oam_row 160 with
      | true => PpuOamBug.edge_run 8 ai 0 (absCore p) | false => absCore p) ai v.toNat)
  rw [eq, hr]
  unfold low
  generalize { glitched p ai with oam := (glitched p ai).oam.set! ai v } = r
  have z : Nat.beq (absCore r).accessed_oam_row 0 = (r.accessed_oam_row == 0) := beq_row r 0
  unfold finish
  rw [z]
  cases r.accessed_oam_row == 0
  · rfl
  · exact row0_link r ai

theorem dmg_edge_write_link (p : Core) (a v : UInt8) :
    absCore (dmg_edge_write p a v) = PpuOamBug.dmg_edge_write (absCore p) a.toNat v.toNat := by
  have m : dmg_edge_write p a v
      = if a.toNat < 0xA0 then low p a.toNat v
        else if p.accessed_oam_row == 0 then { p with oam := p.oam.set! (a.toNat &&& 7) v }
        else p := rfl
  rw [m]
  show _ = (match Nat.blt a.toNat 160 with
    | true => PpuOamBug.write_low (absCore p) a.toNat v.toNat
    | false => match Nat.beq (absCore p).accessed_oam_row 0 with
      | true => PpuOamBug.set_oam (absCore p) (Nat.land a.toNat 7) v.toNat
      | false => absCore p)
  by_cases h : a.toNat < 0xA0
  · rw [if_pos h, blt_t h]; exact low_link p _ v
  · have z : Nat.beq (absCore p).accessed_oam_row 0 = (p.accessed_oam_row == 0) := beq_row p 0
    rw [if_neg h, blt_f h]
    dsimp only
    rw [z]
    cases p.accessed_oam_row == 0
    · rfl
    · exact absCore_oam p _ _

/-! ## `trigger` -/

/-- `trigger`, given the links of the two LCD questions it asks (`Lcd.oam_writable` at the state
with the scanned row recorded, `Lcd.oam_readable` at the state that leaves). -/
theorem trigger_link (p : Core) (addr : UInt16) (kind : UInt8) (q : Core)
    (hq : q = { p with accessed_oam_row := accessed_row p })
    (hw : (absCore (Lcd.oam_writable q q.cc).1, (Lcd.oam_writable q q.cc).2)
      = PpuLcd.oam_writable (absCore q) q.cc.toNat)
    (hr : (absCore (Lcd.oam_readable (Lcd.oam_writable q q.cc).1 q.cc).1,
        (Lcd.oam_readable (Lcd.oam_writable q q.cc).1 q.cc).2)
      = PpuLcd.oam_readable (absCore (Lcd.oam_writable q q.cc).1) q.cc.toNat) :
    absCore (trigger p addr kind) = PpuOamBug.trigger (absCore p) addr.toNat kind.toNat := by
  have eq : { absCore p with accessed_oam_row := PpuOamBug.accessed_row (absCore p) } = absCore q := by
    rw [← accessed_row_link, hq]; rfl
  have c1 : decide (addr < 0xFE00) = Nat.blt addr.toNat 65024 := by
    by_cases h : addr.toNat < 65024
    · rw [blt_t h]; exact decide_eq_true (UInt16.lt_iff_toNat_lt.mpr h)
    · rw [blt_f h]; exact decide_eq_false (fun c => h (UInt16.lt_iff_toNat_lt.mp c))
  have c2 : decide (addr > 0xFEFF) = Nat.blt 65279 addr.toNat := by
    by_cases h : 65279 < addr.toNat
    · rw [blt_t h]; exact decide_eq_true (UInt16.lt_iff_toNat_lt.mpr h)
    · rw [blt_f h]; exact decide_eq_false (fun c => h (UInt16.lt_iff_toNat_lt.mp c))
  have m : trigger p addr kind =
      if (p.cgb || decide (addr < 0xFE00) || decide (addr > 0xFEFF)) = true then p
      else
        let w := Lcd.oam_writable q q.cc
        let r := Lcd.oam_readable w.1 q.cc
        if (kind == 0) = true then
          if (!w.2) = true then read_corruption r.1
          else if (!r.1.oam_dma && !r.2) = true then edge_read r.1 addr else r.1
        else if (kind == 1 && !!w.2) = true then r.1 else write_corruption r.1 := by
    subst hq; rfl
  have s : PpuOamBug.trigger (absCore p) addr.toNat kind.toNat
      = bif p.cgb || Nat.blt addr.toNat 65024 || Nat.blt 65279 addr.toNat then absCore p
        else PpuOamBug.trigger_at
          { absCore p with accessed_oam_row := PpuOamBug.accessed_row (absCore p) }
          addr.toNat kind.toNat := by
    show (match p.cgb || Nat.blt addr.toNat 65024 || Nat.blt 65279 addr.toNat with
      | true => absCore p
      | false => _) = _
    cases p.cgb || Nat.blt addr.toNat 65024 || Nat.blt 65279 addr.toNat <;> rfl
  rw [m, s, eq, c1, c2]
  cases p.cgb || Nat.blt addr.toNat 65024 || Nat.blt 65279 addr.toNat
  case true => rfl
  have e1 : (absCore q).cc = q.cc.toNat := rfl
  have k0 : Nat.beq kind.toNat 0 = (kind == 0) := (u8_beq kind 0).symm
  have k1 : Nat.beq kind.toNat 1 = (kind == 1) := (u8_beq kind 1).symm
  show absCore (let w := Lcd.oam_writable q q.cc
      let r := Lcd.oam_readable w.1 q.cc
      if (kind == 0) = true then
        if (!w.2) = true then read_corruption r.1
        else if (!r.1.oam_dma && !r.2) = true then edge_read r.1 addr else r.1
      else if (kind == 1 && !!w.2) = true then r.1 else write_corruption r.1)
    = PpuOamBug.trigger_at (absCore q) addr.toNat kind.toNat
  unfold PpuOamBug.trigger_at
  try dsimp only
  rw [e1, ← hw]
  dsimp only
  rw [← hr]
  dsimp only
  rw [k0, k1, Bool.not_not]
  generalize Lcd.oam_writable q q.cc = w
  generalize Lcd.oam_readable w.1 q.cc = r
  have d : (absCore r.1).oam_dma = r.1.oam_dma := rfl
  rw [d]
  cases kind == 0
  · dsimp only
    cases h : (kind == 1 && w.2)
    · exact write_corruption_link r.1
    · rfl
  · cases w.2
    · exact read_corruption_link r.1
    · cases h : (!r.1.oam_dma && !r.2)
      · simp only [h, Bool.not_true, Bool.false_eq_true, if_true, if_false]
      · simp only [h, Bool.not_true, Bool.false_eq_true, if_true, if_false]
        exact edge_read_link r.1 addr

end Ratboy.Ppu.LinkOamBug
