/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Ppu.LinkRender
import RatboyModel.Ppu.Render
import RatboyModel.Ppu.Link
import RatboyModel.Ppu.LinkCore
import RatboyModel.Ppu.LinkPalette
import RatboyModel.Spec.PpuRender
/-! The formal link of the loops of `crates/ppu/src/render.rt`: the model of `Ppu/Render.lean` and
`Ppu/RenderBase.lean` is equal to the exported `specs/PpuRender.antt`. -/

namespace Ratboy.Ppu.LinkRenderLoops

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.LinkCore Ratboy.Ppu.LinkPalette
open RatboyModel.Spec
open RatboyModel.Prelude
open Ratboy.Ppu.Render (WIN_DRAW_START WIN_DRAW_STARTED MAX_M3START_CYCLES XPOS_END)

set_option autoImplicit false

/-! ## Integers, booleans -/

/-- `Int64.toInt_lt` and `Int32.toInt_lt` without `Classical.choice`. -/
theorem loops_i64_lt (x : Int64) : x.toInt < 9223372036854775808 := by
  have t : x.toInt = x.toBitVec.toInt := rfl
  have := x.toBitVec.isLt
  rw [t, BitVec.toInt_eq_toNat_cond]
  split <;> omega

/-- `Int32.toInt_lt` without `Classical.choice`. -/
theorem loops_i32_lt (x : Int32) : x.toInt < 2147483648 := by
  have t : x.toInt = x.toBitVec.toInt := rfl
  have := x.toBitVec.isLt
  rw [t, BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem loops_bit_ne32 (x m : UInt32) : (x &&& m != 0) = !(Nat.beq (Nat.land x.toNat m.toNat) 0) := by
  unfold bne; rw [Ratboy.beq32, UInt32.toNat_and]; rfl

theorem loops_i32_sub (a b : Int32) (h1 : -2147483648 ≤ a.toInt - b.toInt)
    (h2 : a.toInt - b.toInt < 2147483648) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int32.toInt_sub, Int.bmod_def]; split <;> omega

theorem loops_i32_add (a b : Int32) (h1 : -2147483648 ≤ a.toInt + b.toInt)
    (h2 : a.toInt + b.toInt < 2147483648) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int32.toInt_add, Int.bmod_def]; split <;> omega

theorem loops_i32_nat (n : Nat) (h : n < 2147483648) : n.toInt32.toInt = (n : Int) := by
  show (Int32.ofNat n).toInt = _
  rw [show Int32.ofNat n = Int32.ofInt (n : Int) from rfl, Int32.toInt_ofInt, Int.bmod_def]
  simp only [show Int32.size = 4294967296 from rfl]
  split <;> omega

theorem loops_i32_byte (x : UInt8) : x.toNat.toInt32.toInt = (x.toNat : Int) :=
  loops_i32_nat _ (by have := x.toNat_lt; omega)

/-! ## Leaves used by the loops -/

/-! ## `shift_sprites` -/

theorem loops_shift_step (xpos : Int32) (hx : -2147483640 ≤ xpos.toInt) (s : UInt8) :
    decide (s.toNat.toInt32 > xpos - 8) = intLtb (intSub xpos.toInt (Int.ofNat 8)) (Int.ofNat s.toNat) := by
  have h8 : (8 : Int32).toInt = 8 := rfl
  have := loops_i32_lt xpos
  rw [Ratboy.intLtb_eq, Ratboy.intSub_eq]
  apply decide_eq_decide.mpr
  show xpos - 8 < s.toNat.toInt32 ↔ xpos.toInt - 8 < (s.toNat : Int)
  rw [Int32.lt_iff_toInt_lt, loops_i32_byte, loops_i32_sub _ _ (by omega) (by omega), h8]

theorem loops_shift_loop (xpos : Int32) (hx : -2147483640 ≤ xpos.toInt) :
    ∀ (k fuel : Nat) (i : Int32) (p : Core), i.toInt = (k : Int) - 1 → k ≤ fuel →
      absCore (Render.shift_loop xpos fuel i p) = PpuRender.shift_down k (absCore p) xpos.toInt
  | 0, fuel, i, p, hi, _ => by
    have h0 : ¬ (i ≥ 0) := by
      show ¬ ((0 : Int32) ≤ i)
      rw [Int32.le_iff_toInt_le]
      show ¬ ((0 : Int) ≤ i.toInt)
      omega
    cases fuel with
    | zero => rfl
    | succ f =>
      rw [Render.shift_loop, decide_eq_false h0]
      rfl
  | k + 1, 0, _, _, _, h => absurd h (Nat.not_succ_le_zero k)
  | k + 1, f + 1, i, p, hi, hf => by
    have hik : i.toInt = (k : Int) := by omega
    have hk : i.toInt.toNat = k := by omega
    have h0 : i ≥ 0 := by
      show (0 : Int32) ≤ i
      rw [Int32.le_iff_toInt_le]
      show (0 : Int) ≤ i.toInt
      omega
    have h1 : (1 : Int32).toInt = 1 := rfl
    have := loops_i32_lt i
    have hi' : (i - 1).toInt = (k : Int) - 1 := by
      rw [loops_i32_sub _ _ (by omega) (by omega)]; omega
    have hat : PpuPalette.at (absCore p).sp_x k = (p.sp_x.get! k).toNat := at_bytes p.sp_x k
    have hw : PpuPalette.at (absCore p).sp_word k = p.sp_word[k]!.toNat :=
      at_map UInt32.toNat rfl p.sp_word k
    have hc := loops_shift_step xpos hx (p.sp_x.get! k)
    rw [Render.shift_loop, PpuRender.shift_down, decide_eq_true h0, hk, Bool.true_and, hat, ← hc]
    by_cases c : (p.sp_x.get! k).toNat.toInt32 > xpos - 8
    · simp only [c, decide_true, if_true]
      rw [loops_shift_loop xpos hx k f (i - 1) _ hi' (by omega)]
      congr 1
      have e : (p.sp_word[k]! >>> 2).toNat = p.sp_word[k]!.toNat / 4 := by
        rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
      rw [hw, ← e]
      have r : ∀ w, absCore { p with sp_word := w }
          = { absCore p with sp_word := w.toList.map UInt32.toNat } := fun _ => rfl
      rw [r, map_set!]
      rfl
    · simp only [c, decide_false, Bool.false_eq_true, if_false]

theorem loops_nat_of_succ (i : Int) : PpuRender.nat_of (intAdd i (Int.ofNat 1)) = (i + 1).toNat := by
  rw [Ratboy.intAdd_eq]
  show PpuRender.nat_of (i + 1) = _
  cases i + 1 <;> rfl

/-- Hypothesis: `xpos - 8` does not underflow `Int32`. -/
theorem shift_sprites_link (p : Core) (first xpos : Int32) (hx : -2147483640 ≤ xpos.toInt) :
    absCore (Render.shift_sprites p first xpos)
      = PpuRender.shift_sprites (absCore p) first.toInt xpos.toInt := by
  unfold Render.shift_sprites
  simp only [PpuRender.shift_sprites]
  rw [loops_nat_of_succ]
  by_cases h : -1 ≤ first.toInt
  · exact loops_shift_loop xpos hx _ _ first p (by omega) (by omega)
  · have e : (first.toInt + 1).toNat = 0 := by omega
    have e' : first.toInt.toNat = 0 := by omega
    have h0 : ¬ (first ≥ 0) := by
      show ¬ ((0 : Int32) ≤ first)
      rw [Int32.le_iff_toInt_le]
      show ¬ ((0 : Int) ≤ first.toInt)
      omega
    rw [e, e', Render.shift_loop, decide_eq_false h0]
    rfl

/-! ## `mix_sprites` -/

/-- The model's loop result as the specification's. -/
def loops_mixAbs (r : Core × UInt32 × UInt8 × UInt32) : PpuState.PpuCore × (Nat × (Nat × Nat)) :=
  (absCore r.1, (r.2.1.toNat, (r.2.2.1.toNat, r.2.2.2.toNat)))

theorem loops_mix_loop (xpos : Int32) (hx : -2147483640 ≤ xpos.toInt) :
    ∀ (k fuel : Nat) (i : Int32) (p : Core) (sd : UInt32) (a : UInt8) (mi : UInt32),
      i.toInt = (k : Int) - 1 → k ≤ fuel →
      loops_mixAbs (Render.mix_loop xpos fuel i p sd a mi)
        = PpuRender.mix_down k (absCore p) xpos.toInt sd.toNat a.toNat mi.toNat
  | 0, fuel, i, p, sd, a, mi, hi, _ => by
    have h0 : ¬ (i ≥ 0) := by
      show ¬ ((0 : Int32) ≤ i)
      rw [Int32.le_iff_toInt_le]
      show ¬ ((0 : Int) ≤ i.toInt)
      omega
    cases fuel with
    | zero => rfl
    | succ f =>
      rw [Render.mix_loop, decide_eq_false h0]
      rfl
  | k + 1, 0, _, _, _, _, _, _, h => absurd h (Nat.not_succ_le_zero k)
  | k + 1, f + 1, i, p, sd, a, mi, hi, hf => by
    have hik : i.toInt = (k : Int) := by omega
    have hk : i.toInt.toNat = k := by omega
    have h0 : i ≥ 0 := by
      show (0 : Int32) ≤ i
      rw [Int32.le_iff_toInt_le]
      show (0 : Int) ≤ i.toInt
      omega
    have h1 : (1 : Int32).toInt = 1 := rfl
    have := loops_i32_lt i
    have hi' : (i - 1).toInt = (k : Int) - 1 := by
      rw [loops_i32_sub _ _ (by omega) (by omega)]; omega
    have hat : PpuPalette.at (absCore p).sp_x k = (p.sp_x.get! k).toNat := at_bytes p.sp_x k
    have hw : PpuPalette.at (absCore p).sp_word k = p.sp_word[k]!.toNat :=
      at_map UInt32.toNat rfl p.sp_word k
    have hop : PpuPalette.at (absCore p).sp_oampos k = (p.sp_oampos.get! k).toNat :=
      at_bytes p.sp_oampos k
    have hsa : PpuPalette.at (absCore p).sp_attrib k = (p.sp_attrib.get! k).toNat :=
      at_bytes p.sp_attrib k
    have hc := loops_shift_step xpos hx (p.sp_x.get! k)
    rw [Render.mix_loop, PpuRender.mix_down, decide_eq_true h0, hk, Bool.true_and, hat, ← hc]
    by_cases c : (p.sp_x.get! k).toNat.toInt32 > xpos - 8
    · simp only [c, decide_true, if_true]
      have ed : (p.sp_word[k]! &&& 3).toNat = Nat.land p.sp_word[k]!.toNat 3 := by
        rw [UInt32.toNat_and]; rfl
      have edne : (p.sp_word[k]! &&& 3 != 0) = !(Nat.beq (Nat.land p.sp_word[k]!.toNat 3) 0) :=
        loops_bit_ne32 _ 3
      have elt : decide ((p.sp_oampos.get! k).toUInt32 < mi)
          = Nat.blt (p.sp_oampos.get! k).toNat mi.toNat := by
        rw [Ratboy.blt_dec]
        apply decide_eq_decide.mpr
        rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]
      have ecgb : (absCore p).cgb = p.cgb := rfl
      have ew : (p.sp_word[k]! >>> 2).toNat = p.sp_word[k]!.toNat / 4 := by
        rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
      have eq : ∀ q : Core, q = { p with sp_word := p.sp_word.set! k (p.sp_word[k]! >>> 2) } →
          absCore q = { absCore p with
            sp_word := List.set (absCore p).sp_word k (PpuPalette.at (absCore p).sp_word k / 4) } := by
        intro q hq
        subst hq
        rw [hw, ← ew]
        have r : ∀ w, absCore { p with sp_word := w }
            = { absCore p with sp_word := w.toList.map UInt32.toNat } := fun _ => rfl
        rw [r, map_set!]
        rfl
      rw [loops_mix_loop xpos hx k f (i - 1) _ _ _ _ hi' (by omega), eq _ rfl]
      rw [hw, hop, hsa, ecgb]
      -- the `take` flag
      have et : (if p.cgb = true then
            (p.sp_word[k]! &&& 3 != 0) && decide ((p.sp_oampos.get! k).toUInt32 < mi)
          else (p.sp_word[k]! &&& 3 != 0))
          = (match p.cgb with
             | true => (!(Nat.beq (Nat.land p.sp_word[k]!.toNat 3) 0))
                 && Nat.blt (p.sp_oampos.get! k).toNat mi.toNat
             | false => !(Nat.beq (Nat.land p.sp_word[k]!.toNat 3) 0)) := by
        rw [edne, elt]; cases p.cgb <;> rfl
      cases hg : p.cgb <;>
        simp only [Bool.false_eq_true, if_false, if_true, edne, elt, ed, UInt8.toNat_toUInt32] <;>
        generalize Nat.beq (Nat.land p.sp_word[k]!.toNat 3) 0 = z <;>
        generalize Nat.blt (p.sp_oampos.get! k).toNat mi.toNat = w <;>
        cases z <;> cases w <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_and, Bool.and_false, Bool.and_true,
          Bool.true_and, Bool.false_eq_true, if_true, if_false, ed, UInt8.toNat_toUInt32] <;>
        first
          | rfl
          | (congr 1; rw [← hg]; rfl)
    · simp only [c, decide_false, Bool.false_eq_true, if_false]
      rfl

/-- The loop of `mix_sprites` from `first` with the initial accumulators. -/
theorem loops_mix_start (p : Core) (first xpos : Int32) (hx : -2147483640 ≤ xpos.toInt) :
    loops_mixAbs (Render.mix_loop xpos (first.toInt.toNat + 1) first p 0 0 0xFF)
      = PpuRender.mix_down (PpuRender.nat_of (intAdd first.toInt (Int.ofNat 1))) (absCore p)
          xpos.toInt 0 0 255 := by
  rw [loops_nat_of_succ]
  by_cases h : -1 ≤ first.toInt
  · exact loops_mix_loop xpos hx _ _ first p 0 0 0xFF (by omega) (by omega)
  · have e : (first.toInt + 1).toNat = 0 := by omega
    have e' : first.toInt.toNat = 0 := by omega
    have h0 : ¬ (first ≥ 0) := by
      show ¬ ((0 : Int32) ≤ first)
      rw [Int32.le_iff_toInt_le]
      show ¬ ((0 : Int) ≤ first.toInt)
      omega
    rw [e, e', Render.mix_loop, decide_eq_false h0]
    rfl

/-- Hypothesis: `xpos - 8` does not underflow `Int32`. State and returned pixel. -/
theorem mix_sprites_link (p : Core) (first xpos : Int32) (twdata : UInt32) (bg : UInt16)
    (hx : -2147483640 ≤ xpos.toInt) :
    absCore (Render.mix_sprites p first xpos twdata bg).1
        = PpuRender.mix_sprites (absCore p) first.toInt xpos.toInt twdata.toNat bg.toNat ∧
    (Render.mix_sprites p first xpos twdata bg).2.toNat
        = PpuRender.mix_sprites_result (absCore p) first.toInt xpos.toInt twdata.toNat bg.toNat := by
  have h := loops_mix_start p first xpos hx
  unfold Render.mix_sprites
  simp only [PpuRender.mix_sprites, PpuRender.mix_sprites_result]
  rw [← h]
  generalize Render.mix_loop xpos (first.toInt.toNat + 1) first p 0 0 0xFF = r
  obtain ⟨q, sd, a, mi⟩ := r
  dsimp only [loops_mixAbs]
  have esd : (sd == 0) = Nat.beq sd.toNat 0 := Ratboy.beq32 sd 0
  have etw : (twdata == 0) = Nat.beq twdata.toNat 0 := Ratboy.beq32 twdata 0
  have elc : (q.lcdc &&& 1 == 0) = Nat.beq (Nat.land (absCore q).lcdc 1) 0 := Ratboy.zero8 q.lcdc 1
  have eor : ((a ||| q.attrib) &&& 0x80 != 0)
      = !(Nat.beq (Nat.land (Nat.lor a.toNat (absCore q).attrib) 128) 0) := bit_or_ne a q.attrib 0x80
  have e80 : (a &&& 0x80 == 0) = Nat.beq (Nat.land a.toNat 128) 0 := Ratboy.zero8 a 0x80
  have e10 : (a &&& 0x10 != 0) = !(Nat.beq (Nat.land a.toNat 16) 0) := Ratboy.some8 a 0x10
  have ecgb : (absCore q).cgb = q.cgb := rfl
  have esp : ∀ n, PpuPalette.at (absCore q).sp_palette n = q.sp_palette[n]!.toNat :=
    fun n => at_u16 q.sp_palette n
  have ecol : PpuPalette.cgb_sp_color (absCore q) a.toNat sd.toNat
      = (Palette.cgb_sp_color q a sd).toNat := (cgb_sp_color_link q a sd).symm
  rw [Ratboy.Ppu.LinkRender.obj_en_link, esd, etw, elc, eor, e80, e10, ecgb, ecol]
  cases (Nat.beq sd.toNat 0 || !PpuRender.obj_en (absCore q))
  · simp only [Bool.false_eq_true, if_false]
    cases q.cgb
    · simp only [Bool.false_eq_true, if_false]
      cases (Nat.beq (Nat.land a.toNat 128) 0 || Nat.beq twdata.toNat 0)
      · exact ⟨rfl, rfl⟩
      · refine ⟨rfl, ?_⟩
        simp only [if_true]
        rw [esp]
        cases Nat.beq (Nat.land a.toNat 16) 0 <;> rfl
    · simp only [if_true]
      cases (!!Nat.beq (Nat.land (Nat.lor a.toNat (absCore q).attrib) 128) 0
          || Nat.beq twdata.toNat 0 || Nat.beq (Nat.land (absCore q).lcdc 1) 0)
      · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-! ## `skip_pixels` -/

theorem loops_skip_loop (x0 : Int32) (n : UInt32) (hx0 : 0 ≤ x0.toInt) (hx1 : x0.toInt < 256) :
    ∀ (k fuel : Nat) (i mx : Int32) (p : Core), i.toInt = (k : Int) - 1 → k ≤ fuel →
      0 ≤ mx.toInt → mx.toInt ≤ 1000 →
      absCore (Render.skip_loop x0 n fuel i mx p)
        = PpuRender.skip_down k (absCore p) x0.toInt n.toNat mx.toInt
  | 0, fuel, i, mx, p, hi, _, _, _ => by
    have h0 : ¬ (i ≥ 0) := by
      show ¬ ((0 : Int32) ≤ i)
      rw [Int32.le_iff_toInt_le]
      show ¬ ((0 : Int) ≤ i.toInt)
      omega
    cases fuel with
    | zero => rfl
    | succ f =>
      rw [Render.skip_loop, if_neg h0]
      rfl
  | k + 1, 0, _, _, _, _, h, _, _ => absurd h (Nat.not_succ_le_zero k)
  | k + 1, f + 1, i, mx, p, hi, hf, hm0, hm1 => by
    have hik : i.toInt = (k : Int) := by omega
    have hk : i.toInt.toNat = k := by omega
    have h0 : i ≥ 0 := by
      show (0 : Int32) ≤ i
      rw [Int32.le_iff_toInt_le]
      show (0 : Int) ≤ i.toInt
      omega
    have h1 : (1 : Int32).toInt = 1 := rfl
    have h8 : (8 : Int32).toInt = 8 := rfl
    have := loops_i32_lt i
    have hi' : (i - 1).toInt = (k : Int) - 1 := by
      rw [loops_i32_sub _ _ (by omega) (by omega)]; omega
    have hat : PpuPalette.at (absCore p).sp_x k = (p.sp_x.get! k).toNat := at_bytes p.sp_x k
    have hw : PpuPalette.at (absCore p).sp_word k = p.sp_word[k]!.toNat :=
      at_map UInt32.toNat rfl p.sp_word k
    have hsx := (p.sp_x.get! k).toNat_lt
    have hsxi : (p.sp_x.get! k).toNat.toInt32.toInt = ((p.sp_x.get! k).toNat : Int) :=
      loops_i32_byte _
    rw [Render.skip_loop, if_pos h0, PpuRender.skip_down]
    simp only [hk, hat, Ratboy.intLtb_eq, Ratboy.intAdd_eq, Ratboy.intSub_eq, Ratboy.intLeb_eq]
    -- the running minimum
    generalize hm : (if (p.sp_x.get! k).toNat.toInt32 < mx then (p.sp_x.get! k).toNat.toInt32
      else mx) = mn
    have hmn : (match decide ((Int.ofNat (p.sp_x.get! k).toNat) < mx.toInt) with
        | true => Int.ofNat (p.sp_x.get! k).toNat
        | false => mx.toInt) = mn.toInt := by
      rw [← hm]
      by_cases c : (p.sp_x.get! k).toNat.toInt32 < mx
      · have c' : (Int.ofNat (p.sp_x.get! k).toNat) < mx.toInt := by
          rw [Int32.lt_iff_toInt_lt, hsxi] at c; exact c
        rw [if_pos c, decide_eq_true c', hsxi]; rfl
      · have c' : ¬ (Int.ofNat (p.sp_x.get! k).toNat) < mx.toInt := by
          rw [Int32.lt_iff_toInt_lt, hsxi] at c; exact c
        rw [if_neg c, decide_eq_false c']
    have hmn0 : 0 ≤ mn.toInt ∧ mn.toInt ≤ 1000 := by
      rw [← hmn]
      by_cases c : (Int.ofNat (p.sp_x.get! k).toNat) < mx.toInt
      · rw [decide_eq_true c]
        show 0 ≤ ((p.sp_x.get! k).toNat : Int) ∧ ((p.sp_x.get! k).toNat : Int) ≤ 1000
        exact ⟨by omega, by omega⟩
      · rw [decide_eq_false c]; exact ⟨hm0, hm1⟩
    generalize hd : decide ((Int.ofNat (p.sp_x.get! k).toNat) < mx.toInt) = d at hmn ⊢
    cases d <;> dsimp only at hmn ⊢ <;> rw [hmn]
    all_goals
      have hadd : (mn + 8).toInt = mn.toInt + 8 := by
        rw [loops_i32_add _ _ (by omega) (by omega), h8]
      have hcnt : (mn + 8 - x0).toInt = mn.toInt + 8 - x0.toInt := by
        rw [loops_i32_sub _ _ (by omega) (by omega), hadd]
      have hsum : mn.toInt + Int.ofNat 8 - x0.toInt = (mn + 8 - x0).toInt := by
        rw [hcnt]; rfl
      rw [hsum]
      have hcb : (mn + 8 - x0).toInt ≤ 1008 := by omega
      generalize mn + 8 - x0 = count at hcb ⊢
      have hle : (count ≤ 0) ↔ count.toInt ≤ Int.ofNat 0 := Int32.le_iff_toInt_le
      by_cases c : count ≤ 0
      · rw [if_pos c, decide_eq_true (hle.mp c)]
      · have c' : ¬ count.toInt ≤ Int.ofNat 0 := fun h => c (hle.mpr h)
        have cpos : 0 < count.toInt := Int.not_le.mp c'
        rw [if_neg c, decide_eq_false c']
        dsimp only
        have hcu : count.toUInt32.toNat = count.toInt.toNat := by
          have e : count.toUInt32.toNat = count.toBitVec.toNat := rfl
          have t : count.toInt = count.toBitVec.toInt := rfl
          rw [t, BitVec.toInt_eq_toNat_cond] at cpos ⊢
          have := count.toBitVec.isLt
          rw [e]
          split at cpos <;> split <;> omega
        have hnat : PpuRender.nat_of count.toInt = count.toInt.toNat := by
          cases count.toInt <;> rfl
        rw [hnat, ← hcu]
        have hcn : count.toUInt32.toNat ≤ 1008 := by omega
        -- the number of pixels shifted out
        generalize hc : (if count.toUInt32 > n then n else count.toUInt32) = cc
        have hcc : (match Nat.blt n.toNat count.toUInt32.toNat with
            | true => n.toNat | false => count.toUInt32.toNat) = cc.toNat := by
          rw [← hc, Ratboy.blt_dec]
          by_cases d : count.toUInt32 > n
          · have d' : n.toNat < count.toUInt32.toNat := UInt32.lt_iff_toNat_lt.mp d
            rw [if_pos d, decide_eq_true d']
          · have d' : ¬ n.toNat < count.toUInt32.toNat := fun h => d (UInt32.lt_iff_toNat_lt.mpr h)
            rw [if_neg d, decide_eq_false d']
        have hccle : cc.toNat ≤ 1008 := by
          rw [← hc]
          by_cases d : count.toUInt32 > n
          · rw [if_pos d]
            have d' : n.toNat < count.toUInt32.toNat := UInt32.lt_iff_toNat_lt.mp d
            omega
          · rw [if_neg d]; exact hcn
        generalize hd2 : Nat.blt n.toNat count.toUInt32.toNat = d2 at hcc ⊢
        cases d2 <;> dsimp only at hcc ⊢ <;> rw [hcc]
        all_goals
          have h2c : (2 * cc).toNat = 2 * cc.toNat := by
            rw [UInt32.toNat_mul]
            show (2 * cc.toNat) % 4294967296 = _
            omega
          have hword : (if 2 * cc ≥ 32 then 0 else p.sp_word[k]! >>> (2 * cc) : UInt32).toNat
              = (match Nat.ble 32 (2 * cc.toNat) with
                 | true => 0
                 | false => PpuPalette.at (absCore p).sp_word k / 2 ^ (2 * cc.toNat)) := by
            rw [Ratboy.ble_dec, hw]
            have g : (2 * cc ≥ 32) ↔ 32 ≤ 2 * cc.toNat := by
              show (32 : UInt32) ≤ 2 * cc ↔ _
              rw [UInt32.le_iff_toNat_le, h2c]; rfl
            by_cases d : 2 * cc ≥ 32
            · rw [if_pos d, decide_eq_true (g.mp d)]; rfl
            · have d' : ¬ 32 ≤ 2 * cc.toNat := fun h => d (g.mpr h)
              rw [if_neg d, decide_eq_false d', UInt32.toNat_shiftRight, h2c,
                Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
          rw [loops_skip_loop x0 n hx0 hx1 k f (i - 1) mn _ hi' (by omega) hmn0.1 hmn0.2]
          congr 1
          have r : ∀ w, absCore { p with sp_word := w }
              = { absCore p with sp_word := w.toList.map UInt32.toNat } := fun _ => rfl
          rw [r, map_set!]
          exact congrArg
            (fun w => { absCore p with sp_word := List.set (absCore p).sp_word k w }) hword

theorem loops_skip_loop_xpos (x0 : Int32) (n : UInt32) :
    ∀ (fuel : Nat) (i mx : Int32) (p : Core),
      (Render.skip_loop x0 n fuel i mx p).xpos = p.xpos ∧
      (Render.skip_loop x0 n fuel i mx p).tileword = p.tileword
  | 0, _, _, _ => ⟨rfl, rfl⟩
  | f + 1, i, mx, p => by
    rw [Render.skip_loop]
    by_cases h : i ≥ 0
    · rw [if_pos h]
      dsimp only
      generalize (if (p.sp_x.get! i.toInt.toNat).toNat.toInt32 < mx then
        (p.sp_x.get! i.toInt.toNat).toNat.toInt32 else mx) = mn
      by_cases c : mn + 8 - x0 ≤ 0
      · rw [if_pos c]; exact ⟨rfl, rfl⟩
      · rw [if_neg c]
        exact loops_skip_loop_xpos x0 n f _ _ _
    · rw [if_neg h]; exact ⟨rfl, rfl⟩

/-- Hypotheses: `2 * n` does not wrap `u32`; the new `xpos` fits a byte. -/
theorem skip_pixels_link (p : Core) (n : UInt32) (hn : n.toNat < 2147483648)
    (hx : p.xpos.toNat + n.toNat % 256 < 256) :
    absCore (Render.skip_pixels p n) = PpuRender.skip_pixels (absCore p) n.toNat := by
  have hns := p.next_sprite.toNat_lt
  have h1 : (1 : Int32).toInt = 1 := rfl
  have h1000 : (1000 : Int32).toInt = 1000 := rfl
  have hi : (p.next_sprite.toNat.toInt32 - 1).toInt = (p.next_sprite.toNat : Int) - 1 := by
    have e := loops_i32_byte p.next_sprite
    rw [loops_i32_sub _ _ (by omega) (by omega), e, h1]
  have hxp := p.xpos.toNat_lt
  have l := loops_skip_loop p.xpos.toNat.toInt32 n (by rw [loops_i32_byte]; omega)
    (by rw [loops_i32_byte]; omega) p.next_sprite.toNat (p.next_sprite.toNat + 1)
    (p.next_sprite.toNat.toInt32 - 1) 1000 p hi (by omega) (by rw [h1000]; omega) (by omega)
  rw [loops_i32_byte, h1000] at l
  have k := loops_skip_loop_xpos p.xpos.toNat.toInt32 n (p.next_sprite.toNat + 1)
    (p.next_sprite.toNat.toInt32 - 1) 1000 p
  have e : PpuRender.skip_pixels (absCore p) n.toNat =
      (let q := PpuRender.skip_down p.next_sprite.toNat (absCore p) (Int.ofNat p.xpos.toNat) n.toNat
        (Int.ofNat 1000)
       { q with xpos := (q.xpos + n.toNat % 256) % 256,
                tileword := (match Nat.ble 32 (2 * n.toNat) with
                  | true => 0 | false => q.tileword / 2 ^ (2 * n.toNat)) }) := rfl
  have l' : absCore (Render.skip_loop p.xpos.toNat.toInt32 n (p.next_sprite.toNat + 1)
      (p.next_sprite.toNat.toInt32 - 1) 1000 p)
      = PpuRender.skip_down p.next_sprite.toNat (absCore p) (Int.ofNat p.xpos.toNat) n.toNat
        (Int.ofNat 1000) := l
  rw [e, ← l']
  unfold Render.skip_pixels
  dsimp only
  generalize Render.skip_loop p.xpos.toNat.toInt32 n (p.next_sprite.toNat + 1)
      (p.next_sprite.toNat.toInt32 - 1) 1000 p = q at k ⊢
  have ex : (q.xpos + n.toUInt8).toNat = (q.xpos.toNat + n.toNat % 256) % 256 := by
    rw [UInt8.toNat_add, UInt32.toNat_toUInt8]
  have h2n : (2 * n).toNat = 2 * n.toNat := by
    rw [UInt32.toNat_mul]
    show (2 * n.toNat) % 4294967296 = _
    omega
  have et : (if 2 * n ≥ 32 then 0 else q.tileword >>> (2 * n) : UInt32).toNat
      = (match Nat.ble 32 (2 * n.toNat) with
         | true => 0 | false => q.tileword.toNat / 2 ^ (2 * n.toNat)) := by
    rw [Ratboy.ble_dec]
    have g : (2 * n ≥ 32) ↔ 32 ≤ 2 * n.toNat := by
      show (32 : UInt32) ≤ 2 * n ↔ _
      rw [UInt32.le_iff_toNat_le, h2n]; rfl
    by_cases d : 2 * n ≥ 32
    · rw [if_pos d, decide_eq_true (g.mp d)]; rfl
    · have d' : ¬ 32 ≤ 2 * n.toNat := fun h => d (g.mpr h)
      rw [if_neg d, decide_eq_false d', UInt32.toNat_shiftRight, h2n,
        Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow]
  have r : ∀ (a : UInt8) (b : UInt32), absCore { q with xpos := a, tileword := b }
      = { absCore q with xpos := a.toNat, tileword := b.toNat } := fun _ _ => rfl
  rw [r, ex, et]
  rfl

/-! ## The sprite skip loop -/

theorem loops_u8_succ (x : UInt8) (h : x.toNat < 255) : (x + 1).toNat = x.toNat + 1 := by
  rw [UInt8.toNat_add]
  show (x.toNat + 1) % 256 = _
  omega

/-- Hypothesis: `next_sprite` stays a byte over the `k` turns. -/
theorem skip_sprites_at_x_link : ∀ (k : Nat) (p : Core), p.next_sprite.toNat + k < 256 →
    absCore (Render.skip_sprites_at_x k p) = PpuRender.skip_at_x k (absCore p)
  | 0, _, _ => rfl
  | k + 1, p, h => by
    have hat : PpuPalette.at (absCore p).sp_x (absCore p).next_sprite
        = (p.sp_x.get! p.next_sprite.toNat).toNat := at_bytes p.sp_x _
    have ex : (absCore p).xpos = p.xpos.toNat := rfl
    rw [Render.skip_sprites_at_x, PpuRender.skip_at_x, hat, ex, ← Ratboy.beq8]
    cases (p.sp_x.get! p.next_sprite.toNat == p.xpos)
    · rfl
    · simp only [if_true]
      have hs : (p.next_sprite + 1).toNat = p.next_sprite.toNat + 1 := loops_u8_succ _ (by omega)
      rw [skip_sprites_at_x_link k _ (by show (p.next_sprite + 1).toNat + k < 256; omega)]
      have r : absCore { p with next_sprite := p.next_sprite + 1 }
          = { absCore p with next_sprite := (p.next_sprite + 1).toNat } := rfl
      have hm : (p.next_sprite + 1).toNat = (p.next_sprite.toNat + 1) % 256 := UInt8.toNat_add _ _
      rw [r, hm]
      rfl

theorem loops_skip_at_xpos : ∀ (k : Nat) (p : Core), (Render.skip_sprites_at_x k p).xpos = p.xpos
  | 0, _ => rfl
  | k + 1, p => by
    rw [Render.skip_sprites_at_x]
    split
    · rw [loops_skip_at_xpos k]
    · rfl

/-! ## The first tile of `M3Start::f1` -/

/-- The model's fetch of one cycle of `M3Start::f1` (the `let` inside its loop). -/
def loops_m3_fetch (p : Core) : Core :=
  let phase := p.xpos &&& 7
  if phase == 0 then
    if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
      Render.fetch_map p (Render.win_map_row p + (p.wscx.toNat / 8) % 32)
    else
      Render.fetch_map p (Render.bg_map_row p + p.scx.toNat / 8)
  else if phase == 2 then { p with reg0 := Render.tile_byte p false }
  else if phase == 4 then
    let r1 := Render.tile_byte p true
    { p with ntileword := Render.tile_word p.reg0 r1 p.nattrib }
  else p

theorem loops_m3_fetch_link (p : Core) :
    absCore (loops_m3_fetch p) = PpuRender.m3_start_fetch (absCore p) := by
  have ph : ∀ m : UInt8, (p.xpos &&& 7 == m) = Nat.beq (Nat.land p.xpos.toNat 7) m.toNat := by
    intro m
    rw [Ratboy.beq8, UInt8.toNat_and]; rfl
  have e2 : (p.win_draw_state &&& WIN_DRAW_STARTED != 0)
      = !(Nat.beq (Nat.land p.win_draw_state.toNat 2) 0) := Ratboy.some8 _ _
  have e : PpuRender.m3_start_fetch (absCore p) =
      (match Nat.beq (Nat.land p.xpos.toNat 7) 0 with
       | true => (match !(Nat.beq (Nat.land p.win_draw_state.toNat 2) 0) with
          | true => PpuRender.fetch_map (absCore p)
              (PpuRender.win_map_row (absCore p) + (p.wscx.toNat / 8) % 32)
          | false => PpuRender.fetch_map (absCore p)
              (PpuRender.bg_map_row (absCore p) + p.scx.toNat / 8))
       | false => (match Nat.beq (Nat.land p.xpos.toNat 7) 2 with
          | true => { absCore p with reg0 := PpuRender.tile_byte (absCore p) false }
          | false => (match Nat.beq (Nat.land p.xpos.toNat 7) 4 with
             | true => { absCore p with ntileword :=
                 (PpuRender.tile_word (absCore p).reg0 (PpuRender.tile_byte (absCore p) true)
                   (absCore p).nattrib) }
             | false => absCore p))) := rfl
  rw [e]
  unfold loops_m3_fetch
  dsimp only
  rw [ph 0, ph 2, ph 4, e2, ← Ratboy.Ppu.LinkRender.win_map_row_link, ← Ratboy.Ppu.LinkRender.bg_map_row_link, ← Ratboy.Ppu.LinkRender.tile_byte_link,
    ← Ratboy.Ppu.LinkRender.tile_byte_link]
  have z : (0 : UInt8).toNat = 0 := rfl
  have t : (2 : UInt8).toNat = 2 := rfl
  have f : (4 : UInt8).toNat = 4 := rfl
  rw [z, t, f]
  cases Nat.beq (Nat.land p.xpos.toNat 7) 0
  · simp only [Bool.false_eq_true, if_false]
    cases Nat.beq (Nat.land p.xpos.toNat 7) 2
    · simp only [Bool.false_eq_true, if_false]
      cases Nat.beq (Nat.land p.xpos.toNat 7) 4
      · rfl
      · simp only [if_true]
        have r : absCore { p with ntileword := Render.tile_word p.reg0 (Render.tile_byte p true) p.nattrib }
            = { absCore p with ntileword :=
                (Render.tile_word p.reg0 (Render.tile_byte p true) p.nattrib).toNat } := rfl
        rw [r, Ratboy.Ppu.LinkRender.tile_word_link]
        rfl
    · rfl
  · simp only [if_true]
    cases !(Nat.beq (Nat.land p.win_draw_state.toNat 2) 0)
    · simp only [Bool.false_eq_true, if_false, Ratboy.Ppu.LinkRender.fetch_map_link]
    · simp only [if_true, Ratboy.Ppu.LinkRender.fetch_map_link]

theorem loops_m3_fetch_keeps (p : Core) :
    (loops_m3_fetch p).xpos = p.xpos ∧ (loops_m3_fetch p).cycles = p.cycles := by
  unfold loops_m3_fetch
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

theorem loops_m3_unfold (fuel : Nat) (p : Core) :
    Render.m3_start_f1_loop (fuel + 1) p =
      if p.xpos.toUInt32 < MAX_M3START_CYCLES then
        if (p.xpos &&& 7) == (p.scx &&& 7) then (p, false)
        else
          let q := loops_m3_fetch p
          let r := { q with xpos := q.xpos + 1, cycles := q.cycles - 1 }
          if r.cycles < 0 then (r, true) else Render.m3_start_f1_loop fuel r
      else (p, false) := rfl

theorem loops_m3_start_left (p : Core) :
    PpuRender.m3_start_left (absCore p) = 80 - p.xpos.toNat := by
  have e : PpuRender.m3_start_left (absCore p)
      = (match Nat.blt p.xpos.toNat 80 with | true => 80 - p.xpos.toNat | false => 0) := rfl
  rw [e, Ratboy.blt_dec]
  by_cases h : p.xpos.toNat < 80
  · rw [decide_eq_true h]
  · rw [decide_eq_false h]
    show 0 = _
    omega

/-- With enough fuel, the model's loop is the specification's with `80 - xpos` turns: the model's
result does not depend on its fuel. Hypothesis: `cycles - 1` does not underflow `Int64`. -/
theorem loops_m3_start : ∀ (fuel : Nat) (p : Core),
    80 - p.xpos.toNat ≤ fuel → -9223372036854775808 < p.cycles.toInt →
    (absCore (Render.m3_start_f1_loop fuel p).1, (Render.m3_start_f1_loop fuel p).2)
      = PpuRender.m3_start_loop (80 - p.xpos.toNat) (absCore p)
  | 0, p, hf, _ => by
    have e : 80 - p.xpos.toNat = 0 := by omega
    rw [e]
    rfl
  | fuel + 1, p, hf, hc => by
    have hcond : (p.xpos.toUInt32 < MAX_M3START_CYCLES) ↔ p.xpos.toNat < 80 := by
      rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]; rfl
    rw [loops_m3_unfold]
    by_cases h : p.xpos.toNat < 80
    · have ek : 80 - p.xpos.toNat = (80 - (p.xpos.toNat + 1)) + 1 := by
        clear hcond; omega
      have eq : ((p.xpos &&& 7) == (p.scx &&& 7))
          = Nat.beq (Nat.land (absCore p).xpos 7) (Nat.land (absCore p).scx 7) := by
        rw [Ratboy.beq8, UInt8.toNat_and, UInt8.toNat_and]; rfl
      rw [if_pos (hcond.mpr h), ek, PpuRender.m3_start_loop, eq]
      cases Nat.beq (Nat.land (absCore p).xpos 7) (Nat.land (absCore p).scx 7)
      · simp only [Bool.false_eq_true, if_false]
        have keep := loops_m3_fetch_keeps p
        have fl := loops_m3_fetch_link p
        dsimp only
        generalize loops_m3_fetch p = q at keep fl ⊢
        have h1 : (1 : Int64).toInt = 1 := rfl
        have hlt := loops_i64_lt p.cycles
        have hxp : (q.xpos + 1).toNat = p.xpos.toNat + 1 := by
          rw [keep.1]; exact loops_u8_succ _ (by clear hcond; omega)
        have hcy : (q.cycles - 1).toInt = p.cycles.toInt - 1 := by
          rw [keep.2, Int64.toInt_sub, h1, Int.bmod_def]; clear hcond; split <;> omega
        have step : absCore { q with xpos := q.xpos + 1, cycles := q.cycles - 1 }
            = PpuRender.m3_start_step (absCore p) := by
          have r : absCore { q with xpos := q.xpos + 1, cycles := q.cycles - 1 }
              = { absCore q with xpos := (q.xpos + 1).toNat, cycles := (q.cycles - 1).toInt } := rfl
          have s : PpuRender.m3_start_step (absCore p) =
              (let q := PpuRender.m3_start_fetch (absCore p)
               { q with xpos := q.xpos + 1, cycles := intSub q.cycles (Int.ofNat 1) }) := rfl
          have ex : (absCore q).xpos = p.xpos.toNat := by
            show q.xpos.toNat = _
            rw [keep.1]
          have ec : (absCore q).cycles = p.cycles.toInt := by
            show q.cycles.toInt = _
            rw [keep.2]
          rw [r, s, ← fl, hxp, hcy]
          dsimp only
          rw [ex, ec, Ratboy.intSub_eq]
          rfl
        rw [← step]
        have neg : (q.cycles - 1 < 0) ↔ (q.cycles - 1).toInt < 0 := Int64.lt_iff_toInt_lt
        have ec : (absCore { q with xpos := q.xpos + 1, cycles := q.cycles - 1 }).cycles
            = (q.cycles - 1).toInt := rfl
        rw [ec, Ratboy.intLtb_eq]
        by_cases n : q.cycles - 1 < 0
        · have n' : (q.cycles - 1).toInt < Int.ofNat 0 := neg.mp n
          rw [if_pos n, decide_eq_true n']
        · have n' : ¬ (q.cycles - 1).toInt < Int.ofNat 0 := fun h => n (neg.mpr h)
          rw [if_neg n, decide_eq_false n']
          have n'' : 0 ≤ (q.cycles - 1).toInt := Int.not_lt.mp n'
          have ih := loops_m3_start fuel { q with xpos := q.xpos + 1, cycles := q.cycles - 1 }
            (by show 80 - (q.xpos + 1).toNat ≤ fuel; clear hcond neg; omega)
            (by show _ < (q.cycles - 1).toInt; clear hcond neg; omega)
          have ex : ({ q with xpos := q.xpos + 1, cycles := q.cycles - 1 } : Core).xpos.toNat
              = p.xpos.toNat + 1 := hxp
          rw [ex] at ih
          exact ih
      · rfl
    · have e : 80 - p.xpos.toNat = 0 := by clear hcond; omega
      rw [if_neg (fun c => h (hcond.mp c)), e]
      rfl

/-- The loop of `m3_start_f1` as the model calls it (fuel 80). Hypothesis: `cycles` is not the
least `i64`. -/
theorem m3_start_f1_loop_link (p : Core) (hc : -9223372036854775808 < p.cycles.toInt) :
    (absCore (Render.m3_start_f1_loop 80 p).1, (Render.m3_start_f1_loop 80 p).2)
      = PpuRender.m3_start_loop (PpuRender.m3_start_left (absCore p)) (absCore p) := by
  rw [loops_m3_start_left]
  exact loops_m3_start 80 p (by omega) hc

/-! ## `plot_pixel` -/

/-- The window part of the model's `plot_pixel`. -/
def loops_plot_window (p : Core) : Core :=
  let xpos := p.xpos.toNat.toInt32
  let wy_hit := p.we_master || (p.wy2 == p.ly && Render.win_en p)
  if p.wx.toNat.toInt32 == xpos && wy_hit && xpos < 167 then
    if p.win_draw_state == 0 && Render.win_en p then
      { p with win_draw_state := WIN_DRAW_START ||| WIN_DRAW_STARTED, win_ypos := p.win_ypos + 1 }
    else if !p.cgb && (p.win_draw_state == 0 || xpos == 166) then
      { p with win_draw_state := p.win_draw_state ||| WIN_DRAW_START }
    else p
  else p

/-- The rest of the model's `plot_pixel`, after the window check. -/
def loops_plot_rest (q : Core) (xpos : Int32) (tileword : UInt32) : Core :=
  let mask : UInt32 := if q.lcdc &&& 1 != 0 || q.cgb then 3 else 0
  let twdata := tileword &&& mask
  let i := q.next_sprite.toNat.toInt32 - 1
  if !q.r717_pixels then Render.shift_sprites q i xpos
  else
    let pixel := q.bg_palette[twdata.toNat + (q.attrib &&& 7).toNat * 4]!
    let r : Core × UInt16 :=
      if i ≥ 0 && (q.sp_x.get! i.toInt.toNat).toNat.toInt32 > xpos - 8 then
        Render.mix_sprites q i xpos twdata pixel
      else (q, pixel)
    let p := r.1
    let pixel := r.2
    if xpos ≥ 8 then p.push_pixel (xpos - 8).toUInt32 p.fb_line.toUInt32 pixel else p

theorem loops_plot_pixel_eq (p : Core) :
    Render.plot_pixel p =
      (let r := loops_plot_rest (loops_plot_window p) p.xpos.toNat.toInt32 p.tileword
       { r with xpos := r.xpos + 1, tileword := p.tileword >>> 2 }) := rfl

theorem plot_window_link (p : Core) :
    absCore (loops_plot_window p)
      = PpuRender.plot_window (absCore p) (Int.ofNat p.xpos.toNat) := by
  have hx := loops_i32_byte p.xpos
  have hw := loops_i32_byte p.wx
  have ewx : (p.wx.toNat.toInt32 == p.xpos.toNat.toInt32)
      = intEqb (Int.ofNat p.wx.toNat) (Int.ofNat p.xpos.toNat) := by
    rw [Ratboy.intEqb_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← Int32.toInt_inj, hx, hw]
    rfl
  have e167 : decide (p.xpos.toNat.toInt32 < 167)
      = intLtb (Int.ofNat p.xpos.toNat) (Int.ofNat 167) := by
    have h : (167 : Int32).toInt = 167 := rfl
    rw [Ratboy.intLtb_eq]
    apply decide_eq_decide.mpr
    rw [Int32.lt_iff_toInt_lt, hx, h]
    rfl
  have e166 : (p.xpos.toNat.toInt32 == 166)
      = intEqb (Int.ofNat p.xpos.toNat) (Int.ofNat 166) := by
    have h : (166 : Int32).toInt = 166 := rfl
    rw [Ratboy.intEqb_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← Int32.toInt_inj, hx, h]
    rfl
  have ewy : (p.wy2 == p.ly) = Nat.beq p.wy2.toNat p.ly.toNat := Ratboy.beq8 _ _
  have ewds : (p.win_draw_state == 0) = Nat.beq p.win_draw_state.toNat 0 := Ratboy.beq8 _ _
  have e : PpuRender.plot_window (absCore p) (Int.ofNat p.xpos.toNat) =
      (let wy_hit := (p.we_master || (Nat.beq p.wy2.toNat p.ly.toNat && PpuRender.win_en (absCore p)))
       match (intEqb (Int.ofNat p.wx.toNat) (Int.ofNat p.xpos.toNat) && wy_hit
          && intLtb (Int.ofNat p.xpos.toNat) (Int.ofNat 167)) with
       | true =>
         (match (Nat.beq p.win_draw_state.toNat 0 && PpuRender.win_en (absCore p)) with
          | true => { absCore p with win_draw_state := 3, win_ypos := (p.win_ypos.toNat + 1) % 256 }
          | false =>
            (match (!p.cgb && (Nat.beq p.win_draw_state.toNat 0
                || intEqb (Int.ofNat p.xpos.toNat) (Int.ofNat 166))) with
             | true => { absCore p with win_draw_state := Nat.lor p.win_draw_state.toNat 1 }
             | false => absCore p))
       | false => absCore p) := rfl
  rw [e]
  unfold loops_plot_window
  dsimp only
  rw [ewx, e167, e166, ewy, ewds, Ratboy.Ppu.LinkRender.win_en_link]
  cases (intEqb (Int.ofNat p.wx.toNat) (Int.ofNat p.xpos.toNat)
      && (p.we_master || (Nat.beq p.wy2.toNat p.ly.toNat && PpuRender.win_en (absCore p)))
      && intLtb (Int.ofNat p.xpos.toNat) (Int.ofNat 167))
  · rfl
  · simp only [if_true]
    cases (Nat.beq p.win_draw_state.toNat 0 && PpuRender.win_en (absCore p))
    · simp only [Bool.false_eq_true, if_false]
      cases (!p.cgb && (Nat.beq p.win_draw_state.toNat 0
          || intEqb (Int.ofNat p.xpos.toNat) (Int.ofNat 166)))
      · rfl
      · simp only [if_true]
        have r : absCore { p with win_draw_state := p.win_draw_state ||| WIN_DRAW_START }
            = { absCore p with win_draw_state := (p.win_draw_state ||| WIN_DRAW_START).toNat } := rfl
        rw [r, UInt8.toNat_or]
        rfl
    · simp only [if_true]
      have r : absCore { p with win_draw_state := WIN_DRAW_START ||| WIN_DRAW_STARTED,
                                win_ypos := p.win_ypos + 1 }
          = { absCore p with win_draw_state := 3, win_ypos := (p.win_ypos + 1).toNat } := rfl
      rw [r, UInt8.toNat_add]
      rfl

theorem loops_plot_window_keeps (p : Core) :
    (loops_plot_window p).xpos = p.xpos ∧ (loops_plot_window p).tileword = p.tileword ∧
    (loops_plot_window p).next_sprite = p.next_sprite := by
  unfold loops_plot_window
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl⟩

theorem loops_shift_xpos (xpos : Int32) : ∀ (fuel : Nat) (i : Int32) (p : Core),
    (Render.shift_loop xpos fuel i p).xpos = p.xpos
  | 0, _, _ => rfl
  | f + 1, i, p => by
    rw [Render.shift_loop]
    split
    · exact loops_shift_xpos xpos f _ _
    · rfl

theorem loops_mix_xpos (xpos : Int32) :
    ∀ (fuel : Nat) (i : Int32) (p : Core) (sd : UInt32) (a : UInt8) (mi : UInt32),
      (Render.mix_loop xpos fuel i p sd a mi).1.xpos = p.xpos
  | 0, _, _, _, _, _ => rfl
  | f + 1, i, p, sd, a, mi => by
    rw [Render.mix_loop]
    split
    · exact loops_mix_xpos xpos f _ _ _ _ _
    · rfl

theorem loops_mix_sprites_xpos (p : Core) (first xpos : Int32) (tw : UInt32) (bg : UInt16) :
    (Render.mix_sprites p first xpos tw bg).1.xpos = p.xpos := by
  have h := loops_mix_xpos xpos (first.toInt.toNat + 1) first p 0 0 0xFF
  unfold Render.mix_sprites
  dsimp only
  repeat' split
  all_goals exact h

theorem loops_push_xpos (p : Core) (x y : UInt32) (c : UInt16) : (p.push_pixel x y c).xpos = p.xpos := by
  unfold Core.push_pixel
  split <;> rfl

theorem loops_plot_rest_xpos (q : Core) (xpos : Int32) (tw : UInt32) :
    (loops_plot_rest q xpos tw).xpos = q.xpos := by
  unfold loops_plot_rest
  dsimp only
  split
  · exact loops_shift_xpos _ _ _ _
  · generalize hr : (if (decide (q.next_sprite.toNat.toInt32 - 1 ≥ 0)
          && decide ((q.sp_x.get! (q.next_sprite.toNat.toInt32 - 1).toInt.toNat).toNat.toInt32
            > xpos - 8)) = true then
        Render.mix_sprites q (q.next_sprite.toNat.toInt32 - 1) xpos
          (tw &&& if (q.lcdc &&& 1 != 0 || q.cgb) = true then 3 else 0)
          q.bg_palette[(tw &&& if (q.lcdc &&& 1 != 0 || q.cgb) = true then 3 else 0).toNat
            + (q.attrib &&& 7).toNat * 4]!
      else (q, q.bg_palette[(tw &&& if (q.lcdc &&& 1 != 0 || q.cgb) = true then 3 else 0).toNat
            + (q.attrib &&& 7).toNat * 4]!)) = r
    have e : r.1.xpos = q.xpos := by
      rw [← hr]
      split
      · exact loops_mix_sprites_xpos _ _ _ _ _
      · rfl
    split
    · rw [loops_push_xpos]; exact e
    · exact e

theorem loops_plot_pixel_xpos (p : Core) : (Render.plot_pixel p).xpos = p.xpos + 1 := by
  rw [loops_plot_pixel_eq]
  show (loops_plot_rest _ _ _).xpos + 1 = _
  rw [loops_plot_rest_xpos, (loops_plot_window_keeps p).1]

/-- The part of the specification's `plot_pixel` after the window check. -/
def loops_spec_rest (q : PpuState.PpuCore) (xpos : Int) (tileword : Nat) : PpuState.PpuCore :=
  let twdata := Nat.land tileword
    (match (!(Nat.beq (Nat.land q.lcdc 1) 0) || q.cgb) with | true => 3 | false => 0)
  let i := intSub (Int.ofNat q.next_sprite) (Int.ofNat 1)
  match !q.r717_pixels with
  | true => PpuRender.shift_sprites q i xpos
  | false =>
    let pixel := PpuPalette.at q.bg_palette (twdata + Nat.land q.attrib 7 * 4)
    let hit := intLeb (Int.ofNat 0) i && intLtb (intSub xpos (Int.ofNat 8))
      (Int.ofNat (PpuPalette.at q.sp_x (intModulo i 18446744073709551616)))
    let m := match hit with | true => PpuRender.mix_sprites q i xpos twdata pixel | false => q
    let px := match hit with
      | true => PpuRender.mix_sprites_result q i xpos twdata pixel | false => pixel
    match intLeb (Int.ofNat 8) xpos with
    | true => PpuPort.push_pixel m (intModulo (intSub xpos (Int.ofNat 8)) 4294967296) m.fb_line px
    | false => m

theorem loops_spec_plot_eq (p : PpuState.PpuCore) :
    PpuRender.plot_pixel p =
      (let r := loops_spec_rest (PpuRender.plot_window p (Int.ofNat p.xpos)) (Int.ofNat p.xpos)
        p.tileword
       { r with xpos := (r.xpos + 1) % 256, tileword := p.tileword / 4 }) := rfl

theorem loops_plot_rest_link (q : Core) (x : UInt8) (tw : UInt32) :
    absCore (loops_plot_rest q x.toNat.toInt32 tw)
      = loops_spec_rest (absCore q) (Int.ofNat x.toNat) tw.toNat := by
  have hx := loops_i32_byte x
  have hxl := x.toNat_lt
  have hns := q.next_sprite.toNat_lt
  have h1 : (1 : Int32).toInt = 1 := rfl
  have h8 : (8 : Int32).toInt = 8 := rfl
  have hi : (q.next_sprite.toNat.toInt32 - 1).toInt = (q.next_sprite.toNat : Int) - 1 := by
    have e := loops_i32_byte q.next_sprite
    rw [loops_i32_sub _ _ (by omega) (by omega), e, h1]
  have hisp : intSub (Int.ofNat (absCore q).next_sprite) (Int.ofNat 1)
      = (q.next_sprite.toNat.toInt32 - 1).toInt := by
    rw [Ratboy.intSub_eq, hi]; rfl
  have hxm : -2147483640 ≤ x.toNat.toInt32.toInt := by omega
  have etw : (tw &&& (if (q.lcdc &&& 1 != 0 || q.cgb) = true then 3 else 0 : UInt32)).toNat
      = Nat.land tw.toNat (match (!(Nat.beq (Nat.land (absCore q).lcdc 1) 0) || (absCore q).cgb) with
          | true => 3 | false => 0) := by
    have e : (q.lcdc &&& 1 != 0) = !(Nat.beq (Nat.land (absCore q).lcdc 1) 0) := Ratboy.some8 q.lcdc 1
    have ec : (absCore q).cgb = q.cgb := rfl
    rw [e, ec, UInt32.toNat_and]
    cases (!(Nat.beq (Nat.land (absCore q).lcdc 1) 0) || q.cgb) <;> rfl
  have er : (absCore q).r717_pixels = q.r717_pixels := rfl
  unfold loops_plot_rest loops_spec_rest
  dsimp only
  rw [← etw, hisp, er]
  generalize (tw &&& (if (q.lcdc &&& 1 != 0 || q.cgb) = true then 3 else 0 : UInt32)) = twd
  generalize hii : q.next_sprite.toNat.toInt32 - 1 = i at hi ⊢
  cases hr : q.r717_pixels
  · simp only [Bool.not_false, if_true]
    rw [shift_sprites_link q i _ hxm, hx]
    rfl
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    have epix : PpuPalette.at (absCore q).bg_palette (twd.toNat + Nat.land (absCore q).attrib 7 * 4)
        = (q.bg_palette[twd.toNat + (q.attrib &&& 7).toNat * 4]!).toNat := by
      have e7 : (q.attrib &&& 7).toNat = Nat.land (absCore q).attrib 7 := by
        rw [UInt8.toNat_and]; rfl
      rw [e7]
      exact at_u16 q.bg_palette _
    rw [epix]
    generalize q.bg_palette[twd.toNat + (q.attrib &&& 7).toNat * 4]! = pixel
    -- the sprite hit test
    have ehit : (decide (i ≥ 0)
          && decide ((q.sp_x.get! i.toInt.toNat).toNat.toInt32 > x.toNat.toInt32 - 8))
        = (intLeb (Int.ofNat 0) i.toInt && intLtb (intSub (Int.ofNat x.toNat) (Int.ofNat 8))
            (Int.ofNat (PpuPalette.at (absCore q).sp_x (intModulo i.toInt 18446744073709551616)))) := by
      have e0 : decide (i ≥ 0) = intLeb (Int.ofNat 0) i.toInt := by
        rw [Ratboy.intLeb_eq]
        apply decide_eq_decide.mpr
        exact Int32.le_iff_toInt_le
      rw [← e0]
      by_cases h0 : i ≥ 0
      · have h0' : 0 ≤ i.toInt := Int32.le_iff_toInt_le.mp h0
        have em : intModulo i.toInt 18446744073709551616 = i.toInt.toNat := by
          have := loops_i32_lt i
          generalize i.toInt = z at h0' this ⊢
          cases z with
          | ofNat n =>
            show n % 18446744073709551616 = n
            have : n < 2147483648 := by
              have : (n : Int) < 2 ^ 31 := this
              omega
            omega
          | negSucc n => omega
        have eat : PpuPalette.at (absCore q).sp_x i.toInt.toNat = (q.sp_x.get! i.toInt.toNat).toNat :=
          at_bytes q.sp_x _
        have s := loops_shift_step x.toNat.toInt32 hxm (q.sp_x.get! i.toInt.toNat)
        rw [hx] at s
        rw [em, eat]
        exact congrArg (decide (i ≥ 0) && ·) s
      · rw [decide_eq_false h0]; rfl
    rw [ehit]
    generalize (intLeb (Int.ofNat 0) i.toInt && intLtb (intSub (Int.ofNat x.toNat) (Int.ofNat 8))
      (Int.ofNat (PpuPalette.at (absCore q).sp_x (intModulo i.toInt 18446744073709551616)))) = hit
    -- mixing
    have mix := mix_sprites_link q i x.toNat.toInt32 twd pixel hxm
    rw [hx] at mix
    change _ ∧ _ = PpuRender.mix_sprites_result (absCore q) i.toInt (Int.ofNat x.toNat) _ _ at mix
    generalize hrr : (if hit = true then Render.mix_sprites q i x.toNat.toInt32 twd pixel
      else (q, pixel)) = r
    have hm : (match (generalizing := false) hit with
        | true => PpuRender.mix_sprites (absCore q) i.toInt (Int.ofNat x.toNat) twd.toNat pixel.toNat
        | false => absCore q) = absCore r.1 := by
      rw [← hrr]
      cases hit
      · rfl
      · exact mix.1.symm
    have hp : (match (generalizing := false) hit with
        | true => PpuRender.mix_sprites_result (absCore q) i.toInt (Int.ofNat x.toNat) twd.toNat
            pixel.toNat
        | false => pixel.toNat) = r.2.toNat := by
      rw [← hrr]
      cases hit
      · rfl
      · exact mix.2.symm
    rw [hm, hp]
    have ege : (x.toNat.toInt32 ≥ 8) ↔ (Int.ofNat 8 : Int) ≤ Int.ofNat x.toNat := by
      show (8 : Int32) ≤ x.toNat.toInt32 ↔ _
      rw [Int32.le_iff_toInt_le, hx, h8]
      rfl
    rw [Ratboy.intLeb_eq]
    by_cases g : x.toNat.toInt32 ≥ 8
    · have g' := ege.mp g
      rw [if_pos g, decide_eq_true g']
      dsimp only
      have g'' : 8 ≤ x.toNat := by
        have : (8 : Int) ≤ (x.toNat : Int) := g'
        omega
      have hsub : (x.toNat.toInt32 - 8).toInt = (x.toNat : Int) - 8 := by
        rw [loops_i32_sub _ _ (by omega) (by omega), hx, h8]
      have hu : (x.toNat.toInt32 - 8).toUInt32.toNat = x.toNat - 8 := by
        generalize x.toNat.toInt32 - 8 = z at hsub
        have e : z.toUInt32.toNat = z.toBitVec.toNat := rfl
        have t : z.toInt = z.toBitVec.toInt := rfl
        rw [t, BitVec.toInt_eq_toNat_cond] at hsub
        have := z.toBitVec.isLt
        rw [e]
        split at hsub <;> omega
      have hmd : intModulo (intSub (Int.ofNat x.toNat) (Int.ofNat 8)) 4294967296 = x.toNat - 8 := by
        have e : intSub (Int.ofNat x.toNat) (Int.ofNat 8) = Int.ofNat (x.toNat - 8) := by
          rw [Ratboy.intSub_eq]
          show (x.toNat : Int) - 8 = ((x.toNat - 8 : Nat) : Int)
          omega
        rw [e]
        show (x.toNat - 8) % 4294967296 = _
        omega
      have hfb : (absCore r.1).fb_line = r.1.fb_line.toUInt32.toNat := by
        show r.1.fb_line.toNat = _
        rw [UInt8.toNat_toUInt32]
      rw [push_pixel_link, hu, hmd, hfb]
    · have g' : ¬ (Int.ofNat 8 : Int) ≤ Int.ofNat x.toNat := fun h => g (ege.mpr h)
      rw [if_neg g, decide_eq_false g']

/-- Hypothesis: `xpos + 1` fits a byte. -/
theorem plot_pixel_link (p : Core) (hx : p.xpos.toNat < 255) :
    absCore (Render.plot_pixel p) = PpuRender.plot_pixel (absCore p) := by
  have ex : (absCore p).xpos = p.xpos.toNat := rfl
  have et : (absCore p).tileword = p.tileword.toNat := rfl
  rw [loops_plot_pixel_eq, loops_spec_plot_eq, ex, et, ← plot_window_link, ← loops_plot_rest_link]
  have keep : (loops_plot_rest (loops_plot_window p) p.xpos.toNat.toInt32 p.tileword).xpos = p.xpos := by
    rw [loops_plot_rest_xpos, (loops_plot_window_keeps p).1]
  generalize loops_plot_rest (loops_plot_window p) p.xpos.toNat.toInt32 p.tileword = r at keep ⊢
  dsimp only
  have r1 : ∀ (a : UInt8) (b : UInt32), absCore { r with xpos := a, tileword := b }
      = { absCore r with xpos := a.toNat, tileword := b.toNat } := fun _ _ => rfl
  have e1 : (r.xpos + 1).toNat = ((absCore r).xpos + 1) % 256 := UInt8.toNat_add _ _
  have e2 : (p.tileword >>> 2).toNat = p.tileword.toNat / 4 := by
    rw [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  rw [r1, e1, e2]

/-- Hypotheses: `next_sprite + 11` and `xpos + 1` fit a byte. -/
theorem plot_pixel_if_no_sprite_link (p : Core) (hs : p.next_sprite.toNat < 245)
    (hx : p.xpos.toNat < 255) :
    absCore (Render.plot_pixel_if_no_sprite p)
      = PpuRender.plot_pixel_if_no_sprite (absCore p) := by
  have hat : PpuPalette.at (absCore p).sp_x (absCore p).next_sprite
      = (p.sp_x.get! p.next_sprite.toNat).toNat := at_bytes p.sp_x _
  have ex : (absCore p).xpos = p.xpos.toNat := rfl
  have ec : (absCore p).cgb = p.cgb := rfl
  unfold Render.plot_pixel_if_no_sprite
  simp only [PpuRender.plot_pixel_if_no_sprite]
  rw [hat, ex, ← Ratboy.beq8, Ratboy.Ppu.LinkRender.obj_en_link, ec]
  cases (p.sp_x.get! p.next_sprite.toNat == p.xpos)
  · simp only [Bool.false_eq_true, if_false]
    exact plot_pixel_link p hx
  · simp only [if_true]
    cases (!(PpuRender.obj_en (absCore p) || p.cgb))
    · rfl
    · simp only [if_true]
      rw [plot_pixel_link _ (by rw [loops_skip_at_xpos]; exact hx),
        skip_sprites_at_x_link 11 p (by omega)]

theorem loops_plot_n_comm (m : Nat) : ∀ (q : Core),
    Render.plot_n m (Render.plot_pixel q) = Render.plot_pixel (Render.plot_n m q) := by
  induction m with
  | zero => intro q; rw [Render.plot_n.eq_1, Render.plot_n.eq_1]
  | succ m ih => intro q; rw [Render.plot_n.eq_2, Render.plot_n.eq_2, ih]

theorem loops_plot_n_succ (n : Nat) (p : Core) :
    Render.plot_n (n + 1) p = Render.plot_pixel (Render.plot_n n p) :=
  by rw [Render.plot_n.eq_2, loops_plot_n_comm]

theorem loops_plot_n_xpos (n : Nat) : ∀ (p : Core), p.xpos.toNat + n < 256 →
    (Render.plot_n n p).xpos.toNat = p.xpos.toNat + n := by
  induction n with
  | zero => intro p _; rfl
  | succ n ih =>
    intro p h
    have e := ih p (by omega)
    rw [loops_plot_n_succ, loops_plot_pixel_xpos, loops_u8_succ _ (by omega), e]
    omega

/-- Hypothesis: the `n` pixels keep `xpos` a byte. -/
theorem plot_n_link (n : Nat) : ∀ (p : Core), p.xpos.toNat + n < 256 →
    absCore (Render.plot_n n p) = PpuRender.plot_n n (absCore p) := by
  induction n with
  | zero => intro p _; rfl
  | succ n ih =>
    intro p h
    have e : PpuRender.plot_n (n + 1) (absCore p)
        = PpuRender.plot_pixel (PpuRender.plot_n n (absCore p)) := PpuRender.plot_n.eq_2 _ _
    have x := loops_plot_n_xpos n p (by omega)
    rw [loops_plot_n_succ, e, ← ih p (by omega)]
    exact plot_pixel_link _ (by omega)

end Ratboy.Ppu.LinkRenderLoops
