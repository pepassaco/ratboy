/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.CatchUp
/-! # The renderer's fast paths are some number of per-cycle states (`FastOk`, `FastRun`) -/

namespace Ratboy.Ppu.CatchUp
open Ratboy.Ppu Ratboy.Ppu.Render

/-- `Int64.toInt_lt` without `Classical.choice`. -/
theorem i64_lt (c : Int64) : c.toInt < 2 ^ 63 := by
  show c.toBitVec.toInt < 2 ^ 63
  rw [BitVec.toInt_eq_toNat_cond]
  have := c.toBitVec.isLt
  split <;> omega

/-! ## Sprite word shifts -/

/-- `v` shifted right by `c` pixels (2 bits each). -/
def sh (v : UInt32) (c : Nat) : UInt32 := UInt32.ofNat (v.toNat >>> (2 * c))

theorem sh_toNat (v : UInt32) (c : Nat) : (sh v c).toNat = v.toNat >>> (2 * c) := by
  unfold sh
  rw [UInt32.toNat_ofNat']
  have h1 : v.toNat >>> (2 * c) ≤ v.toNat := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  have h2 := v.toNat_lt
  exact Nat.mod_eq_of_lt (by omega)

theorem sh_sh (v : UInt32) (a b : Nat) : sh (sh v a) b = sh v (a + b) := by
  apply UInt32.toNat_inj.mp
  rw [sh_toNat, sh_toNat, sh_toNat, Nat.mul_add, Nat.shiftRight_add]

theorem shr_if (v n2 : UInt32) (c : Nat) (hn : n2.toNat = 2 * c) :
    (if n2 ≥ 32 then 0 else v >>> n2) = sh v c := by
  apply UInt32.toNat_inj.mp
  rw [sh_toNat]
  split
  · rename_i h
    have h' : 32 ≤ 2 * c := by
      have := UInt32.le_iff_toNat_le.mp h
      rw [hn] at this; exact this
    have : v.toNat >>> (2 * c) = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_eq_of_lt
      exact Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by omega) h')
    rw [this]; rfl
  · rename_i h
    have h' : 2 * c < 32 := by
      have := mt UInt32.le_iff_toNat_le.mpr h
      rw [hn] at this
      have e : (32 : UInt32).toNat = 32 := rfl
      omega
    rw [UInt32.toNat_shiftRight, hn, Nat.mod_eq_of_lt h']

/-- The effect of `n` pixels from `x0` on the words of the sprites `k-1 .. 0`, with `m` the least
`sp_x` of the sprites already passed. -/
def sk (sx : ByteArray) (x0 n : Nat) : Nat → Nat → Array UInt32 → Array UInt32
  | 0, _, w => w
  | k + 1, m, w =>
    if min (sx.get! k).toNat m + 8 ≤ x0 then w
    else sk sx x0 n k (min (sx.get! k).toNat m)
      (w.set! k (sh w[k]! (min (min (sx.get! k).toNat m + 8 - x0) n)))

theorem get_set_ne (w : Array UInt32) (i j : Nat) (v : UInt32) (h : i ≠ j) : (w.set! i v)[j]! = w[j]! := by
  rw [Array.set!_eq_setIfInBounds, getElem!_def, getElem!_def, Array.getElem?_setIfInBounds_ne h]

theorem set_get_set (w : Array UInt32) (k : Nat) (v : UInt32) (f : UInt32 → UInt32) :
    (w.set! k v).set! k (f (w.set! k v)[k]!) = w.set! k (f v) := by
  simp only [Array.set!_eq_setIfInBounds]
  by_cases h : k < w.size
  · have e : (w.setIfInBounds k v)[k]! = v := by
      rw [getElem!_def, Array.getElem?_setIfInBounds_self_of_lt h]
    rw [e, Array.setIfInBounds_setIfInBounds]
  · have e : ∀ u, w.setIfInBounds k u = w := fun u =>
      Array.setIfInBounds_eq_of_size_le (show w.size ≤ k by omega)
    simp only [e]

theorem set_comm' (w : Array UInt32) (i j : Nat) (u v : UInt32) (h : i ≠ j) :
    (w.set! i u).set! j v = (w.set! j v).set! i u := by
  simp only [Array.set!_eq_setIfInBounds]
  exact Array.setIfInBounds_comm _ _ h

theorem sk_set (sx x0 n) : ∀ (k m : Nat) (w : Array UInt32) (j : Nat) (v : UInt32), k ≤ j →
    sk sx x0 n k m (w.set! j v) = (sk sx x0 n k m w).set! j v := by
  intro k
  induction k with
  | zero => intro m w j v _; rfl
  | succ k ih =>
    intro m w j v h
    simp only [sk]
    split
    · rfl
    · rw [get_set_ne _ _ _ _ (by omega), set_comm' _ _ _ _ _ (by omega : j ≠ k),
        ih _ _ _ _ (by omega)]

theorem sk_sat (sx x0 a b) : ∀ (k m : Nat) (w : Array UInt32), m + 8 ≤ x0 + a →
    sk sx x0 a k m w = sk sx x0 (a + b) k m w := by
  intro k
  induction k with
  | zero => intro m w _; rfl
  | succ k ih =>
    intro m w h
    simp only [sk]
    split
    · rfl
    · have e : min (min (sx.get! k).toNat m + 8 - x0) a = min (min (sx.get! k).toNat m + 8 - x0) (a + b) := by
        omega
      rw [e]
      exact ih _ _ (by omega)

theorem sk_add (sx x0 a b) : ∀ (k m : Nat) (w : Array UInt32),
    sk sx (x0 + a) b k m (sk sx x0 a k m w) = sk sx x0 (a + b) k m w := by
  intro k
  induction k with
  | zero => intro m w; rfl
  | succ k ih =>
    intro m w
    simp only [sk]
    by_cases h1 : min (sx.get! k).toNat m + 8 ≤ x0
    · rw [if_pos h1, if_pos h1, if_pos (by omega)]
    rw [if_neg h1, if_neg h1]
    by_cases h2 : min (sx.get! k).toNat m + 8 ≤ x0 + a
    · rw [if_pos h2]
      have e : min (min (sx.get! k).toNat m + 8 - x0) a = min (min (sx.get! k).toNat m + 8 - x0) (a + b) := by
        omega
      rw [e]
      exact sk_sat sx x0 a b _ _ _ h2
    rw [if_neg h2]
    have ea : min (min (sx.get! k).toNat m + 8 - x0) a = a := by omega
    have eb : a + min (min (sx.get! k).toNat m + 8 - (x0 + a)) b
        = min (min (sx.get! k).toNat m + 8 - x0) (a + b) := by omega
    rw [ea, sk_set sx x0 a k _ w k _ (Nat.le_refl _),
      set_get_set _ _ _ (fun u => sh u (min (min (sx.get! k).toNat m + 8 - (x0 + a)) b)),
      sh_sh, eb, sk_set sx (x0 + a) b k _ _ k _ (Nat.le_refl _), ih,
      sk_set sx x0 (a + b) k _ w k _ (Nat.le_refl _)]

theorem i32_nat (n : Nat) (h : n < 2 ^ 31) : (n.toInt32).toInt = n := by
  show (Int32.ofNat n).toInt = n
  rw [← Int32.ofInt_eq_ofNat, Int32.toInt_ofInt_of_le] <;> omega

theorem i32_u32 (c : Int32) (h : 0 ≤ c.toInt) : c.toUInt32.toNat = c.toInt.toNat := by
  have e : c.toInt = c.toBitVec.toInt := rfl
  have e2 : c.toUInt32.toNat = c.toBitVec.toNat := rfl
  rw [e2, e]
  rw [e] at h
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  have := c.toBitVec.isLt
  split <;> rename_i c' <;> simp only [c', if_true, if_false] at h <;> omega

theorem skip_loop_eq (x0 : Int32) (n : UInt32) (X N : Nat) (hx : x0.toInt = X) (hX : X ≤ 255)
    (hn : n.toNat = N) (hN : N ≤ 255) : ∀ (fuel k m : Nat) (i minx : Int32) (p : Core), k < fuel → k ≤ 255 →
    i.toInt = (k : Int) - 1 → minx.toInt = m → m ≤ 1000 →
    skip_loop x0 n fuel i minx p = { p with sp_word := sk p.sp_x X N k m p.sp_word } := by
  intro fuel
  induction fuel with
  | zero => intro k m i minx p h; exfalso; omega
  | succ fuel ih =>
    intro k m i minx p hf hk hi hm hm'
    have z : (0 : Int32).toInt = 0 := rfl
    have e8 : (8 : Int32).toInt = 8 := rfl
    cases k with
    | zero =>
      have : ¬ i ≥ 0 := by
        intro c; have := Int32.le_iff_toInt_le.mp c; omega
      simp only [skip_loop, if_neg this, sk]
    | succ k =>
      have hge : i ≥ 0 := Int32.le_iff_toInt_le.mpr (by omega)
      have hik : i.toInt.toNat = k := by omega
      have hb : (p.sp_x.get! k).toNat < 256 := (p.sp_x.get! k).toNat_lt
      have hsx : ((p.sp_x.get! k).toNat.toInt32).toInt = (p.sp_x.get! k).toNat := i32_nat _ (by omega)
      have hmin : (if (p.sp_x.get! k).toNat.toInt32 < minx then (p.sp_x.get! k).toNat.toInt32 else minx).toInt
          = (min (p.sp_x.get! k).toNat m : Nat) := by
        split
        · rename_i c
          have := Int32.lt_iff_toInt_lt.mp c
          omega
        · rename_i c
          have := mt Int32.lt_iff_toInt_lt.mpr c
          omega
      simp only [skip_loop, if_pos hge, hik, sk]
      generalize hmx : (if (p.sp_x.get! k).toNat.toInt32 < minx then (p.sp_x.get! k).toNat.toInt32 else minx) = mx at hmin
      have hmm : min (p.sp_x.get! k).toNat m ≤ 255 := by omega
      have hcnt : (mx + 8 - x0).toInt = (min (p.sp_x.get! k).toNat m : Nat) + 8 - (X : Int) := by
        rw [Int32.toInt_sub, Int32.toInt_add, e8, hmin, hx,
          Int.bmod_eq_of_le (n := ((min (p.sp_x.get! k).toNat m : Nat) : Int) + 8) (by omega) (by omega),
          Int.bmod_eq_of_le (by omega) (by omega)]
      by_cases hc : min (p.sp_x.get! k).toNat m + 8 ≤ X
      · have : mx + 8 - x0 ≤ 0 := Int32.le_iff_toInt_le.mpr (by omega)
        rw [if_pos this, if_pos hc]
      · have : ¬ mx + 8 - x0 ≤ 0 := by
          intro c; have := Int32.le_iff_toInt_le.mp c; omega
        rw [if_neg this, if_neg hc]
        have hcu : (mx + 8 - x0).toUInt32.toNat = min (p.sp_x.get! k).toNat m + 8 - X := by
          rw [i32_u32 _ (by omega), hcnt]; omega
        have hmc : (if (mx + 8 - x0).toUInt32 > n then n else (mx + 8 - x0).toUInt32).toNat
            = min (min (p.sp_x.get! k).toNat m + 8 - X) N := by
          split
          · rename_i c
            have := UInt32.lt_iff_toNat_lt.mp c
            omega
          · rename_i c
            have := mt UInt32.lt_iff_toNat_lt.mpr c
            omega
        generalize (if (mx + 8 - x0).toUInt32 > n then n else (mx + 8 - x0).toUInt32) = c at hmc
        have h2 : (2 * c).toNat = 2 * min (min (p.sp_x.get! k).toNat m + 8 - X) N := by
          have e2 : (2 : UInt32).toNat = 2 := rfl
          rw [UInt32.toNat_mul, hmc, e2]; omega
        rw [shr_if _ _ _ h2]
        have hi1 : (i - 1).toInt = (k : Int) - 1 := by
          have e1 : (1 : Int32).toInt = 1 := rfl
          rw [Int32.toInt_sub, e1, Int.bmod_eq_of_le] <;> omega
        rw [ih k (min (p.sp_x.get! k).toNat m) (i - 1) mx _ (by omega) (by omega) hi1 hmin (by omega)]

/-- `n` pixels without r717's: `skip_pixels` by a `Nat`. -/
def skipN (n : Nat) (p : Core) : Core :=
  { p with sp_word := sk p.sp_x p.xpos.toNat n p.next_sprite.toNat 1000 p.sp_word,
           xpos := p.xpos + n.toUInt8, tileword := sh p.tileword n }

theorem skip_pixels_skipN (p : Core) (n : UInt32) (h : n.toNat ≤ 255) : skip_pixels p n = skipN n.toNat p := by
  have hx : p.xpos.toNat < 256 := p.xpos.toNat_lt
  have hk : p.next_sprite.toNat < 256 := p.next_sprite.toNat_lt
  have hi : (p.next_sprite.toNat.toInt32 - 1).toInt = (p.next_sprite.toNat : Int) - 1 := by
    have e1 : (1 : Int32).toInt = 1 := rfl
    rw [Int32.toInt_sub, e1, i32_nat _ (by omega), Int.bmod_eq_of_le] <;> omega
  unfold skip_pixels skipN
  simp only []
  rw [skip_loop_eq p.xpos.toNat.toInt32 n p.xpos.toNat n.toNat (i32_nat _ (by omega)) (by omega) rfl h
    (p.next_sprite.toNat + 1) p.next_sprite.toNat 1000 _ 1000 p (by omega) (by omega) hi rfl (by omega)]
  have h2 : (2 * n).toNat = 2 * n.toNat := by
    have e2 : (2 : UInt32).toNat = 2 := rfl
    rw [UInt32.toNat_mul, e2]; omega
  have en : n.toUInt8 = n.toNat.toUInt8 := by
    apply UInt8.toNat_inj.mp
    simp
  simp only [shr_if _ _ _ h2, en]

theorem u8_nat (n : Nat) (h : n < 256) : (n.toUInt8).toNat = n := by
  simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

theorem xpos_add (x : UInt8) (n : Nat) (h : x.toNat + n < 256) : (x + n.toUInt8).toNat = x.toNat + n := by
  rw [UInt8.toNat_add, u8_nat n (by omega)]
  exact Nat.mod_eq_of_lt h

theorem skipN_skipN (a b : Nat) (p : Core) (h : p.xpos.toNat + a < 256) (h' : p.xpos.toNat + a + b < 256) :
    skipN b (skipN a p) = skipN (a + b) p := by
  have e : (p.xpos + a.toUInt8).toNat = p.xpos.toNat + a := xpos_add _ _ h
  have ex : p.xpos + a.toUInt8 + b.toUInt8 = p.xpos + (a + b).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [xpos_add _ _ (by omega), e, xpos_add _ _ (by omega)]; omega
  unfold skipN
  simp only [e, ex, sh_sh, sk_add]

/-! ## No sprite or window start in the next `n` pixels -/

structure Clear (p : Core) (n : Nat) : Prop where
  r : p.r717_pixels = false
  wd : p.win_draw_state &&& WIN_DRAW_START = 0
  spr : p.xpos.toNat + n ≤ (p.sp_x.get! p.next_sprite.toNat).toNat
  win : (p.we_master || (p.wy2 == p.ly && win_en p)) = true → p.wx.toNat < 167 → p.xpos.toNat ≤ p.wx.toNat →
    p.xpos.toNat + n ≤ p.wx.toNat
  fin : p.xpos.toNat + n ≤ 168

theorem check_win_clear (p : Core) (h : p.win_draw_state &&& WIN_DRAW_START = 0) :
    check_win p = (p, false) := by
  unfold check_win
  rw [h]; rfl

theorem pp_win_clear {p : Core} {n} (h : Clear p n) (hn : 0 < n) : pp_win p = p := by
  have hx : p.xpos.toNat < 256 := p.xpos.toNat_lt
  have hw : p.wx.toNat < 256 := p.wx.toNat_lt
  unfold pp_win
  simp only []
  split
  · rename_i c
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at c
    obtain ⟨⟨c1, c2⟩, c3⟩ := c
    have e1 := congrArg Int32.toInt c1
    rw [i32_nat _ (by omega), i32_nat _ (by omega)] at e1
    have c3' := Int32.lt_iff_toInt_lt.mp c3
    have e167 : (167 : Int32).toInt = 167 := rfl
    rw [i32_nat _ (by omega), e167] at c3'
    have := h.win c2 (by omega) (by omega)
    exfalso; omega
  · rfl

theorem spr_ne {p : Core} {n} (h : Clear p n) (hn : 0 < n) :
    (p.sp_x.get! p.next_sprite.toNat == p.xpos) = false := by
  apply beq_false_of_ne
  intro c
  have := h.spr
  rw [c] at this
  omega

theorem shift_eq_sk (p : Core) (xp : Nat) (hx : xp ≤ 255) :
    ∀ (fuel k m : Nat) (i : Int32) (w : Array UInt32), k ≤ fuel → k ≤ 255 → i.toInt = (k : Int) - 1 → xp < m + 8 →
    shift_loop xp.toInt32 fuel i { p with sp_word := w } = { p with sp_word := sk p.sp_x xp 1 k m w } := by
  intro fuel
  induction fuel with
  | zero =>
    intro k m i w h _ _ _
    have : k = 0 := by omega
    subst this; rfl
  | succ fuel ih =>
    intro k m i w hf hk hi hm
    have z : (0 : Int32).toInt = 0 := rfl
    have e8 : (8 : Int32).toInt = 8 := rfl
    cases k with
    | zero =>
      have : ¬ i ≥ 0 := by
        intro c; have := Int32.le_iff_toInt_le.mp c; omega
      simp [shift_loop, this, sk]
    | succ k =>
      have hge : i ≥ 0 := Int32.le_iff_toInt_le.mpr (by omega)
      have hik : i.toInt.toNat = k := by omega
      have hb : (p.sp_x.get! k).toNat < 256 := (p.sp_x.get! k).toNat_lt
      have hsx : ((p.sp_x.get! k).toNat.toInt32).toInt = (p.sp_x.get! k).toNat := i32_nat _ (by omega)
      have h8 : (xp.toInt32 - 8).toInt = (xp : Int) - 8 := by
        rw [Int32.toInt_sub, e8, i32_nat _ (by omega), Int.bmod_eq_of_le] <;> omega
      have hcond : (i ≥ 0 && (p.sp_x.get! i.toInt.toNat).toNat.toInt32 > xp.toInt32 - 8)
          = decide (xp < (p.sp_x.get! k).toNat + 8) := by
        rw [hik, decide_eq_true hge, Bool.true_and]
        apply decide_eq_decide.mpr
        show xp.toInt32 - 8 < _ ↔ _
        rw [Int32.lt_iff_toInt_lt, h8, hsx]; constructor <;> intro _ <;> omega
      simp only [shift_loop, sk]
      rw [hcond]
      by_cases hc : xp < (p.sp_x.get! k).toNat + 8
      · have hsk : ¬ min (p.sp_x.get! k).toNat m + 8 ≤ xp := by omega
        have e1 : min (min (p.sp_x.get! k).toNat m + 8 - xp) 1 = 1 := by omega
        rw [decide_eq_true hc, if_pos rfl, if_neg hsk, e1, hik]
        have hs : w[k]! >>> (2 : UInt32) = sh w[k]! 1 := by
          rw [← shr_if w[k]! 2 1 rfl, if_neg (by decide)]
        rw [hs]
        have hi1 : (i - 1).toInt = (k : Int) - 1 := by
          have e1 : (1 : Int32).toInt = 1 := rfl
          rw [Int32.toInt_sub, e1, Int.bmod_eq_of_le] <;> omega
        exact ih k (min (p.sp_x.get! k).toNat m) (i - 1) _ (by omega) (by omega) hi1 (by omega)
      · rw [decide_eq_false hc, if_neg (by simp), if_pos (by omega)]

theorem plot_clear {p : Core} {n} (h : Clear p n) (hn : 0 < n) : plot_pixel p = skipN 1 p := by
  have hx : p.xpos.toNat < 256 := p.xpos.toNat_lt
  have hk : p.next_sprite.toNat < 256 := p.next_sprite.toNat_lt
  have hi : (p.next_sprite.toNat.toInt32 - 1).toInt = (p.next_sprite.toNat : Int) - 1 := by
    have e1 : (1 : Int32).toInt = 1 := rfl
    rw [Int32.toInt_sub, e1, i32_nat _ (by omega), Int.bmod_eq_of_le] <;> omega
  rw [plot_pixel_eq p h.r, pp_win_clear h hn]
  unfold shift_sprites
  have e : shift_loop p.xpos.toNat.toInt32 ((p.next_sprite.toNat.toInt32 - 1).toInt.toNat + 1)
        (p.next_sprite.toNat.toInt32 - 1) p
      = { p with sp_word := sk p.sp_x p.xpos.toNat 1 p.next_sprite.toNat 1000 p.sp_word } :=
    shift_eq_sk p p.xpos.toNat (by omega) ((p.next_sprite.toNat.toInt32 - 1).toInt.toNat + 1)
      p.next_sprite.toNat 1000 (p.next_sprite.toNat.toInt32 - 1) p.sp_word (by rw [hi]; omega) (by omega) hi (by omega)
  rw [e]
  have ht : p.tileword >>> 2 = sh p.tileword 1 := by
    rw [← shr_if p.tileword 2 1 rfl, if_neg (by decide)]
  have hx1 : p.xpos + 1 = p.xpos + (1 : Nat).toUInt8 := rfl
  unfold skipN
  rw [ht, hx1]

theorem ifns_clear {p : Core} {n} (h : Clear p n) (hn : 0 < n) : plot_pixel_if_no_sprite p = skipN 1 p := by
  unfold plot_pixel_if_no_sprite
  rw [spr_ne h hn]
  exact plot_clear h hn

end Ratboy.Ppu.CatchUp

namespace Ratboy.Ppu.CatchUp
open Ratboy.Ppu Ratboy.Ppu.Render

/-! ## The tile states at once -/

/-- The tile state `f<k>` (`Tile5` from 5 on). -/
def st (k : Nat) : PState :=
  match k with
  | 0 => .Tile0
  | 1 => .Tile1
  | 2 => .Tile2
  | 3 => .Tile3
  | 4 => .Tile4
  | _ => .Tile5

/-- What state `f<s>` latches. -/
def latch1 (s : Nat) (p : Core) : Core :=
  if s = 0 then f0_pre p else if s = 2 then f2_pre p else if s = 4 then f4_pre p else p

/-- What the states `f<s> .. f<s+n-1>` latch. -/
def latch (s n : Nat) (p : Core) : Core :=
  let p := if s = 0 then f0_pre p else p
  let p := if s ≤ 2 ∧ 2 ≤ s + n - 1 then f2_pre p else p
  if s ≤ 4 ∧ 4 ≤ s + n - 1 then f4_pre p else p

/-- Where `tile_end` stops the tile. -/
def tend (s : Nat) (p : Core) : Nat := if s = 0 then min 168 (p.xpos.toNat + 8) else p.endx.toNat

def npix (s : Nat) (p : Core) : Nat := min (tend s p - p.xpos.toNat) (p.cycles.toInt.toNat + 1)

def finish (s e pixels n : Nat) (q : Core) : Core :=
  if n = pixels then
    if 168 ≤ e then xpos_end { q with cycles := q.cycles - (n.toUInt64.toInt64 - 1) }
    else { q with cycles := q.cycles - n.toUInt64.toInt64, state := PState.Tile0 }
  else { q with cycles := q.cycles - n.toUInt64.toInt64, state := st (min (s + n) 5) }

def T (s : Nat) (p : Core) : Core :=
  finish s (tend s p) (tend s p - p.xpos.toNat) (npix s p) (skipN (npix s p) (latch s (npix s p) p))

theorem of_nat_succ (m : Nat) : (m + 1).toUInt64.toInt64 = m.toUInt64.toInt64 + 1 := by
  show Int64.ofNat (m + 1) = Int64.ofNat m + 1
  rw [Int64.ofNat_add]; rfl

theorem sub_sub' (a b c : Int64) : a - b - c = a - (b + c) := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_sub, Int64.toBitVec_add]
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.sub_eq_add_neg, BitVec.add_assoc]

theorem sub_m1 (c : Int64) (m : Nat) : c - 1 - m.toUInt64.toInt64 = c - (m + 1).toUInt64.toInt64 := by
  rw [sub_sub', of_nat_succ, Int64.add_comm]

theorem sub_m2 (c : Int64) (m : Nat) :
    c - 1 - (m.toUInt64.toInt64 - 1) = c - ((m + 1).toUInt64.toInt64 - 1) := by
  rw [of_nat_succ, Int64.add_sub_cancel]
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_sub]
  have key : ∀ c a o : BitVec 64, c - o - (a - o) = c - a := by
    intro c a o
    apply BitVec.eq_of_toNat_eq
    have := c.isLt; have := a.isLt; have := o.isLt
    simp only [BitVec.toNat_sub]
    omega
  exact key _ _ _

theorem one_m1 (c : Int64) : c - ((1 : Nat).toUInt64.toInt64 - 1) = c := by
  have : (1 : Nat).toUInt64.toInt64 - 1 = 0 := by decide
  rw [this, Int64.sub_zero]

theorem f0_pre_eq (p : Core) : ∃ tw at' ex r1 na,
    f0_pre p = { p with tileword := tw, attrib := at', endx := ex, reg1 := r1, nattrib := na } := by
  unfold f0_pre
  simp only []
  split <;> exact ⟨_, _, _, _, _, rfl⟩

theorem f0_pre_endx (p : Core) : (f0_pre p).endx.toNat = min 168 (p.xpos.toNat + 8) := by
  have e : (f0_pre p).endx
      = (if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8).toUInt8 := by
    unfold f0_pre
    simp only []
    split <;> rfl
  have hx : p.xpos.toNat < 256 := p.xpos.toNat_lt
  have h8 : (p.xpos.toUInt32 + 8).toNat = p.xpos.toNat + 8 := by
    have e8 : (8 : UInt32).toNat = 8 := rfl
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32, e8]; omega
  have e168 : XPOS_END.toNat = 168 := rfl
  rw [e, UInt32.toNat_toUInt8]
  split
  · rename_i c
    have := UInt32.le_iff_toNat_le.mp c
    omega
  · rename_i c
    have := mt UInt32.le_iff_toNat_le.mpr c
    omega

theorem latch1_eq (s : Nat) (p : Core) : ∃ tw at' ex r0 r1 na nt,
    latch1 s p = { p with tileword := tw, attrib := at', endx := ex, reg0 := r0, reg1 := r1, nattrib := na,
                          ntileword := nt } := by
  unfold latch1
  split
  · obtain ⟨tw, a, ex, r1, na, h⟩ := f0_pre_eq p
    exact ⟨tw, a, ex, p.reg0, r1, na, p.ntileword, h⟩
  split
  · exact ⟨_, _, _, _, _, _, _, rfl⟩
  split
  · exact ⟨_, _, _, _, _, _, _, rfl⟩
  · exact ⟨_, _, _, _, _, _, _, rfl⟩

theorem latch1_keep (s : Nat) (p : Core) :
    (latch1 s p).xpos = p.xpos ∧ (latch1 s p).cycles = p.cycles ∧ (latch1 s p).state = p.state := by
  obtain ⟨tw, a, ex, r0, r1, na, nt, h⟩ := latch1_eq s p
  rw [h]; exact ⟨rfl, rfl, rfl⟩

theorem latch1_clear (s : Nat) {p : Core} {n} (h : Clear p n) : Clear (latch1 s p) n := by
  obtain ⟨tw, a, ex, r0, r1, na, nt, e⟩ := latch1_eq s p
  rw [e]; exact ⟨h.r, h.wd, h.spr, h.win, h.fin⟩

theorem latch1_endx (s : Nat) (hs : s ≤ 4) (p : Core) : (latch1 s p).endx.toNat = tend s p := by
  unfold latch1 tend
  split
  · exact f0_pre_endx p
  split
  · rfl
  split <;> rfl

theorem latch_one (s : Nat) (hs : s ≤ 4) (p : Core) : latch s 1 p = latch1 s p := by
  have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases h with h | h | h | h | h <;> subst h <;> rfl

theorem latch_succ (s : Nat) (hs : s ≤ 4) (p : Core) (n : Nat) (hn : 1 ≤ n) :
    latch s (n + 1) p = latch (s + 1) n (latch1 s p) := by
  have h : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases h with h | h | h | h | h <;> subst h <;> unfold latch latch1 <;>
    simp (config := {decide := false}) only [Nat.reduceAdd, Nat.reduceEqDiff, Nat.reduceLeDiff, if_true, if_false,
      true_and, false_and, Nat.zero_add, Nat.le_refl, Nat.zero_le]
  · -- s = 0
    have e1 : (2 ≤ n + 1 - 1) = (2 ≤ 1 + n - 1) := by apply propext; constructor <;> intro _ <;> omega
    have e2 : (4 ≤ n + 1 - 1) = (4 ≤ 1 + n - 1) := by apply propext; constructor <;> intro _ <;> omega
    simp only [e1, e2]
  · have e1 : (2 ≤ 1 + (n + 1) - 1) = (2 ≤ 2 + n - 1) := by apply propext; constructor <;> intro _ <;> omega
    have e2 : (4 ≤ 1 + (n + 1) - 1) = (4 ≤ 2 + n - 1) := by apply propext; constructor <;> intro _ <;> omega
    simp only [e1, e2]
  · have e1 : 2 ≤ 2 + (n + 1) - 1 := by omega
    have e2 : (4 ≤ 2 + (n + 1) - 1) = (4 ≤ 3 + n - 1) := by apply propext; constructor <;> intro _ <;> omega
    simp only [e1, e2, if_true]
  · have e2 : (4 ≤ 3 + (n + 1) - 1) = (4 ≤ 4 + n - 1) := by apply propext; constructor <;> intro _ <;> omega
    simp only [e2]
  · have e2 : 4 ≤ 4 + (n + 1) - 1 := by omega
    simp only [e2, if_true]

theorem latch_skip (s n : Nat) (hs : 1 ≤ s) (p : Core) (C : Int64) (S : PState) :
    latch s n { skipN 1 p with cycles := C, state := S } = { skipN 1 (latch s n p) with cycles := C, state := S } := by
  have h0 : ¬ s = 0 := by omega
  unfold latch
  simp only [if_neg h0]
  by_cases h1 : s ≤ 2 ∧ 2 ≤ s + n - 1 <;> by_cases h2 : s ≤ 4 ∧ 4 ≤ s + n - 1 <;>
    simp only [h1, h2, and_self, if_true, if_false] <;> rfl

theorem tile_inc_clear {p : Core} {n} (h : Clear p n) (hn : 0 < n) (nx : PState) :
    tile_inc p nx = if (skipN 1 p).xpos.toNat = 168 then xpos_end (skipN 1 p) else next_call (skipN 1 p) 1 nx := by
  unfold tile_inc
  simp only [ifns_clear h hn]
  have e : ((skipN 1 p).xpos.toUInt32 == XPOS_END) = decide ((skipN 1 p).xpos.toNat = 168) := by
    apply Bool.eq_iff_iff.mpr
    rw [beq_iff_eq, decide_eq_true_eq, ← UInt32.toNat_inj, UInt8.toNat_toUInt32]
    exact Iff.rfl
  rw [e]
  simp only [decide_eq_true_eq]

theorem dstate_tile (s : Nat) (hs : s ≤ 4) (p : Core) (hst : p.state = st s) (h : Clear p 1) :
    dispatch_state p = tile_inc (latch1 s p) (st (s + 1)) := by
  have cw := check_win_clear p h.wd
  have h' : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
  rcases h' with h' | h' | h' | h' | h' <;> subst h' <;> unfold dispatch_state <;> rw [hst] <;> simp only [st]
  · rw [tile_f0_eq p h.r]; unfold cwq; rw [cw]; rfl
  · unfold tile_simple; rw [cw]; rfl
  · unfold tile_f2; rw [cw]; rfl
  · unfold tile_simple; rw [cw]; rfl
  · unfold tile_f4; rw [cw]; rfl

theorem sloop_one (p : Core) (h : 0 ≤ p.cycles.toInt) : sloop 1 p = dispatch_state p := by
  have : p.cycles ≥ 0 := (ge0 _).mpr h
  simp only [sloop, if_pos this]

theorem clear_mono {p : Core} {n m : Nat} (h : Clear p n) (hm : m ≤ n) : Clear p m := by
  refine ⟨h.r, h.wd, ?_, ?_, ?_⟩
  · have := h.spr; omega
  · intro a b c; have := h.win a b c; omega
  · have := h.fin; omega

theorem clear_adv {p : Core} {n : Nat} (h : Clear p n) (q : Core) (m a : Nat) (ham : a + m ≤ n)
    (e1 : q.r717_pixels = p.r717_pixels) (e2 : q.win_draw_state = p.win_draw_state) (e3 : q.sp_x = p.sp_x)
    (e4 : q.next_sprite = p.next_sprite) (e5 : q.we_master = p.we_master) (e6 : q.wy2 = p.wy2)
    (e7 : q.ly = p.ly) (e8 : q.lcdc = p.lcdc) (e9 : q.wx = p.wx) (ex : q.xpos.toNat = p.xpos.toNat + a) :
    Clear q m := by
  refine ⟨e1 ▸ h.r, e2 ▸ h.wd, ?_, ?_, ?_⟩
  · rw [e3, e4, ex]; have := h.spr; omega
  · unfold win_en
    rw [e5, e6, e7, e8, e9, ex]
    intro c1 c2 c3
    have := h.win c1 c2 (by omega); omega
  · rw [ex]; have := h.fin; omega

theorem adv_fields (q : Core) (c : Int64) (s : PState) :
    let r := next_call (skipN 1 q) c s
    r.r717_pixels = q.r717_pixels ∧ r.win_draw_state = q.win_draw_state ∧ r.sp_x = q.sp_x ∧
    r.next_sprite = q.next_sprite ∧ r.we_master = q.we_master ∧ r.wy2 = q.wy2 ∧ r.ly = q.ly ∧
    r.lcdc = q.lcdc ∧ r.wx = q.wx := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The pixel loop of `tile_f5`. -/
theorem f5_loop_eq : ∀ (n F : Nat) (p : Core), n ≤ F → Clear p n → p.state = PState.Tile5 →
    0 ≤ p.cycles.toInt → p.endx.toNat ≤ 168 → p.xpos.toNat < p.endx.toNat →
    n = min (p.endx.toNat - p.xpos.toNat) (p.cycles.toInt.toNat + 1) →
    tile_f5_loop p.endx F p = finish 5 p.endx.toNat (p.endx.toNat - p.xpos.toNat) n (skipN n p) := by
  intro n
  induction n with
  | zero => intro F p _ _ _ _ _ hx hn; exfalso; omega
  | succ n ih =>
    intro F p hF h hs hc he hx hn
    cases F with
    | zero => exfalso; omega
    | succ F =>
      have h1 : Clear p 1 := clear_mono h (by omega)
      have cw := check_win_clear p h.wd
      have sp := spr_ne h1 (by omega)
      have f5 : f5p p = skipN 1 p := by
        unfold f5p; rw [sp]; exact plot_clear h1 (by omega)
      have hxq : (skipN 1 p).xpos.toNat = p.xpos.toNat + 1 := xpos_add p.xpos 1 (by omega)
      have hbeq : ((skipN 1 p).xpos == p.endx) = decide (p.xpos.toNat + 1 = p.endx.toNat) := by
        apply Bool.eq_iff_iff.mpr
        rw [beq_iff_eq, decide_eq_true_eq, ← UInt8.toNat_inj, hxq]
      rw [f5_loop_succ, cw]
      simp only [Bool.false_eq_true, if_false, sp, Bool.false_and, f5, hbeq, decide_eq_true_eq]
      by_cases hend : p.xpos.toNat + 1 = p.endx.toNat
      · have n0 : n = 0 := by omega
        subst n0
        have hp : p.endx.toNat - p.xpos.toNat = 0 + 1 := by omega
        have h168 : (p.endx.toUInt32 < XPOS_END) ↔ p.endx.toNat < 168 := by
          rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]; exact Iff.rfl
        rw [if_pos hend]
        unfold finish
        rw [if_pos hp.symm]
        by_cases hlt : p.endx.toNat < 168
        · rw [if_pos (h168.mpr hlt), if_neg (by omega : ¬ 168 ≤ p.endx.toNat)]
          rfl
        · rw [if_neg (mt h168.mp hlt), if_pos (by omega : 168 ≤ p.endx.toNat), one_m1]
      · rw [if_neg hend]
        have ec : (skipN 1 p).cycles = p.cycles := rfl
        have es : (skipN 1 p).state = PState.Tile5 := hs
        have c1 : (p.cycles - 1).toInt = p.cycles.toInt - 1 := sub1_toInt _ hc
        have hlt0 : ((next_call (skipN 1 p) 1 (skipN 1 p).state).cycles < 0) ↔ p.cycles.toInt = 0 := by
          show p.cycles - 1 < 0 ↔ _
          rw [lt0, c1]; constructor <;> intro _ <;> omega
        simp only [hlt0]
        clear hlt0
        by_cases h0 : p.cycles.toInt = 0
        · have n0 : n = 0 := by omega
          subst n0
          rw [if_pos h0]
          unfold finish
          rw [if_neg (by omega : ¬ 0 + 1 = p.endx.toNat - p.xpos.toNat), es]
          rfl
        · rw [if_neg h0]
          have hn1 : 1 ≤ n := by omega
          have hcl : Clear (next_call (skipN 1 p) 1 (skipN 1 p).state) n :=
            clear_adv h _ n 1 (by omega) rfl rfl rfl rfl rfl rfl rfl rfl rfl hxq
          have ex : (next_call (skipN 1 p) 1 (skipN 1 p).state).xpos.toNat = p.xpos.toNat + 1 := hxq
          have ecy : (next_call (skipN 1 p) 1 (skipN 1 p).state).cycles.toInt = p.cycles.toInt - 1 := c1
          have := ih F (next_call (skipN 1 p) 1 (skipN 1 p).state) (by omega) hcl es (by omega) he
            (by show _ < p.endx.toNat; omega)
            (by show n = min (p.endx.toNat - _) _; omega)
          rw [show (next_call (skipN 1 p) 1 (skipN 1 p).state).endx = p.endx from rfl] at this
          rw [this, ex]
          have esk : skipN n (next_call (skipN 1 p) 1 (skipN 1 p).state)
              = { skipN (n + 1) p with cycles := p.cycles - 1, state := PState.Tile5 } := by
            have e : skipN n (skipN 1 p) = skipN (n + 1) p := by
              rw [Nat.add_comm]; exact skipN_skipN 1 n p (by omega) (by have := h.fin; omega)
            rw [es, ← e]; rfl
          rw [esk]
          unfold finish
          have hpix : (n = p.endx.toNat - (p.xpos.toNat + 1)) = (n + 1 = p.endx.toNat - p.xpos.toNat) := by
            apply propext; constructor <;> intro _ <;> omega
          have hsk : (skipN (n + 1) p).cycles = p.cycles := rfl
          simp only [hpix, sub_m1, sub_m2, hsk]
          have e5 : min (5 + n) 5 = min (5 + (n + 1)) 5 := by omega
          rw [e5]
          rfl

/-- Keeps a hypothesis with implications out of `omega`'s sight (it would use `Classical.choice`). -/
def Hid (P : Prop) : Prop := P

/-- From `Tile::f<s>` on, the fast path's state is some states of the machine. -/
theorem T_run : ∀ (k s : Nat) (p : Core), s + k = 5 → p.state = st s → Clear p (npix s p) →
    0 ≤ p.cycles.toInt → tend s p ≤ 168 → p.xpos.toNat < tend s p →
    (1 ≤ s → s ≤ 4 → tend s p = 168 ∨ p.xpos.toNat + (6 - s) ≤ tend s p) →
    ∃ j, 0 < j ∧ T s p = sloop j p := by
  intro k
  induction k with
  | zero =>
    intro s p hsk hst h hc he hx _
    have s5 : s = 5 := by omega
    subst s5
    refine ⟨1, by omega, ?_⟩
    have et : tend 5 p = p.endx.toNat := rfl
    have en : npix 5 p = min (p.endx.toNat - p.xpos.toNat) (p.cycles.toInt.toNat + 1) := rfl
    have hst' : p.state = PState.Tile5 := hst
    have hd : dispatch_state p = tile_f5 p := by unfold dispatch_state; rw [hst']
    have hf : tile_f5 p = tile_f5_loop p.endx 512 p := by
      have : ({ p with state := PState.Tile5 } : Core) = p := by rw [← hst']
      show tile_f5_loop p.endx 512 { p with state := PState.Tile5 } = _
      rw [this]
    have hl : latch 5 (npix 5 p) p = p := rfl
    have he' : p.endx.toNat ≤ 168 := et ▸ he
    rw [sloop_one p hc, hd, hf,
      f5_loop_eq (npix 5 p) 512 p (by omega) h hst' hc he' (et ▸ hx) en]
    unfold T
    rw [hl, et]
  | succ k ih =>
    intro s p hsk hst h hc he hx hinv
    replace hinv : Hid (1 ≤ s → s ≤ 4 → tend s p = 168 ∨ p.xpos.toNat + (6 - s) ≤ tend s p) := hinv
    have hs : s ≤ 4 := by omega
    have hn1 : 1 ≤ npix s p := by unfold npix; omega
    have h1 : Clear p 1 := clear_mono h hn1
    have hl := latch1_clear s h1
    have hlk := latch1_keep s p
    have hxq : (skipN 1 (latch1 s p)).xpos.toNat = p.xpos.toNat + 1 := by
      have := h1.fin
      have e := xpos_add (latch1 s p).xpos 1 (by rw [hlk.1]; omega)
      rw [hlk.1] at e
      exact (show (skipN 1 (latch1 s p)).xpos = (latch1 s p).xpos + (1 : Nat).toUInt8 from rfl) ▸ hlk.1 ▸ e
    have hd := dstate_tile s hs p hst h1
    rw [tile_inc_clear hl (by omega), hxq] at hd
    have hcq : (skipN 1 (latch1 s p)).cycles = p.cycles := hlk.2.1
    by_cases h168 : p.xpos.toNat + 1 = 168
    · refine ⟨1, by omega, ?_⟩
      rw [sloop_one p hc, hd, if_pos h168]
      have te : tend s p = 168 := by omega
      have np : npix s p = 1 := by unfold npix; omega
      have pix : tend s p - p.xpos.toNat = 1 := by omega
      unfold T finish
      rw [pix, np, latch_one s hs, te, if_pos rfl, if_pos (Nat.le_refl _), one_m1]
    · rw [if_neg h168] at hd
      have pix2 : 2 ≤ tend s p - p.xpos.toNat := by
        by_cases s0 : s = 0
        · subst s0
          have : tend 0 p = min 168 (p.xpos.toNat + 8) := rfl
          omega
        · have := hinv (by omega) hs; omega
      have c1 : (p.cycles - 1).toInt = p.cycles.toInt - 1 := sub1_toInt _ hc
      by_cases h0 : p.cycles.toInt = 0
      · refine ⟨1, by omega, ?_⟩
        rw [sloop_one p hc, hd]
        have np : npix s p = 1 := by unfold npix; omega
        unfold T finish
        rw [np, latch_one s hs, if_neg (by omega : ¬ 1 = tend s p - p.xpos.toNat)]
        have e : min (s + 1) 5 = s + 1 := by omega
        rw [e, show next_call (skipN 1 (latch1 s p)) 1 (st (s + 1))
          = { skipN 1 (latch1 s p) with cycles := (skipN 1 (latch1 s p)).cycles - 1, state := st (s + 1) } from rfl]
        rfl
      · generalize hp2 : next_call (skipN 1 (latch1 s p)) 1 (st (s + 1)) = p2 at hd
        have p2x : p2.xpos.toNat = p.xpos.toNat + 1 := by rw [← hp2]; exact hxq
        have p2c : p2.cycles = p.cycles - 1 := by
          rw [← hp2]; show (skipN 1 (latch1 s p)).cycles - 1 = _; rw [hcq]
        have p2s : p2.state = st (s + 1) := by rw [← hp2]; rfl
        have p2e : tend (s + 1) p2 = tend s p := by
          have : tend (s + 1) p2 = p2.endx.toNat := by unfold tend; rw [if_neg (by omega)]
          rw [this, ← hp2]
          exact latch1_endx s hs p
        have p2n : npix (s + 1) p2 + 1 = npix s p := by
          unfold npix
          rw [p2e, p2x, p2c, c1]; omega
        have p2cl : Clear p2 (npix (s + 1) p2) := by
          have f : p2.r717_pixels = (latch1 s p).r717_pixels ∧ p2.win_draw_state = (latch1 s p).win_draw_state ∧
              p2.sp_x = (latch1 s p).sp_x ∧ p2.next_sprite = (latch1 s p).next_sprite ∧
              p2.we_master = (latch1 s p).we_master ∧ p2.wy2 = (latch1 s p).wy2 ∧ p2.ly = (latch1 s p).ly ∧
              p2.lcdc = (latch1 s p).lcdc ∧ p2.wx = (latch1 s p).wx := by
            rw [← hp2]; exact adv_fields (latch1 s p) 1 (st (s + 1))
          obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := f
          exact clear_adv (latch1_clear s h) p2 _ 1 (by omega) f1 f2 f3 f4 f5 f6 f7 f8 f9
            (by rw [hlk.1]; exact p2x)
        obtain ⟨j, hj, e⟩ := ih (s + 1) p2 (by omega) p2s p2cl (by rw [p2c, c1]; omega)
          (by rw [p2e]; exact he) (by rw [p2e, p2x]; omega)
          (by intro _ _; rw [p2e, p2x]
              by_cases s0 : s = 0
              · subst s0
                have : tend 0 p = min 168 (p.xpos.toNat + 8) := rfl
                omega
              · have := hinv (by omega) hs; omega)
        refine ⟨1 + j, by omega, ?_⟩
        rw [sloop_add, sloop_one p hc, hd, ← e]
        have nn : 1 ≤ npix (s + 1) p2 := by
          unfold npix
          rw [p2e, p2x, p2c, c1]; omega
        unfold T
        generalize hm : npix (s + 1) p2 = m at p2n nn
        rw [p2e, p2x, ← p2n]
        have el : skipN m (latch (s + 1) m p2)
            = { skipN (m + 1) (latch s (m + 1) p) with cycles := p.cycles - 1, state := st (s + 1) } := by
          have ep : p2 = { skipN 1 (latch1 s p) with cycles := p.cycles - 1, state := st (s + 1) } := by
            rw [← hp2, ← hcq]; rfl
          rw [ep, latch_skip (s + 1) m (by omega), latch_succ s hs p m nn]
          generalize hX : latch (s + 1) m (latch1 s p) = X
          have hXx : X.xpos = p.xpos := by
            rw [← hX]
            unfold latch
            have h0' : ¬ s + 1 = 0 := by omega
            simp only [if_neg h0']
            repeat' split
            all_goals exact hlk.1
          have esk : skipN m (skipN 1 X) = skipN (m + 1) X := by
            rw [Nat.add_comm]
            have := h.fin
            exact skipN_skipN 1 m X (by rw [hXx]; omega) (by rw [hXx]; omega)
          rw [← esk]; rfl
        rw [el]
        unfold finish
        have hpix : (m = tend s p - (p.xpos.toNat + 1)) = (m + 1 = tend s p - p.xpos.toNat) := by
          apply propext; constructor <;> intro _ <;> omega
        have hsk : (skipN (m + 1) (latch s (m + 1) p)).cycles = p.cycles := by
          show (latch s (m + 1) p).cycles = p.cycles
          unfold latch
          simp only []
          repeat' split
          all_goals first
            | rfl
            | (obtain ⟨_, _, _, _, _, hf⟩ := f0_pre_eq p; simp only [f2_pre, f4_pre, hf])
        simp only [hpix, sub_m1, sub_m2, hsk]
        have e5 : min (s + 1 + m) 5 = min (s + (m + 1)) 5 := by omega
        rw [e5]
        repeat' split
        all_goals rfl

end Ratboy.Ppu.CatchUp

namespace Ratboy.Ppu.CatchUp
open Ratboy.Ppu Ratboy.Ppu.Render

theorem u32_u64 (n : UInt32) : n.toUInt64 = n.toNat.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have := n.toNat_lt
  rw [UInt32.toNat_toUInt64]
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  omega

theorem room_toNat (c : Int64) (h : 0 ≤ c.toInt) : (c.toUInt64 + 1).toNat = c.toInt.toNat + 1 := by
  have h1 : c.toUInt64.toNat = c.toInt.toNat := by
    have e : c.toInt = c.toBitVec.toInt := rfl
    have e2 : c.toUInt64.toNat = c.toBitVec.toNat := rfl
    rw [e2, e]
    rw [e] at h
    rw [BitVec.toInt_eq_toNat_cond] at h ⊢
    have := c.toBitVec.isLt
    split <;> rename_i c' <;> simp only [c', if_true, if_false] at h <;> omega
  have h2 := i64_lt c
  have e1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_add, h1, e1]; omega

theorem spr_le (v : UInt8) (x n : UInt32) (h : ¬ v.toUInt32 < x + n) (hx : x.toNat < 256) (hn : n.toNat ≤ 256) :
    x.toNat + n.toNat ≤ v.toNat := by
  have := mt UInt32.lt_iff_toNat_lt.mpr h
  rw [UInt8.toNat_toUInt32, UInt32.toNat_add] at this
  omega

theorem wx_far (p : Core) (x n : UInt32) (hx : x.toNat = p.xpos.toNat) (hn : n.toNat ≤ 256)
    (h : ¬ ((p.we_master || (p.wy2 == p.ly && p.lcdc &&& 0x20 != 0)) && decide (p.wx.toUInt32 < 167)
        && decide (p.wx.toUInt32 ≥ x) && decide (p.wx.toUInt32 < x + n)) = true) :
    (p.we_master || (p.wy2 == p.ly && win_en p)) = true → p.wx.toNat < 167 → p.xpos.toNat ≤ p.wx.toNat →
    p.xpos.toNat + n.toNat ≤ p.wx.toNat := by
  intro a b c
  have hx' : p.xpos.toNat < 256 := p.xpos.toNat_lt
  have e167 : (167 : UInt32).toNat = 167 := rfl
  have a' : (p.we_master || (p.wy2 == p.ly && p.lcdc &&& 0x20 != 0)) = true := a
  have h1 : p.wx.toUInt32 < 167 := UInt32.lt_iff_toNat_lt.mpr (by rw [UInt8.toNat_toUInt32, e167]; exact b)
  have h2 : p.wx.toUInt32 ≥ x := UInt32.le_iff_toNat_le.mpr (by rw [UInt8.toNat_toUInt32]; omega)
  rw [a', decide_eq_true h1, decide_eq_true h2] at h
  simp only [Bool.true_and, decide_eq_true_eq] at h
  have := mt UInt32.lt_iff_toNat_lt.mpr h
  rw [UInt8.toNat_toUInt32, UInt32.toNat_add] at this
  omega

theorem ite_ft {c : Prop} [Decidable c] {a t : Core} {b : Core × Bool}
    (h : (if c then (a, false) else b) = (t, true)) : ¬ c ∧ b = (t, true) := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact absurd (Prod.mk.inj h).2 Bool.false_ne_true
  · rw [if_neg hc] at h; exact ⟨hc, h⟩


set_option maxHeartbeats 3000000 in
theorem tile_steps_spec (p t : Core) (s : Nat) (hs : s ≤ 5) (hr : p.r717_pixels = false)
    (hE168 : tend s p ≤ 168) (h : Fast.tile_steps p s.toUInt32 = (t, true)) :
    Clear p (npix s p) ∧ 0 ≤ p.cycles.toInt ∧ p.xpos.toNat < tend s p ∧ t = T s p := by
  unfold Fast.tile_steps at h
  obtain ⟨g1, h⟩ := ite_ft h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at g1
  obtain ⟨wd, hc0⟩ := g1
  have hc : 0 ≤ p.cycles.toInt := by
    have z : (0 : Int64).toInt = 0 := rfl
    have := mt Int64.lt_iff_toInt_lt.mpr hc0
    omega
  have hx : p.xpos.toNat < 256 := p.xpos.toNat_lt
  have hex : p.endx.toNat < 256 := p.endx.toNat_lt
  have exx : p.xpos.toUInt32.toNat = p.xpos.toNat := UInt8.toNat_toUInt32 _
  generalize hX : p.xpos.toUInt32 = x at h exx
  obtain ⟨g2, h⟩ := ite_ft h
  have e168 : XPOS_END.toNat = 168 := rfl
  have hx168 : p.xpos.toNat < 168 := by
    have := mt UInt32.le_iff_toNat_le.mpr g2
    omega
  have hs0 : (s.toUInt32 == 0) = decide (s = 0) := by
    have : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases this with h' | h' | h' | h' | h' | h' <;> subst h' <;> rfl
  have hsn : s.toUInt32.toNat = s := by
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
    omega
  generalize hS : s.toUInt32 = S at h hs0 hsn
  generalize hE : (if (S == 0) = true then (if XPOS_END ≤ x + 8 then XPOS_END else x + 8) else p.endx.toUInt32) = e at h
  have he : e.toNat = tend s p := by
    rw [← hE, hs0]
    unfold tend
    simp only [decide_eq_true_eq]
    split
    · have e8 : (x + 8).toNat = p.xpos.toNat + 8 := by
        have : (8 : UInt32).toNat = 8 := rfl
        rw [UInt32.toNat_add, this, exx]; omega
      split
      · rename_i c
        have := UInt32.le_iff_toNat_le.mp c
        omega
      · rename_i c
        have := mt UInt32.le_iff_toNat_le.mpr c
        omega
    · exact UInt8.toNat_toUInt32 _
  obtain ⟨g3, h⟩ := ite_ft h
  have hxe : p.xpos.toNat < tend s p := by
    have := mt UInt32.le_iff_toNat_le.mpr g3
    omega
  have htl : tend s p < 256 := by unfold tend; split <;> omega
  have hpix : (e - x).toNat = tend s p - p.xpos.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), he, exx]
  generalize hP : e - x = pix at h hpix
  have hroom := room_toNat p.cycles hc
  generalize hR : p.cycles.toUInt64 + 1 = room at h hroom
  generalize hN : (if pix.toUInt64 < room then pix else room.toUInt32) = n at h
  have hn : n.toNat = npix s p := by
    rw [← hN]
    unfold npix
    split
    · rename_i c
      have := UInt64.lt_iff_toNat_lt.mp c
      rw [UInt32.toNat_toUInt64] at this
      omega
    · rename_i c
      have := mt UInt64.lt_iff_toNat_lt.mpr c
      rw [UInt32.toNat_toUInt64] at this
      rw [UInt64.toNat_toUInt32]
      omega
  have hn1 : 1 ≤ npix s p := by unfold npix; omega
  have hnb : npix s p ≤ 255 := by unfold npix; omega
  obtain ⟨g4, h⟩ := ite_ft h
  try rw [hN] at g4
  try rw [hN] at h
  have hspr := spr_le _ x n g4 (by omega) (by omega)
  obtain ⟨g5, h⟩ := ite_ft h
  try rw [hN] at g5
  try rw [hN] at h
  have hwin := wx_far p x n exx (by omega) g5
  rw [exx, hn] at hspr
  rw [hn] at hwin
  refine ⟨⟨hr, wd, hspr, hwin, ?_⟩, hc, hxe, ?_⟩
  · unfold npix; omega
  -- the state reached
  have hlast : (S + n - 1).toNat = s + npix s p - 1 := by
    have e1 : (1 : UInt32).toNat = 1 := rfl
    have a : (S + n).toNat = s + npix s p := by rw [UInt32.toNat_add, hsn, hn]; omega
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), a, e1]
  have c2 : (decide (S ≤ 2) && decide (S + n - 1 ≥ 2)) = decide (s ≤ 2 ∧ 2 ≤ s + npix s p - 1) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    apply and_congr
    · rw [UInt32.le_iff_toNat_le, hsn]; rfl
    · show (2 : UInt32) ≤ _ ↔ _
      rw [UInt32.le_iff_toNat_le, hlast]; rfl
  have c4 : (decide (S ≤ 4) && decide (S + n - 1 ≥ 4)) = decide (s ≤ 4 ∧ 4 ≤ s + npix s p - 1) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    apply and_congr
    · rw [UInt32.le_iff_toNat_le, hsn]; rfl
    · show (4 : UInt32) ≤ _ ↔ _
      rw [UInt32.le_iff_toNat_le, hlast]; rfl
  simp only [c2, c4, decide_eq_true_eq] at h
  have hf0 : (if (S == 0) = true then
        (let q := { p with tileword := p.ntileword, attrib := p.nattrib, endx := e.toUInt8 }
         let a := Fast.map_addr q x
         let q := { q with reg1 := vram_at q a }
         { q with nattrib := vram_at q (a + 0x2000) })
      else p) = (if s = 0 then f0_pre p else p) := by
    rw [hs0]
    simp only [decide_eq_true_eq]
    split
    · rename_i s0
      have ee : e.toUInt8 = (if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8).toUInt8 := by
        rw [← hE, hs0, decide_eq_true s0, if_pos rfl, hX]
      unfold f0_pre Fast.map_addr
      simp only [ee]
      by_cases hw : (p.win_draw_state &&& WIN_DRAW_STARTED != 0) = true
      · simp only [hw, if_true, exx]; rfl
      · simp only [hw, Bool.false_eq_true, if_false, exx]; rfl
    · rfl
  simp only [] at hf0
  -- `simp only`, not `rw`: the motive check of `rw` on this `h` takes minutes
  simp only [hf0] at h
  have hl : (let q := if s = 0 then f0_pre p else p
      let q := if s ≤ 2 ∧ 2 ≤ s + npix s p - 1 then { q with reg0 := tile_byte q false } else q
      if s ≤ 4 ∧ 4 ≤ s + npix s p - 1 then
        { q with ntileword := Fast.tile_word q.reg0 (tile_byte q true) q.nattrib } else q)
      = latch s (npix s p) p := rfl
  simp only [] at hl
  simp only [hl] at h
  rw [skip_pixels_skipN _ _ (by omega), hn] at h
  have hnp : (n == pix) = decide (npix s p = tend s p - p.xpos.toNat) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt32.toNat_inj, hn, hpix]
  have hee : (decide (e ≥ XPOS_END)) = decide (168 ≤ tend s p) := by
    apply decide_eq_decide.mpr
    show XPOS_END ≤ e ↔ _
    rw [UInt32.le_iff_toNat_le, he, e168]
  have hn64 : n.toUInt64 = (npix s p).toUInt64 := by rw [u32_u64, hn]
  simp only [hnp, hee, hn64, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold T finish
  generalize skipN (npix s p) (latch s (npix s p) p) = q at h ⊢
  have hcq : q.cycles = q.cycles := rfl
  by_cases a : npix s p = tend s p - p.xpos.toNat
  · rw [if_pos a]
    by_cases b : 168 ≤ tend s p
    · rw [if_pos (And.intro a b)] at h
      rw [if_pos b]
      exact (Prod.mk.inj h).1.symm
    · rw [if_neg (fun c => b c.2), if_pos a] at h
      rw [if_neg b]
      exact (Prod.mk.inj h).1.symm
  · rw [if_neg (fun c => a c.1), if_neg a] at h
    rw [if_neg a]
    have hk : (if S + n ≤ 5 then S + n else 5).toNat = min (s + npix s p) 5 := by
      have a : (S + n).toNat = s + npix s p := by rw [UInt32.toNat_add, hsn, hn]; omega
      have e5 : (5 : UInt32).toNat = 5 := rfl
      split
      · rename_i c
        have := UInt32.le_iff_toNat_le.mp c
        omega
      · rename_i c
        have := mt UInt32.le_iff_toNat_le.mpr c
        omega
    rw [hk] at h
    have hk1 : 1 ≤ min (s + npix s p) 5 := by omega
    have hk5 : min (s + npix s p) 5 ≤ 5 := Nat.min_le_right _ _
    generalize min (s + npix s p) 5 = k at h hk1 hk5 ⊢
    have h' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases h' with h' | h' | h' | h' | h' <;> subst h' <;> exact (Prod.mk.inj h).1.symm

end Ratboy.Ppu.CatchUp

namespace Ratboy.Ppu.CatchUp
open Ratboy.Ppu Ratboy.Ppu.Render

/-! ## A sprite fetch at once -/

theorem sloop_succ (n : Nat) (q : Core) (h : 0 ≤ q.cycles.toInt) :
    sloop (n + 1) q = sloop n (dispatch_state q) := by
  have : q.cycles ≥ 0 := (ge0 _).mpr h
  simp only [sloop, if_pos this]

/-- What `Fast.sprite_load` leaves when it applies. -/
def lqB (p : Core) : Core :=
  let nx := p.next_sprite.toNat
  let pos := (p.sp_oampos.get! nx).toNat
  let p := { p with reg1 := oam_at p (pos + 2) }
  let p := { p with sp_attrib := p.sp_attrib.set! nx (oam_at p (pos + 3)) }
  let a := sprite_row_addr p
  let p := { p with reg0 := vram_at p a }
  let p := { p with reg1 := vram_at p (a + 1) }
  let p := { p with next_sprite := p.next_sprite + 1 }
  let p := { p with sp_word := p.sp_word.set! nx (Fast.tile_word p.reg0 p.reg1 (p.sp_attrib.get! nx)) }
  let p := { p with sp_x := p.sp_x.set! nx p.xpos }
  { p with cycles := p.cycles - 6, state := PState.Tile5 }

def lq (p : Core) : Core := lqB { p with current_sprite := p.next_sprite }

/-- What the `Load` states need: a sprite of the list starts at `xpos`, and is the current one. -/
structure AtSprite (q : Core) : Prop where
  wd : q.win_draw_state &&& WIN_DRAW_START = 0
  spr : (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true
  obj : (obj_en q || q.cgb) = true
  ne : (q.xpos == q.endx) = false

theorem load_inc_sprite {q : Core} (h : AtSprite q) (nx : PState) : load_inc q nx = next_call q 1 nx := by
  have e : plot_pixel_if_no_sprite q = q := by
    unfold plot_pixel_if_no_sprite
    rw [if_pos h.spr, h.obj]; rfl
  unfold load_inc
  simp only [e, h.ne, Bool.false_eq_true, if_false]

def L1 (p : Core) : Core :=
  next_call { p with reg1 := oam_at p ((p.sp_oampos.get! (cur p)).toNat + 2) } 1 PState.Load1
def L2 (p : Core) : Core :=
  next_call { p with sp_attrib := p.sp_attrib.set! (cur p) (oam_at p ((p.sp_oampos.get! (cur p)).toNat + 3)) } 1
    PState.Load2
def L3 (p : Core) : Core := next_call { p with reg0 := vram_at p (sprite_row_addr p) } 1 PState.Load3
def L4 (p : Core) : Core := next_call p 1 PState.Load4
def L5 (p : Core) : Core := next_call { p with reg1 := vram_at p (sprite_row_addr p + 1) } 1 PState.Load5
def L6 (p : Core) : Core :=
  next_call { p with next_sprite := p.next_sprite + 1,
                     sp_word := p.sp_word.set! (cur p) (Fast.tile_word p.reg0 p.reg1 (p.sp_attrib.get! (cur p))),
                     sp_x := p.sp_x.set! (cur p) p.xpos } 1 PState.Tile5

theorem AtSprite.d0 {q : Core} (h : q.state = PState.Load0) : dispatch_state q = L1 q := by
  unfold dispatch_state; rw [h]; rfl

theorem AtSprite.d1 {q : Core} (a : AtSprite q) (h : q.state = PState.Load1) : dispatch_state q = L2 q := by
  unfold dispatch_state; rw [h]
  show load_f1 q = _
  unfold load_f1
  rw [check_win_clear q a.wd]
  simp only [Bool.false_eq_true, if_false]
  refine load_inc_sprite ?_ _
  exact ⟨a.wd, a.spr, a.obj, a.ne⟩

theorem AtSprite.d2 {q : Core} (a : AtSprite q) (h : q.state = PState.Load2) : dispatch_state q = L3 q := by
  unfold dispatch_state; rw [h]
  show load_byte q false = _
  unfold load_byte
  rw [check_win_clear q a.wd]
  simp only [Bool.false_eq_true, if_false]
  refine load_inc_sprite ?_ _
  exact ⟨a.wd, a.spr, a.obj, a.ne⟩

theorem AtSprite.d3 {q : Core} (a : AtSprite q) (h : q.state = PState.Load3) : dispatch_state q = L4 q := by
  unfold dispatch_state; rw [h]
  show load_f3 q = _
  unfold load_f3
  rw [check_win_clear q a.wd]
  simp only [Bool.false_eq_true, if_false]
  refine load_inc_sprite ?_ _
  exact ⟨a.wd, a.spr, a.obj, a.ne⟩

theorem AtSprite.d4 {q : Core} (a : AtSprite q) (h : q.state = PState.Load4) : dispatch_state q = L5 q := by
  unfold dispatch_state; rw [h]
  show load_byte q true = _
  unfold load_byte
  rw [check_win_clear q a.wd]
  simp only [Bool.false_eq_true, if_false, if_true]
  refine load_inc_sprite ?_ _
  exact ⟨a.wd, a.spr, a.obj, a.ne⟩

theorem AtSprite.d5 {q : Core} (a : AtSprite q) (h : q.state = PState.Load5) (hc : cur q = q.next_sprite.toNat) :
    dispatch_state q = L6 q := by
  unfold dispatch_state; rw [h]
  show load_f5 q = _
  have e : plot_pixel_if_no_sprite q = q := by
    unfold plot_pixel_if_no_sprite
    rw [if_pos a.spr, a.obj]; rfl
  unfold load_f5
  rw [check_win_clear q a.wd]
  simp only [Bool.false_eq_true, if_false, e, hc, beq_iff_eq, if_true, a.ne]
  unfold L6
  rw [hc]
  rfl

/-- The states on the way: only these fields move. -/
def lf (p : Core) (r1 : UInt8) (att : ByteArray) (r0 : UInt8) (cyc : Int64) (s : PState) : Core :=
  { p with reg1 := r1, sp_attrib := att, reg0 := r0, cycles := cyc, state := s }

theorem load_run (p : Core) (h0 : p.state = PState.Load0) (a : AtSprite p) (hc : 5 ≤ p.cycles.toInt)
    (hcur : p.current_sprite = p.next_sprite) : lq p = sloop 6 p := by
  have c1 : (p.cycles - 1).toInt = p.cycles.toInt - 1 := sub1_toInt _ (by omega)
  have c2 : (p.cycles - 1 - 1).toInt = p.cycles.toInt - 2 := by
    rw [sub1_toInt _ (by omega), c1]; omega
  have c3 : (p.cycles - 1 - 1 - 1).toInt = p.cycles.toInt - 3 := by
    rw [sub1_toInt _ (by omega), c2]; omega
  have c4 : (p.cycles - 1 - 1 - 1 - 1).toInt = p.cycles.toInt - 4 := by
    rw [sub1_toInt _ (by omega), c3]; omega
  have c5 : (p.cycles - 1 - 1 - 1 - 1 - 1).toInt = p.cycles.toInt - 5 := by
    rw [sub1_toInt _ (by omega), c4]; omega
  generalize hra : oam_at p ((p.sp_oampos.get! (cur p)).toNat + 2) = ra
  generalize hatt : p.sp_attrib.set! (cur p) (oam_at p ((p.sp_oampos.get! (cur p)).toNat + 3)) = att
  have s1 : dispatch_state p = lf p ra p.sp_attrib p.reg0 (p.cycles - 1) PState.Load1 := by
    rw [AtSprite.d0 h0, ← hra]; rfl
  generalize hq1 : lf p ra p.sp_attrib p.reg0 (p.cycles - 1) PState.Load1 = q1 at s1
  have a1 : AtSprite q1 := by subst hq1; exact ⟨a.wd, a.spr, a.obj, a.ne⟩
  have s2 : dispatch_state q1 = lf p ra att p.reg0 (p.cycles - 1 - 1) PState.Load2 := by
    rw [a1.d1 (by subst hq1; rfl), ← hatt, ← hq1]; rfl
  have k1 : q1.cycles = p.cycles - 1 := by subst hq1; rfl
  generalize hq2 : lf p ra att p.reg0 (p.cycles - 1 - 1) PState.Load2 = q2 at s2
  have a2 : AtSprite q2 := by subst hq2; exact ⟨a.wd, a.spr, a.obj, a.ne⟩
  have k2 : q2.cycles = p.cycles - 1 - 1 := by subst hq2; rfl
  generalize hA : sprite_row_addr q2 = A
  generalize hr0 : vram_at p A = r0
  have s3 : dispatch_state q2 = lf p ra att r0 (p.cycles - 1 - 1 - 1) PState.Load3 := by
    rw [a2.d2 (by subst hq2; rfl)]
    unfold L3
    rw [hA, ← hr0, ← hq2]; rfl
  generalize hq3 : lf p ra att r0 (p.cycles - 1 - 1 - 1) PState.Load3 = q3 at s3
  have a3 : AtSprite q3 := by subst hq3; exact ⟨a.wd, a.spr, a.obj, a.ne⟩
  have k3 : q3.cycles = p.cycles - 1 - 1 - 1 := by subst hq3; rfl
  have s4 : dispatch_state q3 = lf p ra att r0 (p.cycles - 1 - 1 - 1 - 1) PState.Load4 := by
    rw [a3.d3 (by subst hq3; rfl), ← hq3]; rfl
  generalize hq4 : lf p ra att r0 (p.cycles - 1 - 1 - 1 - 1) PState.Load4 = q4 at s4
  have a4 : AtSprite q4 := by subst hq4; exact ⟨a.wd, a.spr, a.obj, a.ne⟩
  have k4 : q4.cycles = p.cycles - 1 - 1 - 1 - 1 := by subst hq4; rfl
  have hA4 : sprite_row_addr q4 = A := by rw [← hA, ← hq2, ← hq4]; rfl
  generalize hr1 : vram_at p (A + 1) = r1
  have s5 : dispatch_state q4 = lf p r1 att r0 (p.cycles - 1 - 1 - 1 - 1 - 1) PState.Load5 := by
    rw [a4.d4 (by subst hq4; rfl)]
    unfold L5
    rw [hA4, ← hr1, ← hq4]; rfl
  generalize hq5 : lf p r1 att r0 (p.cycles - 1 - 1 - 1 - 1 - 1) PState.Load5 = q5 at s5
  have a5 : AtSprite q5 := by subst hq5; exact ⟨a.wd, a.spr, a.obj, a.ne⟩
  have k5 : q5.cycles = p.cycles - 1 - 1 - 1 - 1 - 1 := by subst hq5; rfl
  have s6 : dispatch_state q5 = L6 q5 :=
    a5.d5 (by subst hq5; rfl) (by subst hq5; show p.current_sprite.toNat = p.next_sprite.toNat; rw [hcur])
  rw [sloop_succ 5 p (by omega), s1, sloop_succ 4 q1 (by rw [k1]; omega), s2,
    sloop_succ 3 q2 (by rw [k2]; omega), s3, sloop_succ 2 q3 (by rw [k3]; omega), s4,
    sloop_succ 1 q4 (by rw [k4]; omega), s5, sloop_succ 0 q5 (by rw [k5]; omega), s6]
  have self : ({ p with current_sprite := p.next_sprite } : Core) = p :=
    (congrArg (fun c => ({ p with current_sprite := c } : Core)) hcur).symm
  have nx : p.next_sprite.toNat = cur p := by unfold cur; rw [hcur]
  have eA : sprite_row_addr (lf p ra att p.reg0 p.cycles p.state) = A := by rw [← hA, ← hq2]; rfl
  have six : p.cycles - 1 - 1 - 1 - 1 - 1 - 1 = p.cycles - 6 := by
    rw [sub_sub', sub_sub', sub_sub', sub_sub', sub_sub']; rfl
  unfold lq
  rw [self, ← hq5]
  unfold L6 lf next_call
  simp only []
  rw [six, ← hr1, ← hr0, ← eA, ← hatt, ← hra]
  unfold lqB
  rw [nx]
  rfl

theorem sprite_load_ok (p t : Core) (hst : p.state = PState.Tile5 ∨ p.state = PState.Load0)
    (h : Fast.sprite_load p = (t, true)) : ∃ k, 0 < k ∧ t = sloop k p := by
  unfold Fast.sprite_load at h
  simp only [] at h
  obtain ⟨g1, h⟩ := ite_ft h
  obtain ⟨g2, h⟩ := ite_ft h
  obtain ⟨g3, h⟩ := ite_ft h
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, bne_iff_ne, ne_eq, Decidable.not_not] at g1
  obtain ⟨⟨wd, hc5⟩, hxe⟩ := g1
  have hc : 5 ≤ p.cycles.toInt := by
    have z : (5 : Int64).toInt = 5 := rfl
    have := mt Int64.lt_iff_toInt_lt.mpr hc5
    omega
  have hx : p.xpos.toNat < p.endx.toNat := by
    have := mt UInt8.le_iff_toNat_le.mpr hxe
    omega
  have ne : (p.xpos == p.endx) = false := by
    apply beq_false_of_ne
    intro c; rw [c] at hx; omega
  have spr : (p.sp_x.get! p.next_sprite.toNat == p.xpos) = true := by
    cases e : (p.sp_x.get! p.next_sprite.toNat == p.xpos)
    · exact absurd (by simp only [bne, e, Bool.not_false, Bool.true_or]) g2
    · rfl
  have obj : (obj_en p || p.cgb) = true := by
    unfold obj_en
    cases e : (p.lcdc &&& 0x02 != 0 || p.cgb)
    · exact absurd (by rw [e, Bool.not_false, Bool.or_true]) g2
    · rfl
  have ht : t = lq p := ((Prod.mk.inj h).1).symm
  rcases hst with h5 | h0
  · -- `Tile::f5` switches to `LoadSprites::f0` without spending a cycle
    have d : dispatch_state p = { p with current_sprite := p.next_sprite, state := PState.Load0 } := by
      unfold dispatch_state; rw [h5]
      show tile_f5_loop p.endx 512 { p with state := PState.Tile5 } = _
      generalize hq : ({ p with state := PState.Tile5 } : Core) = q
      have e1 : q.win_draw_state &&& WIN_DRAW_START = 0 := by subst hq; exact wd
      have e2 : (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true := by subst hq; exact spr
      have e3 : (obj_en q || q.cgb) = true := by subst hq; exact obj
      rw [show (512 : Nat) = 511 + 1 from rfl, f5_loop_succ, check_win_clear q e1]
      simp only [Bool.false_eq_true, if_false, e2, e3, Bool.and_self, if_true]
      subst hq; rfl
    have c0 : 0 ≤ p.cycles.toInt := by omega
    have r := load_run { p with current_sprite := p.next_sprite, state := PState.Load0 } rfl
      ⟨wd, spr, obj, ne⟩ hc rfl
    refine ⟨7, by omega, ?_⟩
    rw [ht, sloop_succ 6 p c0, d, ← r]
    rfl
  · have cu : p.current_sprite = p.next_sprite := by
      have e : (p.state == PState.Tile5) = false := by rw [h0]; rfl
      rw [e] at g3
      have : p.current_sprite.toNat = p.next_sprite.toNat := by
        cases d : decEq p.current_sprite.toNat p.next_sprite.toNat
        · rename_i n
          exact absurd (by simp only [Bool.not_false, Bool.true_and, bne_iff_ne]; exact n) g3
        · rename_i y; exact y
      exact UInt8.toNat_inj.mp this
    exact ⟨6, by omega, ht.trans (load_run p h0 ⟨wd, spr, obj, ne⟩ hc cu)⟩

/-! ## Whole tiles -/

set_option maxRecDepth 8000 in
theorem exp_le (i : Nat) : (Fast.EXPAND[i]!).toNat ≤ 0x5555 := by
  have a0 : Fast.EXPAND.toList.all (fun x => decide (x.toNat ≤ 0x5555)) = true := by rfl
  have all : ∀ x ∈ Fast.EXPAND.toList, x.toNat ≤ 0x5555 := fun x h =>
    of_decide_eq_true (List.all_eq_true.mp a0 x h)
  by_cases h : i < Fast.EXPAND.size
  · rw [getElem!_pos Fast.EXPAND i h]
    exact all _ (Array.getElem_mem_toList h)
  · rw [getElem!_neg Fast.EXPAND i h]; decide

set_option maxRecDepth 8000 in
theorem expf_le (i : Nat) : (Fast.EXPAND_FLIP[i]!).toNat ≤ 0x5555 := by
  have a0 : Fast.EXPAND_FLIP.toList.all (fun x => decide (x.toNat ≤ 0x5555)) = true := by rfl
  have all : ∀ x ∈ Fast.EXPAND_FLIP.toList, x.toNat ≤ 0x5555 := fun x h =>
    of_decide_eq_true (List.all_eq_true.mp a0 x h)
  by_cases h : i < Fast.EXPAND_FLIP.size
  · rw [getElem!_pos Fast.EXPAND_FLIP i h]
    exact all _ (Array.getElem_mem_toList h)
  · rw [getElem!_neg Fast.EXPAND_FLIP i h]; decide

/-- A tile word has no pixels past the eighth. -/
theorem tw_sh (lo hi a : UInt8) : sh (Fast.tile_word lo hi a) 8 = 0 := by
  have key : ∀ u v : UInt16, u.toNat ≤ 0x5555 → v.toNat ≤ 0x5555 → sh (u.toUInt32 + v.toUInt32 * 2) 8 = 0 := by
    intro u v hu hv
    apply UInt32.toNat_inj.mp
    rw [sh_toNat, Nat.shiftRight_eq_div_pow]
    apply Nat.div_eq_of_lt
    have e2 : (2 : UInt32).toNat = 2 := rfl
    rw [UInt32.toNat_add, UInt32.toNat_mul, UInt16.toNat_toUInt32, UInt16.toNat_toUInt32, e2]
    omega
  unfold Fast.tile_word
  split
  · exact key _ _ (expf_le _) (expf_le _)
  · exact key _ _ (exp_le _) (exp_le _)

/-- The fetches of the last tile (at `last`), with `at_` the attributes it is drawn with. -/
def wpre (p : Core) (at_ : UInt8) (last : UInt32) : Core :=
  let q := { p with attrib := at_ }
  let a := Fast.map_addr q last
  let q := { q with reg1 := vram_at q a }
  let q := { q with nattrib := vram_at q (a + 0x2000) }
  let t := tile_addr q
  let q := { q with reg0 := vram_at q t }
  let r1 := vram_at q (t + 1)
  let q := { q with ntileword := Fast.tile_word q.reg0 r1 q.nattrib }
  { q with endx := (last + 8).toUInt8 }

def wbody (p : Core) (tw : UInt32) (at_ : UInt8) (last : UInt32) (n : Nat) : Core :=
  let q := skipN n (wpre p at_ last)
  { q with tileword := tw, cycles := q.cycles - n.toUInt64.toInt64, state := PState.Tile0 }

theorem wbody_comp (p : Core) (tw0 tw : UInt32) (at0 at_ : UInt8) (l0 l : UInt32) (n : Nat)
    (h : p.xpos.toNat + 8 + n < 256) :
    wbody (wbody p tw0 at0 l0 8) tw at_ l n = wbody p tw at_ l (8 + n) := by
  have e : wpre (wbody p tw0 at0 l0 8) at_ l
      = { wpre p at_ l with sp_word := sk p.sp_x p.xpos.toNat 8 p.next_sprite.toNat 1000 p.sp_word,
                            xpos := p.xpos + (8 : Nat).toUInt8, tileword := tw0,
                            cycles := p.cycles - (8 : Nat).toUInt64.toInt64, state := PState.Tile0 } := by
    cases p; rfl
  have ex : (p.xpos + (8 : Nat).toUInt8).toNat = p.xpos.toNat + 8 := xpos_add _ _ (by omega)
  have ex2 : p.xpos + (8 : Nat).toUInt8 + n.toUInt8 = p.xpos + (8 + n).toUInt8 := by
    apply UInt8.toNat_inj.mp
    rw [xpos_add _ _ (by omega), ex, xpos_add _ _ (by omega)]; omega
  have cy : p.cycles - (8 : Nat).toUInt64.toInt64 - n.toUInt64.toInt64
      = p.cycles - (8 + n).toUInt64.toInt64 := by
    rw [sub_sub']
    congr 1
    show Int64.ofNat 8 + Int64.ofNat n = Int64.ofNat (8 + n)
    rw [Int64.ofNat_add]
  have esk : sk p.sp_x (p.xpos.toNat + 8) n p.next_sprite.toNat 1000
        (sk p.sp_x p.xpos.toNat 8 p.next_sprite.toNat 1000 p.sp_word)
      = sk p.sp_x p.xpos.toNat (8 + n) p.next_sprite.toNat 1000 p.sp_word := sk_add _ _ _ _ _ _ _
  show ({ skipN n (wpre (wbody p tw0 at0 l0 8) at_ l) with
      tileword := tw, cycles := (skipN n (wpre (wbody p tw0 at0 l0 8) at_ l)).cycles - n.toUInt64.toInt64,
      state := PState.Tile0 } : Core) = _
  rw [e]
  unfold wbody skipN
  simp only []
  rw [show (wpre p at_ l).sp_x = p.sp_x from rfl, show (wpre p at_ l).xpos = p.xpos from rfl,
    show (wpre p at_ l).next_sprite = p.next_sprite from rfl, show (wpre p at_ l).sp_word = p.sp_word from rfl,
    show (wpre p at_ l).cycles = p.cycles from rfl, ex, ex2, cy, esk]

def lastK (K : Nat) (p : Core) : UInt32 := (p.xpos.toNat + 8 * (K - 1)).toUInt32

/-- What `Fast.whole_tiles` leaves for `K` tiles. -/
def C (K : Nat) (p : Core) : Core :=
  wbody p (if 2 ≤ K then 0 else sh p.ntileword 8)
    (if 2 ≤ K then vram_at p (Fast.map_addr p (lastK K p - 8) + 0x2000) else p.nattrib) (lastK K p) (8 * K)

theorem T0_wbody (p : Core) (hx : p.xpos.toNat + 8 < 168) (hc : 7 ≤ p.cycles.toInt) :
    T 0 p = wbody p (sh p.ntileword 8) p.nattrib p.xpos.toUInt32 8 := by
  have et : tend 0 p = p.xpos.toNat + 8 := by
    show min 168 (p.xpos.toNat + 8) = _; omega
  have en : npix 0 p = 8 := by
    unfold npix; rw [et]; omega
  have e168 : XPOS_END.toNat = 168 := rfl
  have h8 : (p.xpos.toUInt32 + 8).toNat = p.xpos.toNat + 8 := by
    have e8 : (8 : UInt32).toNat = 8 := rfl
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32, e8]; omega
  have ee : (if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8)
      = p.xpos.toUInt32 + 8 := by
    apply if_neg
    intro c
    have := UInt32.le_iff_toNat_le.mp c
    omega
  have ef : f0_pre p =
      { p with tileword := p.ntileword, attrib := p.nattrib, endx := (p.xpos.toUInt32 + 8).toUInt8,
               reg1 := vram_at p (Fast.map_addr p p.xpos.toUInt32),
               nattrib := vram_at p (Fast.map_addr p p.xpos.toUInt32 + 0x2000) } := by
    unfold f0_pre Fast.map_addr
    simp only [ee, UInt8.toNat_toUInt32]
    by_cases hw : (p.win_draw_state &&& WIN_DRAW_STARTED != 0) = true
    · simp only [hw, if_true]; cases p; rfl
    · simp only [hw, Bool.false_eq_true, if_false]; cases p; rfl
  have el : latch 0 8 p = f4_pre (f2_pre (f0_pre p)) := rfl
  unfold T finish
  rw [en, et]
  have e1 : p.xpos.toNat + 8 - p.xpos.toNat = 8 := by omega
  rw [e1, if_pos rfl, if_neg (by omega : ¬ 168 ≤ p.xpos.toNat + 8), el, ef]
  cases p; rfl

theorem whole_run : ∀ (m : Nat) (p : Core), p.state = PState.Tile0 → Clear p (8 * (m + 1)) →
    ((8 * (m + 1) : Nat) : Int) ≤ p.cycles.toInt + 1 → p.xpos.toNat + 8 * (m + 1) < 168 →
    ∃ j, 0 < j ∧ C (m + 1) p = sloop j p := by
  intro m
  induction m with
  | zero =>
    intro p hst h hc hx
    have h8 : p.xpos.toNat + 8 < 168 := by omega
    have c7 : 7 ≤ p.cycles.toInt := by omega
    have et : tend 0 p = p.xpos.toNat + 8 := by
      show min 168 (p.xpos.toNat + 8) = _; omega
    have en : npix 0 p = 8 := by
      unfold npix; rw [et]; omega
    obtain ⟨j, hj, e⟩ := T_run 5 0 p rfl hst (en ▸ h) (by omega) (by rw [et]; omega) (by rw [et]; omega)
      (by intro c; omega)
    refine ⟨j, hj, ?_⟩
    have el : lastK 1 p = p.xpos.toUInt32 := by
      apply UInt32.toNat_inj.mp
      unfold lastK
      rw [UInt8.toNat_toUInt32, Nat.toUInt32_eq, UInt32.toNat_ofNat']
      omega
    rw [← e, T0_wbody p h8 c7]
    unfold C
    rw [el, if_neg (by omega : ¬ 2 ≤ 0 + 1), if_neg (by omega : ¬ 2 ≤ 0 + 1)]
  | succ m ih =>
    intro p hst h hc hx
    have h8 : p.xpos.toNat + 8 < 168 := by omega
    have c7 : 7 ≤ p.cycles.toInt := by omega
    have et : tend 0 p = p.xpos.toNat + 8 := by
      show min 168 (p.xpos.toNat + 8) = _; omega
    have en : npix 0 p = 8 := by
      unfold npix; rw [et]; omega
    have h0 : Clear p (npix 0 p) := by rw [en]; exact clear_mono h (by omega)
    obtain ⟨j, hj, e⟩ := T_run 5 0 p rfl hst h0 (by omega) (by rw [et]; omega) (by rw [et]; omega)
      (by intro c; omega)
    rw [T0_wbody p h8 c7] at e
    generalize hq : wbody p (sh p.ntileword 8) p.nattrib p.xpos.toUInt32 8 = q at e
    have qx : q.xpos.toNat = p.xpos.toNat + 8 := by
      subst hq; exact xpos_add p.xpos 8 (by omega)
    have qc : q.cycles.toInt = p.cycles.toInt - 8 := by
      subst hq
      show (p.cycles - (8 : Nat).toUInt64.toInt64).toInt = _
      have e8 : (8 : Nat).toUInt64.toInt64.toInt = 8 := rfl
      have := i64_lt p.cycles
      rw [Int64.toInt_sub, e8, Int.bmod_eq_of_le] <;> omega
    have qs : q.state = PState.Tile0 := by subst hq; cases p; rfl
    have qcl : Clear q (8 * (m + 1)) := by
      have f : q.r717_pixels = p.r717_pixels ∧ q.win_draw_state = p.win_draw_state ∧ q.sp_x = p.sp_x ∧
          q.next_sprite = p.next_sprite ∧ q.we_master = p.we_master ∧ q.wy2 = p.wy2 ∧ q.ly = p.ly ∧
          q.lcdc = p.lcdc ∧ q.wx = p.wx := by
        subst hq; cases p; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := f
      exact clear_adv h q _ 8 (by omega) f1 f2 f3 f4 f5 f6 f7 f8 f9 qx
    obtain ⟨k, hk, e2⟩ := ih q qs qcl (by rw [qc]; omega) (by rw [qx]; omega)
    refine ⟨j + k, by omega, ?_⟩
    rw [sloop_add, ← e, ← e2]
    have el : lastK (m + 1) q = lastK (m + 2) p := by
      unfold lastK
      rw [qx]
      congr 1
      omega
    have ntw : sh q.ntileword 8 = 0 := by subst hq; cases p; exact tw_sh _ _ _
    have eat : (if 2 ≤ m + 1 then vram_at q (Fast.map_addr q (lastK (m + 2) p - 8) + 0x2000) else q.nattrib)
        = vram_at p (Fast.map_addr p (lastK (m + 2) p - 8) + 0x2000) := by
      split
      · subst hq; cases p; rfl
      · have m0 : m = 0 := by omega
        subst m0
        have : lastK (0 + 2) p - 8 = p.xpos.toUInt32 := by
          have a : (lastK (0 + 2) p).toNat = p.xpos.toNat + 8 := by
            unfold lastK
            rw [Nat.toUInt32_eq, UInt32.toNat_ofNat']
            omega
          have e8 : (8 : UInt32).toNat = 8 := rfl
          apply UInt32.toNat_inj.mp
          rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), a, e8,
            UInt8.toNat_toUInt32]
          omega
        rw [this]; subst hq; cases p; rfl
    have etw : (if 2 ≤ m + 1 then 0 else sh q.ntileword 8) = (0 : UInt32) := by
      split
      · rfl
      · exact ntw
    unfold C
    rw [el, etw, eat, if_pos (by omega : 2 ≤ m + 1 + 1), if_pos (by omega : 2 ≤ m + 1 + 1), ← hq,
      wbody_comp p _ _ _ _ _ _ _ (by omega)]
    have : 8 * (m + 1 + 1) = 8 + 8 * (m + 1) := by omega
    rw [this]

theorem cu_toNat (c : Int64) (h : 0 ≤ c.toInt) : c.toUInt64.toNat = c.toInt.toNat := by
  have := room_toNat c h
  have h2 := i64_lt c
  have e1 : (1 : UInt64).toNat = 1 := rfl
  rw [UInt64.toNat_add, e1] at this
  have := c.toUInt64.toNat_lt
  omega

theorem i64_div8 (a : Int64) (v : Int) (h : a.toInt = v) (h0 : 0 ≤ v) : (a / 8).toInt = v / 8 := by
  have e : a.toBitVec.toInt = v := h
  rw [BitVec.toInt_eq_toNat_cond] at e
  have lt := a.toBitVec.isLt
  have two : 2 * a.toBitVec.toNat < 2 ^ 64 := by
    split at e
    · assumption
    · exfalso; omega
  rw [if_pos two] at e
  have m : a.toBitVec.msb = false := by
    rw [BitVec.msb_eq_decide]
    exact decide_eq_false (by omega)
  have q : (a / 8).toBitVec = a.toBitVec / (8 : Int64).toBitVec := by
    rw [Int64.toBitVec_div, BitVec.sdiv_eq, m, show (8 : Int64).toBitVec.msb = false from rfl]
    rfl
  have n : (a / 8).toBitVec.toNat = a.toBitVec.toNat / 8 := by
    rw [q, BitVec.toNat_udiv]
    rfl
  show (a / 8).toBitVec.toInt = v / 8
  rw [BitVec.toInt_eq_toNat_cond, n, if_pos (by omega)]
  omega

/-- What `run_length` promises about the number of tiles. -/
theorem run_length_spec (p : Core) (h : (Fast.run_length p).toNat ≠ 0) :
    7 ≤ p.cycles.toInt ∧ ((8 * (Fast.run_length p).toNat : Nat) : Int) ≤ p.cycles.toInt + 1 ∧
    p.xpos.toNat + 8 * (Fast.run_length p).toNat < 168 ∧
    p.xpos.toNat + 8 * (Fast.run_length p).toNat ≤ (p.sp_x.get! p.next_sprite.toNat).toNat ∧
    ((p.we_master || (p.wy2 == p.ly && win_en p)) = true → p.wx.toNat < 167 → p.xpos.toNat ≤ p.wx.toNat →
      p.xpos.toNat + 8 * (Fast.run_length p).toNat ≤ p.wx.toNat) := by
  generalize hK : Fast.run_length p = K at h ⊢
  unfold Fast.run_length at hK
  simp only [] at hK
  have exx : p.xpos.toUInt32.toNat = p.xpos.toNat := UInt8.toNat_toUInt32 _
  have hx : p.xpos.toNat < 256 := p.xpos.toNat_lt
  generalize hX : p.xpos.toUInt32 = x at hK exx
  have e8 : (8 : UInt32).toNat = 8 := rfl
  have e9 : (9 : UInt32).toNat = 9 := rfl
  have e1 : (1 : UInt32).toNat = 1 := rfl
  have e168 : XPOS_END.toNat = 168 := rfl
  have h8 : (x + 8).toNat = p.xpos.toNat + 8 := by rw [UInt32.toNat_add, exx, e8]; omega
  split at hK
  · subst hK; exact absurd rfl h
  rename_i g1
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at g1
  obtain ⟨g1c, g1x⟩ := g1
  have hc : 7 ≤ p.cycles.toInt := by
    have z : (7 : Int64).toInt = 7 := rfl
    have := mt Int64.lt_iff_toInt_lt.mpr g1c
    omega
  have hx8 : p.xpos.toNat + 8 < 168 := by
    have := mt UInt32.le_iff_toNat_le.mpr g1x
    omega
  -- the bound by the line
  have a : (XPOS_END - 9 - x).toNat = 159 - p.xpos.toNat := by
    have s1 : (XPOS_END - 9).toNat = 159 := rfl
    rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), s1, exx]
  have k0 : ((XPOS_END - 9 - x) / 8 + 1).toNat = (159 - p.xpos.toNat) / 8 + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_div, a, e8, e1]; omega
  generalize hk0 : (XPOS_END - 9 - x) / 8 + 1 = k0' at hK k0
  -- the bound by the budget
  have c7 : (p.cycles - 7).toInt = p.cycles.toInt - 7 := by
    have z : (7 : Int64).toInt = 7 := rfl
    have := i64_lt p.cycles
    rw [Int64.toInt_sub, z, Int.bmod_eq_of_le] <;> omega
  have cd : ((p.cycles - 7) / 8 + 1).toInt = (p.cycles.toInt - 7) / 8 + 1 := by
    have z8 : (8 : Int64).toInt = 8 := rfl
    have z1 : (1 : Int64).toInt = 1 := rfl
    have := i64_lt p.cycles
    have d : ((p.cycles - 7) / 8).toInt = (p.cycles.toInt - 7) / 8 := i64_div8 _ _ c7 (by omega)
    rw [Int64.toInt_add, d, z1, Int.bmod_eq_of_le] <;> omega
  have kbn : (((p.cycles - 7) / 8 + 1).toUInt64).toNat = (p.cycles.toInt.toNat - 7) / 8 + 1 := by
    rw [cu_toNat _ (by omega), cd]; omega
  generalize hkb : ((p.cycles - 7) / 8 + 1).toUInt64 = kb at hK kbn
  generalize hk1 : (if kb < k0'.toUInt64 then kb.toUInt32 else k0') = k1 at hK
  have k1n : k1.toNat ≤ (159 - p.xpos.toNat) / 8 + 1 ∧ k1.toNat ≤ (p.cycles.toInt.toNat - 7) / 8 + 1 := by
    rw [← hk1]
    split
    · rename_i c
      have := UInt64.lt_iff_toNat_lt.mp c
      rw [UInt32.toNat_toUInt64] at this
      rw [UInt64.toNat_toUInt32]
      constructor <;> omega
    · rename_i c
      have := mt UInt64.lt_iff_toNat_lt.mpr c
      rw [UInt32.toNat_toUInt64] at this
      constructor <;> omega
  generalize hspx : (p.sp_x.get! p.next_sprite.toNat).toUInt32 = spx at hK
  have spxn : spx.toNat = (p.sp_x.get! p.next_sprite.toNat).toNat := by
    rw [← hspx]; exact UInt8.toNat_toUInt32 _
  split at hK
  · subst hK; exact absurd rfl h
  rename_i g2
  have hs8 : p.xpos.toNat + 8 ≤ spx.toNat := by
    have := mt UInt32.lt_iff_toNat_lt.mpr g2
    omega
  have ksn : ((spx - x - 8) / 8 + 1).toNat = (spx.toNat - p.xpos.toNat - 8) / 8 + 1 := by
    have s1 : (spx - x).toNat = spx.toNat - p.xpos.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), exx]
    have s2 : (spx - x - 8).toNat = spx.toNat - p.xpos.toNat - 8 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), s1, e8]
    have := spx.toNat_lt
    rw [UInt32.toNat_add, UInt32.toNat_div, s2, e8, e1]; omega
  generalize hks : (spx - x - 8) / 8 + 1 = ks at hK ksn
  generalize hk2 : (if ks < k1 then ks else k1) = k2 at hK
  have k2n : k2.toNat ≤ k1.toNat ∧ k2.toNat ≤ ks.toNat := by
    rw [← hk2]
    split
    · rename_i c
      have := UInt32.lt_iff_toNat_lt.mp c
      constructor <;> omega
    · rename_i c
      have := mt UInt32.lt_iff_toNat_lt.mpr c
      constructor <;> omega
  have wxn : p.wx.toUInt32.toNat = p.wx.toNat := UInt8.toNat_toUInt32 _
  generalize hwx : p.wx.toUInt32 = wx at hK wxn
  -- every candidate is at most `k2`
  have fin : K.toNat ≤ k2.toNat ∧ ((p.we_master || (p.wy2 == p.ly && win_en p)) = true → p.wx.toNat < 167 →
      p.xpos.toNat ≤ p.wx.toNat → p.xpos.toNat + 8 * K.toNat ≤ p.wx.toNat) := by
    split at hK
    · rename_i c
      have c' : (p.we_master || (p.wy2 == p.ly && p.lcdc &&& 0x20 != 0)) = true ∧ wx < 167 ∧ wx ≥ x := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c
        exact ⟨c.1.1, c.1.2, c.2⟩
      have hge := UInt32.le_iff_toNat_le.mp c'.2.2
      have kw : ((wx - x) / 8).toNat = (p.wx.toNat - p.xpos.toNat) / 8 := by
        rw [UInt32.toNat_div, UInt32.toNat_sub_of_le _ _ c'.2.2, e8, wxn, exx]
      generalize (wx - x) / 8 = kw' at hK kw
      split at hK
      · rename_i d
        have := UInt32.lt_iff_toNat_lt.mp d
        subst hK
        exact ⟨by omega, fun _ _ _ => by omega⟩
      · rename_i d
        have := mt UInt32.lt_iff_toNat_lt.mpr d
        subst hK
        exact ⟨Nat.le_refl _, fun _ _ _ => by omega⟩
    · rename_i c
      subst hK
      refine ⟨Nat.le_refl _, fun a b d => absurd ?_ c⟩
      have a' : (p.we_master || (p.wy2 == p.ly && p.lcdc &&& 0x20 != 0)) = true := a
      have e167 : (167 : UInt32).toNat = 167 := rfl
      have h1 : wx < 167 := UInt32.lt_iff_toNat_lt.mpr (by omega)
      have h2 : wx ≥ x := UInt32.le_iff_toNat_le.mpr (by omega)
      rw [a', decide_eq_true h1, decide_eq_true h2]; rfl
  obtain ⟨f1, f2⟩ := fin
  refine ⟨hc, ?_, ?_, ?_, f2⟩
  all_goals clear f2; omega

/-- The last tile's fetches. -/
def wfetch (p : Core) (at_ : UInt8) (l : UInt32) : Core :=
  let p := { p with attrib := at_ }
  let a := Fast.map_addr p l
  let p := { p with reg1 := vram_at p a }
  let p := { p with nattrib := vram_at p (a + 0x2000) }
  let t := tile_addr p
  let p := { p with reg0 := vram_at p t }
  let r1 := vram_at p (t + 1)
  let p := { p with ntileword := Fast.tile_word p.reg0 r1 p.nattrib }
  { p with endx := (l + 8).toUInt8 }

theorem wfetch_eq (p : Core) (at_ : UInt8) (l : UInt32) : wfetch p at_ l = wpre p at_ l := by
  cases p; rfl

/-- The `k` tiles' pixels. -/
def wt_fin (p : Core) (k tw : UInt32) : Core :=
  let p := skip_pixels p (8 * k)
  let p := { p with tileword := tw }
  let p := { p with cycles := p.cycles - 8 * k.toUInt64.toInt64 }
  { p with state := PState.Tile0 }

theorem wt_fin_eq (p : Core) (k tw : UInt32) : wt_fin p k tw =
    { skip_pixels p (8 * k) with
      tileword := tw, cycles := (skip_pixels p (8 * k)).cycles - 8 * k.toUInt64.toInt64,
      state := PState.Tile0 } := by
  unfold wt_fin
  generalize skip_pixels p (8 * k) = q
  rfl

/-- The body of `Fast.whole_tiles` for `k` tiles. -/
def wt_body (p : Core) (k : UInt32) : Core :=
  let x0 := p.xpos.toUInt32
  let last := x0 + 8 * (k - 1)
  wt_fin (wfetch p (if k ≥ 2 then Fast.map_attrib p (last - 8) else p.nattrib) last) k
    (if k ≥ 2 then 0 else p.ntileword >>> 16)

theorem whole_tiles_eq (p : Core) : Fast.whole_tiles p =
    if (Fast.run_length p == 0) = true then (p, false) else (wt_body p (Fast.run_length p), true) := by
  cases p; rfl

theorem whole_tiles_ok (p t : Core) (hst : p.state = PState.Tile0) (hr : p.r717_pixels = false)
    (wd : p.win_draw_state &&& WIN_DRAW_START = 0) (h : Fast.whole_tiles p = (t, true)) :
    ∃ k, 0 < k ∧ t = sloop k p := by
  rw [whole_tiles_eq] at h
  obtain ⟨g, h⟩ := ite_ft h
  have hk : (Fast.run_length p).toNat ≠ 0 := by
    intro c
    apply g
    rw [beq_iff_eq, ← UInt32.toNat_inj]
    exact c
  obtain ⟨_, s2, s3, s4, s5⟩ := run_length_spec p hk
  generalize hK : Fast.run_length p = K at h hk s2 s3 s4 s5
  obtain ⟨m, hm⟩ : ∃ m, K.toNat = m + 1 := ⟨K.toNat - 1, by omega⟩
  have hcl : Clear p (8 * (m + 1)) := by
    refine ⟨hr, wd, ?_, ?_, ?_⟩
    · omega
    · intro a b c; have := s5 a b c; omega
    · omega
  obtain ⟨j, hj, e⟩ := whole_run m p hst hcl (by omega) (by omega)
  refine ⟨j, hj, ?_⟩
  rw [← e]
  have ht := (Prod.mk.inj h).1
  rw [← ht]
  have hx : p.xpos.toNat < 256 := p.xpos.toNat_lt
  have e8 : (8 : UInt32).toNat = 8 := rfl
  have e1 : (1 : UInt32).toNat = 1 := rfl
  have e2 : (2 : UInt32).toNat = 2 := rfl
  have el : p.xpos.toUInt32 + 8 * (K - 1) = lastK (m + 1) p := by
    apply UInt32.toNat_inj.mp
    have s1 : (K - 1).toNat = m := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by omega)), e1]; omega
    unfold lastK
    rw [UInt32.toNat_add, UInt32.toNat_mul, s1, e8, UInt8.toNat_toUInt32, Nat.toUInt32_eq,
      UInt32.toNat_ofNat']
    omega
  have n8 : (8 * K).toNat = 8 * (m + 1) := by rw [UInt32.toNat_mul, e8]; omega
  have two : (K ≥ 2) = (2 ≤ m + 1) := by
    apply propext
    show (2 : UInt32) ≤ K ↔ _
    rw [UInt32.le_iff_toNat_le, e2, hm]
  have tw : p.ntileword >>> 16 = sh p.ntileword 8 := by
    rw [← shr_if p.ntileword 16 8 rfl, if_neg (by decide)]
  have cy : (8 : Int64) * K.toUInt64.toInt64 = (8 * (m + 1)).toUInt64.toInt64 := by
    have a : K.toUInt64 = (m + 1).toUInt64 := by rw [u32_u64, hm]
    rw [a]
    show Int64.ofNat 8 * Int64.ofNat (m + 1) = Int64.ofNat (8 * (m + 1))
    rw [Int64.ofNat_mul]
  unfold wt_body
  simp only []
  rw [wt_fin_eq, wfetch_eq, skip_pixels_skipN _ _ (by omega), n8]
  simp only [el, two, tw, cy]
  unfold C wbody Fast.map_attrib
  rfl

/-! ## The invariant -/

/-- `Tile::f1` to `f4` (the states that are entered with the tile under way). -/
def mid : PState → Bool
  | .Tile1 => true
  | .Tile2 => true
  | .Tile3 => true
  | .Tile4 => true
  | _ => false

/-- What the fast paths need of the state: the tile ends on the line, and a tile under way has a pixel
left for each of the states `f<k> .. f5`, unless it ends with the line. -/
structure TileInv (s : Core) : Prop where
  endx : s.endx.toNat ≤ 168
  tile : ∀ k, 1 ≤ k → k ≤ 4 → s.state = st k → s.endx.toNat = 168 ∨ s.xpos.toNat + (6 - k) ≤ s.endx.toNat

theorem inv_nm {q : Core} (he : q.endx.toNat ≤ 168) (hm : mid q.state = false) : TileInv q := by
  refine ⟨he, fun k h1 h4 hs => ?_⟩
  have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  rcases this with h | h | h | h <;> subst h <;> rw [hs] at hm <;> exact absurd hm (by decide)

/-- `q` keeps `p`'s tile end and is not in the middle of a tile. -/
def Out (p q : Core) : Prop := q.endx = p.endx ∧ mid q.state = false

theorem Out.inv {p q : Core} (h : Out p q) (he : p.endx.toNat ≤ 168) : TileInv q :=
  inv_nm (by rw [h.1]; exact he) h.2

theorem shift_loop_keeps (x : Int32) : ∀ (fuel : Nat) (i : Int32) (p : Core),
    (shift_loop x fuel i p).endx = p.endx ∧ (shift_loop x fuel i p).xpos = p.xpos := by
  intro fuel
  induction fuel with
  | zero => intro i p; exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    intro i p
    simp only [shift_loop]
    split
    · exact ih _ _
    · exact ⟨rfl, rfl⟩

theorem mix_loop_keeps (x : Int32) : ∀ (fuel : Nat) (i : Int32) (p : Core) (a : UInt32) (b : UInt8) (c : UInt32),
    (mix_loop x fuel i p a b c).1.endx = p.endx ∧ (mix_loop x fuel i p a b c).1.xpos = p.xpos := by
  intro fuel
  induction fuel with
  | zero => intros; exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    intro i p a b c
    simp only [mix_loop]
    split
    · exact ih _ _ _ _ _
    · exact ⟨rfl, rfl⟩

theorem mix_keeps (p : Core) (f x : Int32) (tw : UInt32) (bg : UInt16) :
    (mix_sprites p f x tw bg).1.endx = p.endx ∧ (mix_sprites p f x tw bg).1.xpos = p.xpos := by
  have k := mix_loop_keeps x (f.toInt.toNat + 1) f p 0 0 0xFF
  unfold mix_sprites
  simp only []
  repeat' split
  all_goals exact k

theorem push_keeps (p : Core) (x y : UInt32) (c : UInt16) :
    (p.push_pixel x y c).endx = p.endx ∧ (p.push_pixel x y c).xpos = p.xpos := by
  unfold Core.push_pixel
  split <;> exact ⟨rfl, rfl⟩

theorem plot_keeps (p : Core) : (plot_pixel p).endx = p.endx ∧ (plot_pixel p).xpos = p.xpos + 1 := by
  unfold plot_pixel
  simp only []
  generalize hq : (if (p.wx.toNat.toInt32 == p.xpos.toNat.toInt32 &&
      (p.we_master || (p.wy2 == p.ly && win_en p)) && decide (p.xpos.toNat.toInt32 < 167)) = true then _ else p) = q
  have kq : q.endx = p.endx ∧ q.xpos = p.xpos := by
    rw [← hq]
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  refine ⟨?_, ?_⟩
  · show Core.endx _ = _
    rw [← kq.1]
    split
    · exact (shift_loop_keeps _ _ _ q).1
    · split
      · rw [(push_keeps _ _ _ _).1]
        split
        · exact (mix_keeps _ _ _ _ _).1
        · rfl
      · split
        · exact (mix_keeps _ _ _ _ _).1
        · rfl
  · show Core.xpos _ + 1 = _
    rw [← kq.2]
    congr 1
    split
    · exact (shift_loop_keeps _ _ _ q).2
    · split
      · rw [(push_keeps _ _ _ _).2]
        split
        · exact (mix_keeps _ _ _ _ _).2
        · rfl
      · split
        · exact (mix_keeps _ _ _ _ _).2
        · rfl

theorem skip_sprites_keeps : ∀ (n : Nat) (p : Core),
    (skip_sprites_at_x n p).endx = p.endx ∧ (skip_sprites_at_x n p).xpos = p.xpos := by
  intro n
  induction n with
  | zero => intro p; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro p
    simp only [skip_sprites_at_x]
    split
    · exact ih _
    · exact ⟨rfl, rfl⟩

theorem plot_state (p : Core) : (plot_pixel p).state = p.state := by
  have sl : ∀ (x : Int32) (fuel : Nat) (i : Int32) (p : Core), (shift_loop x fuel i p).state = p.state := by
    intro x fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro i p; simp only [shift_loop]; split
      · exact ih _ _
      · rfl
  have ml : ∀ (x : Int32) (fuel : Nat) (i : Int32) (p : Core) (a : UInt32) (b : UInt8) (c : UInt32),
      (mix_loop x fuel i p a b c).1.state = p.state := by
    intro x fuel
    induction fuel with
    | zero => intros; rfl
    | succ fuel ih =>
      intro i p a b c; simp only [mix_loop]; split
      · exact ih _ _ _ _ _
      · rfl
  have ms : ∀ (p : Core) (f x : Int32) (tw : UInt32) (bg : UInt16),
      (mix_sprites p f x tw bg).1.state = p.state := by
    intro p f x tw bg
    have k := ml x (f.toInt.toNat + 1) f p 0 0 0xFF
    unfold mix_sprites
    simp only []
    repeat' split
    all_goals exact k
  have pu : ∀ (p : Core) (x y : UInt32) (c : UInt16), (p.push_pixel x y c).state = p.state := by
    intro p x y c; unfold Core.push_pixel; split <;> rfl
  unfold plot_pixel
  simp only []
  generalize hw : (if (p.wx.toNat.toInt32 == p.xpos.toNat.toInt32 &&
      (p.we_master || (p.wy2 == p.ly && win_en p)) && decide (p.xpos.toNat.toInt32 < 167)) = true then _ else p) = w
  have ws : w.state = p.state := by
    rw [← hw]
    repeat' split
    all_goals rfl
  show Core.state _ = _
  rw [← ws]
  split
  · exact sl _ _ _ w
  · split
    · rw [pu]
      split
      · exact ms _ _ _ _ _
      · rfl
    · split
      · exact ms _ _ _ _ _
      · rfl

theorem toNat_succ_le (x : UInt8) : (x + 1).toNat ≤ x.toNat + 1 := by
  rw [UInt8.toNat_add]; exact Nat.mod_le _ _

theorem ifns_keeps (p : Core) : (plot_pixel_if_no_sprite p).endx = p.endx ∧
    (plot_pixel_if_no_sprite p).xpos.toNat ≤ p.xpos.toNat + 1 := by
  unfold plot_pixel_if_no_sprite
  split
  · split
    · have a := plot_keeps (skip_sprites_at_x 11 p)
      have b := skip_sprites_keeps 11 p
      exact ⟨a.1.trans b.1, by rw [a.2, b.2]; exact toNat_succ_le _⟩
    · exact ⟨rfl, by omega⟩
  · have a := plot_keeps p
    exact ⟨a.1, by rw [a.2]; exact toNat_succ_le _⟩

theorem xpos_end_out (p : Core) : Out p (xpos_end p) := by
  refine ⟨rfl, ?_⟩
  unfold xpos_end next_call
  simp only []
  split <;> rfl

theorem eot_out (p : Core) : Out p (end_of_tile p) := by
  unfold end_of_tile
  split
  · exact ⟨rfl, rfl⟩
  · exact xpos_end_out p

theorem load_inc_out (p : Core) (nx : PState) (h : mid nx = false) : Out p (load_inc p nx) := by
  have e := (ifns_keeps p).1
  unfold load_inc
  simp only []
  generalize plot_pixel_if_no_sprite p = q at e ⊢
  split
  · exact ⟨(eot_out q).1.trans e, (eot_out q).2⟩
  · exact ⟨e, h⟩

theorem check_win_keeps (p : Core) : (check_win p).1.endx = p.endx ∧ (check_win p).1.xpos = p.xpos ∧
    ((check_win p).2 = true → (check_win p).1.state = PState.Win0) ∧
    ((check_win p).2 = false → (check_win p).1.state = p.state) := by
  unfold check_win
  split
  · exact ⟨rfl, rfl, fun h => absurd h Bool.false_ne_true, fun _ => rfl⟩
  · simp only []
    split
    · exact ⟨rfl, rfl, fun _ => rfl, fun h => absurd h.symm Bool.false_ne_true⟩
    · exact ⟨rfl, rfl, fun h => absurd h Bool.false_ne_true, fun _ => rfl⟩

theorem Out.of {p q r : Core} (h : Out q r) (e : q.endx = p.endx) : Out p r := ⟨h.1.trans e, h.2⟩

theorem f5_out : ∀ (endx : UInt8) (n : Nat) (p : Core), p.state = PState.Tile5 → Out p (tile_f5_loop endx n p) := by
  intro endx n
  induction n with
  | zero => intro p h; exact ⟨rfl, by show mid p.state = false; rw [h]; rfl⟩
  | succ n ih =>
    intro p h
    have k := check_win_keeps p
    rw [f5_loop_succ]
    split
    · rename_i c
      exact ⟨k.1, by rw [k.2.2.1 c]; rfl⟩
    · rename_i c
      have c' : (check_win p).2 = false := by
        cases d : (check_win p).2
        · rfl
        · exact absurd d c
      have hs : (check_win p).1.state = PState.Tile5 := (k.2.2.2 c').trans h
      have he := k.1
      generalize (check_win p).1 = q at hs he ⊢
      simp only []
      split
      · exact ⟨he, rfl⟩
      · generalize hr : (if (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true then skip_sprites_at_x 11 q else q) = r
        have re : r.endx = p.endx := by
          rw [← hr]; split
          · exact (skip_sprites_keeps 11 q).1.trans he
          · exact he
        have rs : r.state = PState.Tile5 := by
          rw [← hr]; split
          · obtain ⟨k, hk⟩ := skip_sprites_eq 11 q
            rw [hk]; exact hs
          · exact hs
        have ps : (plot_pixel r).state = PState.Tile5 := by
          rw [show (plot_pixel r).state = r.state from plot_state r, rs]
        have pe : (plot_pixel r).endx = p.endx := (plot_keeps r).1.trans re
        have f5 : f5p q = plot_pixel r := by unfold f5p; rw [hr]
        rw [f5]
        generalize plot_pixel r = w at ps pe ⊢
        split
        · split
          · exact ⟨pe, rfl⟩
          · exact (xpos_end_out w).of pe
        · split
          · exact ⟨pe, by show mid w.state = false; rw [ps]; rfl⟩
          · exact (ih (next_call w 1 w.state) ps).of pe

theorem win_inc_out (p : Core) (nx : PState) (h : mid nx = false) : Out p (win_inc p nx) := by
  have e := (ifns_keeps p).1
  unfold win_inc
  split
  · simp only []
    generalize plot_pixel_if_no_sprite p = q at e ⊢
    split
    · exact ⟨(eot_out q).1.trans e, (eot_out q).2⟩
    · exact ⟨e, h⟩
  · exact ⟨rfl, h⟩

/-- One pixel of a tile: what `tile_inc` leaves satisfies the invariant. -/
theorem tile_inc_inv (p : Core) (s : Nat) (hs : s ≤ 4) (he : p.endx.toNat ≤ 168)
    (h : p.endx.toNat = 168 ∨ p.xpos.toNat + (6 - s) ≤ p.endx.toNat) : TileInv (tile_inc p (st (s + 1))) := by
  have k := ifns_keeps p
  unfold tile_inc
  simp only []
  generalize plot_pixel_if_no_sprite p = q at k ⊢
  split
  · exact (xpos_end_out q).inv (by rw [k.1]; exact he)
  · refine ⟨by show q.endx.toNat ≤ 168; rw [k.1]; exact he, fun j h1 h4 hj => ?_⟩
    have ej : j = s + 1 := by
      have a : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      have b : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 := by omega
      change st (s + 1) = st j at hj
      rcases a with a | a | a | a <;> rcases b with b | b | b | b | b <;> subst a <;> subst b <;>
        first | rfl | cases hj
    show q.endx.toNat = 168 ∨ q.xpos.toNat + (6 - j) ≤ q.endx.toNat
    have := k.2
    rw [k.1]; omega

def wt_pre (p : Core) : Core :=
  let x := p.xpos.toUInt32
  let p := { p with tileword := p.ntileword, attrib := p.nattrib, endx := (x + 8).toUInt8 }
  if p.win_draw_state &&& WIN_DRAW_STARTED != 0 then
    let col := ((x.toNat + p.wscx.toNat) / 8) % 32
    fetch_map p (win_map_row p + col)
  else
    let lag : Nat := if p.cgb then 1 else 0
    let col := ((p.scx.toNat + x.toNat + 1 - lag) / 8) &&& 0x1F
    fetch_map p (bg_map_row p + col)

def wt_end (p : Core) : Core :=
  let p := { p with reg0 := tile_byte p false }
  let r1 := tile_byte p true
  let next_word := tile_word p.reg0 r1 p.nattrib
  let p := if p.r717_pixels then plot_n 8 p else skip_pixels p 8
  { p with ntileword := next_word, cycles := p.cycles - 8, state := PState.Tile0 }

theorem whole_tile_eq (p : Core) : whole_tile p =
    if (p.cycles < 7 || p.xpos.toUInt32 + 8 ≥ XPOS_END) = true then (p, false)
    else if (p.sp_x.get! p.next_sprite.toNat).toUInt32 < p.xpos.toUInt32 + 8 then (p, false)
    else if ((p.we_master || (p.wy2 == p.ly && win_en p)) && p.wx.toUInt32 ≥ p.xpos.toUInt32
        && p.wx.toUInt32 < p.xpos.toUInt32 + 8 && p.wx.toUInt32 < 167) = true then (p, false)
    else (wt_end (wt_pre p), true) := rfl

theorem wt_end_endx (p : Core) : (wt_end p).endx = p.endx := by
  have rep : ∀ (n : Nat) (w : Core), (plot_n n w).endx = w.endx := by
    intro n
    induction n with
    | zero => intro w; rfl
    | succ n ih => intro w; exact (ih _).trans (plot_keeps w).1
  have res : ∀ w : Core, (skip_pixels w 8).endx = w.endx := by
    intro w; rw [skip_pixels_skipN w 8 (by decide)]; rfl
  show Core.endx (if _ then plot_n 8 _ else skip_pixels _ 8) = _
  split
  · exact rep _ _
  · exact res _

theorem whole_tile_inv (p : Core) : (whole_tile p).2 = true →
    (whole_tile p).1.endx.toNat ≤ 168 ∧ mid (whole_tile p).1.state = false := by
  rw [whole_tile_eq]
  split
  · intro c; cases c
  rename_i g
  split
  · intro c; cases c
  split
  · intro c; cases c
  intro _
  refine ⟨?_, rfl⟩
  have hx : p.xpos.toNat < 256 := p.xpos.toNat_lt
  have h8 : (p.xpos.toUInt32 + 8).toNat = p.xpos.toNat + 8 := by
    have e8 : (8 : UInt32).toNat = 8 := rfl
    rw [UInt32.toNat_add, UInt8.toNat_toUInt32, e8]; omega
  have lt : p.xpos.toNat + 8 < 168 := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at g
    have := mt UInt32.le_iff_toNat_le.mpr g.2
    have e168 : XPOS_END.toNat = 168 := rfl
    omega
  have e : (wt_pre p).endx = (p.xpos.toUInt32 + 8).toUInt8 := by
    unfold wt_pre
    simp only []
    split <;> rfl
  show (wt_end (wt_pre p)).endx.toNat ≤ 168
  rw [wt_end_endx, e, UInt32.toNat_toUInt8, h8]; omega

/-- What `load_f5` does after its pixel. -/
def f5_join (p : Core) : Core :=
  let c := cur p
  let same := c == p.next_sprite.toNat
  let entry := if same then c else p.next_sprite.toNat - 1
  let p :=
    if same then { p with next_sprite := p.next_sprite + 1 }
    else
      { p with sp_x := p.sp_x.set! entry (p.sp_x.get! c),
               sp_oampos := p.sp_oampos.set! entry (p.sp_oampos.get! c),
               sp_line := p.sp_line.set! entry (p.sp_line.get! c),
               sp_attrib := p.sp_attrib.set! entry (p.sp_attrib.get! c) }
  let a := p.sp_attrib.get! entry
  let p := { p with sp_word := p.sp_word.set! entry (tile_word p.reg0 p.reg1 a) }
  let p := { p with sp_x := p.sp_x.set! entry p.xpos }
  if p.xpos == p.endx then end_of_tile p else next_call p 1 PState.Tile5

theorem f5_join_out (p : Core) : Out p (f5_join p) := by
  have key : ∀ w : Core, w.endx = p.endx →
      Out p (if (w.xpos == w.endx) = true then end_of_tile w else next_call w 1 PState.Tile5) := by
    intro w e
    split
    · exact (eot_out w).of e
    · exact ⟨e, rfl⟩
  unfold f5_join
  refine key _ ?_
  show Core.endx (if _ then _ else _) = _
  split <;> rfl

theorem tileInv_dispatch (p : Core) (h : TileInv p) : TileInv (dispatch_state p) := by
  have he := h.endx
  have out : ∀ q, Out p q → TileInv q := fun q o => o.inv he
  -- the states `f1` to `f4`
  have mids : ∀ (q : Core) (s : Nat), 1 ≤ s → s ≤ 4 → p.state = st s → q.endx = p.endx → q.xpos = p.xpos →
      TileInv (tile_inc q (st (s + 1))) := by
    intro q s h1 h4 hs e1 e2
    exact tile_inc_inv q s h4 (by rw [e1]; exact he) (by rw [e1, e2]; exact h.tile s h1 h4 hs)
  unfold dispatch_state
  cases hs : p.state <;> simp only []
  case M2Ly0 => exact out _ ⟨rfl, rfl⟩
  case M2LyNon0F0 =>
    apply out
    unfold m2_lynon0_f0 next_call
    simp only []
    refine ⟨?_, rfl⟩
    split <;> rfl
  case M2LyNon0F1 =>
    apply out
    unfold m2_lynon0_f1 next_call
    simp only []
    refine ⟨?_, rfl⟩
    split <;> rfl
  case M3StartF0 =>
    apply out
    unfold m3_start_f0
    simp only []
    refine ⟨?_, rfl⟩
    show Core.endx _ = _
    split <;> rfl
  case M3StartF1 =>
    have lp : ∀ (n : Nat) (q : Core), (m3_start_f1_loop n q).1.endx = q.endx ∧
        (m3_start_f1_loop n q).1.state = q.state := by
      intro n
      induction n with
      | zero => intro q; exact ⟨rfl, rfl⟩
      | succ n ih =>
        intro q
        simp only [m3_start_f1_loop]
        split
        · split
          · exact ⟨rfl, rfl⟩
          · generalize hr : (if (q.xpos &&& 7 == 0) = true then _ else _ : Core) = r
            have kr : r.endx = q.endx ∧ r.state = q.state := by
              rw [← hr]
              repeat' split
              all_goals exact ⟨rfl, rfl⟩
            split
            · exact kr
            · exact ⟨(ih _).1.trans kr.1, (ih _).2.trans kr.2⟩
        · exact ⟨rfl, rfl⟩
    rw [m3_f1_eq]
    split
    · exact out _ ⟨(lp 80 p).1, by rw [(lp 80 p).2, hs]; rfl⟩
    · generalize (m3_start_f1_loop 80 p).1 = r
      have te : (m3_tail r).endx = 8 - ((load_sprite_list r).scx &&& 7) := rfl
      have tx : (m3_tail r).xpos = 0 := rfl
      have ts : (m3_tail r).state = (match ((load_sprite_list r).scx &&& 7).toNat with
        | 0 => PState.Tile0 | 1 => PState.Tile1 | 2 => PState.Tile2 | 3 => PState.Tile3
        | 4 => PState.Tile4 | _ => PState.Tile5) := rfl
      generalize m3_tail r = t at te tx ts ⊢
      generalize load_sprite_list r = q at te ts
      have h7 : (q.scx &&& 7).toNat ≤ 7 := by
        rw [UInt8.toNat_and]; exact Nat.and_le_right
      have e : (8 - (q.scx &&& 7)).toNat = 8 - (q.scx &&& 7).toNat := by
        have e8 : (8 : UInt8).toNat = 8 := rfl
        rw [UInt8.toNat_sub_of_le _ _ (UInt8.le_iff_toNat_le.mpr (by omega)), e8]
      refine ⟨by rw [te]; omega, fun j h1 h4 hj => Or.inr ?_⟩
      rw [tx, te, e]
      rw [ts] at hj
      show 0 + (6 - j) ≤ 8 - (q.scx &&& 7).toNat
      have a : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
      have b : (q.scx &&& 7).toNat = 0 ∨ (q.scx &&& 7).toNat = 1 ∨ (q.scx &&& 7).toNat = 2 ∨
          (q.scx &&& 7).toNat = 3 ∨ (q.scx &&& 7).toNat = 4 ∨ 5 ≤ (q.scx &&& 7).toNat := by omega
      rcases b with b | b | b | b | b | b
      iterate 5
        rw [b] at hj ⊢
        rcases a with a | a | a | a <;> subst a <;> first | omega | cases hj
      obtain ⟨d, hd⟩ : ∃ d, (q.scx &&& 7).toNat = d + 5 := ⟨(q.scx &&& 7).toNat - 5, by omega⟩
      rw [hd] at hj
      rcases a with a | a | a | a <;> subst a <;> cases hj
  case Tile0 =>
    have k := check_win_keeps p
    unfold tile_f0
    simp only []
    split
    · rename_i c
      exact out _ ⟨k.1, by rw [k.2.2.1 c]; rfl⟩
    · have k1 := k.1
      generalize (check_win p).1 = q at k1 ⊢
      have wt := whole_tile_inv q
      generalize hf : (if q.r717_pixels = true then whole_tile q else (q, false)) = fr
      split
      · rename_i c
        have : fr = whole_tile q := by
          rw [← hf] at c ⊢
          split
          · rfl
          · rename_i d; rw [if_neg d] at c; exact absurd c Bool.false_ne_true
        rw [this] at c ⊢
        exact inv_nm (wt c).1 (wt c).2
      · rename_i c
        have : fr.1 = q := by
          rw [← hf] at c ⊢
          split
          · rename_i d
            rw [if_pos d] at c
            have key : (whole_tile q).2 = false → (whole_tile q).1 = q := by
              rw [whole_tile_eq]
              repeat' split
              all_goals first
                | (intro _; rfl)
                | (intro c; cases c)
            exact key (by
              cases e : (whole_tile q).2
              · rfl
              · exact absurd e c)
          · rfl
        rw [this]
        have fp := f0_pre_endx q
        have fx : (f0_pre q).xpos = q.xpos := by
          obtain ⟨tw, a, ex, r1, na, e⟩ := f0_pre_eq q; rw [e]
        have e0 : st (0 + 1) = PState.Tile1 := rfl
        have goal : TileInv (tile_inc (f0_pre q) PState.Tile1) := by
          rw [← e0]
          refine tile_inc_inv _ 0 (by omega) (by rw [fp]; omega) ?_
          rw [fp, fx]; omega
        exact goal
  case Tile1 =>
    have k := check_win_keeps p
    unfold tile_simple
    simp only []
    split
    · rename_i c
      exact out _ ⟨k.1, by rw [k.2.2.1 c]; rfl⟩
    · exact mids _ 1 (by omega) (by omega) hs k.1 k.2.1
  case Tile2 =>
    have k := check_win_keeps p
    unfold tile_f2
    simp only []
    split
    · rename_i c
      exact out _ ⟨k.1, by rw [k.2.2.1 c]; rfl⟩
    · exact mids _ 2 (by omega) (by omega) hs k.1 k.2.1
  case Tile3 =>
    have k := check_win_keeps p
    unfold tile_simple
    simp only []
    split
    · rename_i c
      exact out _ ⟨k.1, by rw [k.2.2.1 c]; rfl⟩
    · exact mids _ 3 (by omega) (by omega) hs k.1 k.2.1
  case Tile4 =>
    have k := check_win_keeps p
    unfold tile_f4
    simp only []
    split
    · rename_i c
      exact out _ ⟨k.1, by rw [k.2.2.1 c]; rfl⟩
    · exact mids _ 4 (by omega) (by omega) hs k.1 k.2.1
  case Tile5 =>
    apply out
    exact (f5_out p.endx 512 { p with state := PState.Tile5 } rfl).of rfl
  case Load0 => exact out _ ⟨rfl, rfl⟩
  case Load1 =>
    have k := check_win_keeps p
    unfold load_f1
    simp only []
    split
    · rename_i c
      exact out _ ⟨k.1, by rw [k.2.2.1 c]; rfl⟩
    · exact out _ ((load_inc_out _ .Load2 rfl).of k.1)
  case Load2 =>
    have k := check_win_keeps p
    unfold load_byte
    simp only [Bool.false_eq_true, if_false]
    split
    · rename_i c
      exact out _ ⟨k.1, by rw [k.2.2.1 c]; rfl⟩
    · exact out _ ((load_inc_out _ .Load3 rfl).of k.1)
  case Load3 =>
    have k := check_win_keeps p
    unfold load_f3
    simp only []
    split
    · rename_i c
      exact out _ ⟨k.1, by rw [k.2.2.1 c]; rfl⟩
    · exact out _ ((load_inc_out _ .Load4 rfl).of k.1)
  case Load4 =>
    have k := check_win_keeps p
    unfold load_byte
    simp only [if_true]
    split
    · rename_i c
      exact out _ ⟨k.1, by rw [k.2.2.1 c]; rfl⟩
    · exact out _ ((load_inc_out _ .Load5 rfl).of k.1)
  case Load5 =>
    have k := check_win_keeps p
    have eq : load_f5 p = if (check_win p).2 = true then (check_win p).1
        else f5_join (plot_pixel_if_no_sprite (check_win p).1) := rfl
    rw [eq]
    split
    · rename_i c
      exact out _ ⟨k.1, by rw [k.2.2.1 c]; rfl⟩
    · exact out _ ((f5_join_out _).of ((ifns_keeps _).1.trans k.1))
  case Win0 =>
    unfold win_f0
    simp only []
    generalize hq : (if (p.xpos == p.endx) = true then _ else p : Core) = q
    have qe : q.endx.toNat ≤ 168 := by
      rw [← hq]; split
      · have h8 : (p.xpos.toUInt32 + 8).toNat ≤ p.xpos.toNat + 8 := by
          have e8 : (8 : UInt32).toNat = 8 := rfl
          rw [UInt32.toNat_add, UInt8.toNat_toUInt32, e8]; exact Nat.mod_le _ _
        show (UInt32.toUInt8 _).toNat ≤ 168
        rw [UInt32.toNat_toUInt8]
        refine Nat.le_trans (Nat.mod_le _ _) ?_
        split
        · exact Nat.le_refl _
        · rename_i c
          have := mt UInt32.le_iff_toNat_le.mpr c
          have e168 : XPOS_END.toNat = 168 := rfl
          omega
      · exact he
    generalize hr : (if ({ q with wscx := 8 - q.xpos }.win_draw_state &&& WIN_DRAW_STARTED != 0) = true
      then _ else _ : Core) = r
    have re : r.endx = q.endx := by
      rw [← hr]; split <;> rfl
    split
    · exact inv_nm (by show r.endx.toNat ≤ 168; rw [re]; exact qe) rfl
    · exact (win_inc_out r .Win1 rfl).inv (by rw [re]; exact qe)
  case Win1 => exact out _ (win_inc_out p .Win2 rfl)
  case Win2 => exact out _ ((win_inc_out _ .Win3 rfl).of rfl)
  case Win3 => exact out _ (win_inc_out p .Win4 rfl)
  case Win4 => exact out _ ((win_inc_out _ .Win5 rfl).of rfl)
  case Win5 => exact out _ (win_inc_out p .Tile0 rfl)

/-! ## `FastOk` and `FastRun` -/

theorem tile_fast (p t : Core) (s : Nat) (hs : s ≤ 5) (hst : p.state = st s) (inv : TileInv p)
    (hr : p.r717_pixels = false)
    (h : (if (if (s.toUInt32 == 5) = true then Fast.sprite_load p else (p, false)).2 = true
          then (if (s.toUInt32 == 5) = true then Fast.sprite_load p else (p, false))
          else if (if (s.toUInt32 == 0 && p.win_draw_state &&& WIN_DRAW_START == 0) = true
                    then Fast.whole_tiles p else (p, false)).2 = true
            then (if (s.toUInt32 == 0 && p.win_draw_state &&& WIN_DRAW_START == 0) = true
                    then Fast.whole_tiles p else (p, false))
            else Fast.tile_steps p s.toUInt32) = (t, true)) :
    ∃ k, 0 < k ∧ t = sloop k p := by
  have cs : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  generalize hsl : (if (s.toUInt32 == 5) = true then Fast.sprite_load p else (p, false)) = sl at h
  generalize hwt : (if (s.toUInt32 == 0 && p.win_draw_state &&& WIN_DRAW_START == 0) = true
    then Fast.whole_tiles p else (p, false)) = wt at h
  cases c1 : sl.2
  case true =>
    rw [if_pos c1] at h
    subst h
    have s5 : s = 5 := by
      rcases cs with a | a | a | a | a | a <;> subst a <;> first | rfl | cases (Prod.mk.inj hsl).2
    subst s5
    exact sprite_load_ok p t (Or.inl hst) hsl
  rw [c1, if_neg Bool.false_ne_true] at h
  cases c2 : wt.2
  case true =>
    rw [if_pos c2] at h
    subst h
    split at hwt
    · rename_i d
      rw [Bool.and_eq_true] at d
      have s0 : s = 0 := by
        rcases cs with a | a | a | a | a | a <;> subst a <;> first | rfl | cases d.1
      subst s0
      exact whole_tiles_ok p t hst hr (eq_of_beq d.2) hwt
    · cases (Prod.mk.inj hwt).2
  rw [c2, if_neg Bool.false_ne_true] at h
  have hE : tend s p ≤ 168 := by
    unfold tend
    split
    · exact Nat.min_le_left _ _
    · exact inv.endx
  obtain ⟨hcl, hc, hx, e⟩ := tile_steps_spec p t s hs hr hE h
  obtain ⟨j, hj, e'⟩ := T_run (5 - s) s p (by omega) hst hcl hc hE hx (fun a b => by
    have : tend s p = p.endx.toNat := by unfold tend; rw [if_neg (by omega)]
    rw [this]; exact inv.tile s a b hst)
  exact ⟨j, hj, e.trans e'⟩

theorem fastOk_of_inv (s : Core) (h : TileInv s) (hr : s.r717_pixels = false) : FastOk s := by
  intro t ht
  unfold Fast.tile_state at ht
  cases hs : s.state <;> rw [hs] at ht <;> simp only [] at ht
  case Tile0 => exact tile_fast s t 0 (by omega) hs h hr ht
  case Tile1 => exact tile_fast s t 1 (by omega) hs h hr ht
  case Tile2 => exact tile_fast s t 2 (by omega) hs h hr ht
  case Tile3 => exact tile_fast s t 3 (by omega) hs h hr ht
  case Tile4 => exact tile_fast s t 4 (by omega) hs h hr ht
  case Tile5 => exact tile_fast s t 5 (by omega) hs h hr ht
  case Load0 =>
    rw [if_pos (by decide)] at ht
    exact sprite_load_ok s t (Or.inr hs) ht
  all_goals
    rw [if_neg (by decide)] at ht
    exact absurd (Prod.mk.inj ht).2 Bool.false_ne_true

theorem tileInv_sloop (n : Nat) (s : Core) (h : TileInv s) : TileInv (sloop n s) := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    simp only [sloop]
    split
    · exact ih _ (tileInv_dispatch s h)
    · exact h

theorem fastRun_of_inv (s : Core) (h : TileInv s) (hr : s.r717_pixels = false) : FastRun s :=
  fun j => fastOk_of_inv _ (tileInv_sloop j s h) (sloop_r717 j s hr)

end Ratboy.Ppu.CatchUp
