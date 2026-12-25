/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Predict
import RatboyModel.Ppu.LinkCore
import RatboyModel.Ppu.LinkPalette
import RatboyModel.Ppu.LinkLcd
import RatboyModel.Ppu.LinkSprites
import RatboyModel.Ppu.Frame
import RatboyModel.Spec.PpuPredict
import RatboyModel.Spec.PpuRender
/-! The formal link of `crates/ppu/src/predict.rt`: the model's x-position prediction is the
specification `specs/PpuPredict.antt`. -/

namespace Ratboy.Ppu.LinkPredict

/- `omega` uses `Classical.choice` on a conjunction: split it first. -/
local macro "omg" : tactic => `(tactic| ((repeat' apply And.intro) <;> omega))

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Render Ratboy.Ppu.Predict
open RatboyModel.Spec RatboyModel.Spec.PpuPredict
open RatboyModel.Prelude

/-! ## Words -/

theorem u32_add (a b : UInt32) : (a + b).toNat = w32 (a.toNat + b.toNat) := by
  rw [UInt32.toNat_add]; rfl

theorem u32_sub (a b : UInt32) : (a - b).toNat = sub32 a.toNat b.toNat := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have e : (a - b).toNat = (2 ^ 32 - b.toNat + a.toNat) % 2 ^ 32 := UInt32.toNat_sub a b
  have f : sub32 a.toNat b.toNat = (a.toNat + 4294967296 - b.toNat) % 4294967296 := rfl
  rw [e, f]
  omg

theorem i32_range (x : Int32) : -2147483648 ≤ x.toInt ∧ x.toInt < 2147483648 := by
  have h : x.toInt = x.toBitVec.toInt := rfl
  have l := x.toBitVec.isLt
  rw [h, BitVec.toInt_eq_toNat_cond]
  by_cases c : 2 * x.toBitVec.toNat < 2 ^ 32
  · rw [if_pos c]; exact ⟨by omg, by omg⟩
  · rw [if_neg c]; exact ⟨by omg, by omg⟩

theorem i32_add (a b : Int32) (h : -2147483648 ≤ a.toInt + b.toInt)
    (h' : a.toInt + b.toInt < 2147483648) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int32.toInt_add]; exact Int.bmod_eq_of_le (by omg) (by omg)

theorem i32_sub (a b : Int32) (h : -2147483648 ≤ a.toInt - b.toInt)
    (h' : a.toInt - b.toInt < 2147483648) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int32.toInt_sub]; exact Int.bmod_eq_of_le (by omg) (by omg)

theorem i32_u32 (x : Int32) : x.toUInt32.toNat = u32_of x.toInt := by
  have e : x.toUInt32.toNat = x.toBitVec.toNat := rfl
  have h : x.toInt = x.toBitVec.toInt := rfl
  have l := x.toBitVec.isLt
  rw [e, h, BitVec.toInt_eq_toNat_cond]
  generalize x.toBitVec.toNat = n at l ⊢
  by_cases c : 2 * n < 2 ^ 32
  · rw [if_pos c]
    show n = n % 4294967296
    omg
  · rw [if_neg c]
    have q : (n : Int) - ((2 ^ 32 : Nat) : Int) = Int.negSucc (4294967295 - n) := by
      rw [Int.negSucc_eq]; omg
    rw [q]
    show n = 4294967296 - Nat.succ ((4294967295 - n) % 4294967296)
    omg

open Ratboy.Ppu.LinkLcd (intAdd_eq intSub_eq intLeb_eq intLtb_eq cond_ite)
open Ratboy.Ppu.LinkCore (sub64_link w64_add shl_ds_link u8_beq u64_beq)
open Ratboy.Ppu.LinkPalette (at_bytes)
open Ratboy.Ppu.LinkSprites (ensure_sorted_link num_sprites_link)

theorem i32_lt (a b : Int32) : (a < b) = (a.toInt < b.toInt) := propext Int32.lt_iff_toInt_lt
theorem i32_le (a b : Int32) : (a ≤ b) = (a.toInt ≤ b.toInt) := propext Int32.le_iff_toInt_le

theorem u8_i32 (x : UInt8) : (Predict.i32 x).toInt = (x.toNat : Int) := by
  have := x.toNat_lt
  unfold Predict.i32 Nat.toInt32
  exact Int32.toInt_ofNat_of_lt (by omg)

theorem min_link (a b : Int32) :
    (Predict.min_i32 a b).toInt = PpuPredict.min_i32 a.toInt b.toInt := by
  unfold Predict.min_i32 PpuPredict.min_i32
  simp only [intLtb_eq, i32_lt]
  by_cases h : a.toInt < b.toInt
  · rw [if_pos h, decide_eq_true h]
  · rw [if_neg h, decide_eq_false h]

/-! ## The helpers of render.rt and sprites.rt -/

theorem win_en_link (p : Core) : Predict.win_en p = PpuRender.win_en (absCore p) := by
  show (p.lcdc &&& 32 != 0) = !(Nat.beq (Nat.land (absCore p).lcdc 32) 0)
  rw [Ratboy.Ppu.LinkCore.bit_ne]; rfl

theorem obj_en_link (p : Core) : Predict.obj_en p = PpuRender.obj_en (absCore p) := by
  show (p.lcdc &&& 2 != 0) = !(Nat.beq (Nat.land (absCore p).lcdc 2) 0)
  rw [Ratboy.Ppu.LinkCore.bit_ne]; rfl

/- `Render.win_en` and `Render.obj_en` are the same tests. -/
theorem render_win_en (p : Core) : Render.win_en p = Predict.win_en p := rfl
theorem render_obj_en (p : Core) : Render.obj_en p = Predict.obj_en p := rfl

theorem intEqb_eq (a b : Int) : intEqb a b = decide (a = b) := by
  unfold intEqb
  have h : ∀ m n : Nat, Nat.beq m n = decide (m = n) := fun m n => by
    by_cases c : m = n
    · rw [decide_eq_true c, c, Nat.beq_refl]
    · rw [decide_eq_false c]
      cases e : Nat.beq m n
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true e) c
  rw [h]
  cases a <;> cases b <;> simp only [intPositivePart, intNegativePart, Int.ofNat_eq_natCast] <;>
    exact decide_eq_decide.mpr ⟨fun h => by omg, fun h => by omg⟩

theorem win_start_req_link (p : Core) (x : UInt32) (wds : UInt8) :
    PpuRender.win_start_req (absCore p) x.toNat wds.toNat =
        (Render.win_start_req p x wds).2.toNat ∧
      PpuRender.win_start_req_result (absCore p) x.toNat wds.toNat =
        (Render.win_start_req p x wds).1 := by
  have e1 : (absCore p).cgb = p.cgb := rfl
  have l : (x < 167) = (x.toNat < 167) := by rw [UInt32.lt_iff_toNat_lt]; rfl
  have a : (wds &&& 2).toNat = Nat.land wds.toNat 2 := UInt8.toNat_and _ _
  have b : ∀ y : UInt8, (y &&& ~~~2).toNat = Nat.land y.toNat 253 := fun y => by
    rw [UInt8.toNat_and]
    have : (~~~(2 : UInt8)).toNat = 253 := by decide
    rw [this]; rfl
  have w : Render.win_en p = PpuRender.win_en (absCore p) := win_en_link p
  have z : ∀ y : UInt8, (y != 0) = !(Nat.beq y.toNat 0) := fun y => by
    have h : ∀ n : Fin 256, (UInt8.ofNat n.val != 0) = !(Nat.beq n.val 0) := by
      set_option maxRecDepth 8000 in decide
    have := h ⟨y.toNat, y.toNat_lt⟩
    rwa [UInt8.ofNat_toNat] at this
  have blt : Nat.blt x.toNat 167 = decide (x.toNat < 167) := Ratboy.Ppu.LinkLcd.nblt _ _
  unfold PpuRender.win_start_req PpuRender.win_start_req_result Render.win_start_req
  simp only [e1, l, blt, w, WIN_DRAW_STARTED]
  cases hc : p.cgb <;> by_cases h : x.toNat < 167 <;>
    cases k : PpuRender.win_en (absCore p) <;>
    simp [h, k, a, b, z]

theorem next_m2_time_link (p : Core) (hly : p.ly.toNat ≤ 154) :
    (Render.next_m2_time p).toNat = PpuRender.next_m2_time (absCore p) := by
  have lt := Ratboy.Ppu.LinkCore.line_time_link p
  have e : (absCore p).ly = p.ly.toNat := rfl
  have e1 : (absCore p).ly_time = p.ly_time.toNat := rfl
  have e2 : (absCore p).cgb = p.cgb := rfl
  have l : (p.ly.toUInt64 < VRES - 1) = (p.ly.toNat < 143) := by
    rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; rfl
  have lte : PpuRender.next_m2_time (absCore p) =
      PpuLycnt.w64 (PpuLycnt.sub64 p.ly_time.toNat (PpuLycnt.line_time (absCore p)) +
        PpuLycnt.shl_ds (absCore p)
          (if p.ly.toNat < 143 then 450 else 456 * (154 - p.ly.toNat) + (if p.cgb then 2 else 1))) := by
    unfold PpuRender.next_m2_time
    simp only [e, e1, e2]
    have blt : Nat.blt p.ly.toNat 143 = decide (p.ly.toNat < 143) := Ratboy.Ppu.LinkLcd.nblt _ _
    rw [blt]
    by_cases h : p.ly.toNat < 143
    · rw [decide_eq_true h, if_pos h]
    · have m : intModulo (PpuRender.we_master_check_ly0 (absCore p)) 18446744073709551616 =
          (if p.cgb then 2 else 1) := by
        show intModulo (match (absCore p).cgb with | true => Int.ofNat 2 | false => Int.ofNat 1)
          18446744073709551616 = _
        rw [e2]; cases p.cgb <;> rfl
      rw [decide_eq_false h, if_neg h, m]
  rw [lte]
  unfold Render.next_m2_time
  dsimp only
  rw [w64_add, sub64_link, shl_ds_link, lt]
  congr 3
  simp only [l]
  by_cases h : p.ly.toNat < 143
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]
    have w : (we_master_check_ly0 p).toUInt64.toNat = (if p.cgb then 2 else 1) := by
      unfold we_master_check_ly0; cases p.cgb <;> decide
    have s : (154 - p.ly.toUInt64).toNat = 154 - p.ly.toNat := by
      rw [UInt64.toNat_sub_of_le, UInt8.toNat_toUInt64]
      · rfl
      · rw [UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]; exact hly
    have q : (if p.cgb = true then 2 else 1) ≤ 2 := by cases p.cgb <;> decide
    rw [UInt64.toNat_add, UInt64.toNat_mul, s, w, show (456 : UInt64).toNat = 456 from rfl]
    omg

theorem u8_ne0 (y : UInt8) : (y != 0) = !(Nat.beq y.toNat 0) := by
  have h : ∀ n : Fin 256, (UInt8.ofNat n.val != 0) = !(Nat.beq n.val 0) := by
    set_option maxRecDepth 8000 in decide
  have := h ⟨y.toNat, y.toNat_lt⟩
  rwa [UInt8.ofNat_toNat] at this

theorem x0_sprite_wait_link (p : Core) (first : UInt32) :
    (Render.x0_sprite_wait p first).toNat =
      PpuRender.x0_sprite_wait (absCore p) first.toNat := by
  have e1 : (absCore p).cgb = p.cgb := rfl
  have e2 : (absCore p).scx = p.scx.toNat := rfl
  have e3 : (absCore p).lcdc = p.lcdc.toNat := rfl
  have f : (first != 0) = !(Nat.beq first.toNat 0) := by
    have c : (first = 0) = (first.toNat = 0) := by
      rw [← UInt32.toNat_inj]; rfl
    rw [Ratboy.Ppu.LinkLcd.nbeq]
    by_cases h : first.toNat = 0
    · have : first = 0 := c ▸ h
      subst this; rfl
    · rw [decide_eq_false h]
      have : first ≠ 0 := fun q => h (c ▸ q)
      exact bne_iff_ne.mpr this
  have o : (Render.obj_en p) = PpuRender.obj_en (absCore p) := obj_en_link p
  have s7 : ((p.scx &&& 7).toUInt32).toNat = Nat.land p.scx.toNat 7 := by
    rw [UInt8.toNat_toUInt32, UInt8.toNat_and]; rfl
  have lt5 : ((p.scx &&& 7).toUInt32 < 5) = (Nat.land p.scx.toNat 7 < 5) := by
    rw [UInt32.lt_iff_toNat_lt, s7]; rfl
  unfold Render.x0_sprite_wait
  show _ = (match (!(Nat.beq first.toNat 0) || !(PpuRender.obj_en (absCore p) || p.cgb)) with
    | true => 0
    | false => match Nat.blt (Nat.land p.scx.toNat 7) 5 with
      | true => Nat.land p.scx.toNat 7
      | false => 5)
  dsimp only
  rw [f, o, Ratboy.Ppu.LinkLcd.nblt]
  generalize (!(Nat.beq first.toNat 0)) = A
  generalize PpuRender.obj_en (absCore p) = B
  cases A <;> cases B <;> cases p.cgb <;>
    simp only [Bool.not_true, Bool.not_false, Bool.or_true, Bool.or_false, Bool.true_or,
      Bool.false_or, Bool.false_eq_true, if_true, if_false] <;>
    (try rfl) <;>
    (simp only [lt5]
     by_cases h : Nat.land p.scx.toNat 7 < 5
     · rw [if_pos h, decide_eq_true h]; exact s7
     · rw [if_neg h, decide_eq_false h]; rfl)

theorem wx0_extra_link (p : Core) (x : Int32) (wds : UInt8) :
    (Render.wx0_extra p x wds).toNat =
      PpuRender.wx0_extra (absCore p) x.toInt wds.toNat := by
  have e1 : (absCore p).wx = p.wx.toNat := rfl
  have e2 : (absCore p).scx = p.scx.toNat := rfl
  have e3 : (absCore p).lcdc = p.lcdc.toNat := rfl
  have a : (p.wx == 0) = Nat.beq p.wx.toNat 0 := u8_beq _ _
  have b : (x == 1) = intEqb x.toInt (Int.ofNat 1) := by
    rw [intEqb_eq]
    have k : (1 : Int32).toInt = Int.ofNat 1 := by decide
    by_cases h : x.toInt = Int.ofNat 1
    · rw [decide_eq_true h]
      exact beq_iff_eq.mpr (Int32.toInt_inj.mp (h.trans k.symm))
    · rw [decide_eq_false h]
      exact beq_eq_false_iff_ne.mpr (fun c => h (by rw [c, k]))
  have c : (p.scx &&& 7 != 0) = !(Nat.beq (Nat.land p.scx.toNat 7) 0) := by
    rw [u8_ne0, UInt8.toNat_and]; rfl
  have d : (wds &&& WIN_DRAW_STARTED != 0) = !(Nat.beq (Nat.land wds.toNat 2) 0) := by
    rw [u8_ne0, UInt8.toNat_and]; rfl
  have w : Render.win_en p = PpuRender.win_en (absCore p) := win_en_link p
  unfold Render.wx0_extra
  rw [a, b, c, d, w]
  show _ = (match (Nat.beq p.wx.toNat 0 && intEqb x.toInt (Int.ofNat 1) &&
    !(Nat.beq (Nat.land p.scx.toNat 7) 0) && !(Nat.beq (Nat.land wds.toNat 2) 0) &&
    PpuRender.win_en (absCore p)) with | true => 1 | false => 0)
  generalize (Nat.beq p.wx.toNat 0 && intEqb x.toInt (Int.ofNat 1) &&
    !(Nat.beq (Nat.land p.scx.toNat 7) 0) && !(Nat.beq (Nat.land wds.toNat 2) 0) &&
    PpuRender.win_en (absCore p)) = C
  cases C <;> rfl


/-! ## The predictor -/

open Ratboy.Ppu.LinkLcd (nblt nble nbeq)

def absPos (q : Predict.Pos) : PpuPos :=
  { xpos := q.xpos.toInt, endx := q.endx.toInt, ly := q.ly.toNat, next_sprite := q.next_sprite,
    we_master := q.we_master, wds := q.wds.toNat, fno := q.fno.toInt }

def R (r : Core × UInt32) : PpuState.PpuCore × Nat := (absCore r.1, r.2.toNat)

theorem u32_toInt32 (x : UInt32) (h : x.toNat < 2147483648) : x.toInt32.toInt = (x.toNat : Int) := by
  have e : x.toInt32.toInt = x.toBitVec.toInt := rfl
  rw [e, BitVec.toInt_eq_toNat_cond, UInt32.toNat_toBitVec, if_pos (by omg)]

theorem list_spx_link (p : Core) (ly k : Nat) :
    PpuPredict.list_spx (absCore p) ly k =
      (p.oam_buf.get! ((p.sprite_map.get! (ly * 10 + k)).toNat + 1)).toNat := by
  show PpuPalette.at (PortLink.bytes p.oam_buf)
    (PpuPalette.at (PortLink.bytes p.sprite_map) (ly * 10 + k) + 1) = _
  rw [at_bytes, at_bytes]

theorem add_loop_link (p : Core) (ly end_ : Nat) (max first : UInt32) :
    ∀ (fuel k : Nat) (prev : UInt32) (sum : Int32), 0 ≤ sum.toInt →
      sum.toInt + 11 * (fuel : Int) ≤ 1000000 →
      PpuPredict.add_loop (absCore p) ly end_ max.toNat first.toNat fuel k prev.toNat sum.toInt =
        ((Predict.add_loop p ly end_ max first fuel k prev sum).1,
          (Predict.add_loop p ly end_ max first fuel k prev sum).2.toInt) := by
  intro fuel
  induction fuel with
  | zero => intro k prev sum _ _; rfl
  | succ n ih =>
    intro k prev sum h0 h1
    simp only [PpuPredict.add_loop, Predict.add_loop]
    by_cases hk : k < end_
    · rw [if_pos hk, nblt k, decide_eq_true hk]
      dsimp only
      rw [list_spx_link]
      generalize p.oam_buf.get! ((p.sprite_map.get! (ly * 10 + k)).toNat + 1) = b
      have eb : b.toUInt32.toNat = b.toNat := UInt8.toNat_toUInt32 b
      have gt : Nat.blt max.toNat b.toNat = decide (b.toUInt32 > max) := by
        rw [nblt]; exact decide_eq_decide.mpr (by rw [gt_iff_lt, UInt32.lt_iff_toNat_lt, eb])
      rw [gt]
      by_cases hm : b.toUInt32 > max
      · rw [if_pos hm, decide_eq_true hm]
      · rw [if_neg hm, decide_eq_false hm]
        dsimp only
        have er : PpuPredict.sub32 b.toNat first.toNat = (b.toUInt32 - first).toNat := by
          rw [u32_sub, eb]
        rw [er]
        generalize b.toUInt32 - first = rel
        have et : Nat.land rel.toNat 4294967288 = (rel &&& ~~~7).toNat := by
          rw [UInt32.toNat_and, show (~~~(7 : UInt32)).toNat = 4294967288 by decide]; rfl
        rw [et]
        generalize rel &&& ~~~7 = tile
        have ed : (rel % 8).toNat = rel.toNat % 8 := by rw [UInt32.toNat_mod]; rfl
        have di : ((rel % 8).toInt32).toInt = ((rel.toNat % 8 : Nat) : Int) := by
          rw [u32_toInt32 _ (by rw [ed]; omg), ed]
        have c : (Nat.blt (rel.toNat % 8) 5 && !(Nat.beq tile.toNat prev.toNat)) =
            (decide ((rel % 8).toInt32 < 5) && (tile != prev)) := by
          have a : Nat.blt (rel.toNat % 8) 5 = decide ((rel % 8).toInt32 < 5) := by
            rw [nblt]
            refine decide_eq_decide.mpr ?_
            rw [Int32.lt_iff_toInt_lt, di, show (5 : Int32).toInt = 5 by decide]
            exact ⟨fun h => by omg, fun h => by omg⟩
          have b' : (!(Nat.beq tile.toNat prev.toNat)) = (tile != prev) := by
            rw [nbeq]
            by_cases q : tile = prev
            · subst q; rw [decide_eq_true rfl]; exact (bne_self_eq_false' (a := tile)).symm
            · have : tile.toNat ≠ prev.toNat := fun w => q (UInt32.toNat_inj.mp w)
              rw [decide_eq_false this]; exact (bne_iff_ne.mpr q).symm
          rw [a, b']
        rw [c]
        have step : ∀ (cycles : Int32) (cy : Nat), cycles.toInt = (cy : Int) → cy ≤ 11 →
            PpuPredict.add_loop (absCore p) ly end_ max.toNat first.toNat n (k + 1) tile.toNat
                (intAdd sum.toInt (Int.ofNat cy)) =
              ((Predict.add_loop p ly end_ max first n (k + 1) tile (sum + cycles)).1,
                (Predict.add_loop p ly end_ max first n (k + 1) tile (sum + cycles)).2.toInt) := by
          intro cycles cy e le
          have add := i32_add sum cycles (by omg) (by omg)
          rw [intAdd_eq, show Int.ofNat cy = cycles.toInt from e.symm, ← add]
          exact ih (k + 1) tile (sum + cycles) (by omg) (by omg)
        generalize hC : (decide ((rel % 8).toInt32 < 5) && (tile != prev)) = cnd
        cases cnd
        · dsimp only
          rw [if_neg Bool.false_ne_true]
          exact step 6 6 (by decide) (by omg)
        · dsimp only
          rw [if_pos rfl]
          rw [Bool.and_eq_true, decide_eq_true_eq, Int32.lt_iff_toInt_lt, di,
            show (5 : Int32).toInt = 5 by decide] at hC
          have h5 := hC.1
          have k11 : (11 : Int32).toInt = 11 := by decide
          refine step (11 - (rel % 8).toInt32) (11 - rel.toNat % 8) ?_ (Nat.sub_le _ _)
          rw [i32_sub _ _ (by rw [k11, di]; omg) (by rw [k11, di]; omg), k11, di]
          omg
    · rw [if_neg hk, nblt k, decide_eq_false hk]

theorem add_sprite_cycles_link (p : Core) (ly start end_ : Nat) (max first prev acc : UInt32)
    (he : end_ ≤ 1000) :
    PpuPredict.add_sprite_cycles (absCore p) ly start end_ max.toNat first.toNat prev.toNat acc.toNat =
      ((Predict.add_sprite_cycles p ly start end_ max first prev acc).1,
        (Predict.add_sprite_cycles p ly start end_ max first prev acc).2.toNat) := by
  have z : (0 : Int32).toInt = 0 := by decide
  have h := add_loop_link p ly end_ max first (end_ - start) start prev 0 (by rw [z]; omg)
    (by rw [z]; omg)
  rw [z] at h
  unfold PpuPredict.add_sprite_cycles Predict.add_sprite_cycles
  dsimp only
  rw [show (Int.ofNat 0) = (0 : Int) from rfl, h]
  dsimp only
  rw [u32_add, i32_u32 (Predict.add_loop p ly end_ max first (end_ - start) start prev 0).2]

theorem num_sprites_le (p : Core) (ly : Nat) : Sprites.num_sprites p ly ≤ 127 := by
  unfold Sprites.num_sprites
  by_cases h : ly ≥ 144
  · rw [if_pos h]; omg
  · rw [if_neg h, UInt8.toNat_and]; exact Nat.and_le_right

def PosOk (n : Nat) (q : Predict.Pos) : Prop :=
  0 ≤ q.xpos.toInt ∧ q.xpos.toInt + 8 * (n : Int) ≤ 1400 ∧ 0 ≤ q.endx.toInt ∧
    q.endx.toInt ≤ 1500 ∧ 0 ≤ q.fno.toInt ∧ q.fno.toInt ≤ 5

def TxOk (tx : Int32) : Prop := 0 ≤ tx.toInt ∧ tx.toInt ≤ 200

theorem tile_sprites_link (p : Core) (q : Predict.Pos) (nwx tx : Int32) (c : UInt32)
    (hx : 0 ≤ q.xpos.toInt ∧ q.xpos.toInt ≤ 1400) (hf : 0 ≤ q.fno.toInt ∧ q.fno.toInt ≤ 5)
    (hn : 0 ≤ nwx.toInt ∧ nwx.toInt ≤ 255) (ht : TxOk tx) (p' : Core)
    (hp : p' = Sprites.ensure_sorted p q.ly.toNat) :
    (Predict.tile_sprites p q nwx tx c).1 = p' ∧
    (Predict.tile_sprites p q nwx tx c).2.toNat =
      PpuPredict.tile_sprites_sorted (absCore p') (absPos q) nwx.toInt tx.toInt c.toNat := by
  unfold Predict.tile_sprites PpuPredict.tile_sprites_sorted
  dsimp only
  rw [← hp]
  have eh : (absPos q).ly = q.ly.toNat := rfl
  have ek : (absPos q).next_sprite = q.next_sprite := rfl
  have ex : (absPos q).xpos = q.xpos.toInt := rfl
  have ee : (absPos q).endx = q.endx.toInt := rfl
  have ef : (absPos q).fno = q.fno.toInt := rfl
  rw [eh, ek, ex, ee, ef, ← num_sprites_link]
  have le := num_sprites_le p' q.ly.toNat
  generalize Sprites.num_sprites p' q.ly.toNat = stop at le ⊢
  rw [nble]
  by_cases hk : q.next_sprite ≥ stop
  · rw [if_pos hk, decide_eq_true hk]; exact ⟨rfl, rfl⟩
  · rw [if_neg hk, decide_eq_false hk]
    dsimp only
    rw [list_spx_link]
    generalize p'.oam_buf.get! ((p'.sprite_map.get! (q.ly.toNat * 10 + q.next_sprite)).toNat + 1) = b
    have sp : (Predict.i32 b).toInt = (b.toNat : Int) := u8_i32 b
    have bl := b.toNat_lt
    rw [show Int.ofNat b.toNat = (Predict.i32 b).toInt from sp.symm]
    have sr : 0 ≤ (Predict.i32 b).toInt ∧ (Predict.i32 b).toInt ≤ 255 := by rw [sp]; omg
    generalize Predict.i32 b = spx at sr ⊢
    have first : u32_of q.endx.toInt % 8 = (q.endx.toUInt32 % 8).toNat := by
      rw [UInt32.toNat_mod, i32_u32 q.endx]; rfl
    rw [first]
    generalize q.endx.toUInt32 % 8 = ftx
    have prev : Nat.land (PpuPredict.sub32 (u32_of q.xpos.toInt) ftx.toNat) 4294967288 =
        ((q.xpos.toUInt32 - ftx) &&& ~~~7).toNat := by
      rw [UInt32.toNat_and, show (~~~(7 : UInt32)).toNat = 4294967288 by decide, u32_sub, i32_u32 q.xpos]
      rfl
    rw [prev]
    generalize (q.xpos.toUInt32 - ftx) &&& ~~~7 = pt
    have a1 := i32_add q.fno spx (by omg) (by omg)
    have a2 := i32_sub (q.fno + spx) q.xpos (by omg) (by omg)
    have dd : intSub (intAdd q.fno.toInt spx.toInt) q.xpos.toInt = (q.fno + spx - q.xpos).toInt := by
      rw [intSub_eq, intAdd_eq, a2, a1]
    rw [dd]
    have dr : -1400 ≤ (q.fno + spx - q.xpos).toInt ∧ (q.fno + spx - q.xpos).toInt ≤ 260 := by
      rw [a2, a1]; omg
    generalize q.fno + spx - q.xpos = d at dr ⊢
    have early : (intLtb d.toInt (Int.ofNat 5) && intLeb spx.toInt nwx.toInt) =
        (decide (d < 5) && decide (spx ≤ nwx)) := by
      rw [intLtb_eq, intLeb_eq]
      congr 1
      · exact decide_eq_decide.mpr (by
          rw [Int32.lt_iff_toInt_lt, show (5 : Int32).toInt = Int.ofNat 5 by decide])
      · exact decide_eq_decide.mpr (by rw [Int32.le_iff_toInt_le])
    rw [early]
    have k11 : (11 : Int32).toInt = 11 := by decide
    have s11 := i32_sub 11 d (by omg) (by omg)
    have cyc : PpuPredict.w32 (c.toNat + u32_of (intSub (Int.ofNat 11) d.toInt)) =
        (c + (11 - d).toUInt32).toNat := by
      rw [u32_add, i32_u32 (11 - d), s11, k11, intSub_eq]; rfl
    rw [cyc]
    generalize (decide (d < 5) && decide (spx ≤ nwx)) = e
    have fin : ∀ (cycles : UInt32) (k1 : Nat),
        (if nwx < tx then
              let r := Predict.add_sprite_cycles p' q.ly.toNat k1 stop nwx.toUInt32 ftx pt cycles
              let r2 := Predict.add_sprite_cycles p' q.ly.toNat r.1 stop tx.toUInt32 (nwx + 1).toUInt32 1 r.2
              (p', r2.2)
            else (p', (Predict.add_sprite_cycles p' q.ly.toNat k1 stop tx.toUInt32 ftx pt cycles).2)).1 = p' ∧
        (if nwx < tx then
              let r := Predict.add_sprite_cycles p' q.ly.toNat k1 stop nwx.toUInt32 ftx pt cycles
              let r2 := Predict.add_sprite_cycles p' q.ly.toNat r.1 stop tx.toUInt32 (nwx + 1).toUInt32 1 r.2
              (p', r2.2)
            else (p', (Predict.add_sprite_cycles p' q.ly.toNat k1 stop tx.toUInt32 ftx pt cycles).2)).2.toNat =
          (match intLtb nwx.toInt tx.toInt with
            | true =>
              let r := PpuPredict.add_sprite_cycles (absCore p') q.ly.toNat k1 stop (u32_of nwx.toInt)
                ftx.toNat pt.toNat cycles.toNat
              (PpuPredict.add_sprite_cycles (absCore p') q.ly.toNat r.1 stop (u32_of tx.toInt)
                (u32_of (intAdd nwx.toInt (Int.ofNat 1))) 1 r.2).2
            | false =>
              (PpuPredict.add_sprite_cycles (absCore p') q.ly.toNat k1 stop (u32_of tx.toInt) ftx.toNat
                pt.toNat cycles.toNat).2) := by
      intro cycles k1
      have lt : intLtb nwx.toInt tx.toInt = decide (nwx < tx) := by
        rw [intLtb_eq]; exact decide_eq_decide.mpr (by rw [Int32.lt_iff_toInt_lt])
      rw [lt]
      have ux : u32_of tx.toInt = tx.toUInt32.toNat := (i32_u32 tx).symm
      have un : u32_of nwx.toInt = nwx.toUInt32.toNat := (i32_u32 nwx).symm
      have un1 : u32_of (intAdd nwx.toInt (Int.ofNat 1)) = (nwx + 1).toUInt32.toNat := by
        have k1 : (1 : Int32).toInt = 1 := by decide
        have := ht.2
        rw [i32_u32, i32_add _ _ (by omg) (by omg), k1, intAdd_eq]; rfl
      rw [ux, un, un1]
      by_cases h : nwx < tx
      · rw [if_pos h, decide_eq_true h]
        dsimp only
        rw [add_sprite_cycles_link _ _ _ _ _ _ _ _ (by omg)]
        dsimp only
        rw [show (1 : Nat) = (1 : UInt32).toNat from rfl,
          add_sprite_cycles_link _ _ _ _ _ _ _ _ (by omg)]
        exact ⟨rfl, rfl⟩
      · rw [if_neg h, decide_eq_false h]
        dsimp only
        rw [add_sprite_cycles_link _ _ _ _ _ _ _ _ (by omg)]
        exact ⟨rfl, rfl⟩
    cases e
    · exact fin c q.next_sprite
    · exact fin (c + (11 - d).toUInt32) (q.next_sprite + 1)


theorem run_succ (n : Nat) (P : PpuState.PpuCore) (call : PpuPredCall) :
    predict_run (n + 1) P call = predict_after (predict_run n) (predict_step P call) := rfl

/-- What the induction on the fuel gives, for all the functions of the mutual group. -/
structure Linked (n : Nat) : Prop where
  tile : ∀ (p : Core) (q : Predict.Pos) (tx : Int32) (c : UInt32), p.ly.toNat ≤ 153 → PosOk n q →
    TxOk tx → R (Predict.tile n p q tx c) =
      predict_run n (absCore p) (PpuPredCall.CallTile (absPos q) tx.toInt c.toNat)
  win : ∀ (p : Core) (q : Predict.Pos) (tx : Int32) (c : UInt32), p.ly.toNat ≤ 153 → PosOk n q →
    TxOk tx → R (Predict.win n p q tx c) =
      predict_run n (absCore p) (PpuPredCall.CallWin (absPos q) tx.toInt c.toNat)
  next_line : ∀ (p : Core) (wds : UInt8) (tx : Int32), p.ly.toNat ≤ 153 → TxOk tx →
    R (Predict.next_line n p wds tx) =
      predict_run n (absCore p) (PpuPredCall.CallNextLine wds.toNat tx.toInt)
  f1 : ∀ (p : Core) (xpos : UInt32) (ly : UInt8) (wm : Bool) (wds : UInt8) (tx : Int32)
    (c : UInt32), p.ly.toNat ≤ 153 → TxOk tx → R (Predict.m3_start_f1 n p xpos ly wm wds tx c) =
      predict_run n (absCore p)
        (PpuPredCall.CallF1 xpos.toNat ly.toNat wm wds.toNat tx.toInt c.toNat)
  f0 : ∀ (p : Core) (ly : UInt8) (wm : Bool) (wds : UInt8) (tx : Int32) (c : UInt32),
    p.ly.toNat ≤ 153 → TxOk tx → R (Predict.m3_start_f0 n p ly wm wds tx c) =
      predict_run n (absCore p) (PpuPredCall.CallF0 ly.toNat wm wds.toNat tx.toInt c.toNat)
  ly0 : ∀ (p : Core) (wds : UInt8) (tx : Int32) (c : UInt32), p.ly.toNat ≤ 153 → TxOk tx →
    R (Predict.m2_ly0 n p wds tx c) =
      predict_run n (absCore p) (PpuPredCall.CallLy0 wds.toNat tx.toInt c.toNat)
  n0f1 : ∀ (p : Core) (wm : Bool) (wds : UInt8) (tx : Int32) (c : UInt32), p.ly.toNat ≤ 153 →
    TxOk tx → R (Predict.m2_lynon0_f1 n p wm wds tx c) =
      predict_run n (absCore p) (PpuPredCall.CallN0f1 wm wds.toNat tx.toInt c.toNat)
  n0f0 : ∀ (p : Core) (wds : UInt8) (tx : Int32) (c : UInt32), p.ly.toNat ≤ 153 → TxOk tx →
    R (Predict.m2_lynon0_f0 n p wds tx c) =
      predict_run n (absCore p) (PpuPredCall.CallN0f0 wds.toNat tx.toInt c.toNat)

theorem linked_zero : Linked 0 where
  tile := fun _ _ _ _ _ _ _ => rfl
  win := fun _ _ _ _ _ _ _ => rfl
  next_line := fun _ _ _ _ _ => rfl
  f1 := fun _ _ _ _ _ _ _ _ _ => rfl
  f0 := fun _ _ _ _ _ _ _ _ => rfl
  ly0 := fun _ _ _ _ _ _ => rfl
  n0f1 := fun _ _ _ _ _ _ _ => rfl
  n0f0 := fun _ _ _ _ _ _ => rfl

theorem f0_succ (n : Nat) (ih : Linked n) (p : Core) (ly : UInt8) (wm : Bool) (wds : UInt8)
    (tx : Int32) (c : UInt32) (hl : p.ly.toNat ≤ 153) (ht : TxOk tx) :
    R (Predict.m3_start_f0 (n + 1) p ly wm wds tx c) =
      predict_run (n + 1) (absCore p)
        (PpuPredCall.CallF0 ly.toNat wm wds.toNat tx.toInt c.toNat) := by
  have w : (if (wds &&& WIN_DRAW_START != 0 && Predict.win_en p) = true then WIN_DRAW_STARTED
        else 0).toNat =
      (match (!(Nat.beq (Nat.land wds.toNat 1) 0) && PpuRender.win_en (absCore p)) with
        | true => 2
        | false => 0) := by
    have a : (wds &&& WIN_DRAW_START != 0) = !(Nat.beq (Nat.land wds.toNat 1) 0) := by
      rw [u8_ne0, UInt8.toNat_and]; rfl
    rw [a, win_en_link]
    cases (!(Nat.beq (Nat.land wds.toNat 1) 0) && PpuRender.win_en (absCore p)) <;> rfl
  rw [run_succ]
  show R (Predict.m3_start_f1 n p 0 ly wm _ tx c) =
    predict_run n (absCore p) (PpuPredCall.CallF1 0 ly.toNat wm _ tx.toInt c.toNat)
  exact (ih.f1 p 0 ly wm _ tx c hl ht).trans (congrArg
    (fun z => predict_run n (absCore p) (PpuPredCall.CallF1 0 ly.toNat wm z tx.toInt c.toNat)) w)

theorem n0f0_succ (n : Nat) (ih : Linked n) (p : Core) (wds : UInt8) (tx : Int32) (c : UInt32)
    (hl : p.ly.toNat ≤ 153) (ht : TxOk tx) :
    R (Predict.m2_lynon0_f0 (n + 1) p wds tx c) =
      predict_run (n + 1) (absCore p) (PpuPredCall.CallN0f0 wds.toNat tx.toInt c.toNat) := by
  have wm : (p.we_master || (Predict.win_en p && p.ly == p.wy)) =
      ((absCore p).we_master || (PpuRender.win_en (absCore p) &&
        Nat.beq (absCore p).ly (absCore p).wy)) := by
    rw [win_en_link, u8_beq]; rfl
  have cy : (c + (WE_MASTER_AFTER - WE_MASTER_PRIOR).toUInt64.toUInt32).toNat =
      PpuPredict.w32 (c.toNat + 4) := by
    rw [u32_add, show (WE_MASTER_AFTER - WE_MASTER_PRIOR).toUInt64.toUInt32.toNat = 4 by decide]
  rw [run_succ]
  show R (Predict.m2_lynon0_f1 n p _ wds tx _) =
    predict_run n (absCore p) (PpuPredCall.CallN0f1 _ wds.toNat tx.toInt (PpuPredict.w32 (c.toNat + 4)))
  rw [← wm, ← cy]
  exact ih.n0f1 p _ wds tx _ hl ht

theorem n0f1_succ (n : Nat) (ih : Linked n) (p : Core) (wm0 : Bool) (wds : UInt8) (tx : Int32)
    (c : UInt32) (hl : p.ly.toNat ≤ 153) (ht : TxOk tx) :
    R (Predict.m2_lynon0_f1 (n + 1) p wm0 wds tx c) =
      predict_run (n + 1) (absCore p) (PpuPredCall.CallN0f1 wm0 wds.toNat tx.toInt c.toNat) := by
  have ly : (p.ly + 1).toNat = ((absCore p).ly + 1) % 256 := by
    rw [UInt8.toNat_add]; rfl
  have wm : (wm0 || (Predict.win_en p && (p.ly + 1) == p.wy)) =
      (wm0 || (PpuRender.win_en (absCore p) &&
        Nat.beq (((absCore p).ly + 1) % 256) (absCore p).wy)) := by
    rw [win_en_link, u8_beq, ly]; rfl
  have cy : (c + (456 - WE_MASTER_AFTER + Render.m3_start_line_cycle p).toUInt64.toUInt32).toNat =
      PpuPredict.w32 (c.toNat + PpuPredict.u32_of
        (intAdd (Int.ofNat 2) (PpuRender.m3_start_line_cycle (absCore p)))) := by
    rw [u32_add]
    have e : (absCore p).cgb = p.cgb := rfl
    have : (456 - WE_MASTER_AFTER + Render.m3_start_line_cycle p).toUInt64.toUInt32.toNat =
        PpuPredict.u32_of (intAdd (Int.ofNat 2) (PpuRender.m3_start_line_cycle (absCore p))) := by
      unfold Render.m3_start_line_cycle PpuRender.m3_start_line_cycle
      dsimp only
      rw [e]; cases p.cgb <;> decide
    rw [this]
  rw [run_succ]
  show R (Predict.m3_start_f0 n p (p.ly + 1) _ wds tx _) =
    predict_run n (absCore p) (PpuPredCall.CallF0 (((absCore p).ly + 1) % 256) _ wds.toNat tx.toInt
      (PpuPredict.w32 (c.toNat + PpuPredict.u32_of
        (intAdd (Int.ofNat 2) (PpuRender.m3_start_line_cycle (absCore p))))))
  rw [← wm, ← cy, ← ly]
  exact ih.f0 p _ _ wds tx _ hl ht

theorem ly0_succ (n : Nat) (ih : Linked n) (p : Core) (wds : UInt8) (tx : Int32) (c : UInt32)
    (hl : p.ly.toNat ≤ 153) (ht : TxOk tx) :
    R (Predict.m2_ly0 (n + 1) p wds tx c) =
      predict_run (n + 1) (absCore p) (PpuPredCall.CallLy0 wds.toNat tx.toInt c.toNat) := by
  have wm : (Predict.win_en p && p.wy == 0) =
      (PpuRender.win_en (absCore p) && Nat.beq (absCore p).wy 0) := by
    rw [win_en_link, u8_beq]; rfl
  have cy : (c + (Render.m3_start_line_cycle p - we_master_check_ly0 p).toUInt64.toUInt32).toNat =
      PpuPredict.w32 (c.toNat + PpuPredict.u32_of
        (intSub (PpuRender.m3_start_line_cycle (absCore p))
          (PpuRender.we_master_check_ly0 (absCore p)))) := by
    rw [u32_add]
    have e : (absCore p).cgb = p.cgb := rfl
    have : (Render.m3_start_line_cycle p - we_master_check_ly0 p).toUInt64.toUInt32.toNat =
        PpuPredict.u32_of (intSub (PpuRender.m3_start_line_cycle (absCore p))
          (PpuRender.we_master_check_ly0 (absCore p))) := by
      unfold Render.m3_start_line_cycle PpuRender.m3_start_line_cycle we_master_check_ly0
        PpuRender.we_master_check_ly0
      dsimp only
      rw [e]; cases p.cgb <;> decide
    rw [this]
  rw [run_succ]
  show R (Predict.m3_start_f0 n p 0 _ wds tx _) =
    predict_run n (absCore p) (PpuPredCall.CallF0 0 _ wds.toNat tx.toInt
      (PpuPredict.w32 (c.toNat + PpuPredict.u32_of
        (intSub (PpuRender.m3_start_line_cycle (absCore p))
          (PpuRender.we_master_check_ly0 (absCore p))))))
  rw [← wm, ← cy]
  exact ih.f0 p 0 _ wds tx _ hl ht

theorem next_line_succ (n : Nat) (ih : Linked n) (p : Core) (wds0 : UInt8) (tx : Int32)
    (hl : p.ly.toNat ≤ 153) (ht : TxOk tx) :
    R (Predict.next_line (n + 1) p wds0 tx) =
      predict_run (n + 1) (absCore p) (PpuPredCall.CallNextLine wds0.toNat tx.toInt) := by
  have e1 : (absCore p).wx = p.wx.toNat := rfl
  have e2 : (absCore p).cgb = p.cgb := rfl
  have e3 : (absCore p).xpos = p.xpos.toNat := rfl
  have e4 : (absCore p).we_master = p.we_master := rfl
  have e5 : (absCore p).wy2 = p.wy2.toNat := rfl
  have e6 : (absCore p).ly = p.ly.toNat := rfl
  have e7 : (absCore p).now = p.now.toNat := rfl
  have e8 : (absCore p).ds = p.ds := rfl
  have hit : (p.wx == 166 && !p.cgb && decide (p.xpos.toUInt32 < 167) &&
        (p.we_master || (p.wy2 == p.ly && Predict.win_en p))) =
      (Nat.beq p.wx.toNat 166 && !p.cgb && Nat.blt p.xpos.toNat 167 &&
        (p.we_master || (Nat.beq p.wy2.toNat p.ly.toNat && PpuRender.win_en (absCore p)))) := by
    have x : decide (p.xpos.toUInt32 < 167) = Nat.blt p.xpos.toNat 167 := by
      rw [nblt]
      exact decide_eq_decide.mpr (by rw [UInt32.lt_iff_toNat_lt, UInt8.toNat_toUInt32]; rfl)
    rw [u8_beq, u8_beq, x, win_en_link]; rfl
  have w : (if (p.wx == 166 && !p.cgb && decide (p.xpos.toUInt32 < 167) &&
          (p.we_master || (p.wy2 == p.ly && Predict.win_en p))) = true then
        WIN_DRAW_START ||| (if Predict.win_en p = true then WIN_DRAW_STARTED else 0)
      else wds0).toNat =
      (match (Nat.beq p.wx.toNat 166 && !p.cgb && Nat.blt p.xpos.toNat 167 &&
          (p.we_master || (Nat.beq p.wy2.toNat p.ly.toNat && PpuRender.win_en (absCore p)))) with
        | true => Nat.lor 1 (match PpuRender.win_en (absCore p) with | true => 2 | false => 0)
        | false => wds0.toNat) := by
    rw [hit, win_en_link]
    cases (Nat.beq p.wx.toNat 166 && !p.cgb && Nat.blt p.xpos.toNat 167 &&
        (p.we_master || (Nat.beq p.wy2.toNat p.ly.toNat && PpuRender.win_en (absCore p))))
    · rfl
    · cases PpuRender.win_en (absCore p) <;> exact UInt8.toNat_or _ _
  have m2 := next_m2_time_link p (by omg)
  have cy : (if p.ds = true then (Render.next_m2_time p - p.now) >>> 1
        else Render.next_m2_time p - p.now).toUInt32.toNat =
      PpuPredict.w32 (match p.ds with
        | true => PpuLycnt.sub64 (PpuRender.next_m2_time (absCore p)) p.now.toNat / 2
        | false => PpuLycnt.sub64 (PpuRender.next_m2_time (absCore p)) p.now.toNat) := by
    rw [UInt64.toNat_toUInt32, ← m2, ← sub64_link]
    unfold PpuPredict.w32
    cases p.ds
    · rfl
    · simp only [if_true, UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.shiftRight_eq_div_pow]
  have v : (p.ly.toUInt64 == VRES - 1) = Nat.beq p.ly.toNat 143 := by
    rw [u64_beq, UInt8.toNat_toUInt64]; rfl
  rw [run_succ]
  show _ = predict_after (predict_run n) (PpuPredict.next_line_step (absCore p) wds0.toNat tx.toInt)
  have go : ∀ (wds : UInt8) (cycles : UInt32),
      R (if (p.ly.toUInt64 == VRES - 1) = true then Predict.m2_ly0 n p wds tx cycles
          else Predict.m2_lynon0_f0 n p wds tx cycles) =
        predict_after (predict_run n) (match Nat.beq p.ly.toNat 143 with
          | true => PpuPredStep.StepGo (absCore p)
              (PpuPredCall.CallLy0 wds.toNat tx.toInt cycles.toNat)
          | false => PpuPredStep.StepGo (absCore p)
              (PpuPredCall.CallN0f0 wds.toNat tx.toInt cycles.toNat)) := by
    intro wds cycles
    rw [v]
    cases Nat.beq p.ly.toNat 143
    · exact ih.n0f0 p wds tx cycles hl ht
    · exact ih.ly0 p wds tx cycles hl ht
  have g := go (if (p.wx == 166 && !p.cgb && decide (p.xpos.toUInt32 < 167) &&
          (p.we_master || (p.wy2 == p.ly && Predict.win_en p))) = true then
        WIN_DRAW_START ||| (if Predict.win_en p = true then WIN_DRAW_STARTED else 0)
      else wds0)
    (if p.ds = true then (Render.next_m2_time p - p.now) >>> 1
      else Render.next_m2_time p - p.now).toUInt32
  rw [w, cy] at g
  exact g

theorem sorted_ly (p : Core) (ly : Nat) : (Sprites.ensure_sorted p ly).ly = p.ly :=
  congrArg LcdView.ly (Ratboy.Ppu.Sprites.ensure_sorted_lcdView p ly)


theorem f1_succ (n : Nat) (hn : n < 64) (ih : Linked n) (p : Core) (xpos : UInt32) (ly : UInt8)
    (wm : Bool) (wds : UInt8) (tx : Int32) (c : UInt32) (hl : p.ly.toNat ≤ 153) (ht : TxOk tx) :
    R (Predict.m3_start_f1 (n + 1) p xpos ly wm wds tx c) =
      predict_run (n + 1) (absCore p)
        (PpuPredCall.CallF1 xpos.toNat ly.toNat wm wds.toNat tx.toInt c.toNat) := by
  have e1 : (absCore p).scx = p.scx.toNat := rfl
  have e2 : (absCore p).cgb = p.cgb := rfl
  have sx : p.scx.toUInt32.toNat = p.scx.toNat := UInt8.toNat_toUInt32 _
  rw [run_succ]
  show _ = predict_after (predict_run n) (PpuPredict.f1_step (absCore p) xpos.toNat ly.toNat wm
    wds.toNat tx.toInt c.toNat)
  unfold Predict.m3_start_f1 PpuPredict.f1_step
  dsimp only
  rw [e1, e2, ← ensure_sorted_link]
  have l' : (Sprites.ensure_sorted p ly.toNat).ly.toNat ≤ 153 := by rw [sorted_ly]; exact hl
  generalize Sprites.ensure_sorted p ly.toNat = s at l' ⊢
  have a : ((p.scx.toUInt32 - xpos) % 8).toNat = PpuPredict.sub32 p.scx.toNat xpos.toNat % 8 := by
    rw [UInt32.toNat_mod, u32_sub, sx]; rfl
  have b : (80 - xpos).toNat = PpuPredict.sub32 80 xpos.toNat := by rw [u32_sub]; rfl
  have wait : (if (p.scx.toUInt32 - xpos) % 8 < 80 - xpos then (p.scx.toUInt32 - xpos) % 8
        else 80 - xpos).toNat =
      (match Nat.blt (PpuPredict.sub32 p.scx.toNat xpos.toNat % 8)
          (PpuPredict.sub32 80 xpos.toNat) with
        | true => PpuPredict.sub32 p.scx.toNat xpos.toNat % 8
        | false => PpuPredict.sub32 80 xpos.toNat) := by
    rw [← a, ← b, nblt]
    by_cases h : (p.scx.toUInt32 - xpos) % 8 < 80 - xpos
    · rw [if_pos h, decide_eq_true (UInt32.lt_iff_toNat_lt.mp h)]
    · rw [if_neg h, decide_eq_false (fun q => h (UInt32.lt_iff_toNat_lt.mpr q))]
  have lag : (if p.cgb = true then (0 : UInt32) else 1).toNat =
      (match p.cgb with | true => 0 | false => 1) := by cases p.cgb <;> rfl
  have first : (if Sprites.num_sprites s ly.toNat > 0 then
        (s.oam_buf.get! ((s.sprite_map.get! (ly.toNat * 10)).toNat + 1)).toUInt32 else 0xFF).toNat =
      (match Nat.blt 0 (PpuSprites.num_sprites (absCore s) ly.toNat) with
        | true => PpuPredict.list_spx (absCore s) ly.toNat 0
        | false => 255) := by
    rw [← num_sprites_link, list_spx_link, nblt]
    by_cases h : Sprites.num_sprites s ly.toNat > 0
    · rw [if_pos h, decide_eq_true h]
      exact UInt8.toNat_toUInt32 _
    · rw [if_neg h, decide_eq_false h]; rfl
  have m8 : (p.scx.toUInt32 % 8).toNat = p.scx.toNat % 8 := by rw [UInt32.toNat_mod, sx]; rfl
  have m8l : p.scx.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have fno : (if p.scx.toUInt32 % 8 < 5 then (p.scx.toUInt32 % 8).toInt32 else 5).toInt =
      (match Nat.blt (p.scx.toNat % 8) 5 with
        | true => Int.ofNat (p.scx.toNat % 8)
        | false => Int.ofNat 5) := by
    rw [nblt]
    have c5 : (p.scx.toUInt32 % 8 < 5) = (p.scx.toNat % 8 < 5) := by
      rw [UInt32.lt_iff_toNat_lt, m8]; rfl
    by_cases h : p.scx.toNat % 8 < 5
    · rw [if_pos (c5 ▸ h), decide_eq_true h, u32_toInt32 _ (by rw [m8]; omg), m8]; rfl
    · rw [if_neg (c5 ▸ h), decide_eq_false h]; show _ = Int.ofNat 5; decide
  have fr : 0 ≤ (if p.scx.toUInt32 % 8 < 5 then (p.scx.toUInt32 % 8).toInt32 else 5).toInt ∧
      (if p.scx.toUInt32 % 8 < 5 then (p.scx.toUInt32 % 8).toInt32 else 5).toInt ≤ 5 := by
    rw [fno, nblt]
    by_cases h : p.scx.toNat % 8 < 5
    · rw [decide_eq_true h]; show 0 ≤ Int.ofNat (p.scx.toNat % 8) ∧ Int.ofNat (p.scx.toNat % 8) ≤ 5
      simp only [Int.ofNat_eq_natCast]; omg
    · rw [decide_eq_false h]; show 0 ≤ Int.ofNat 5 ∧ Int.ofNat 5 ≤ 5; decide
  have en : ((8 - p.scx.toUInt32 % 8).toInt32).toInt = Int.ofNat (8 - p.scx.toNat % 8) := by
    have h : (8 - p.scx.toUInt32 % 8).toNat = 8 - p.scx.toNat % 8 := by
      rw [UInt32.toNat_sub_of_le, m8]
      · rfl
      · rw [UInt32.le_iff_toNat_le, m8]; exact Nat.le_of_lt m8l
    rw [u32_toInt32 _ (by rw [h]; omg), h]; rfl
  have go : ∀ (wv lv fv : UInt32),
      R (Predict.tile n s
          { xpos := 0, endx := (8 - p.scx.toUInt32 % 8).toInt32, ly := ly, next_sprite := 0,
            we_master := wm, wds := wds,
            fno := if p.scx.toUInt32 % 8 < 5 then (p.scx.toUInt32 % 8).toInt32 else 5 }
          tx (c + wv + lv + Render.x0_sprite_wait s fv)) =
        predict_after (predict_run n) (PpuPredStep.StepGo (absCore s) (PpuPredCall.CallTile
          { xpos := Int.ofNat 0, endx := ((8 - p.scx.toUInt32 % 8).toInt32).toInt, ly := ly.toNat,
            next_sprite := 0, we_master := wm, wds := wds.toNat,
            fno := (if p.scx.toUInt32 % 8 < 5 then (p.scx.toUInt32 % 8).toInt32 else 5).toInt }
          tx.toInt (PpuPredict.w32 (PpuPredict.w32 (PpuPredict.w32 (c.toNat + wv.toNat) + lv.toNat) +
            PpuRender.x0_sprite_wait (absCore s) fv.toNat)))) := by
    intro wv lv fv
    rw [← x0_sprite_wait_link, ← u32_add, ← u32_add, ← u32_add]
    generalize c + wv + lv + Render.x0_sprite_wait s fv = cycles
    refine ih.tile s _ tx cycles l' ?_ ht
    have z : (0 : Int32).toInt = 0 := by decide
    refine ⟨?_, ?_, ?_, ?_, fr.1, fr.2⟩
    · show 0 ≤ (0 : Int32).toInt; omg
    · show (0 : Int32).toInt + _ ≤ 1400; omg
    · show 0 ≤ ((8 - p.scx.toUInt32 % 8).toInt32).toInt
      rw [en]; exact Int.natCast_nonneg _
    · show ((8 - p.scx.toUInt32 % 8).toInt32).toInt ≤ 1500
      rw [en]; simp only [Int.ofNat_eq_natCast]; omg
  have g := go (if (p.scx.toUInt32 - xpos) % 8 < 80 - xpos then (p.scx.toUInt32 - xpos) % 8
      else 80 - xpos) (if p.cgb = true then (0 : UInt32) else 1)
    (if Sprites.num_sprites s ly.toNat > 0 then
      (s.oam_buf.get! ((s.sprite_map.get! (ly.toNat * 10)).toNat + 1)).toUInt32 else 0xFF)
  rw [wait, lag, first, en, fno] at g
  exact g

theorem tile_open_link (p : Core) (q : Predict.Pos) :
    PpuPredict.tile_open (absCore p) (absPos q) =
      (absPos { q with wds := (if (q.wds &&& WIN_DRAW_START != 0) = true then
          Render.win_start_req p q.xpos.toUInt32 q.wds else (false, q.wds)).2 },
        (if (q.wds &&& WIN_DRAW_START != 0) = true then
          Render.win_start_req p q.xpos.toUInt32 q.wds else (false, q.wds)).1) := by
  have asked : (q.wds &&& WIN_DRAW_START != 0) = !(Nat.beq (Nat.land q.wds.toNat 1) 0) := by
    rw [u8_ne0, UInt8.toNat_and]; rfl
  have req := win_start_req_link p q.xpos.toUInt32 q.wds
  rw [i32_u32] at req
  unfold PpuPredict.tile_open
  dsimp only [absPos]
  rw [asked]
  generalize (!(Nat.beq (Nat.land q.wds.toNat 1) 0)) = as
  cases as
  · rfl
  · simp only [Bool.true_and, if_true]
    rw [req.2, req.1]

theorem tile_window_link (p : Core) (q : Predict.Pos) (tx : Int32) :
    PpuPredict.tile_window (absCore p) (absPos q) tx.toInt =
      (decide (p.wx.toUInt32 - q.xpos.toUInt32 < tx.toUInt32 - q.xpos.toUInt32) &&
        Predict.win_en p && (q.we_master || p.wy2 == q.ly) &&
        q.wds &&& WIN_DRAW_STARTED == 0 && (p.cgb || p.wx != 166)) := by
  have wxr : PpuPredict.sub32 p.wx.toNat (PpuPredict.u32_of q.xpos.toInt) =
      (p.wx.toUInt32 - q.xpos.toUInt32).toNat := by
    rw [u32_sub, i32_u32 q.xpos, UInt8.toNat_toUInt32]
  have txr : PpuPredict.sub32 (PpuPredict.u32_of tx.toInt) (PpuPredict.u32_of q.xpos.toInt) =
      (tx.toUInt32 - q.xpos.toUInt32).toNat := by
    rw [u32_sub, i32_u32 q.xpos, i32_u32 tx]
  have a : ∀ x y : UInt32, Nat.blt x.toNat y.toNat = decide (x < y) := fun x y => by
    rw [nblt]; exact decide_eq_decide.mpr (by rw [UInt32.lt_iff_toNat_lt])
  have b : (q.wds &&& WIN_DRAW_STARTED == 0) = Nat.beq (Nat.land q.wds.toNat 2) 0 := by
    rw [u8_beq, UInt8.toNat_and]; rfl
  have d : (p.wx != 166) = !(Nat.beq p.wx.toNat 166) := by
    show (!(p.wx == 166)) = _
    rw [u8_beq]; rfl
  have w : (p.wy2 == q.ly) = Nat.beq p.wy2.toNat q.ly.toNat := u8_beq _ _
  have e1 : (absCore p).wx = p.wx.toNat := rfl
  have e2 : (absCore p).wy2 = p.wy2.toNat := rfl
  have e3 : (absCore p).cgb = p.cgb := rfl
  unfold PpuPredict.tile_window
  dsimp only [absPos]
  rw [e1, e2, e3, wxr, txr, a, b, d, w, win_en_link]

theorem tile_hit_link (n : Nat) (p : Core) (q : Predict.Pos) (h : Bool) (tx : Int32)
    (base : UInt32) (hx : 0 ≤ q.xpos.toInt ∧ q.xpos.toInt ≤ 1400)
    (hf : 0 ≤ q.fno.toInt ∧ q.fno.toInt ≤ 5) (ht : TxOk tx) :
    R (if (Predict.obj_en p || p.cgb) = true then
          Predict.tile_sprites p q (if h = true then Predict.i32 p.wx else 0xFF) tx
            (if (h && p.wx == 0 && p.scx &&& 7 != 0) = true then
              (if h = true then base + 6 else base) + 1 else if h = true then base + 6 else base)
        else (p, if (h && p.wx == 0 && p.scx &&& 7 != 0) = true then
              (if h = true then base + 6 else base) + 1 else if h = true then base + 6 else base)) =
      predict_after (predict_run n)
        (PpuPredict.tile_hit (absCore p) (absPos q) h tx.toInt base.toNat) := by
  have e1 : (absCore p).wx = p.wx.toNat := rfl
  have e2 : (absCore p).scx = p.scx.toNat := rfl
  have e3 : (absCore p).cgb = p.cgb := rfl
  have z1 : Nat.beq p.wx.toNat 0 = (p.wx == 0) := (u8_beq p.wx 0).symm
  have z2 : (!(Nat.beq (Nat.land p.scx.toNat 7) 0)) = (p.scx &&& 7 != 0) := by
    rw [u8_ne0, UInt8.toNat_and]; rfl
  have o : PpuRender.obj_en (absCore p) = Predict.obj_en p := (obj_en_link p).symm
  have pw : Int.ofNat p.wx.toNat = (Predict.i32 p.wx).toInt := (u8_i32 p.wx).symm
  have ff : Int.ofNat 255 = (0xFF : Int32).toInt := by decide
  have wr : 0 ≤ (Predict.i32 p.wx).toInt ∧ (Predict.i32 p.wx).toInt ≤ 255 := by
    have := p.wx.toNat_lt
    rw [u8_i32]; omg
  have fr : 0 ≤ (0xFF : Int32).toInt ∧ (0xFF : Int32).toInt ≤ 255 := by decide
  have s6 : (6 : UInt32).toNat = 6 := by decide
  have s1 : (1 : UInt32).toNat = 1 := by decide
  have w6 : PpuPredict.w32 (base.toNat + 6) = (base + 6).toNat := by rw [u32_add, s6]
  have w1 : ∀ x : UInt32, PpuPredict.w32 (x.toNat + 1) = (x + 1).toNat := fun x => by
    rw [u32_add, s1]
  have spr : ∀ (nv : Int32) (cycles : UInt32), 0 ≤ nv.toInt ∧ nv.toInt ≤ 255 →
      R (Predict.tile_sprites p q nv tx cycles) =
      predict_after (predict_run n)
        (PpuPredStep.StepStop (PpuSprites.ensure_sorted (absCore p) q.ly.toNat)
          (PpuPredict.tile_sprites_sorted (PpuSprites.ensure_sorted (absCore p) q.ly.toNat)
            (absPos q) nv.toInt tx.toInt cycles.toNat)) := by
    intro nv cycles nr
    rw [← ensure_sorted_link]
    have t := tile_sprites_link p q nv tx cycles hx hf nr ht _ rfl
    show R _ = (_, _)
    unfold R
    rw [t.1, t.2]
  unfold PpuPredict.tile_hit
  dsimp only
  have eq : (absPos q).ly = q.ly.toNat := rfl
  rw [e1, e2, e3, o, z1, z2, eq]
  cases h
  · simp only [Bool.false_and, Bool.false_eq_true, if_false]
    cases (Predict.obj_en p || p.cgb)
    · rfl
    · simp only [if_true]
      rw [ff]
      exact spr 0xFF base fr
  · simp only [Bool.true_and, if_true]
    generalize (p.wx == 0 && p.scx &&& 7 != 0) = e
    cases e
    · simp only [Bool.false_eq_true, if_false]
      rw [w6, pw]
      cases (Predict.obj_en p || p.cgb)
      · rfl
      · exact spr (Predict.i32 p.wx) (base + 6) wr
    · simp only [if_true]
      rw [w6, w1, pw]
      cases (Predict.obj_en p || p.cgb)
      · rfl
      · exact spr (Predict.i32 p.wx) (base + 6 + 1) wr

theorem tile_succ (n : Nat) (ih : Linked n) (p : Core) (q : Predict.Pos) (tx : Int32)
    (c : UInt32) (hl : p.ly.toNat ≤ 153) (hq : PosOk (n + 1) q) (ht : TxOk tx) :
    R (Predict.tile (n + 1) p q tx c) =
      predict_run (n + 1) (absCore p) (PpuPredCall.CallTile (absPos q) tx.toInt c.toNat) := by
  obtain ⟨x0, x1, e0, e1, f0, f1⟩ := hq
  obtain ⟨t0, t1⟩ := ht
  have hn : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg _
  rw [run_succ]
  show _ = predict_after (predict_run n) (PpuPredict.tile_step (absCore p) (absPos q) tx.toInt c.toNat)
  rw [show PpuPredict.tile_step (absCore p) (absPos q) tx.toInt c.toNat =
    PpuPredict.tile_go (absCore p) (PpuPredict.tile_open (absCore p) (absPos q)).1
      (PpuPredict.tile_open (absCore p) (absPos q)).2 tx.toInt c.toNat from rfl, tile_open_link]
  unfold Predict.tile
  dsimp only
  generalize (if (q.wds &&& WIN_DRAW_START != 0) = true then
    Render.win_start_req p q.xpos.toUInt32 q.wds else (false, q.wds)) = ws
  obtain ⟨start, wds⟩ := ws
  unfold PpuPredict.tile_go
  dsimp only [absPos]
  cases start
  case true =>
    have z : (0 : Int32).toInt = Int.ofNat 0 := by decide
    simp only [if_true]
    rw [← z]
    refine ih.win p _ tx c hl ?_ ⟨t0, t1⟩
    exact ⟨x0, by show q.xpos.toInt + 8 * (n : Int) ≤ 1400; omg, e0, e1,
      by show 0 ≤ (0 : Int32).toInt; rw [z]; decide,
      by show (0 : Int32).toInt ≤ 5; rw [z]; decide⟩
  case false =>
    simp only [Bool.false_eq_true, if_false]
    have gt : intLtb tx.toInt q.xpos.toInt = decide (q.xpos > tx) := by
      rw [intLtb_eq]; exact decide_eq_decide.mpr (by rw [gt_iff_lt, Int32.lt_iff_toInt_lt])
    rw [gt]
    by_cases g : q.xpos > tx
    · rw [if_pos g, decide_eq_true g]
      exact ih.next_line p wds tx hl ⟨t0, t1⟩
    · rw [if_neg g, decide_eq_false g]
      show _ = predict_after (predict_run n)
        (PpuPredict.tile_hit (absCore p) (absPos { q with wds := wds })
          (PpuPredict.tile_window (absCore p) (absPos { q with wds := wds }) tx.toInt) tx.toInt
          (PpuPredict.w32 (c.toNat + PpuPredict.u32_of (intSub tx.toInt q.xpos.toInt))))
      have base : PpuPredict.w32 (c.toNat + PpuPredict.u32_of (intSub tx.toInt q.xpos.toInt)) =
          (c + (tx - q.xpos).toUInt32).toNat := by
        rw [u32_add, i32_u32 (tx - q.xpos), i32_sub _ _ (by omg) (by omg), intSub_eq]
      rw [base, tile_window_link p { q with wds := wds } tx]
      generalize c + (tx - q.xpos).toUInt32 = base_
      generalize (decide (p.wx.toUInt32 - q.xpos.toUInt32 < tx.toUInt32 - q.xpos.toUInt32) &&
        Predict.win_en p && (q.we_master || p.wy2 == q.ly) &&
        wds &&& WIN_DRAW_STARTED == 0 && (p.cgb || p.wx != 166)) = h
      exact tile_hit_link n p { q with wds := wds } h tx base_
        ⟨x0, by show q.xpos.toInt ≤ 1400; omg⟩ ⟨f0, f1⟩ ⟨t0, t1⟩

theorem win_succ (n : Nat) (hn : n < 64) (ih : Linked n) (p : Core) (q : Predict.Pos) (tx : Int32)
    (c : UInt32) (hl : p.ly.toNat ≤ 153) (hq : PosOk (n + 1) q) (ht : TxOk tx) :
    R (Predict.win (n + 1) p q tx c) =
      predict_run (n + 1) (absCore p) (PpuPredCall.CallWin (absPos q) tx.toInt c.toNat) := by
  obtain ⟨x0, x1, e0, e1, f0, f1⟩ := hq
  obtain ⟨t0, t1⟩ := ht
  have hn0 : (0 : Int) ≤ (n : Int) := Int.natCast_nonneg _
  have hn1 : (n : Int) < 64 := by exact_mod_cast hn
  rw [run_succ]
  show _ = predict_after (predict_run n) (PpuPredict.win_step (absCore p) (absPos q) tx.toInt c.toNat)
  unfold Predict.win PpuPredict.win_step
  dsimp only
  have gt : intLtb tx.toInt (absPos q).xpos = decide (q.xpos > tx) := by
    rw [intLtb_eq]; exact decide_eq_decide.mpr (by rw [gt_iff_lt, Int32.lt_iff_toInt_lt]; rfl)
  rw [gt]
  by_cases g : q.xpos > tx
  · rw [if_pos g, decide_eq_true g]
    exact ih.next_line p q.wds tx hl ⟨t0, t1⟩
  rw [if_neg g, decide_eq_false g]
  dsimp only
  -- the cycles of the window's own fetch
  have cinc : PpuPredict.win_cinc (absCore p) (absPos q) =
        (if (q.fno == 0) = true then 6 - q.fno + (wx0_extra p q.xpos q.wds).toInt32
          else 6 - q.fno).toInt ∧
      1 ≤ (if (q.fno == 0) = true then 6 - q.fno + (wx0_extra p q.xpos q.wds).toInt32
          else 6 - q.fno).toInt ∧
      (if (q.fno == 0) = true then 6 - q.fno + (wx0_extra p q.xpos q.wds).toInt32
          else 6 - q.fno).toInt ≤ 7 := by
    have six : (6 : Int32).toInt = 6 := by decide
    have s6 := i32_sub 6 q.fno (by omg) (by omg)
    have wl : (wx0_extra p q.xpos q.wds).toNat ≤ 1 := by
      unfold wx0_extra; split <;> decide
    have wi : ((wx0_extra p q.xpos q.wds).toInt32).toInt = ((wx0_extra p q.xpos q.wds).toNat : Int) :=
      u32_toInt32 _ (by omg)
    have z : intEqb q.fno.toInt (Int.ofNat 0) = (q.fno == 0) := by
      rw [intEqb_eq]
      have k : (0 : Int32).toInt = Int.ofNat 0 := by decide
      by_cases h : q.fno.toInt = Int.ofNat 0
      · rw [decide_eq_true h]
        exact (beq_iff_eq.mpr (Int32.toInt_inj.mp (h.trans k.symm))).symm
      · rw [decide_eq_false h]
        exact (beq_eq_false_iff_ne.mpr (fun c => h (by rw [c, k]))).symm
    have base : intSub (Int.ofNat 6) q.fno.toInt = (6 - q.fno).toInt := by
      rw [intSub_eq, s6, six]; rfl
    unfold PpuPredict.win_cinc
    show (match intEqb q.fno.toInt (Int.ofNat 0) with
        | true => intAdd (intSub (Int.ofNat 6) q.fno.toInt)
            (Int.ofNat (PpuRender.wx0_extra (absCore p) q.xpos.toInt q.wds.toNat))
        | false => intSub (Int.ofNat 6) q.fno.toInt) = _ ∧ _
    rw [z, base, ← wx0_extra_link]
    cases (q.fno == 0)
    · rw [if_neg Bool.false_ne_true, s6, six]
      exact ⟨rfl, by omg, by omg⟩
    · rw [if_pos rfl]
      have add := i32_add (6 - q.fno) (wx0_extra p q.xpos q.wds).toInt32
        (by rw [s6, six, wi]; omg) (by rw [s6, six, wi]; omg)
      refine ⟨?_, ?_, ?_⟩
      · dsimp only
        rw [intAdd_eq, add, wi]; rfl
      · rw [add, s6, six, wi]; omg
      · rw [add, s6, six, wi]; omg
  rw [cinc.1]
  generalize (if (q.fno == 0) = true then 6 - q.fno + (wx0_extra p q.xpos q.wds).toInt32
    else 6 - q.fno) = ci at cinc ⊢
  obtain ⟨_, c1, c7⟩ := cinc
  -- the window switched off mid-fetch
  have one : (1 : Int32).toInt = 1 := by decide
  have tp := i32_add tx 1 (by omg) (by omg)
  have m1 := min_link q.endx (tx + 1)
  have m1r : 0 ≤ (Predict.min_i32 q.endx (tx + 1)).toInt ∧
      (Predict.min_i32 q.endx (tx + 1)).toInt ≤ 201 := by
    unfold Predict.min_i32
    split
    · rename_i h
      rw [Int32.lt_iff_toInt_lt, tp, one] at h
      omg
    · rename_i h
      rw [Int32.lt_iff_toInt_lt] at h
      rw [tp, one] at h ⊢
      omg
  have sub := i32_sub (Predict.min_i32 q.endx (tx + 1)) q.xpos (by omg) (by omg)
  have xi : (Predict.min_i32 ci (Predict.min_i32 q.endx (tx + 1) - q.xpos)).toInt =
      PpuPredict.min_i32 ci.toInt (intSub (PpuPredict.min_i32 q.endx.toInt
        (intAdd tx.toInt (Int.ofNat 1))) q.xpos.toInt) := by
    rw [min_link, sub, m1, tp, one, intSub_eq, intAdd_eq]; rfl
  have xr : -1400 ≤ (Predict.min_i32 ci (Predict.min_i32 q.endx (tx + 1) - q.xpos)).toInt ∧
      (Predict.min_i32 ci (Predict.min_i32 q.endx (tx + 1) - q.xpos)).toInt ≤ 7 ∧
      0 ≤ q.xpos.toInt + (Predict.min_i32 ci (Predict.min_i32 q.endx (tx + 1) - q.xpos)).toInt := by
    generalize Predict.min_i32 q.endx (tx + 1) = m at m1r sub ⊢
    unfold Predict.min_i32
    split
    · rename_i h
      rw [Int32.lt_iff_toInt_lt, sub] at h
      omg
    · rename_i h
      rw [Int32.lt_iff_toInt_lt, sub] at h
      rw [sub]; omg
  generalize hx : Predict.min_i32 ci (Predict.min_i32 q.endx (tx + 1) - q.xpos) = xinc at xi xr
  obtain ⟨xr0, xr1, xr2⟩ := xr
  have xa := i32_add q.xpos xinc (by omg) (by omg)
  have live : ∀ k : Nat, (Predict.i32 (p.sp_x.get! k)).toInt =
        Int.ofNat (PpuPalette.at (absCore p).sp_x k) ∧
      0 ≤ (Predict.i32 (p.sp_x.get! k)).toInt ∧ (Predict.i32 (p.sp_x.get! k)).toInt ≤ 255 := by
    intro k
    have e : (absCore p).sp_x = PortLink.bytes p.sp_x := rfl
    have := (p.sp_x.get! k).toNat_lt
    rw [e, at_bytes, u8_i32]
    exact ⟨rfl, by omg, by omg⟩
  have idx : (match Nat.blt q.next_sprite 11 with | true => q.next_sprite | false => 10) =
      (if q.next_sprite < 11 then q.next_sprite else 10) := by
    rw [nblt]
    by_cases h : q.next_sprite < 11
    · rw [if_pos h, decide_eq_true h]
    · rw [if_neg h, decide_eq_false h]
  have lv := live (if q.next_sprite < 11 then q.next_sprite else 10)
  generalize hlv : Predict.i32 (p.sp_x.get! (if q.next_sprite < 11 then q.next_sprite else 10))
    = lspx at lv
  obtain ⟨lv, l0, l1⟩ := lv
  have op : (!(PpuRender.win_en (absCore p)) && (absCore p).cgb) = (!Predict.win_en p && p.cgb) := by
    rw [win_en_link]; rfl
  have ob : (PpuRender.obj_en (absCore p) || (absCore p).cgb) = (Predict.obj_en p || p.cgb) := by
    rw [obj_en_link]; rfl
  have ltl : intLtb lspx.toInt (intAdd q.xpos.toInt xinc.toInt) = decide (lspx < q.xpos + xinc) := by
    rw [intLtb_eq, intAdd_eq, ← xa]
    exact decide_eq_decide.mpr (by rw [Int32.lt_iff_toInt_lt])
  generalize hsp : ((Predict.obj_en p || p.cgb) && decide (lspx < q.xpos + xinc)) = spr
  generalize hop : (!Predict.win_en p && p.cgb) = opn at op
  -- what both sides carry on with
  have go : ∀ (x cc : Int32), 0 ≤ x.toInt → x.toInt + 8 * (n : Int) ≤ 1400 →
      R (if x ≤ tx then
            Predict.tile n p ({ xpos := x, endx := (Predict.min_i32 (XPOS_END.toInt32) (x + 8)), ly := q.ly, next_sprite := q.next_sprite, we_master := q.we_master, wds := q.wds, fno := 0 } : Predict.Pos) tx (c + cc.toUInt32)
          else (p, c + cc.toUInt32 - 1)) =
        predict_after (predict_run n)
          (PpuPredict.win_go (absCore p) (absPos q) tx.toInt c.toNat (x.toInt, cc.toInt)) := by
    intro x cc h0 h1
    have eight : (8 : Int32).toInt = 8 := by decide
    have x8 := i32_add x 8 (by omg) (by omg)
    have cy : PpuPredict.w32 (c.toNat + PpuPredict.u32_of cc.toInt) = (c + cc.toUInt32).toNat := by
      rw [u32_add, i32_u32 cc]
    have le : intLeb x.toInt tx.toInt = decide (x ≤ tx) := by
      rw [intLeb_eq]; exact decide_eq_decide.mpr (by rw [Int32.le_iff_toInt_le])
    unfold PpuPredict.win_go
    dsimp only
    rw [cy, le]
    generalize c + cc.toUInt32 = cycles
    by_cases h : x ≤ tx
    · rw [if_pos h, decide_eq_true h]
      have en : (Predict.min_i32 (XPOS_END.toInt32) (x + 8)).toInt =
          PpuPredict.min_i32 (Int.ofNat 168) (intAdd x.toInt (Int.ofNat 8)) := by
        rw [min_link, x8, eight, intAdd_eq]
        rfl
      have er : 0 ≤ (Predict.min_i32 (XPOS_END.toInt32) (x + 8)).toInt ∧
          (Predict.min_i32 (XPOS_END.toInt32) (x + 8)).toInt ≤ 168 := by
        have k : (XPOS_END.toInt32).toInt = 168 := by decide
        unfold Predict.min_i32
        split
        · rename_i hh
          rw [k]; omg
        · rename_i hh
          rw [Int32.lt_iff_toInt_lt, k, x8, eight] at hh
          rw [x8, eight]; omg
      have z : (0 : Int32).toInt = Int.ofNat 0 := by decide
      rw [← en, ← z]
      refine ih.tile p _ tx cycles hl ⟨h0, h1, er.1, by
        show (Predict.min_i32 (XPOS_END.toInt32) (x + 8)).toInt ≤ 1500; omg,
        by show 0 ≤ (0 : Int32).toInt; rw [z]; decide,
        by show (0 : Int32).toInt ≤ 5; rw [z]; decide⟩ ⟨t0, t1⟩
    · rw [if_neg h, decide_eq_false h]
      show R (p, cycles - 1) = (absCore p, PpuPredict.sub32 cycles.toNat 1)
      unfold R
      rw [u32_sub]; rfl
  have mv : PpuPredict.win_open (absCore p) (absPos q) tx.toInt ci.toInt =
      (match opn with
        | true => (match spr with
          | true => (lspx.toInt, ci.toInt)
          | false => ((q.xpos + xinc).toInt, xinc.toInt))
        | false => (q.xpos.toInt, ci.toInt)) := by
    unfold PpuPredict.win_open
    show (match (!(PpuRender.win_en (absCore p)) && (absCore p).cgb) with
      | true => (match ((PpuRender.obj_en (absCore p) || (absCore p).cgb) && intLtb
            (Int.ofNat (PpuPalette.at (absCore p).sp_x
              (match Nat.blt q.next_sprite 11 with | true => q.next_sprite | false => 10)))
            (intAdd q.xpos.toInt (PpuPredict.min_i32 ci.toInt (intSub (PpuPredict.min_i32 q.endx.toInt
              (intAdd tx.toInt (Int.ofNat 1))) q.xpos.toInt)))) with
          | true => (Int.ofNat (PpuPalette.at (absCore p).sp_x
              (match Nat.blt q.next_sprite 11 with | true => q.next_sprite | false => 10)), ci.toInt)
          | false => (intAdd q.xpos.toInt (PpuPredict.min_i32 ci.toInt (intSub
              (PpuPredict.min_i32 q.endx.toInt (intAdd tx.toInt (Int.ofNat 1))) q.xpos.toInt)),
            PpuPredict.min_i32 ci.toInt (intSub (PpuPredict.min_i32 q.endx.toInt
              (intAdd tx.toInt (Int.ofNat 1))) q.xpos.toInt)))
      | false => (q.xpos.toInt, ci.toInt)) = _
    simp only [intAdd_eq] at xi ltl
    have lt2 : intLtb lspx.toInt (q.xpos + xinc).toInt = decide (lspx < q.xpos + xinc) := by
      rw [intLtb_eq]; exact decide_eq_decide.mpr (by rw [Int32.lt_iff_toInt_lt])
    simp only [op, ob, idx, ← lv, intAdd_eq, ← xi, ← xa, lt2, hsp]
    cases opn
    · rfl
    · cases spr <;> rfl
  refine Eq.trans ?_ (congrArg (fun z => predict_after (predict_run n)
    (PpuPredict.win_go (absCore p) (absPos q) tx.toInt c.toNat z)) mv).symm
  cases opn
  · have h := go q.xpos ci x0 (by omg)
    simp only [Bool.false_and, Bool.false_eq_true, if_false]
    exact h
  · cases spr
    · have h := go (q.xpos + xinc) xinc (by rw [xa]; omg) (by rw [xa]; omg)
      simp only [hlv, hx, hsp, Bool.true_and, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      exact h
    · have h := go lspx ci l0 (by omg)
      simp only [hlv, hx, hsp, Bool.true_and, Bool.not_true, Bool.false_eq_true, if_false, if_true]
      exact h

theorem linked : ∀ n, n ≤ 64 → Linked n := by
  intro n
  induction n with
  | zero => intro _; exact linked_zero
  | succ n ih =>
    intro h
    have i := ih (by omg)
    have lt : n < 64 := by omg
    exact {
      tile := fun p q tx c hl hq ht => tile_succ n i p q tx c hl hq ht
      win := fun p q tx c hl hq ht => win_succ n lt i p q tx c hl hq ht
      next_line := fun p wds tx hl ht => next_line_succ n i p wds tx hl ht
      f1 := fun p xpos ly wm wds tx c hl ht => f1_succ n lt i p xpos ly wm wds tx c hl ht
      f0 := fun p ly wm wds tx c hl ht => f0_succ n i p ly wm wds tx c hl ht
      ly0 := fun p wds tx c hl ht => ly0_succ n i p wds tx c hl ht
      n0f1 := fun p wm wds tx c hl ht => n0f1_succ n i p wm wds tx c hl ht
      n0f0 := fun p wds tx c hl ht => n0f0_succ n i p wds tx c hl ht }

/-! ## The entry points -/

open Ratboy.Ppu.LinkCore (shl_ds_link w64_add)

theorem intModulo_int (a : Int) (n : Nat) (hn : 0 < n) : (intModulo a n : Int) = a % (n : Int) := by
  cases a with
  | ofNat m => exact (Int.natCast_emod m n)
  | negSucc m =>
    show ((n - Nat.succ (m % n) : Nat) : Int) = Int.negSucc m % (n : Int)
    have h : m % n < n := Nat.mod_lt _ hn
    have e : Int.negSucc m = ((n - Nat.succ (m % n) : Nat) : Int) +
        (n : Int) * (-((m / n : Nat) : Int) - 1) := by
      rw [Int.negSucc_eq]
      have d := Nat.mod_add_div m n
      have dc : ((m % n : Nat) : Int) + (n : Int) * ((m / n : Nat) : Int) = (m : Int) := by
        exact_mod_cast d
      have k : (n : Int) * (-((m / n : Nat) : Int) - 1) =
          -((n : Int) * ((m / n : Nat) : Int)) - (n : Int) := by
        rw [Int.mul_sub, Int.mul_neg, Int.mul_one]
      rw [k]; omg
    rw [e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omg) (by omg)]

theorem neg_u32_link (c : Int64) :
    (Int64.neg c).toUInt64.toUInt32.toNat = PpuPredict.neg_u32 c.toInt := by
  have lhs : (Int64.neg c).toUInt64.toUInt32.toNat =
      ((2 ^ 64 - c.toBitVec.toNat) % 2 ^ 64) % 2 ^ 32 := by
    rw [UInt64.toNat_toUInt32]
    have : (Int64.neg c).toUInt64.toNat = (-c.toBitVec).toNat := rfl
    rw [this, BitVec.toNat_neg]
  have l := c.toBitVec.isLt
  have ci : c.toInt = c.toBitVec.toInt := rfl
  rw [lhs, ci, BitVec.toInt_eq_toNat_cond]
  generalize c.toBitVec.toNat = n at l ⊢
  unfold PpuPredict.neg_u32 PpuPredict.u32_of PpuPredict.signed_of
  dsimp only
  rw [intSub_eq]
  have m64 : ∀ v : Int, v = (if 2 * n < 2 ^ 64 then (n : Int) else (n : Int) - ((2 ^ 64 : Nat) : Int)) →
      intModulo (Int.ofNat 0 - v) 18446744073709551616 = (2 ^ 64 - n) % 2 ^ 64 := by
    intro v hv
    have h := intModulo_int (Int.ofNat 0 - v) 18446744073709551616 (by decide)
    have z : Int.ofNat 0 = 0 := rfl
    rw [z] at h ⊢
    by_cases c : 2 * n < 2 ^ 64
    · rw [if_pos c] at hv; subst hv; omg
    · rw [if_neg c] at hv; subst hv; omg
  rw [m64 _ rfl]
  have klt : (2 ^ 64 - n) % 2 ^ 64 < 18446744073709551616 := Nat.mod_lt _ (by decide)
  generalize (2 ^ 64 - n) % 2 ^ 64 = k at klt ⊢
  have fin : ∀ v : Int, (v = (k : Int) ∨ v = (k : Int) - 18446744073709551616) →
      intModulo v 4294967296 = k % 2 ^ 32 := by
    intro v hv
    have h := intModulo_int v 4294967296 (by decide)
    rcases hv with e | e <;> subst e <;> omg
  refine (fin _ ?_).symm
  rw [nblt]
  by_cases h : k < 9223372036854775808
  · rw [decide_eq_true h]; exact Or.inl rfl
  · rw [decide_eq_false h]
    refine Or.inr ?_
    show intDifference k 18446744073709551616 = _
    have : ¬ Nat.ble 18446744073709551616 k = true := fun c =>
      absurd (Nat.le_of_ble_eq_true c) (by omg)
    unfold intDifference
    cases hb : Nat.ble 18446744073709551616 k
    · show Int.negSucc _ = _
      rw [Int.negSucc_eq]; omg
    · exact absurd hb this

theorem tile_cur_link (p : Core) (endx fno tx : Int32) (c : UInt32) (hl : p.ly.toNat ≤ 153)
    (he : 0 ≤ endx.toInt ∧ endx.toInt ≤ 1500) (hf : 0 ≤ fno.toInt ∧ fno.toInt ≤ 5) (ht : TxOk tx) :
    R (Predict.tile_cur p endx fno tx c) =
      PpuPredict.tile_cur (absCore p) endx.toInt fno.toInt tx.toInt c.toNat := by
  have x := u8_i32 p.xpos
  have xl := p.xpos.toNat_lt
  have h := (linked 64 (by omg)).tile p
    { xpos := Predict.i32 p.xpos, endx := endx, ly := p.ly, next_sprite := p.next_sprite.toNat,
      we_master := p.we_master, wds := p.win_draw_state, fno := fno } tx c hl
    ⟨by show 0 ≤ (Predict.i32 p.xpos).toInt; rw [x]; omg,
      by show (Predict.i32 p.xpos).toInt + _ ≤ 1400; rw [x]; omg, he.1, he.2, hf.1, hf.2⟩ ht
  unfold Predict.tile_cur Predict.FUEL
  refine h.trans ?_
  unfold PpuPredict.tile_cur
  refine congrArg (fun q => predict_run 64 (absCore p) (PpuPredCall.CallTile q tx.toInt c.toNat)) ?_
  show absPos _ = PpuPredict.cur_pos (absCore p) endx.toInt fno.toInt
  unfold absPos PpuPredict.cur_pos
  dsimp only
  rw [x]; rfl

theorem win_cur_link (p : Core) (endx fno tx : Int32) (c : UInt32) (hl : p.ly.toNat ≤ 153)
    (he : 0 ≤ endx.toInt ∧ endx.toInt ≤ 1500) (hf : 0 ≤ fno.toInt ∧ fno.toInt ≤ 5) (ht : TxOk tx) :
    R (Predict.win_cur p endx fno tx c) =
      PpuPredict.win_cur (absCore p) endx.toInt fno.toInt tx.toInt c.toNat := by
  have x := u8_i32 p.xpos
  have xl := p.xpos.toNat_lt
  have h := (linked 64 (by omg)).win p
    { xpos := Predict.i32 p.xpos, endx := endx, ly := p.ly, next_sprite := p.next_sprite.toNat,
      we_master := p.we_master, wds := p.win_draw_state, fno := fno } tx c hl
    ⟨by show 0 ≤ (Predict.i32 p.xpos).toInt; rw [x]; omg,
      by show (Predict.i32 p.xpos).toInt + _ ≤ 1400; rw [x]; omg, he.1, he.2, hf.1, hf.2⟩ ht
  unfold Predict.win_cur Predict.FUEL
  refine h.trans ?_
  unfold PpuPredict.win_cur
  refine congrArg (fun q => predict_run 64 (absCore p) (PpuPredCall.CallWin q tx.toInt c.toNat)) ?_
  show absPos _ = PpuPredict.cur_pos (absCore p) endx.toInt fno.toInt
  unfold absPos PpuPredict.cur_pos
  dsimp only
  rw [x]; rfl

theorem load_link (p : Core) (fno tx : Int32) (c : UInt32) (hl : p.ly.toNat ≤ 153)
    (hf : 0 ≤ fno.toInt ∧ fno.toInt ≤ 5) (ht : TxOk tx) :
    R (Predict.load p fno tx c) =
      PpuPredict.load (absCore p) fno.toInt tx.toInt c.toNat := by
  have x := u8_i32 p.xpos
  have xl := p.xpos.toNat_lt
  have e := u8_i32 p.endx
  have el := p.endx.toNat_lt
  have five : (5 : Int32).toInt = 5 := by decide
  have six : (6 : Int32).toInt = 6 := by decide
  have o : (PpuRender.obj_en (absCore p) || (absCore p).cgb) = (Predict.obj_en p || p.cgb) := by
    rw [obj_en_link]; rfl
  have cy : PpuPredict.w32 (c.toNat + PpuPredict.u32_of (intSub (Int.ofNat 6) fno.toInt)) =
      (c + (6 - fno).toUInt32).toNat := by
    rw [u32_add, i32_u32 (6 - fno), i32_sub _ _ (by omg) (by omg), six, intSub_eq]; rfl
  have go : ∀ (cycles : UInt32) (nx : Nat),
      R (Predict.tile 64 p
          { xpos := Predict.i32 p.xpos, endx := Predict.i32 p.endx, ly := p.ly, next_sprite := nx,
            we_master := p.we_master, wds := p.win_draw_state, fno := 5 } tx cycles) =
        predict_run 64 (absCore p) (PpuPredCall.CallTile
          { PpuPredict.cur_pos (absCore p) (Int.ofNat (absCore p).endx) (Int.ofNat 5) with
            next_sprite := nx } tx.toInt cycles.toNat) := by
    intro cycles nx
    have h := (linked 64 (by omg)).tile p
      { xpos := Predict.i32 p.xpos, endx := Predict.i32 p.endx, ly := p.ly, next_sprite := nx,
        we_master := p.we_master, wds := p.win_draw_state, fno := 5 } tx cycles hl
      ⟨by show 0 ≤ (Predict.i32 p.xpos).toInt; rw [x]; omg,
        by show (Predict.i32 p.xpos).toInt + _ ≤ 1400; rw [x]; omg,
        by show 0 ≤ (Predict.i32 p.endx).toInt; rw [e]; omg,
        by show (Predict.i32 p.endx).toInt ≤ 1500; rw [e]; omg,
        by show 0 ≤ (5 : Int32).toInt; omg, by show (5 : Int32).toInt ≤ 5; omg⟩ ht
    refine h.trans (congrArg (fun q => predict_run 64 (absCore p)
      (PpuPredCall.CallTile q tx.toInt cycles.toNat)) ?_)
    unfold absPos PpuPredict.cur_pos
    dsimp only
    rw [x, e, five]; rfl
  unfold Predict.load Predict.FUEL PpuPredict.load
  dsimp only
  rw [o, cy]
  cases (Predict.obj_en p || p.cgb)
  · exact go c p.next_sprite.toNat
  · exact go (c + (6 - fno).toUInt32) (p.next_sprite.toNat + 1)

theorem from_state_link (p : Core) (tx : Int32) (c : UInt32) (hl : p.ly.toNat ≤ 153)
    (ht : TxOk tx) :
    R (Predict.from_state p tx c) = PpuPredict.from_state (absCore p) tx.toInt c.toNat := by
  have i := linked 64 (by omg)
  have es : (absCore p).state = absPState p.state := rfl
  have x := u8_i32 p.xpos
  have xl := p.xpos.toNat_lt
  have e := u8_i32 p.endx
  have el := p.endx.toNat_lt
  have eight : (8 : Int32).toInt = 8 := by decide
  have k168 : (XPOS_END.toInt32).toInt = 168 := by decide
  have x8 := i32_add (Predict.i32 p.xpos) 8 (by omg) (by omg)
  have mn : (Predict.min_i32 (XPOS_END.toInt32) (Predict.i32 p.xpos + 8)).toInt =
      PpuPredict.min_i32 (Int.ofNat 168) (intAdd (Int.ofNat (absCore p).xpos) (Int.ofNat 8)) := by
    rw [min_link, x8, x, eight, k168, intAdd_eq]; rfl
  have mr : 0 ≤ (Predict.min_i32 (XPOS_END.toInt32) (Predict.i32 p.xpos + 8)).toInt ∧
      (Predict.min_i32 (XPOS_END.toInt32) (Predict.i32 p.xpos + 8)).toInt ≤ 1500 := by
    unfold Predict.min_i32
    split
    · rw [k168]; omg
    · rename_i hh
      rw [Int32.lt_iff_toInt_lt, k168, x8, eight, x] at hh
      rw [x8, eight, x]; omg
  have er : 0 ≤ (Predict.i32 p.endx).toInt ∧ (Predict.i32 p.endx).toInt ≤ 1500 := by
    rw [e]; omg
  have ev : Int.ofNat (absCore p).endx = (Predict.i32 p.endx).toInt := e.symm
  have f : ∀ k : Int32, k.toInt = 0 ∨ k.toInt = 1 ∨ k.toInt = 2 ∨ k.toInt = 3 ∨ k.toInt = 4 ∨
      k.toInt = 5 → 0 ≤ k.toInt ∧ k.toInt ≤ 5 := fun k h => by omg
  have z0 : Int.ofNat 0 = (0 : Int32).toInt := by decide
  have z1 : Int.ofNat 1 = (1 : Int32).toInt := by decide
  have z2 : Int.ofNat 2 = (2 : Int32).toInt := by decide
  have z3 : Int.ofNat 3 = (3 : Int32).toInt := by decide
  have z4 : Int.ofNat 4 = (4 : Int32).toInt := by decide
  have z5 : Int.ofNat 5 = (5 : Int32).toInt := by decide
  have r0 : 0 ≤ (0 : Int32).toInt ∧ (0 : Int32).toInt ≤ 5 := by decide
  have r1 : 0 ≤ (1 : Int32).toInt ∧ (1 : Int32).toInt ≤ 5 := by decide
  have r2 : 0 ≤ (2 : Int32).toInt ∧ (2 : Int32).toInt ≤ 5 := by decide
  have r3 : 0 ≤ (3 : Int32).toInt ∧ (3 : Int32).toInt ≤ 5 := by decide
  have r4 : 0 ≤ (4 : Int32).toInt ∧ (4 : Int32).toInt ≤ 5 := by decide
  have r5 : 0 ≤ (5 : Int32).toInt ∧ (5 : Int32).toInt ≤ 5 := by decide
  unfold Predict.from_state PpuPredict.from_state
  dsimp only
  rw [es]
  cases hst : p.state <;> simp only [absPState, PpuPredict.from_state_at]
  case M2Ly0 => exact i.ly0 p _ tx c hl ht
  case M2LyNon0F0 => exact i.n0f0 p _ tx c hl ht
  case M2LyNon0F1 => exact i.n0f1 p _ _ tx c hl ht
  case M3StartF1 =>
    have h := i.f1 p p.xpos.toUInt32 p.ly p.we_master p.win_draw_state tx c hl ht
    rw [show p.xpos.toUInt32.toNat = (absCore p).xpos from UInt8.toNat_toUInt32 _] at h
    exact h
  case M3StartF0 =>
    have ly : (p.ly + (if p.ly_time - p.now < 16 then 1 else 0)).toNat =
        ((absCore p).ly + (match Nat.blt (PpuLycnt.sub64 (absCore p).ly_time (absCore p).now) 16 with
          | true => 1 | false => 0)) % 256 := by
      have a : PpuLycnt.sub64 (absCore p).ly_time (absCore p).now = (p.ly_time - p.now).toNat := by
        rw [Ratboy.Ppu.LinkCore.sub64_link]; rfl
      rw [a, nblt, UInt8.toNat_add]
      have b : (p.ly_time - p.now < 16) = ((p.ly_time - p.now).toNat < 16) := by
        rw [UInt64.lt_iff_toNat_lt]; rfl
      by_cases h : (p.ly_time - p.now).toNat < 16
      · rw [if_pos (b ▸ h), decide_eq_true h]; rfl
      · rw [if_neg (b ▸ h), decide_eq_false h]; rfl
    have h := i.f0 p (p.ly + (if p.ly_time - p.now < 16 then 1 else 0)) p.we_master
      p.win_draw_state tx c hl ht
    rw [ly] at h
    exact h
  case Tile0 =>
    rw [← mn, z0]; exact tile_cur_link p _ _ tx c hl mr r0 ht
  case Tile1 => rw [ev, z1]; exact tile_cur_link p _ _ tx c hl er r1 ht
  case Tile2 => rw [ev, z2]; exact tile_cur_link p _ _ tx c hl er r2 ht
  case Tile3 => rw [ev, z3]; exact tile_cur_link p _ _ tx c hl er r3 ht
  case Tile4 => rw [ev, z4]; exact tile_cur_link p _ _ tx c hl er r4 ht
  case Tile5 => rw [ev, z5]; exact tile_cur_link p _ _ tx c hl er r5 ht
  case Load0 => rw [z0]; exact load_link p _ tx c hl r0 ht
  case Load1 => rw [z1]; exact load_link p _ tx c hl r1 ht
  case Load2 => rw [z2]; exact load_link p _ tx c hl r2 ht
  case Load3 => rw [z3]; exact load_link p _ tx c hl r3 ht
  case Load4 => rw [z4]; exact load_link p _ tx c hl r4 ht
  case Load5 => rw [z5]; exact load_link p _ tx c hl r5 ht
  case Win0 =>
    have q : Nat.beq (absCore p).xpos (absCore p).endx = (p.xpos == p.endx) := (u8_beq _ _).symm
    rw [q, ← mn, ev, z0]
    cases (p.xpos == p.endx)
    · exact win_cur_link p _ _ tx c hl er r0 ht
    · exact win_cur_link p _ _ tx c hl mr r0 ht
  case Win1 => rw [ev, z1]; exact win_cur_link p _ _ tx c hl er r1 ht
  case Win2 => rw [ev, z2]; exact win_cur_link p _ _ tx c hl er r2 ht
  case Win3 => rw [ev, z3]; exact win_cur_link p _ _ tx c hl er r3 ht
  case Win4 => rw [ev, z4]; exact win_cur_link p _ _ tx c hl er r4 ht
  case Win5 => rw [ev, z5]; exact win_cur_link p _ _ tx c hl er r5 ht

/-- The prediction, for any target up to x = 200 (the emulator asks for 166 and 167) on a line
up to 153. -/
theorem predicted_next_xpos_time_link (p : Core) (xpos : UInt32) (hl : p.ly.toNat ≤ 153)
    (hx : xpos.toNat ≤ 200) :
    (absCore (Predict.predicted_next_xpos_time p xpos).1,
        (Predict.predicted_next_xpos_time p xpos).2.toNat) =
      PpuPredict.predicted_next_xpos_time (absCore p) xpos.toNat := by
  have xi : xpos.toInt32.toInt = (xpos.toNat : Int) := u32_toInt32 _ (by omg)
  have i32o : PpuPredict.i32_of xpos.toNat = xpos.toInt32.toInt := by
    rw [xi]
    unfold PpuPredict.i32_of PpuPredict.signed_of
    have m : intModulo (Int.ofNat xpos.toNat) 4294967296 = xpos.toNat :=
      Nat.mod_eq_of_lt (by omg)
    dsimp only
    rw [m, nblt, decide_eq_true (by omg : xpos.toNat < 2147483648)]
    rfl
  have h := from_state_link p xpos.toInt32 (Int64.neg p.cycles).toUInt64.toUInt32 hl
    ⟨by rw [xi]; omg, by rw [xi]; omg⟩
  unfold Predict.predicted_next_xpos_time PpuPredict.predicted_next_xpos_time
  dsimp only
  have e : (absCore p).cycles = p.cycles.toInt := rfl
  rw [i32o, e, ← neg_u32_link, ← h]
  generalize Predict.from_state p xpos.toInt32 (Int64.neg p.cycles).toUInt64.toUInt32 = r
  unfold R
  dsimp only
  have n : (absCore r.1).now = r.1.now.toNat := rfl
  rw [w64_add, shl_ds_link, n, UInt32.toNat_toUInt64]

end Ratboy.Ppu.LinkPredict
