/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Ppu.LinkRenderRun
import RatboyModel.Ppu.FastOk
import RatboyModel.Spec.PpuFast
/-! The formal link of `crates/ppu/src/fast.rt`: the model of `Ppu/Fast.lean` is equal to the
exported `specs/PpuFast.antt`. -/

namespace Ratboy.Ppu.LinkFast

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Render
open RatboyModel.Spec
open RatboyModel.Prelude
open Ratboy.Ppu.LinkRender
open Ratboy.Ppu.LinkRenderLoops
open Ratboy.Ppu.LinkRenderStates


open Ratboy.Ppu.LinkPalette (at_bytes bytes_set!)
open Ratboy.Ppu.CatchUp (whole_tiles_eq wt_body wt_fin wt_fin_eq wfetch wfetch_eq run_length_spec
  i64_div8 room_toNat cu_toNat)

theorem map_addr_link (p : Core) (x : UInt32) :
    Fast.map_addr p x = PpuFast.map_addr (absCore p) x.toNat :=
  tile_map_addr_link p x

theorem map_attrib_link (p : Core) (x : UInt32) :
    (Fast.map_attrib p x).toNat = PpuFast.map_attrib (absCore p) x.toNat := by
  unfold Fast.map_attrib PpuFast.map_attrib
  dsimp only
  rw [LinkRender.vram_at_link, map_addr_link]

theorem u32_lt (a b : UInt32) : (a < b) = (a.toNat < b.toNat) := by
  rw [UInt32.lt_iff_toNat_lt]

theorem u32_le (a b : UInt32) : (a ≤ b) = (a.toNat ≤ b.toNat) := by
  rw [UInt32.le_iff_toNat_le]

/-! ## `run_length` -/

/-- The specification's minimum of the three bounds, over plain numbers. -/
def lengths (x0 k2 spx wx : Nat) (hit : Bool) : Nat :=
  match Nat.blt spx (x0 + 8) with
  | true => 0
  | false =>
    let ks := (spx - x0 - 8) / 8 + 1
    let k3 := (match Nat.blt ks k2 with | true => ks | false => k2)
    match hit && Nat.blt wx 167 && Nat.ble x0 wx with
    | true => (let kw := (wx - x0) / 8; match Nat.blt kw k3 with | true => kw | false => k3)
    | false => k3

theorem run_length_link (p : Core) :
    (Fast.run_length p).toNat = PpuFast.run_length (absCore p) := by
  have hx := p.xpos.toNat_lt
  have hw := p.wx.toNat_lt
  have hs := (p.sp_x.get! p.next_sprite.toNat).toNat_lt
  have exx : p.xpos.toUInt32.toNat = p.xpos.toNat := UInt8.toNat_toUInt32 _
  have ew : p.wx.toUInt32.toNat = p.wx.toNat := UInt8.toNat_toUInt32 _
  have es : (p.sp_x.get! p.next_sprite.toNat).toUInt32.toNat
      = (p.sp_x.get! p.next_sprite.toNat).toNat := UInt8.toNat_toUInt32 _
  have s8 : (p.xpos.toUInt32 + 8).toNat = p.xpos.toNat + 8 := by
    rw [UInt32.toNat_add, exx, show (8 : UInt32).toNat = 8 from rfl]; omega
  have c1 : (p.cycles < 7) = (p.cycles.toInt < 7) := by
    have : (7 : Int64).toInt = 7 := by decide
    exact propext (by rw [Int64.lt_iff_toInt_lt, this])
  have c2 : (p.xpos.toUInt32 + 8 ≥ XPOS_END) = (168 ≤ p.xpos.toNat + 8) := by
    show (XPOS_END ≤ p.xpos.toUInt32 + 8) = _
    rw [u32_le, s8]; rfl
  have hat : PpuPalette.at (absCore p).sp_x (absCore p).next_sprite
      = (p.sp_x.get! p.next_sprite.toNat).toNat := at_bytes p.sp_x _
  have whit : PpuFast.wy_hit (absCore p) = (p.we_master || (p.wy2 == p.ly && p.lcdc &&& 0x20 != 0)) := by
    show (p.we_master || (Nat.beq p.wy2.toNat p.ly.toNat && !(Nat.beq (Nat.land p.lcdc.toNat 32) 0))) = _
    have a : (p.wy2 == p.ly) = Nat.beq p.wy2.toNat p.ly.toNat := Ratboy.beq8 _ _
    have b : (p.lcdc &&& 0x20 != 0) = !(Nat.beq (Nat.land p.lcdc.toNat 32) 0) := Ratboy.some8 _ _
    rw [a, b]
  have e : PpuFast.run_length (absCore p) =
      (match intLtb p.cycles.toInt (Int.ofNat 7) || Nat.ble 168 (p.xpos.toNat + 8) with
       | true => 0
       | false =>
         let k1 := (168 - 9 - p.xpos.toNat) / 8 + 1
         let kb := intModulo (intAdd (intDiv (intSub p.cycles.toInt (Int.ofNat 7)) (Int.ofNat 8))
           (Int.ofNat 1)) 18446744073709551616
         let k2 := (match Nat.blt kb k1 with | true => kb % 4294967296 | false => k1)
         lengths p.xpos.toNat k2 (p.sp_x.get! p.next_sprite.toNat).toNat p.wx.toNat
           (PpuFast.wy_hit (absCore p))) := by
    unfold PpuFast.run_length lengths
    dsimp only
    rw [hat]
    rfl
  rw [e, Ratboy.intLtb_eq, Ratboy.ble_dec, whit]
  unfold Fast.run_length
  dsimp only
  simp only [c1, c2]
  rw [show decide (p.cycles.toInt < Int.ofNat 7) = decide (p.cycles.toInt < 7) from rfl]
  by_cases a : p.cycles.toInt < 7
  · simp only [a, decide_true, Bool.true_or, if_true, UInt32.toNat_zero]
  by_cases b : 168 ≤ p.xpos.toNat + 8
  · simp only [b, decide_true, Bool.or_true, if_true, UInt32.toNat_zero]
  simp only [a, b, decide_false, Bool.or_false, Bool.false_eq_true, if_false]
  -- the tiles the line still has
  have k1 : ((XPOS_END - 9 - p.xpos.toUInt32) / 8 + 1).toNat = (168 - 9 - p.xpos.toNat) / 8 + 1 := by
    have d1 : (XPOS_END - 9).toNat = 159 := rfl
    have d2 : (XPOS_END - 9 - p.xpos.toUInt32).toNat = 159 - p.xpos.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, d1, exx]; omega), d1, exx]
    rw [UInt32.toNat_add, UInt32.toNat_div, d2, show (8 : UInt32).toNat = 8 from rfl,
      show (1 : UInt32).toNat = 1 from rfl]
    omega
  -- the tiles the budget pays for
  have up := (i64_range p.cycles).2
  have c7 : (p.cycles - 7).toInt = p.cycles.toInt - 7 := by
    have o : (7 : Int64).toInt = 7 := by decide
    rw [i64_sub _ _ (by omega) (by omega), o]
  have d8 : ((p.cycles - 7) / 8).toInt = (p.cycles.toInt - 7) / 8 := i64_div8 _ _ c7 (by omega)
  have kbi : ((p.cycles - 7) / 8 + 1).toInt = (p.cycles.toInt - 7) / 8 + 1 := by
    have o : (1 : Int64).toInt = 1 := by decide
    rw [Int64.toInt_add, d8, o]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have kb : ((p.cycles - 7) / 8 + 1).toUInt64.toNat
      = intModulo (intAdd (intDiv (intSub p.cycles.toInt (Int.ofNat 7)) (Int.ofNat 8)) (Int.ofNat 1))
          18446744073709551616 := by
    rw [i64_u64, kbi]
    congr 1
    have c0 : 7 ≤ p.cycles.toInt := Int.not_lt.mp a
    have s : intSub p.cycles.toInt (Int.ofNat 7) = Int.ofNat (p.cycles.toInt - 7).toNat := by
      rw [intSub_eq]
      show p.cycles.toInt - 7 = (((p.cycles.toInt - 7).toNat : Nat) : Int)
      omega
    rw [s, intAdd_eq]
    show (p.cycles.toInt - 7) / 8 + 1 = ((((p.cycles.toInt - 7).toNat / 8 : Nat)) : Int) + 1
    omega
  rw [← kb, ← k1]
  generalize ((XPOS_END - 9 - p.xpos.toUInt32) / 8 + 1) = K1
  generalize ((p.cycles - 7) / 8 + 1).toUInt64 = KB
  have K1l := K1.toNat_lt
  have k2 : (if KB < K1.toUInt64 then KB.toUInt32 else K1).toNat
      = (match Nat.blt KB.toNat K1.toNat with | true => KB.toNat % 4294967296 | false => K1.toNat) := by
    have l : (KB < K1.toUInt64) = (KB.toNat < K1.toNat) := by
      rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64]
    rw [Ratboy.blt_dec]
    simp only [l]
    by_cases h : KB.toNat < K1.toNat
    · rw [if_pos h, decide_eq_true h, UInt64.toNat_toUInt32]
    · rw [if_neg h, decide_eq_false h]
  rw [← k2]
  generalize (if KB < K1.toUInt64 then KB.toUInt32 else K1) = K2
  generalize (p.we_master || (p.wy2 == p.ly && p.lcdc &&& 0x20 != 0)) = W
  unfold lengths
  have c3 : ((p.sp_x.get! p.next_sprite.toNat).toUInt32 < p.xpos.toUInt32 + 8)
      = ((p.sp_x.get! p.next_sprite.toNat).toNat < p.xpos.toNat + 8) := by
    rw [u32_lt, s8, es]
  rw [Ratboy.blt_dec]
  simp only [c3]
  by_cases d : (p.sp_x.get! p.next_sprite.toNat).toNat < p.xpos.toNat + 8
  · simp only [d, decide_true, if_true, UInt32.toNat_zero]
  simp only [d, decide_false, if_false]
  have ks : (((p.sp_x.get! p.next_sprite.toNat).toUInt32 - p.xpos.toUInt32 - 8) / 8 + 1).toNat
      = ((p.sp_x.get! p.next_sprite.toNat).toNat - p.xpos.toNat - 8) / 8 + 1 := by
    have d1 : ((p.sp_x.get! p.next_sprite.toNat).toUInt32 - p.xpos.toUInt32).toNat
        = (p.sp_x.get! p.next_sprite.toNat).toNat - p.xpos.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, exx, es]; omega), es, exx]
    have d2 : ((p.sp_x.get! p.next_sprite.toNat).toUInt32 - p.xpos.toUInt32 - 8).toNat
        = (p.sp_x.get! p.next_sprite.toNat).toNat - p.xpos.toNat - 8 := by
      rw [UInt32.toNat_sub_of_le _ _ (by
        rw [UInt32.le_iff_toNat_le, d1, show (8 : UInt32).toNat = 8 from rfl]; omega), d1]
      rfl
    rw [UInt32.toNat_add, UInt32.toNat_div, d2, show (8 : UInt32).toNat = 8 from rfl,
      show (1 : UInt32).toNat = 1 from rfl]
    omega
  rw [← ks]
  generalize (((p.sp_x.get! p.next_sprite.toNat).toUInt32 - p.xpos.toUInt32 - 8) / 8 + 1) = KS
  have k3 : (if KS < K2 then KS else K2).toNat
      = (match Nat.blt KS.toNat K2.toNat with | true => KS.toNat | false => K2.toNat) := by
    rw [Ratboy.blt_dec]
    simp only [u32_lt]
    by_cases h : KS.toNat < K2.toNat
    · rw [if_pos h, decide_eq_true h]
    · rw [if_neg h, decide_eq_false h]
  rw [← k3]
  generalize (if KS < K2 then KS else K2) = K3
  have c4 : (p.wx.toUInt32 < 167) = (p.wx.toNat < 167) := by rw [u32_lt, ew]; rfl
  have c5 : (p.wx.toUInt32 ≥ p.xpos.toUInt32) = (p.xpos.toNat ≤ p.wx.toNat) := by
    show (p.xpos.toUInt32 ≤ p.wx.toUInt32) = _
    rw [u32_le, exx, ew]
  rw [Ratboy.blt_dec, Ratboy.ble_dec]
  simp only [c4, c5]
  by_cases f : (W && decide (p.wx.toNat < 167) && decide (p.xpos.toNat ≤ p.wx.toNat)) = true
  · rw [if_pos f, f]
    have g : p.xpos.toNat ≤ p.wx.toNat := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at f
      exact f.2
    have kw : ((p.wx.toUInt32 - p.xpos.toUInt32) / 8).toNat = (p.wx.toNat - p.xpos.toNat) / 8 := by
      rw [UInt32.toNat_div, UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, exx, ew]; exact g),
        exx, ew]
      rfl
    dsimp only
    rw [← kw]
    generalize (p.wx.toUInt32 - p.xpos.toUInt32) / 8 = KW
    rw [Ratboy.blt_dec]
    simp only [u32_lt]
    by_cases h : KW.toNat < K3.toNat
    · rw [if_pos h, decide_eq_true h]
    · rw [if_neg h, decide_eq_false h]
  · rw [if_neg f, Bool.not_eq_true _ |>.mp f]

/-! ## `whole_tiles` -/

/-- The budget after the pixels skipped. -/
theorem spec_skip_cycles (s : PpuState.PpuCore) (n : Nat) :
    (PpuRender.skip_pixels s n).cycles = s.cycles := by
  have d : ∀ (k : Nat) (s : PpuState.PpuCore) (x : Int) (m : Nat) (y : Int),
      (PpuRender.skip_down k s x m y).cycles = s.cycles := by
    intro k
    induction k with
    | zero => intros; rfl
    | succ k ih =>
      intro s x m y
      rw [PpuRender.skip_down]
      dsimp only
      split
      · rfl
      · rw [ih]
  exact d _ _ _ _ _

theorem i64_nat (n : Nat) (h : n < 1000) : (n.toUInt64.toInt64).toInt = (n : Int) := by
  have e : (n.toUInt64.toInt64) = Int64.ofNat n := rfl
  rw [e, Int64.toInt_ofNat_of_lt (by omega)]

/-! The single writes of the fetches, in the specification. -/

def g1 (a : Nat) (q : PpuState.PpuCore) : PpuState.PpuCore := { q with reg1 := PpuRender.vram_at q a }
def g2 (a : Nat) (q : PpuState.PpuCore) : PpuState.PpuCore :=
  { q with nattrib := PpuRender.vram_at q (a + 8192) }
def g3 (t : Nat) (q : PpuState.PpuCore) : PpuState.PpuCore := { q with reg0 := PpuRender.vram_at q t }
def g4 (t : Nat) (q : PpuState.PpuCore) : PpuState.PpuCore :=
  { q with ntileword := (PpuRender.tile_word q.reg0 (PpuRender.vram_at q (t + 1)) q.nattrib) }
def g5 (e : Nat) (q : PpuState.PpuCore) : PpuState.PpuCore := { q with endx := e }

def m1 (a : Nat) (q : Core) : Core := { q with reg1 := vram_at q a }
def m2 (a : Nat) (q : Core) : Core := { q with nattrib := vram_at q (a + 0x2000) }
def m3 (t : Nat) (q : Core) : Core := { q with reg0 := vram_at q t }
def m4 (t : Nat) (q : Core) : Core :=
  { q with ntileword := Fast.tile_word q.reg0 (vram_at q (t + 1)) q.nattrib }
def m5 (e : UInt8) (q : Core) : Core := { q with endx := e }

theorem g1_link (a : Nat) (q : Core) : g1 a (absCore q) = absCore (m1 a q) := by
  unfold g1 m1; rw [← LinkRender.vram_at_link]; rfl
theorem g2_link (a : Nat) (q : Core) : g2 a (absCore q) = absCore (m2 a q) := by
  unfold g2 m2; rw [← LinkRender.vram_at_link]; rfl
theorem g3_link (t : Nat) (q : Core) : g3 t (absCore q) = absCore (m3 t q) := by
  unfold g3 m3; rw [← LinkRender.vram_at_link]; rfl
theorem g4_link (t : Nat) (q : Core) : g4 t (absCore q) = absCore (m4 t q) := by
  unfold g4 m4
  rw [← LinkRender.vram_at_link]
  show ({ absCore q with ntileword :=
    (PpuRender.tile_word q.reg0.toNat (vram_at q (t + 1)).toNat q.nattrib.toNat) } : PpuState.PpuCore) = _
  rw [← tile_word_link]; rfl
theorem g5_link (e : UInt8) (q : Core) : g5 e.toNat (absCore q) = absCore (m5 e q) := rfl

/-- The last tile's fetches in the specification. -/
def sfetch (q : PpuState.PpuCore) (last : Nat) : PpuState.PpuCore :=
  let a := PpuFast.map_addr q last
  let q3 := g2 a (g1 a q)
  let t := PpuRender.tile_addr q3
  g5 ((last + 8) % 256) (g4 t (g3 t q3))

theorem sfetch_link (q : Core) (last : UInt32) (h : last.toNat + 8 < 4294967296) :
    absCore (wfetch q q.attrib last) = sfetch (absCore q) last.toNat := by
  rw [wfetch_eq]
  have w : Ratboy.Ppu.CatchUp.wpre q q.attrib last =
      m5 (last + 8).toUInt8 (m4 (tile_addr (m2 (Fast.map_addr q last) (m1 (Fast.map_addr q last) q)))
        (m3 (tile_addr (m2 (Fast.map_addr q last) (m1 (Fast.map_addr q last) q)))
          (m2 (Fast.map_addr q last) (m1 (Fast.map_addr q last) q)))) := by
    cases q; rfl
  have e : (last + 8).toUInt8.toNat = (last.toNat + 8) % 256 := by
    rw [UInt32.toNat_toUInt8, UInt32.toNat_add, show (8 : UInt32).toNat = 8 from rfl]
    omega
  rw [w]
  unfold sfetch
  dsimp only
  rw [← map_addr_link, g1_link, g2_link, ← tile_addr_link, g3_link, g4_link, ← e, g5_link]

theorem sfetch_keeps (q : Core) (last : UInt32) :
    (wfetch q q.attrib last).xpos = q.xpos ∧ (wfetch q q.attrib last).cycles = q.cycles := by
  cases q; exact ⟨rfl, rfl⟩

theorem whole_tiles_do_eq (q : PpuState.PpuCore) (k : Nat) : PpuFast.whole_tiles_do q k =
    (let last := q.xpos + 8 * (k - 1)
     let tileword := (match Nat.ble 2 k with | true => 0 | false => q.ntileword / 65536)
     let q1 := { q with attrib := (match Nat.ble 2 k with
       | true => PpuFast.map_attrib q (last - 8) | false => q.nattrib) }
     let q7 := PpuRender.skip_pixels (sfetch q1 last) (8 * k)
     { q7 with tileword := tileword, cycles := intSub q7.cycles (intMul (Int.ofNat 8) (Int.ofNat k)),
               state := .PsTile0 }) := rfl

/-- What `whole_tiles` does with the state whose `attrib` it has set. -/
def wfin (x : PpuState.PpuCore) (last k tw : Nat) : PpuState.PpuCore :=
  let q7 := PpuRender.skip_pixels (sfetch x last) (8 * k)
  { q7 with tileword := tw, cycles := intSub q7.cycles (intMul (Int.ofNat 8) (Int.ofNat k)),
            state := .PsTile0 }

theorem wt_body_link (p : Core) (k : UInt32) (hk : k.toNat ≠ 0)
    (hx : p.xpos.toNat + 8 * k.toNat < 168) (hc : 7 ≤ p.cycles.toInt)
    (hc8 : ((8 * k.toNat : Nat) : Int) ≤ p.cycles.toInt + 1) :
    absCore (wt_body p k) = PpuFast.whole_tiles_do (absCore p) k.toNat := by
  have exx : p.xpos.toUInt32.toNat = p.xpos.toNat := UInt8.toNat_toUInt32 _
  have k1 : (k - 1).toNat = k.toNat - 1 := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, show (1 : UInt32).toNat = 1 from rfl]; omega)]
    rfl
  have m8 : (8 * (k - 1)).toNat = 8 * (k.toNat - 1) := by
    rw [UInt32.toNat_mul, k1, show (8 : UInt32).toNat = 8 from rfl]; omega
  have mk : (8 * k).toNat = 8 * k.toNat := by
    rw [UInt32.toNat_mul, show (8 : UInt32).toNat = 8 from rfl]; omega
  have el : (p.xpos.toUInt32 + 8 * (k - 1)).toNat = p.xpos.toNat + 8 * (k.toNat - 1) := by
    rw [UInt32.toNat_add, exx, m8]; omega
  have k2 : (k ≥ 2) = (2 ≤ k.toNat) := by
    show ((2 : UInt32) ≤ k) = _
    rw [u32_le]; rfl
  have ex : (absCore p).xpos = p.xpos.toNat := rfl
  rw [whole_tiles_do_eq]
  dsimp only
  rw [ex, ← el, Ratboy.ble_dec]
  unfold wt_body
  dsimp only
  simp only [k2]
  generalize hl : p.xpos.toUInt32 + 8 * (k - 1) = last at el ⊢
  generalize hA : (if 2 ≤ k.toNat then Fast.map_attrib p (last - 8) else p.nattrib) = at_
  generalize hT : (if 2 ≤ k.toNat then (0 : UInt32) else p.ntileword >>> 16) = tw
  have wq : wfetch p at_ last = wfetch { p with attrib := at_ } { p with attrib := at_ }.attrib last := by
    cases p; rfl
  have q1 : absCore { p with attrib := at_ }
      = { absCore p with attrib := (match decide (2 ≤ k.toNat) with
          | true => PpuFast.map_attrib (absCore p) (last.toNat - 8)
          | false => (absCore p).nattrib) } := by
    have a : at_.toNat = (match decide (2 ≤ k.toNat) with
        | true => PpuFast.map_attrib (absCore p) (last.toNat - 8)
        | false => (absCore p).nattrib) := by
      rw [← hA]
      by_cases h : 2 ≤ k.toNat
      · have l8 : (last - 8).toNat = last.toNat - 8 := by
          rw [UInt32.toNat_sub_of_le _ _ (by
            rw [UInt32.le_iff_toNat_le, el, show (8 : UInt32).toNat = 8 from rfl]; omega)]
          rfl
        rw [if_pos h, decide_eq_true h, map_attrib_link, l8]
      · rw [if_neg h, decide_eq_false h]; rfl
    rw [← a]; rfl
  have lb : last.toNat + 8 < 4294967296 := by rw [el]; omega
  have f := sfetch_link { p with attrib := at_ } last lb
  have g := sfetch_keeps { p with attrib := at_ } last
  have tw' : tw.toNat = (match decide (2 ≤ k.toNat) with
      | true => 0 | false => (absCore p).ntileword / 65536) := by
    rw [← hT]
    by_cases h : 2 ≤ k.toNat
    · rw [if_pos h, decide_eq_true h]; rfl
    · rw [if_neg h, decide_eq_false h, UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  refine Eq.trans ?_ (congrArg (fun x => wfin x last.toNat k.toNat tw.toNat) q1) |>.trans
    (by rw [tw']; rfl)
  show _ = wfin (absCore { p with attrib := at_ }) last.toNat k.toNat tw.toNat
  unfold wfin
  rw [← f, wq]
  generalize wfetch { p with attrib := at_ } { p with attrib := at_ }.attrib last = q at g ⊢
  have gx : q.xpos = p.xpos := g.1
  have gc : q.cycles = p.cycles := g.2
  have sk := skip_pixels_link q (8 * k) (by rw [mk]; omega) (by rw [mk, gx]; omega)
  have kc : (skip_pixels q (8 * k)).cycles = p.cycles := by
    have h := congrArg PpuState.PpuCore.cycles sk
    rw [spec_skip_cycles] at h
    exact (Int64.toInt_inj.mp h).trans gc
  rw [mk] at sk
  rw [← sk, wt_fin_eq]
  generalize skip_pixels q (8 * k) = r at kc ⊢
  have cy : (r.cycles - 8 * k.toUInt64.toInt64).toInt
      = intSub (absCore r).cycles (intMul (Int.ofNat 8) (Int.ofNat k.toNat)) := by
    have kk : (k.toUInt64.toInt64).toInt = (k.toNat : Int) := by
      have : k.toUInt64 = k.toNat.toUInt64 := Ratboy.Ppu.CatchUp.u32_u64 k
      rw [this, i64_nat _ (by omega)]
    have m : (8 * k.toUInt64.toInt64).toInt = 8 * (k.toNat : Int) := by
      have o : (8 : Int64).toInt = 8 := by decide
      rw [Int64.toInt_mul, o, kk]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    have up := (i64_range p.cycles).2
    have im : intMul (Int.ofNat 8) (Int.ofNat k.toNat) = 8 * (k.toNat : Int) := rfl
    have ec : (absCore r).cycles = r.cycles.toInt := rfl
    rw [im, ec, intSub_eq, i64_sub _ _ (by rw [m, kc]; omega) (by rw [m, kc]; omega), m]
  exact congrArg (fun c => ({ absCore r with tileword := tw.toNat, cycles := c, state := PpuState.PpuPState.PsTile0 } : PpuState.PpuCore)) cy

theorem whole_tiles_link (p : Core) :
    absCore (Fast.whole_tiles p).1 = PpuFast.whole_tiles (absCore p) ∧
      (Fast.whole_tiles p).2 = PpuFast.whole_tiles_result (absCore p) ∧
      ((Fast.whole_tiles p).2 = false → (Fast.whole_tiles p).1 = p) := by
  have l := run_length_link p
  rw [whole_tiles_eq]
  unfold PpuFast.whole_tiles PpuFast.whole_tiles_result
  dsimp only
  rw [← l]
  have z : (Fast.run_length p == 0) = Nat.beq (Fast.run_length p).toNat 0 := Ratboy.beq32 _ _
  rw [z]
  cases h : Nat.beq (Fast.run_length p).toNat 0
  case true => exact ⟨rfl, rfl, fun _ => rfl⟩
  simp only [Bool.false_eq_true, if_false, Bool.not_false]
  have hk := Nat.ne_of_beq_eq_false h
  have s := run_length_spec p hk
  exact ⟨wt_body_link p _ hk s.2.2.1 s.1 s.2.1, trivial, fun c => Bool.noConfusion c⟩

/-! ## `sprite_load` -/

def h1 (ns : Nat) (q : PpuState.PpuCore) : PpuState.PpuCore := { q with current_sprite := ns }
def h2 (pos : Nat) (q : PpuState.PpuCore) : PpuState.PpuCore :=
  { q with reg1 := PpuRender.oam_at q (pos + 2) }
def h3 (ns pos : Nat) (q : PpuState.PpuCore) : PpuState.PpuCore :=
  { q with sp_attrib := (List.set q.sp_attrib ns (PpuRender.oam_at q (pos + 3))) }
def h6 (q : PpuState.PpuCore) : PpuState.PpuCore :=
  { q with next_sprite := ((q.next_sprite + 1) % 256) }
def h7 (ns : Nat) (q : PpuState.PpuCore) : PpuState.PpuCore :=
  { q with sp_word := (List.set q.sp_word ns
      (PpuRender.tile_word q.reg0 q.reg1 (PpuPalette.at q.sp_attrib ns))) }
def h8 (ns : Nat) (q : PpuState.PpuCore) : PpuState.PpuCore :=
  { q with sp_x := List.set q.sp_x ns q.xpos }
def h9 (q : PpuState.PpuCore) : PpuState.PpuCore :=
  { q with cycles := intSub q.cycles (Int.ofNat 6), state := .PsTile5 }

/-- `sprite_load_do` as the composition of its writes. -/
def sload (p : PpuState.PpuCore) : PpuState.PpuCore :=
  let ns := p.next_sprite
  let q1 := h1 ns p
  let pos := PpuPalette.at q1.sp_oampos ns
  let q3 := h3 ns pos (h2 pos q1)
  let a := PpuRender.sprite_row_addr q3
  h9 (h8 ns (h7 ns (h6 (g1 (a + 1) (g3 a q3)))))

theorem sload_eq (p : PpuState.PpuCore) : PpuFast.sprite_load_do p = sload p := rfl

def n2 (pos : Nat) (q : Core) : Core := { q with reg1 := oam_at q (pos + 2) }
def n3 (ns pos : Nat) (q : Core) : Core :=
  { q with sp_attrib := q.sp_attrib.set! ns (oam_at q (pos + 3)) }
def n6 (q : Core) : Core := { q with next_sprite := q.next_sprite + 1 }
def n7 (ns : Nat) (q : Core) : Core :=
  { q with sp_word := q.sp_word.set! ns (Fast.tile_word q.reg0 q.reg1 (q.sp_attrib.get! ns)) }
def n8 (ns : Nat) (q : Core) : Core := { q with sp_x := q.sp_x.set! ns q.xpos }
def n9 (q : Core) : Core := { q with cycles := q.cycles - 6, state := PState.Tile5 }
def n1 (q : Core) : Core := { q with current_sprite := q.next_sprite }

theorem h1_link (q : Core) : h1 q.next_sprite.toNat (absCore q) = absCore (n1 q) := rfl
theorem h2_link (pos : Nat) (q : Core) : h2 pos (absCore q) = absCore (n2 pos q) := by
  unfold h2 n2; rw [← oam_at_link]; rfl
theorem h3_link (ns pos : Nat) (q : Core) : h3 ns pos (absCore q) = absCore (n3 ns pos q) := by
  have a : ∀ x : ByteArray, absCore { q with sp_attrib := x }
      = { absCore q with sp_attrib := PortLink.bytes x } := fun _ => rfl
  unfold h3 n3
  rw [a (q.sp_attrib.set! ns (oam_at q (pos + 3))), bytes_set!, ← oam_at_link]; rfl
theorem h6_link (q : Core) (h : q.next_sprite.toNat < 255) : h6 (absCore q) = absCore (n6 q) := by
  have s : (q.next_sprite + 1).toNat = (q.next_sprite.toNat + 1) % 256 := UInt8.toNat_add _ _
  unfold h6 n6
  show ({ absCore q with next_sprite := ((q.next_sprite.toNat + 1) % 256) } : PpuState.PpuCore) = _
  rw [← s]; rfl
theorem h7_link (ns : Nat) (q : Core) : h7 ns (absCore q) = absCore (n7 ns q) := by
  have at_ : PpuPalette.at (absCore q).sp_attrib ns = (q.sp_attrib.get! ns).toNat := at_bytes _ _
  have w : (q.sp_word.set! ns (Fast.tile_word q.reg0 q.reg1 (q.sp_attrib.get! ns))).toList.map UInt32.toNat
      = (q.sp_word.toList.map UInt32.toNat).set ns
          (Fast.tile_word q.reg0 q.reg1 (q.sp_attrib.get! ns)).toNat :=
    Ratboy.Ppu.LinkPalette.map_set! UInt32.toNat _ _ _
  have t : (Fast.tile_word q.reg0 q.reg1 (q.sp_attrib.get! ns)).toNat
      = PpuRender.tile_word q.reg0.toNat q.reg1.toNat (q.sp_attrib.get! ns).toNat :=
    tile_word_link _ _ _
  have e : absCore (n7 ns q) = { absCore q with sp_word :=
      (q.sp_word.set! ns (Fast.tile_word q.reg0 q.reg1 (q.sp_attrib.get! ns))).toList.map UInt32.toNat } := rfl
  rw [e, w, t, ← at_]
  rfl

theorem h8_link (ns : Nat) (q : Core) : h8 ns (absCore q) = absCore (n8 ns q) := by
  have a : ∀ x : ByteArray, absCore { q with sp_x := x }
      = { absCore q with sp_x := PortLink.bytes x } := fun _ => rfl
  unfold h8 n8
  rw [a (q.sp_x.set! ns q.xpos), bytes_set!]; rfl
theorem h9_link (q : Core) (h : 5 ≤ q.cycles.toInt) : h9 (absCore q) = absCore (n9 q) := by
  have cy : (q.cycles - 6).toInt = intSub (absCore q).cycles (Int.ofNat 6) := by
    have o : (6 : Int64).toInt = 6 := by decide
    have up := (i64_range q.cycles).2
    have ec : (absCore q).cycles = q.cycles.toInt := rfl
    rw [ec, intSub_eq, i64_sub _ _ (by rw [o]; omega) (by rw [o]; omega), o]
    rfl
  unfold h9 n9
  rw [← cy]; rfl

/-- The model's writes, up to the sprite row's address. -/
def nhead (p : Core) : Core :=
  let ns := p.next_sprite.toNat
  let pos := (p.sp_oampos.get! ns).toNat
  n3 ns pos (n2 pos (n1 p))

def ntail (ns a : Nat) (q : Core) : Core := n9 (n8 ns (n7 ns (n6 (m1 (a + 1) (m3 a q)))))

def sbody (p : Core) : Core :=
  let nx := p.next_sprite.toNat
  let p := { p with current_sprite := p.next_sprite }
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

theorem sprite_load_shape (p : Core) : Fast.sprite_load p =
    if p.win_draw_state &&& WIN_DRAW_START != 0 || p.cycles < 5 || p.xpos ≥ p.endx then (p, false)
    else if p.sp_x.get! p.next_sprite.toNat != p.xpos || !(p.lcdc &&& 0x02 != 0 || p.cgb) then (p, false)
    else if !(p.state == PState.Tile5) && p.current_sprite.toNat != p.next_sprite.toNat then (p, false)
    else (sbody p, true) := by
  cases p; rfl

theorem nhead_keeps (p : Core) :
    (nhead p).cycles = p.cycles ∧ (nhead p).next_sprite = p.next_sprite := by
  unfold nhead n3 n2 n1
  exact ⟨rfl, rfl⟩

theorem n8_cycles (ns a : Nat) (q : Core) :
    (n8 ns (n7 ns (n6 (m1 (a + 1) (m3 a q))))).cycles = q.cycles := by
  unfold n8 n7 n6 m1 m3
  rfl

theorem m3_next (a : Nat) (q : Core) : (m1 (a + 1) (m3 a q)).next_sprite = q.next_sprite := by
  unfold m1 m3
  rfl

theorem sbody_eq (p : Core) :
    sbody p = ntail p.next_sprite.toNat (sprite_row_addr (nhead p)) (nhead p) := by
  cases p; rfl

theorem sbody_link (p : Core) (hc : 5 ≤ p.cycles.toInt) (hn : p.next_sprite.toNat < 255) :
    absCore (sbody p) = PpuFast.sprite_load_do (absCore p) := by
  have ens : (absCore p).next_sprite = p.next_sprite.toNat := rfl
  have so : PpuPalette.at (h1 p.next_sprite.toNat (absCore p)).sp_oampos p.next_sprite.toNat
      = (p.sp_oampos.get! p.next_sprite.toNat).toNat := at_bytes _ _
  rw [sload_eq, sbody_eq]
  unfold sload
  dsimp only
  rw [ens, so, h1_link, h2_link, h3_link]
  have e : n3 p.next_sprite.toNat (p.sp_oampos.get! p.next_sprite.toNat).toNat
      (n2 (p.sp_oampos.get! p.next_sprite.toNat).toNat (n1 p)) = nhead p := rfl
  have k := nhead_keeps p
  rw [e]
  unfold ntail
  generalize nhead p = q at k ⊢
  rw [← sprite_row_addr_link]
  generalize sprite_row_addr q = a
  have k1 : (m1 (a + 1) (m3 a q)).next_sprite.toNat < 255 := by
    rw [m3_next, k.2]; exact hn
  have k2 : 5 ≤ (n8 p.next_sprite.toNat (n7 p.next_sprite.toNat (n6 (m1 (a + 1) (m3 a q))))).cycles.toInt := by
    rw [n8_cycles, k.1]; exact hc
  rw [g3_link, g1_link, h6_link _ k1, h7_link, h8_link, h9_link _ k2]

theorem sprite_load_link (p : Core) (hn : p.next_sprite.toNat < 255) :
    absCore (Fast.sprite_load p).1 = PpuFast.sprite_load (absCore p) ∧
      (Fast.sprite_load p).2 = PpuFast.sprite_load_result (absCore p) ∧
      ((Fast.sprite_load p).2 = false → (Fast.sprite_load p).1 = p) := by
  have e : PpuFast.sprite_load_ok (absCore p) =
      (!(!(Nat.beq (Nat.land p.win_draw_state.toNat 1) 0) || intLtb p.cycles.toInt (Int.ofNat 5)
            || Nat.ble p.endx.toNat p.xpos.toNat)
        && !(!(Nat.beq (PpuPalette.at (absCore p).sp_x p.next_sprite.toNat) p.xpos.toNat)
            || !(!(Nat.beq (Nat.land p.lcdc.toNat 2) 0) || p.cgb))
        && !(!(PpuFast.is_tile5 (absPState p.state))
            && !(Nat.beq p.current_sprite.toNat p.next_sprite.toNat))) := rfl
  have hat : PpuPalette.at (absCore p).sp_x p.next_sprite.toNat
      = (p.sp_x.get! p.next_sprite.toNat).toNat := at_bytes _ _
  have a : (p.win_draw_state &&& WIN_DRAW_START != 0)
      = !(Nat.beq (Nat.land p.win_draw_state.toNat 1) 0) := Ratboy.some8 _ _
  have b : (p.lcdc &&& 0x02 != 0) = !(Nat.beq (Nat.land p.lcdc.toNat 2) 0) := Ratboy.some8 _ _
  have c : decide (p.cycles < 5) = intLtb p.cycles.toInt (Int.ofNat 5) := by
    rw [Ratboy.intLtb_eq]
    apply decide_eq_decide.mpr
    have : (5 : Int64).toInt = 5 := by decide
    rw [Int64.lt_iff_toInt_lt, this]
    rfl
  have d : decide (p.xpos ≥ p.endx) = Nat.ble p.endx.toNat p.xpos.toNat := by
    rw [Ratboy.ble_dec]
    apply decide_eq_decide.mpr
    show p.endx ≤ p.xpos ↔ _
    exact UInt8.le_iff_toNat_le
  have f : (p.sp_x.get! p.next_sprite.toNat != p.xpos)
      = !(Nat.beq (p.sp_x.get! p.next_sprite.toNat).toNat p.xpos.toNat) := by
    rw [← Ratboy.beq8]; rfl
  have g : (p.current_sprite.toNat != p.next_sprite.toNat)
      = !(Nat.beq p.current_sprite.toNat p.next_sprite.toNat) := by
    rw [Ratboy.beq_dec]
    by_cases h : p.current_sprite.toNat = p.next_sprite.toNat
    · rw [decide_eq_true h, h]; exact bne_eq_false_iff_eq.mpr rfl
    · rw [decide_eq_false h]; exact bne_iff_ne.mpr h
  have t : (p.state == PState.Tile5) = PpuFast.is_tile5 (absPState p.state) := by
    cases p.state <;> rfl
  have cyc5 : intLtb p.cycles.toInt (Int.ofNat 5) = false → 5 ≤ p.cycles.toInt := by
    intro h
    rw [Ratboy.intLtb_eq] at h
    have := of_decide_eq_false h
    exact Int.not_lt.mp this
  unfold PpuFast.sprite_load PpuFast.sprite_load_result
  dsimp only
  rw [sprite_load_shape, e, hat, a, b, c, d, f, g, t]
  generalize (!(Nat.beq (Nat.land p.win_draw_state.toNat 1) 0)) = A
  generalize hC : intLtb p.cycles.toInt (Int.ofNat 5) = C
  generalize Nat.ble p.endx.toNat p.xpos.toNat = D
  cases h1 : (A || C || D)
  case true => exact ⟨rfl, rfl, fun _ => rfl⟩
  simp only [Bool.false_eq_true, if_false, Bool.not_false, Bool.true_and]
  have hc : 5 ≤ p.cycles.toInt := by
    apply cyc5
    rw [hC]
    cases C
    · rfl
    · rw [Bool.or_true, Bool.true_or] at h1; exact Bool.noConfusion h1
  generalize (!(Nat.beq (p.sp_x.get! p.next_sprite.toNat).toNat p.xpos.toNat)
      || !(!(Nat.beq (Nat.land p.lcdc.toNat 2) 0) || p.cgb)) = E
  cases E
  case true => exact ⟨rfl, rfl, fun _ => rfl⟩
  simp only [Bool.false_eq_true, if_false, Bool.not_false, Bool.true_and]
  generalize (!(PpuFast.is_tile5 (absPState p.state))
      && !(Nat.beq p.current_sprite.toNat p.next_sprite.toNat)) = F
  cases F
  case true => exact ⟨rfl, rfl, fun _ => rfl⟩
  exact ⟨sbody_link p hc hn, rfl, fun h => Bool.noConfusion h⟩

/-! ## `tile_steps` -/

def te (p : Core) (s : UInt32) : UInt32 :=
  if s == 0 then (if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8)
  else p.endx.toUInt32

def tn (p : Core) (s : UInt32) : UInt32 :=
  if (te p s - p.xpos.toUInt32).toUInt64 < p.cycles.toUInt64 + 1 then te p s - p.xpos.toUInt32
  else (p.cycles.toUInt64 + 1).toUInt32

def tfetch (p : Core) (s e x last : UInt32) : Core :=
  let p :=
    if s == 0 then
      let p := { p with tileword := p.ntileword, attrib := p.nattrib, endx := e.toUInt8 }
      let a := Fast.map_addr p x
      let p := { p with reg1 := vram_at p a }
      { p with nattrib := vram_at p (a + 0x2000) }
    else p
  let p := if s ≤ 2 && last ≥ 2 then { p with reg0 := tile_byte p false } else p
  if s ≤ 4 && last ≥ 4 then
    let r1 := tile_byte p true
    { p with ntileword := Fast.tile_word p.reg0 r1 p.nattrib }
  else p

def tfin (p : Core) (s n pixels e : UInt32) : Core × Bool :=
  if n == pixels && e ≥ XPOS_END then
    (xpos_end { p with cycles := p.cycles - (n.toUInt64.toInt64 - 1) }, true)
  else if n == pixels then
    ({ p with cycles := p.cycles - n.toUInt64.toInt64, state := PState.Tile0 }, true)
  else
    let k := if s + n ≤ 5 then s + n else 5
    let st : PState :=
      match k.toNat with
      | 1 => .Tile1
      | 2 => .Tile2
      | 3 => .Tile3
      | 4 => .Tile4
      | _ => .Tile5
    ({ p with cycles := p.cycles - n.toUInt64.toInt64, state := st }, true)

theorem tile_steps_shape (p : Core) (s : UInt32) : Fast.tile_steps p s =
    if p.win_draw_state &&& WIN_DRAW_START != 0 || p.cycles < 0 then (p, false)
    else if p.xpos.toUInt32 ≥ XPOS_END then (p, false)
    else if te p s ≤ p.xpos.toUInt32 then (p, false)
    else if (p.sp_x.get! p.next_sprite.toNat).toUInt32 < p.xpos.toUInt32 + tn p s then (p, false)
    else if (p.we_master || (p.wy2 == p.ly && p.lcdc &&& 0x20 != 0)) && p.wx.toUInt32 < 167
        && p.wx.toUInt32 ≥ p.xpos.toUInt32 && p.wx.toUInt32 < p.xpos.toUInt32 + tn p s then (p, false)
    else tfin (skip_pixels (tfetch p s (te p s) p.xpos.toUInt32 (s + tn p s - 1)) (tn p s)) s (tn p s)
        (te p s - p.xpos.toUInt32) (te p s) := by
  cases p; rfl

theorem skip_loop_shape (x0 : Int32) (n : UInt32) : ∀ (fuel : Nat) (i mx : Int32) (p : Core),
    ∃ w, skip_loop x0 n fuel i mx p = { p with sp_word := w }
  | 0, _, _, p => ⟨p.sp_word, rfl⟩
  | f + 1, i, mx, p => by
    rw [skip_loop]
    split
    · dsimp only
      generalize (if ((p.sp_x.get! i.toInt.toNat).toNat.toInt32 < mx) then
        (p.sp_x.get! i.toInt.toNat).toNat.toInt32 else mx) = m
      split
      · exact ⟨p.sp_word, rfl⟩
      · have ih := fun v => skip_loop_shape x0 n f (i - 1) m { p with sp_word := v }
        obtain ⟨w, h⟩ := ih _
        exact ⟨w, h⟩
    · exact ⟨p.sp_word, rfl⟩

theorem skip_shape (p : Core) (n : UInt32) : ∃ w x t,
    skip_pixels p n = { p with sp_word := w, xpos := x, tileword := t } := by
  unfold skip_pixels
  dsimp only
  obtain ⟨w, h⟩ := skip_loop_shape p.xpos.toNat.toInt32 n (p.next_sprite.toNat + 1)
    (p.next_sprite.toNat.toInt32 - 1) 1000 p
  rw [h]
  exact ⟨w, _, _, rfl⟩

theorem tfetch_keeps (p : Core) (s e x last : UInt32) :
    (tfetch p s e x last).xpos = p.xpos ∧ (tfetch p s e x last).cycles = p.cycles ∧
      (tfetch p s e x last).ly = p.ly ∧ (tfetch p s e x last).ly_time = p.ly_time ∧
      (tfetch p s e x last).ds = p.ds ∧ (tfetch p s e x last).cgb = p.cgb ∧
      (tfetch p s e x last).now = p.now := by
  unfold tfetch
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/- The specification's three writes of `steps_fetch`. -/
def s1 (p : PpuState.PpuCore) (s e x : Nat) : PpuState.PpuCore :=
  match Nat.beq s 0 with
  | true =>
    let a0 := { p with tileword := p.ntileword, attrib := p.nattrib, endx := (e % 256) }
    let a := PpuFast.map_addr a0 x
    let a1 := { a0 with reg1 := PpuRender.vram_at a0 a }
    { a1 with nattrib := PpuRender.vram_at a1 (a + 8192) }
  | false => p

def s2 (q : PpuState.PpuCore) (s last : Nat) : PpuState.PpuCore :=
  match Nat.ble s 2 && Nat.ble 2 last with
  | true => { q with reg0 := PpuRender.tile_byte q false }
  | false => q

def s3 (q : PpuState.PpuCore) (s last : Nat) : PpuState.PpuCore :=
  match Nat.ble s 4 && Nat.ble 4 last with
  | true => { q with ntileword := (PpuRender.tile_word q.reg0 (PpuRender.tile_byte q true) q.nattrib) }
  | false => q

theorem steps_fetch_eq (p : PpuState.PpuCore) (s e x last : Nat) :
    PpuFast.steps_fetch p s e x last = s3 (s2 (s1 p s e x) s last) s last := rfl

def m0 (e : UInt32) (q : Core) : Core :=
  { q with tileword := q.ntileword, attrib := q.nattrib, endx := e.toUInt8 }
def g0 (e : Nat) (q : PpuState.PpuCore) : PpuState.PpuCore :=
  { q with tileword := q.ntileword, attrib := q.nattrib, endx := (e % 256) }
def lo (q : Core) : Core := { q with reg0 := tile_byte q false }
def hi (q : Core) : Core := { q with ntileword := Fast.tile_word q.reg0 (tile_byte q true) q.nattrib }

theorem g0_link (e : UInt32) (q : Core) : g0 e.toNat (absCore q) = absCore (m0 e q) := by
  unfold g0 m0
  rw [← UInt32.toNat_toUInt8]; rfl

theorem lo_link (q : Core) :
    ({ absCore q with reg0 := PpuRender.tile_byte (absCore q) false } : PpuState.PpuCore)
      = absCore (lo q) := by
  unfold lo; rw [← tile_byte_link]; rfl

theorem hi_link (q : Core) :
    ({ absCore q with ntileword := (PpuRender.tile_word (absCore q).reg0
        (PpuRender.tile_byte (absCore q) true) (absCore q).nattrib) } : PpuState.PpuCore)
      = absCore (hi q) := by
  have t : (Fast.tile_word q.reg0 (tile_byte q true) q.nattrib).toNat
      = PpuRender.tile_word q.reg0.toNat (tile_byte q true).toNat q.nattrib.toNat :=
    tile_word_link _ _ _
  have e : absCore (hi q) = { absCore q with ntileword :=
      (Fast.tile_word q.reg0 (tile_byte q true) q.nattrib).toNat } := rfl
  rw [e, t, tile_byte_link]; rfl

theorem tfetch_link (p : Core) (s e x last : UInt32) :
    absCore (tfetch p s e x last)
      = PpuFast.steps_fetch (absCore p) s.toNat e.toNat x.toNat last.toNat := by
  have z : (s == 0) = Nat.beq s.toNat 0 := Ratboy.beq32 _ _
  have l1 : (s ≤ 2 && last ≥ 2) = (Nat.ble s.toNat 2 && Nat.ble 2 last.toNat) := by
    rw [Ratboy.ble_dec, Ratboy.ble_dec]
    have a : (s ≤ 2) = (s.toNat ≤ 2) := by rw [u32_le]; rfl
    have b : (last ≥ 2) = (2 ≤ last.toNat) := by
      show ((2 : UInt32) ≤ last) = _
      rw [u32_le]; rfl
    simp only [a, b]
  have l2 : (s ≤ 4 && last ≥ 4) = (Nat.ble s.toNat 4 && Nat.ble 4 last.toNat) := by
    rw [Ratboy.ble_dec, Ratboy.ble_dec]
    have a : (s ≤ 4) = (s.toNat ≤ 4) := by rw [u32_le]; rfl
    have b : (last ≥ 4) = (4 ≤ last.toNat) := by
      show ((4 : UInt32) ≤ last) = _
      rw [u32_le]; rfl
    simp only [a, b]
  have m : tfetch p s e x last
      = (let q1 := if s == 0 then m2 (Fast.map_addr (m0 e p) x) (m1 (Fast.map_addr (m0 e p) x) (m0 e p)) else p
         let q2 := if s ≤ 2 && last ≥ 2 then lo q1 else q1
         if s ≤ 4 && last ≥ 4 then hi q2 else q2) := by
    cases p; rfl
  have h1 : ∀ q : Core, absCore (if s == 0 then m2 (Fast.map_addr (m0 e q) x) (m1 (Fast.map_addr (m0 e q) x) (m0 e q)) else q)
      = s1 (absCore q) s.toNat e.toNat x.toNat := by
    intro q
    unfold s1
    rw [z]
    cases Nat.beq s.toNat 0
    · rfl
    simp only [if_true]
    show _ = g2 (PpuFast.map_addr (g0 e.toNat (absCore q)) x.toNat)
      (g1 (PpuFast.map_addr (g0 e.toNat (absCore q)) x.toNat) (g0 e.toNat (absCore q)))
    rw [g0_link, ← map_addr_link, g1_link, g2_link]
  have h2 : ∀ q : Core, absCore (if s ≤ 2 && last ≥ 2 then lo q else q)
      = s2 (absCore q) s.toNat last.toNat := by
    intro q
    unfold s2
    rw [l1]
    cases (Nat.ble s.toNat 2 && Nat.ble 2 last.toNat)
    · rfl
    simp only [if_true]
    exact (lo_link q).symm
  have h3 : ∀ q : Core, absCore (if s ≤ 4 && last ≥ 4 then hi q else q)
      = s3 (absCore q) s.toNat last.toNat := by
    intro q
    unfold s3
    rw [l2]
    cases (Nat.ble s.toNat 4 && Nat.ble 4 last.toNat)
    · rfl
    simp only [if_true]
    exact (hi_link q).symm
  rw [m, steps_fetch_eq, ← h1, ← h2, ← h3]

def tstate (k : Nat) : PState :=
  match k with
  | 1 => .Tile1
  | 2 => .Tile2
  | 3 => .Tile3
  | 4 => .Tile4
  | _ => .Tile5

theorem tstate_link : ∀ k, k ≠ 0 → absPState (tstate k) = PpuFast.steps_state k
  | 0, h => absurd rfl h
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | _ + 5, _ => rfl

theorem tfin_link (q : Core) (s n pixels e : UInt32) (b : Base q) (hs : s.toNat ≤ 5)
    (hn0 : 0 < n.toNat) (hnc : (n.toNat : Int) ≤ q.cycles.toInt + 1) (hn : n.toNat ≤ 256) :
    absCore (tfin q s n pixels e).1
        = PpuFast.steps_finish (absCore q) s.toNat n.toNat pixels.toNat e.toNat ∧
      (tfin q s n pixels e).2 = true := by
  have up := (i64_range q.cycles).2
  have c0 := b.c
  have nn : (n.toUInt64.toInt64).toInt = (n.toNat : Int) := by
    have : n.toUInt64 = n.toNat.toUInt64 := Ratboy.Ppu.CatchUp.u32_u64 n
    rw [this, i64_nat _ (by omega)]
  have m1 : (n.toUInt64.toInt64 - 1).toInt = (n.toNat : Int) - 1 := by
    have o : (1 : Int64).toInt = 1 := by decide
    rw [i64_sub _ _ (by omega) (by omega), o, nn]
  have c1 : (q.cycles - (n.toUInt64.toInt64 - 1)).toInt = q.cycles.toInt - ((n.toNat : Int) - 1) := by
    rw [i64_sub _ _ (by rw [m1]; omega) (by rw [m1]; omega), m1]
  have cn : (q.cycles - n.toUInt64.toInt64).toInt = q.cycles.toInt - (n.toNat : Int) := by
    rw [i64_sub _ _ (by rw [nn]; omega) (by rw [nn]; omega), nn]
  have z : (n == pixels) = Nat.beq n.toNat pixels.toNat := Ratboy.beq32 _ _
  have g : decide (e ≥ XPOS_END) = Nat.ble 168 e.toNat := by
    rw [Ratboy.ble_dec]
    apply decide_eq_decide.mpr
    show XPOS_END ≤ e ↔ _
    rw [u32_le]; rfl
  unfold tfin PpuFast.steps_finish
  dsimp only
  rw [z, g]
  cases h : (Nat.beq n.toNat pixels.toNat && Nat.ble 168 e.toNat)
  case true =>
    refine ⟨?_, rfl⟩
    simp only [if_true]
    have b' : Base { q with cycles := q.cycles - (n.toUInt64.toInt64 - 1) } :=
      ⟨by show 0 ≤ (q.cycles - (n.toUInt64.toInt64 - 1)).toInt
          rw [c1]; omega, b.ly, b.m2⟩
    have r : absCore { q with cycles := q.cycles - (n.toUInt64.toInt64 - 1) }
        = { absCore q with cycles := (intSub (absCore q).cycles (intSub (Int.ofNat n.toNat) (Int.ofNat 1))) } := by
      have ec : (absCore q).cycles = q.cycles.toInt := rfl
      rw [ec, intSub_eq, intSub_eq]
      show _ = { absCore q with cycles := q.cycles.toInt - ((n.toNat : Int) - 1) }
      rw [← c1]; rfl
    exact (xpos_end_base _ b').trans (congrArg PpuRender.xpos_end r)
  simp only [Bool.false_eq_true, if_false]
  have r : ∀ st, absCore { q with cycles := q.cycles - n.toUInt64.toInt64, state := st }
      = { absCore q with cycles := (intSub (absCore q).cycles (Int.ofNat n.toNat)), state := (absPState st) } := by
    intro st
    have ec : (absCore q).cycles = q.cycles.toInt := rfl
    rw [ec, intSub_eq]
    show _ = { absCore q with cycles := q.cycles.toInt - (n.toNat : Int), state := absPState st }
    rw [← cn]; rfl
  cases Nat.beq n.toNat pixels.toNat
  case true => exact ⟨r _, rfl⟩
  simp only [Bool.false_eq_true, if_false]
  refine ⟨?_, trivial⟩
  have sn : (s + n).toNat = s.toNat + n.toNat := by rw [UInt32.toNat_add]; omega
  have k : (if s + n ≤ 5 then s + n else 5).toNat
      = (match Nat.blt (s.toNat + n.toNat) 5 with | true => s.toNat + n.toNat | false => 5) := by
    have c : (s + n ≤ 5) = (s.toNat + n.toNat ≤ 5) := by rw [u32_le, sn]; rfl
    rw [Ratboy.blt_dec]
    simp only [c]
    by_cases h5 : s.toNat + n.toNat < 5
    · rw [if_pos (by omega), decide_eq_true h5, sn]
    · rw [decide_eq_false h5]
      by_cases h6 : s.toNat + n.toNat ≤ 5
      · rw [if_pos h6, sn]; show _ = 5; omega
      · rw [if_neg h6]; rfl
  have k0 : (if s + n ≤ 5 then s + n else 5).toNat ≠ 0 := by
    rw [k, Ratboy.blt_dec]
    by_cases h5 : s.toNat + n.toNat < 5
    · rw [decide_eq_true h5]; show s.toNat + n.toNat ≠ 0; omega
    · rw [decide_eq_false h5]; show (5 : Nat) ≠ 0; omega
  exact (r (tstate (if s + n ≤ 5 then s + n else 5).toNat)).trans
    (congrArg (fun st => ({ absCore q with cycles := (intSub (absCore q).cycles (Int.ofNat n.toNat)), state := st } : PpuState.PpuCore))
      ((tstate_link _ k0).trans (congrArg PpuFast.steps_state k)))

theorem tile_steps_link (p : Core) (s : UInt32) (b : Base p) (hs : s.toNat ≤ 5) :
    absCore (Fast.tile_steps p s).1 = PpuFast.tile_steps (absCore p) s.toNat ∧
      (Fast.tile_steps p s).2 = PpuFast.tile_steps_result (absCore p) s.toNat ∧
      ((Fast.tile_steps p s).2 = false → (Fast.tile_steps p s).1 = p) := by
  have hx := p.xpos.toNat_lt
  have he' := p.endx.toNat_lt
  have hw := p.wx.toNat_lt
  have c0 := b.c
  have up := (i64_range p.cycles).2
  have exx : p.xpos.toUInt32.toNat = p.xpos.toNat := UInt8.toNat_toUInt32 _
  have ee : (te p s).toNat = PpuFast.steps_e (absCore p) s.toNat ∧ (te p s).toNat < 256 := by
    have z : (s == 0) = Nat.beq s.toNat 0 := Ratboy.beq32 _ _
    have d : PpuFast.steps_e (absCore p) s.toNat = (match Nat.beq s.toNat 0 with
        | true => PpuRender.end_of_tile_x p.xpos.toNat | false => p.endx.toNat) := rfl
    rw [d]
    unfold te
    rw [z]
    cases Nat.beq s.toNat 0
    · simp only [Bool.false_eq_true, if_false, UInt8.toNat_toUInt32]
      exact ⟨trivial, he'⟩
    · simp only [if_true]
      have l := end_of_tile_x_link p.xpos
      have small : (if XPOS_END ≤ p.xpos.toUInt32 + 8 then XPOS_END else p.xpos.toUInt32 + 8).toNat
          < 256 := by
        have s8 : (p.xpos.toUInt32 + 8).toNat = p.xpos.toNat + 8 := by
          rw [UInt32.toNat_add, exx, show (8 : UInt32).toNat = 8 from rfl]; omega
        split
        · decide
        · rename_i h
          rw [u32_le, s8, show XPOS_END.toNat = 168 from rfl] at h
          omega
      rw [UInt32.toNat_toUInt8, Nat.mod_eq_of_lt small] at l
      exact ⟨l, small⟩
  have room : (p.cycles.toUInt64 + 1).toNat = p.cycles.toInt.toNat + 1 := room_toNat _ c0
  have spec_room : intModulo (absCore p).cycles 18446744073709551616 = p.cycles.toInt.toNat := by
    have : (absCore p).cycles = Int.ofNat p.cycles.toInt.toNat := by
      show p.cycles.toInt = ((p.cycles.toInt.toNat : Nat) : Int); omega
    rw [this]
    show p.cycles.toInt.toNat % 18446744073709551616 = _
    omega
  -- when the tile has pixels left
  have en : p.xpos.toNat < (te p s).toNat →
      (tn p s).toNat = PpuFast.steps_n (absCore p) s.toNat ∧ 0 < (tn p s).toNat ∧
        (tn p s).toNat ≤ (te p s).toNat - p.xpos.toNat ∧
        ((tn p s).toNat : Int) ≤ p.cycles.toInt + 1 := by
    intro lt
    have pix : (te p s - p.xpos.toUInt32).toNat = (te p s).toNat - p.xpos.toNat := by
      rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, exx]; omega), exx]
    have d : PpuFast.steps_n (absCore p) s.toNat =
        (match Nat.blt (PpuFast.steps_e (absCore p) s.toNat - p.xpos.toNat)
            (intModulo (absCore p).cycles 18446744073709551616 + 1) with
         | true => PpuFast.steps_e (absCore p) s.toNat - p.xpos.toNat
         | false => (intModulo (absCore p).cycles 18446744073709551616 + 1) % 4294967296) := rfl
    have v : (tn p s).toNat = (if (te p s).toNat - p.xpos.toNat < p.cycles.toInt.toNat + 1
        then (te p s).toNat - p.xpos.toNat else (p.cycles.toInt.toNat + 1) % 4294967296) := by
      unfold tn
      have c : ((te p s - p.xpos.toUInt32).toUInt64 < p.cycles.toUInt64 + 1)
          = ((te p s).toNat - p.xpos.toNat < p.cycles.toInt.toNat + 1) := by
        rw [UInt64.lt_iff_toNat_lt, UInt32.toNat_toUInt64, pix, room]
      simp only [c]
      split
      · exact pix
      · rw [UInt64.toNat_toUInt32, room]
    have small := ee.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [d, spec_room, ← ee.1, v, Ratboy.blt_dec]
      by_cases h : (te p s).toNat - p.xpos.toNat < p.cycles.toInt.toNat + 1
      · rw [if_pos h, decide_eq_true h]
      · rw [if_neg h, decide_eq_false h]
    · rw [v]; split <;> omega
    · rw [v]; split <;> omega
    · rw [v]; split <;> omega
  have e : PpuFast.tile_steps_ok (absCore p) s.toNat =
      (!(!(Nat.beq (Nat.land p.win_draw_state.toNat 1) 0) || intLtb p.cycles.toInt (Int.ofNat 0))
        && !(Nat.ble 168 p.xpos.toNat)
        && !(Nat.ble (PpuFast.steps_e (absCore p) s.toNat) p.xpos.toNat)
        && !(Nat.blt (PpuPalette.at (absCore p).sp_x p.next_sprite.toNat)
              (p.xpos.toNat + PpuFast.steps_n (absCore p) s.toNat))
        && !(PpuFast.wy_hit (absCore p) && Nat.blt p.wx.toNat 167 && Nat.ble p.xpos.toNat p.wx.toNat
              && Nat.blt p.wx.toNat (p.xpos.toNat + PpuFast.steps_n (absCore p) s.toNat))) := rfl
  have hat : PpuPalette.at (absCore p).sp_x p.next_sprite.toNat
      = (p.sp_x.get! p.next_sprite.toNat).toNat := at_bytes _ _
  have whit : PpuFast.wy_hit (absCore p) = (p.we_master || (p.wy2 == p.ly && p.lcdc &&& 0x20 != 0)) := by
    show (p.we_master || (Nat.beq p.wy2.toNat p.ly.toNat && !(Nat.beq (Nat.land p.lcdc.toNat 32) 0))) = _
    have a : (p.wy2 == p.ly) = Nat.beq p.wy2.toNat p.ly.toNat := Ratboy.beq8 _ _
    have b : (p.lcdc &&& 0x20 != 0) = !(Nat.beq (Nat.land p.lcdc.toNat 32) 0) := Ratboy.some8 _ _
    rw [a, b]
  have a : (p.win_draw_state &&& WIN_DRAW_START != 0)
      = !(Nat.beq (Nat.land p.win_draw_state.toNat 1) 0) := Ratboy.some8 _ _
  have c : decide (p.cycles < 0) = intLtb p.cycles.toInt (Int.ofNat 0) := by
    rw [Ratboy.intLtb_eq]
    apply decide_eq_decide.mpr
    have : (0 : Int64).toInt = 0 := by decide
    rw [Int64.lt_iff_toInt_lt, this]
    rfl
  have c' : intLtb p.cycles.toInt (Int.ofNat 0) = false := by
    rw [Ratboy.intLtb_eq]
    exact decide_eq_false (by show ¬ p.cycles.toInt < 0; omega)
  have x1 : (p.xpos.toUInt32 ≥ XPOS_END) = (168 ≤ p.xpos.toNat) := by
    show (XPOS_END ≤ p.xpos.toUInt32) = _
    rw [u32_le, exx]; rfl
  have x2 : (te p s ≤ p.xpos.toUInt32) = ((te p s).toNat ≤ p.xpos.toNat) := by rw [u32_le, exx]
  unfold PpuFast.tile_steps PpuFast.tile_steps_result
  dsimp only
  rw [tile_steps_shape, e, hat, whit, a, c, c']
  generalize (!(Nat.beq (Nat.land p.win_draw_state.toNat 1) 0)) = A
  cases A
  rotate_left
  · exact ⟨rfl, rfl, fun _ => rfl⟩
  simp only [Bool.or_false, Bool.false_eq_true, if_false, Bool.not_false, Bool.true_and]
  rw [← ee.1, Ratboy.ble_dec, Ratboy.ble_dec]
  simp only [x1, x2]
  by_cases h1 : 168 ≤ p.xpos.toNat
  · simp only [h1, decide_true, Bool.not_true, Bool.false_and, if_true]
    exact ⟨trivial, trivial, fun _ => trivial⟩
  simp only [h1, decide_false, if_false, Bool.not_false, Bool.true_and]
  by_cases h2 : (te p s).toNat ≤ p.xpos.toNat
  · simp only [h2, decide_true, Bool.not_true, Bool.false_and, if_true]
    exact ⟨trivial, trivial, fun _ => trivial⟩
  simp only [h2, decide_false, if_false, Bool.not_false, Bool.true_and]
  have n := en (by omega)
  have small := ee.2
  have xn : (p.xpos.toUInt32 + tn p s).toNat = p.xpos.toNat + (tn p s).toNat := by
    rw [UInt32.toNat_add, exx]; omega
  have x3 : ((p.sp_x.get! p.next_sprite.toNat).toUInt32 < p.xpos.toUInt32 + tn p s)
      = ((p.sp_x.get! p.next_sprite.toNat).toNat < p.xpos.toNat + (tn p s).toNat) := by
    rw [u32_lt, xn, UInt8.toNat_toUInt32]
  have x4 : (p.wx.toUInt32 < 167) = (p.wx.toNat < 167) := by
    rw [u32_lt, UInt8.toNat_toUInt32]; rfl
  have x5 : (p.wx.toUInt32 ≥ p.xpos.toUInt32) = (p.xpos.toNat ≤ p.wx.toNat) := by
    show (p.xpos.toUInt32 ≤ p.wx.toUInt32) = _
    rw [u32_le, exx, UInt8.toNat_toUInt32]
  have x6 : (p.wx.toUInt32 < p.xpos.toUInt32 + tn p s) = (p.wx.toNat < p.xpos.toNat + (tn p s).toNat) := by
    rw [u32_lt, xn, UInt8.toNat_toUInt32]
  rw [← n.1, Ratboy.blt_dec, Ratboy.blt_dec, Ratboy.ble_dec, Ratboy.blt_dec]
  simp only [x3, x4, x5, x6]
  by_cases h3 : (p.sp_x.get! p.next_sprite.toNat).toNat < p.xpos.toNat + (tn p s).toNat
  · simp only [h3, decide_true, Bool.not_true, Bool.false_and, if_true]
    exact ⟨trivial, trivial, fun _ => trivial⟩
  simp only [h3, decide_false, if_false, Bool.not_false, Bool.true_and]
  generalize ((p.we_master || (p.wy2 == p.ly && p.lcdc &&& 0x20 != 0)) && decide (p.wx.toNat < 167)
    && decide (p.xpos.toNat ≤ p.wx.toNat) && decide (p.wx.toNat < p.xpos.toNat + (tn p s).toNat)) = W
  cases W
  rotate_left
  · exact ⟨rfl, rfl, fun _ => rfl⟩
  simp only [Bool.false_eq_true, if_false, Bool.not_false]
  have pix : (te p s - p.xpos.toUInt32).toNat = (te p s).toNat - p.xpos.toNat := by
    rw [UInt32.toNat_sub_of_le _ _ (by rw [UInt32.le_iff_toNat_le, exx]; omega), exx]
  have last : (s + tn p s - 1).toNat = s.toNat + (tn p s).toNat - 1 := by
    have s1' : (s + tn p s).toNat = s.toNat + (tn p s).toNat := by
      rw [UInt32.toNat_add]; omega
    rw [UInt32.toNat_sub_of_le _ _ (by
      rw [UInt32.le_iff_toNat_le, s1', show (1 : UInt32).toNat = 1 from rfl]; omega), s1']
    rfl
  have d : PpuFast.tile_steps_do (absCore p) s.toNat =
      PpuFast.steps_finish (PpuRender.skip_pixels (PpuFast.steps_fetch (absCore p) s.toNat
          (PpuFast.steps_e (absCore p) s.toNat) p.xpos.toNat
          (s.toNat + PpuFast.steps_n (absCore p) s.toNat - 1)) (PpuFast.steps_n (absCore p) s.toNat))
        s.toNat (PpuFast.steps_n (absCore p) s.toNat)
        (PpuFast.steps_e (absCore p) s.toNat - p.xpos.toNat) (PpuFast.steps_e (absCore p) s.toNat) := rfl
  have fl := tfetch_link p s (te p s) p.xpos.toUInt32 (s + tn p s - 1)
  rw [exx, last] at fl
  have k := tfetch_keeps p s (te p s) p.xpos.toUInt32 (s + tn p s - 1)
  rw [d, ← ee.1, ← n.1, ← fl, ← pix]
  generalize tfetch p s (te p s) p.xpos.toUInt32 (s + tn p s - 1) = q at k ⊢
  obtain ⟨kx, kc, kly, klt, kds, kcgb, know⟩ := k
  have nm : (tn p s).toNat % 256 ≤ (tn p s).toNat := Nat.mod_le _ _
  have sk := skip_pixels_link q (tn p s) (by omega) (by rw [kx]; omega)
  rw [← sk]
  obtain ⟨w, x, t, sh⟩ := skip_shape q (tn p s)
  rw [sh]
  have b' : Base { q with sp_word := w, xpos := x, tileword := t } :=
    b.of_glob_except ⟨kly, klt, kds, kcgb, know, kc⟩
  have f := tfin_link { q with sp_word := w, xpos := x, tileword := t } s (tn p s)
    (te p s - p.xpos.toUInt32) (te p s) b' hs n.2.1
    (show ((tn p s).toNat : Int) ≤ q.cycles.toInt + 1 by rw [kc]; exact n.2.2.2) (by omega)
  refine ⟨f.1, f.2, fun c => ?_⟩
  rw [f.2] at c
  exact Bool.noConfusion c

/-! ## `tile_state` -/

theorem tile_state_tile_link (p : Core) (s : UInt32) (b : Base p) (hs : s.toNat ≤ 5)
    (hn : p.next_sprite.toNat < 255) :
    let sl := if s == 5 then Fast.sprite_load p else (p, false)
    let r := if sl.2 then sl else
      (let wt := if s == 0 && p.win_draw_state &&& WIN_DRAW_START == 0 then Fast.whole_tiles p
        else (p, false)
       if wt.2 then wt else Fast.tile_steps p s)
    absCore r.1 = PpuFast.tile_state_tile (absCore p) s.toNat ∧
      r.2 = PpuFast.tile_state_tile_result (absCore p) s.toNat ∧ (r.2 = false → r.1 = p) := by
  intro sl r
  have l1 := sprite_load_link p hn
  have l2 := whole_tiles_link p
  have l3 := tile_steps_link p s b hs
  have e5 : (s == 5) = Nat.beq s.toNat 5 := Ratboy.beq32 _ _
  have e0 : (s == 0) = Nat.beq s.toNat 0 := Ratboy.beq32 _ _
  have wd : (p.win_draw_state &&& WIN_DRAW_START == 0)
      = Nat.beq (Nat.land (absCore p).win_draw_state 1) 0 := Ratboy.zero8 _ _
  have hsl : sl = if Nat.beq s.toNat 5 then Fast.sprite_load p else (p, false) := by
    show ite _ _ _ = _
    rw [e5]
  have hr : r = if sl.2 then sl else
      (if (if Nat.beq s.toNat 0 && Nat.beq (Nat.land (absCore p).win_draw_state 1) 0
              then Fast.whole_tiles p else (p, false)).2
       then (if Nat.beq s.toNat 0 && Nat.beq (Nat.land (absCore p).win_draw_state 1) 0
              then Fast.whole_tiles p else (p, false))
       else Fast.tile_steps p s) := by
    show ite _ _ (ite _ _ _) = _
    rw [e0, wd]
  unfold PpuFast.tile_state_tile PpuFast.tile_state_tile_result
  dsimp only
  rw [hr, hsl]
  generalize Nat.beq (Nat.land (absCore p).win_draw_state 1) 0 = W
  generalize Nat.beq s.toNat 5 = A
  generalize Nat.beq s.toNat 0 = Z
  rw [← l1.2.1, ← l2.2.1, ← l3.2.1]
  -- the last two tries
  have rest :
      let r2 := (if (if (Z && W) = true then Fast.whole_tiles p else (p, false)).2 = true
        then (if (Z && W) = true then Fast.whole_tiles p else (p, false)) else Fast.tile_steps p s)
      absCore r2.1 = (match Z && W && (Fast.whole_tiles p).2 with
          | true => PpuFast.whole_tiles (absCore p)
          | false => PpuFast.tile_steps (absCore p) s.toNat) ∧
        r2.2 = (Z && W && (Fast.whole_tiles p).2 || (Fast.tile_steps p s).2) ∧
        (r2.2 = false → r2.1 = p) := by
    cases hz : (Z && W)
    · simp only [Bool.false_eq_true, if_false, Bool.false_and, Bool.false_or]
      exact ⟨l3.1, trivial, l3.2.2⟩
    · simp only [if_true, Bool.true_and]
      cases hw : (Fast.whole_tiles p).2
      · simp only [Bool.false_eq_true, if_false, Bool.false_or]
        exact ⟨l3.1, trivial, l3.2.2⟩
      · simp only [if_true, Bool.true_or]
        exact ⟨l2.1, hw, fun c => by rw [hw] at c; exact Bool.noConfusion c⟩
  dsimp only at rest
  cases A
  · simp only [Bool.false_eq_true, if_false, Bool.false_and, Bool.false_or]
    exact rest
  · simp only [if_true, Bool.true_and]
    cases hv : (Fast.sprite_load p).2
    · simp only [Bool.false_eq_true, if_false, Bool.false_or]
      exact rest
    · simp only [if_true, Bool.true_or]
      exact ⟨l1.1, hv, fun c => by rw [hv] at c; exact Bool.noConfusion c⟩

theorem tile_state_link (p : Core) (b : Base p) (hn : p.next_sprite.toNat < 255) :
    absCore (Fast.tile_state p).1 = PpuFast.tile_state (absCore p) ∧
      (Fast.tile_state p).2 = PpuFast.tile_state_result (absCore p) ∧
      ((Fast.tile_state p).2 = false → (Fast.tile_state p).1 = p) := by
  have e : (absCore p).state = absPState p.state := rfl
  unfold PpuFast.tile_state PpuFast.tile_state_result
  dsimp only
  rw [e]
  unfold Fast.tile_state
  cases h : p.state
  case Tile0 => exact tile_state_tile_link p 0 b (by decide) hn
  case Tile1 => exact tile_state_tile_link p 1 b (by decide) hn
  case Tile2 => exact tile_state_tile_link p 2 b (by decide) hn
  case Tile3 => exact tile_state_tile_link p 3 b (by decide) hn
  case Tile4 => exact tile_state_tile_link p 4 b (by decide) hn
  case Tile5 => exact tile_state_tile_link p 5 b (by decide) hn
  case Load0 => exact sprite_load_link p hn
  all_goals exact ⟨rfl, rfl, fun _ => rfl⟩

end Ratboy.Ppu.LinkFast
