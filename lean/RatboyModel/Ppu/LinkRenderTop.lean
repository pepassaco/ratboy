/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.LinkFast
import RatboyModel.Ppu.LinkCore
/-! The formal link of `dispatch`, `run`, `update` and `set_lcdc` of `crates/ppu/src/render.rt`
(`specs/PpuRenderRun.antt`).

`dispatch` needs `Ok`: a budget that is not negative, the line's times in range and counters far
from wrapping. `run` and `update` need `Ok` at every state the loop reaches (`RunOk`): these
links do not prove that `Ok` is kept. -/

namespace Ratboy.Ppu.LinkRenderTop

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Render
open RatboyModel.Spec
open RatboyModel.Prelude
open Ratboy.Ppu.LinkRender
open Ratboy.Ppu.LinkRenderLoops
open Ratboy.Ppu.LinkRenderStates
open Ratboy.Ppu.LinkRenderRun
open Ratboy.Ppu.LinkCore (bit_ne bit_eq u8_beq sub64_link w64_add shl_ds_link reset_link)
open Ratboy.Ppu.LinkLcd (nblt nble nbeq intAdd_eq intSub_eq)

theorem dispatch_link (p : Core) (h : Ok p) :
    absCore (Render.dispatch p) = PpuRenderRun.dispatch (absCore p) := by
  have ds := dispatch_state_link p h
  have t := LinkFast.tile_state_link p h.base (by have := h.ns; omega)
  have er : (absCore p).r717_pixels = p.r717_pixels := rfl
  unfold Render.dispatch PpuRenderRun.dispatch
  dsimp only
  rw [er]
  cases p.r717_pixels
  · simp only [Bool.not_false, if_true, Bool.true_and]
    rw [← t.2.1]
    cases hf : (Fast.tile_state p).2
    · simp only [Bool.false_eq_true, if_false]
      rw [← t.1, t.2.2 hf]
      exact ds
    · simp only [if_true]
      exact t.1
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, Bool.false_and]
    exact ds

/-- `Ok` at every state the loop of `run` reaches in `n` turns. -/
def RunOk : Nat → Core → Prop
  | 0, _ => True
  | n + 1, p => 0 ≤ p.cycles.toInt → Ok p ∧ RunOk n (Render.dispatch p)

theorem run_loop_link : ∀ (n : Nat) (p : Core), RunOk n p →
    absCore (run_loop n p) = PpuRenderRun.run_upto n (absCore p)
  | 0, _, _ => rfl
  | n + 1, p, h => by
    have ec : (absCore p).cycles = p.cycles.toInt := rfl
    have z : (0 : Int64).toInt = 0 := by decide
    have c : (p.cycles ≥ 0) = (0 ≤ p.cycles.toInt) := by
      show ((0 : Int64) ≤ p.cycles) = _
      exact propext (by rw [Int64.le_iff_toInt_le, z])
    rw [run_loop, PpuRenderRun.run_upto, ec, loops_intLeb]
    simp only [c]
    by_cases k : 0 ≤ p.cycles.toInt
    · have k' : Int.ofNat 0 ≤ p.cycles.toInt := k
      rw [if_pos k, decide_eq_true k']
      have o := h k
      dsimp only
      rw [← dispatch_link p o.1]
      exact run_loop_link n _ o.2
    · have k' : ¬ Int.ofNat 0 ≤ p.cycles.toInt := k
      rw [if_neg k, decide_eq_false k']

theorem run_link (p : Core) (h : RunOk 100000 p) :
    absCore (Render.run p) = PpuRenderRun.run (absCore p) := by
  unfold Render.run PpuRenderRun.run
  exact run_loop_link _ p h

/-! ## `update` -/

theorem wrap64_eq (n : Int) : PpuRenderRun.wrap64 n = n.bmod 18446744073709551616 := by
  have m : intModulo n 18446744073709551616 = (n % 18446744073709551616).toNat := by
    cases n with
    | ofNat k =>
      show k % 18446744073709551616 = (((k : Int)) % 18446744073709551616).toNat
      omega
    | negSucc k =>
      show 18446744073709551616 - Nat.succ (k % 18446744073709551616)
        = ((Int.negSucc k) % 18446744073709551616).toNat
      rw [Int.negSucc_eq]; omega
  unfold PpuRenderRun.wrap64 PpuRender.signed64
  dsimp only
  rw [m, nblt, Int.bmod_def]
  by_cases h : (n % 18446744073709551616).toNat < 9223372036854775808
  · rw [decide_eq_true h]
    dsimp only
    rw [if_pos (by omega)]
    show (((n % 18446744073709551616).toNat : Nat) : Int) = _
    omega
  · rw [decide_eq_false h]
    dsimp only
    rw [if_neg (by omega)]
    unfold intDifference
    have b : Nat.ble 18446744073709551616 (n % 18446744073709551616).toNat = false := by
      rw [nble]; exact decide_eq_false (by omega)
    rw [b]
    dsimp only
    rw [Int.negSucc_eq]
    omega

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

theorem update_link (p : Core) (cc : UInt64)
    (hc : -9223372036854775808 ≤ p.cycles.toInt +
      (if p.ds then (cc - p.now).toInt64 >>> 1 else (cc - p.now).toInt64).toInt)
    (hc' : p.cycles.toInt +
      (if p.ds then (cc - p.now).toInt64 >>> 1 else (cc - p.now).toInt64).toInt < 9223372036854775808)
    (run : ∀ q : Core, q = (let cycles := if p.ds then (cc - p.now).toInt64 >>> 1 else (cc - p.now).toInt64
        { p with now := p.now + shl_ds p cycles.toUInt64, cycles := p.cycles + cycles,
                 fb_line := p.ly }) → RunOk 100000 q) :
    absCore (Render.update p cc) = PpuRenderRun.update (absCore p) cc.toNat := by
  let cycles := if p.ds then (cc - p.now).toInt64 >>> 1 else (cc - p.now).toInt64
  have diff : PpuRender.signed64 (PpuLycnt.sub64 cc.toNat p.now.toNat) = ((cc - p.now).toInt64).toInt := by
    rw [← sub64_link]
    exact (u64_i64 _).symm
  have cl : (match p.ds with
      | true => intFloorDiv (PpuRender.signed64 (PpuLycnt.sub64 cc.toNat p.now.toNat)) 2
      | false => PpuRender.signed64 (PpuLycnt.sub64 cc.toNat p.now.toNat)) = cycles.toInt := by
    rw [diff]
    show _ = (ite _ _ _ : Int64).toInt
    cases p.ds
    · rfl
    · simp only [if_true]
      rw [half_link]
  have b1 : -9223372036854775808 ≤ p.cycles.toInt + cycles.toInt := hc
  have b2 : p.cycles.toInt + cycles.toInt < 9223372036854775808 := hc'
  have sum : (p.cycles + cycles).toInt = p.cycles.toInt + cycles.toInt := by
    rw [Int64.toInt_add]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have nw : (p.now + shl_ds p cycles.toUInt64).toNat = PpuLycnt.w64 (p.now.toNat +
      PpuLycnt.shl_ds (absCore p) (intModulo cycles.toInt 18446744073709551616)) := by
    rw [w64_add, shl_ds_link, i64_u64]
  have wr : PpuRenderRun.wrap64 (intAdd p.cycles.toInt cycles.toInt) = (p.cycles + cycles).toInt := by
    rw [wrap64_eq, intAdd_eq, sum]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  have q1 : absCore { p with now := p.now + shl_ds p cycles.toUInt64 }
      = { absCore p with now := PpuLycnt.w64 (p.now.toNat +
            PpuLycnt.shl_ds (absCore p) (intModulo cycles.toInt 18446744073709551616)) } := by
    rw [← nw]; rfl
  have q2 : absCore { p with now := p.now + shl_ds p cycles.toUInt64, cycles := p.cycles + cycles }
      = { absCore { p with now := p.now + shl_ds p cycles.toUInt64 } with
          cycles := PpuRenderRun.wrap64 (intAdd p.cycles.toInt cycles.toInt) } := by
    rw [wr]; rfl
  have m : Render.update p cc =
      (let q : Core := { p with now := p.now + shl_ds p cycles.toUInt64, cycles := p.cycles + cycles }
       if q.cycles ≥ 0 then Render.run { q with fb_line := q.ly } else q) := rfl
  have s : PpuRenderRun.update (absCore p) cc.toNat =
      (let c := (match p.ds with
          | true => intFloorDiv (PpuRender.signed64 (PpuLycnt.sub64 cc.toNat p.now.toNat)) 2
          | false => PpuRender.signed64 (PpuLycnt.sub64 cc.toNat p.now.toNat))
       let q := { absCore p with now := PpuLycnt.w64 (p.now.toNat +
                    PpuLycnt.shl_ds (absCore p) (intModulo c 18446744073709551616)) }
       let r := { q with cycles := PpuRenderRun.wrap64 (intAdd p.cycles.toInt c) }
       match intLeb (Int.ofNat 0) r.cycles with
       | true => PpuRenderRun.run { r with fb_line := r.ly }
       | false => r) := rfl
  rw [s, m]
  dsimp only [cl]
  rw [cl]
  have r2 := q2.trans (by rw [q1])
  have z : (0 : Int64).toInt = 0 := by decide
  have ge : (p.cycles + cycles ≥ 0) = (0 ≤ (p.cycles + cycles).toInt) := by
    show ((0 : Int64) ≤ p.cycles + cycles) = _
    exact propext (by rw [Int64.le_iff_toInt_le, z])
  have le : intLeb (Int.ofNat 0) (PpuRenderRun.wrap64 (intAdd p.cycles.toInt cycles.toInt))
      = decide (0 ≤ (p.cycles + cycles).toInt) := by
    rw [wr, loops_intLeb]; rfl
  rw [le]
  simp only [ge]
  by_cases k : 0 ≤ (p.cycles + cycles).toInt
  · rw [if_pos k, decide_eq_true k]
    have ro := run _ rfl
    refine (run_link _ ro).trans ?_
    exact congrArg (fun z => PpuRenderRun.run { z with fb_line := z.ly }) r2
  · rw [if_neg k, decide_eq_false k]
    exact r2

/-! ## `set_lcdc` -/

/- The writes of `set_lcdc` on a rising enable, after `enable_display`. -/
def mc (lcdc : UInt8) (b : Core) : Core :=
  { b with we_master := lcdc &&& 0x20 != 0 && b.wy == 0, win_draw_state := 0, state := PState.M3StartF0 }

def mr (d : Core) : Core := { d with cycles := Int64.neg (m3_start_line_cycle d + 2) }

def sc (lcdc : Nat) (b : PpuState.PpuCore) : PpuState.PpuCore :=
  { b with we_master := (!(Nat.beq (Nat.land lcdc 32) 0) && Nat.beq b.wy 0), win_draw_state := 0,
           state := .PsM3StartF0 }

def sr (c : PpuState.PpuCore) : PpuState.PpuCore :=
  { c with cycles := intNeg (intAdd (PpuRender.m3_start_line_cycle c) (Int.ofNat 2)) }

theorem sc_link (lcdc : UInt8) (b : Core) : sc lcdc.toNat (absCore b) = absCore (mc lcdc b) := by
  have w : (lcdc &&& 0x20 != 0 && b.wy == 0)
      = (!(Nat.beq (Nat.land lcdc.toNat 32) 0) && Nat.beq (absCore b).wy 0) := by
    rw [bit_ne, u8_beq]; rfl
  unfold sc mc
  rw [← w]; rfl

theorem sr_link (d : Core) : sr (absCore d) = absCore (mr d) := by
  have cy : (Int64.neg (m3_start_line_cycle d + 2)).toInt
      = intNeg (intAdd (PpuRender.m3_start_line_cycle (absCore d)) (Int.ofNat 2)) := by
    have ec : (absCore d).cgb = d.cgb := rfl
    unfold m3_start_line_cycle PpuRender.m3_start_line_cycle
    dsimp only
    rw [ec]
    cases d.cgb <;> decide
  unfold sr mr
  rw [← cy]; rfl

theorem set_lcdc_link (p : Core) (lcdc : UInt8) (cc : UInt64) :
    absCore (Render.set_lcdc p lcdc cc) = PpuRenderRun.set_lcdc (absCore p) lcdc.toNat cc.toNat := by
  have x : ∀ m : UInt8, ((p.lcdc ^^^ lcdc) &&& m != 0)
      = !(Nat.beq (Nat.land (Nat.xor p.lcdc.toNat lcdc.toNat) m.toNat) 0) := by
    intro m
    rw [bit_ne, UInt8.toNat_xor]; rfl
  have r : ((p.lcdc ^^^ lcdc) &&& lcdc &&& 0x80 != 0)
      = !(Nat.beq (Nat.land (Nat.land (Nat.xor p.lcdc.toNat lcdc.toNat) lcdc.toNat) 128) 0) := by
    rw [bit_ne, UInt8.toNat_and, UInt8.toNat_xor]; rfl
  -- the first block of each side
  let rising : Core :=
    let a := { p with now := cc, last_m0_time := 0 }
    let b := Sprites.enable_display (Lycnt.reset a 0 cc) cc
    let c := { b with we_master := lcdc &&& 0x20 != 0 && b.wy == 0, win_draw_state := 0,
                      state := PState.M3StartF0 }
    { c with cycles := Int64.neg (m3_start_line_cycle c + 2) }
  let other : Core :=
    if (p.lcdc ^^^ lcdc) &&& 0x20 != 0 then
      if lcdc &&& 0x20 == 0 then
        if p.win_draw_state == WIN_DRAW_STARTED || p.xpos.toUInt32 == XPOS_END then
          { p with win_draw_state := p.win_draw_state &&& ~~~WIN_DRAW_STARTED }
        else p
      else if p.win_draw_state == WIN_DRAW_START then
        { p with win_draw_state := p.win_draw_state ||| WIN_DRAW_STARTED, win_ypos := p.win_ypos + 1 }
      else p
    else p
  let q : Core := if (p.lcdc ^^^ lcdc) &&& lcdc &&& 0x80 != 0 then rising else other
  let last : Core → Core := fun q =>
    if (q.lcdc ^^^ lcdc) &&& 0x04 != 0 then
      let s := if q.lcdc &&& lcdc &&& 0x80 != 0 then Sprites.change q cc else q
      { s with large_sprites_src := lcdc &&& 0x04 != 0 }
    else q
  have m : Render.set_lcdc p lcdc cc = { last q with lcdc := lcdc } := rfl
  let srising : PpuState.PpuCore :=
    let a := { absCore p with now := cc.toNat, last_m0_time := 0 }
    let b := PpuSprites.enable_display (PpuLycnt.reset a 0 cc.toNat) cc.toNat
    let c := { b with we_master := (!(Nat.beq (Nat.land lcdc.toNat 32) 0) && Nat.beq b.wy 0),
                      win_draw_state := 0, state := .PsM3StartF0 }
    { c with cycles := intNeg (intAdd (PpuRender.m3_start_line_cycle c) (Int.ofNat 2)) }
  let sother : PpuState.PpuCore :=
    match !(Nat.beq (Nat.land (Nat.xor p.lcdc.toNat lcdc.toNat) 32) 0) with
    | true => (match Nat.beq (Nat.land lcdc.toNat 32) 0 with
      | true => (match Nat.beq p.win_draw_state.toNat 2 || Nat.beq p.xpos.toNat 168 with
        | true => { absCore p with win_draw_state := Nat.land p.win_draw_state.toNat 253 }
        | false => absCore p)
      | false => (match Nat.beq p.win_draw_state.toNat 1 with
        | true => { absCore p with win_draw_state := Nat.lor p.win_draw_state.toNat 2,
                                   win_ypos := ((p.win_ypos.toNat + 1) % 256) }
        | false => absCore p))
    | false => absCore p
  let sq : PpuState.PpuCore :=
    match !(Nat.beq (Nat.land (Nat.land (Nat.xor p.lcdc.toNat lcdc.toNat) lcdc.toNat) 128) 0) with
    | true => srising
    | false => sother
  let slast : PpuState.PpuCore → PpuState.PpuCore := fun q =>
    match !(Nat.beq (Nat.land (Nat.xor q.lcdc lcdc.toNat) 4) 0) with
    | true =>
      let s := (match !(Nat.beq (Nat.land (Nat.land q.lcdc lcdc.toNat) 128) 0) with
        | true => PpuSprites.change q cc.toNat
        | false => q)
      { s with large_sprites_src := !(Nat.beq (Nat.land lcdc.toNat 4) 0) }
    | false => q
  have sm : PpuRenderRun.set_lcdc (absCore p) lcdc.toNat cc.toNat
      = { slast sq with lcdc := lcdc.toNat } := rfl
  have h1 : absCore rising = srising := by
    have a : absCore { p with now := cc, last_m0_time := 0 }
        = { absCore p with now := cc.toNat, last_m0_time := 0 } := rfl
    have rl := reset_link { p with now := cc, last_m0_time := 0 } 0 cc
    rw [a, show (0 : UInt64).toNat = 0 from rfl] at rl
    have el := Ratboy.Ppu.LinkSprites.enable_display_link
      (Lycnt.reset { p with now := cc, last_m0_time := 0 } 0 cc) cc
    rw [rl] at el
    have m : rising = mr (mc lcdc
        (Sprites.enable_display (Lycnt.reset { p with now := cc, last_m0_time := 0 } 0 cc) cc)) := rfl
    have s : srising = sr (sc lcdc.toNat (PpuSprites.enable_display
        (PpuLycnt.reset { absCore p with now := cc.toNat, last_m0_time := 0 } 0 cc.toNat) cc.toNat)) := rfl
    rw [m, s, ← el, sc_link, sr_link]
  have h2 : absCore other = sother := by
    have a : ((p.lcdc ^^^ lcdc) &&& 0x20 != 0)
        = !(Nat.beq (Nat.land (Nat.xor p.lcdc.toNat lcdc.toNat) 32) 0) := x 0x20
    have b : (lcdc &&& 0x20 == 0) = Nat.beq (Nat.land lcdc.toNat 32) 0 := bit_eq _ _
    have c : (p.win_draw_state == WIN_DRAW_STARTED) = Nat.beq p.win_draw_state.toNat 2 := u8_beq _ _
    have d : (p.xpos.toUInt32 == XPOS_END) = Nat.beq p.xpos.toNat 168 := x168 _
    have e : (p.win_draw_state == WIN_DRAW_START) = Nat.beq p.win_draw_state.toNat 1 := u8_beq _ _
    dsimp only [other, sother]
    rw [a, b, c, d, e]
    cases (!(Nat.beq (Nat.land (Nat.xor p.lcdc.toNat lcdc.toNat) 32) 0))
    · rfl
    simp only [if_true]
    cases Nat.beq (Nat.land lcdc.toNat 32) 0
    · simp only [Bool.false_eq_true, if_false]
      cases Nat.beq p.win_draw_state.toNat 1
      · rfl
      simp only [if_true]
      have w1 : (p.win_draw_state ||| WIN_DRAW_STARTED).toNat = Nat.lor p.win_draw_state.toNat 2 := by
        rw [UInt8.toNat_or]; rfl
      have w2 : (p.win_ypos + 1).toNat = (p.win_ypos.toNat + 1) % 256 := by
        rw [UInt8.toNat_add]; rfl
      rw [← w1, ← w2]; rfl
    · simp only [if_true]
      cases (Nat.beq p.win_draw_state.toNat 2 || Nat.beq p.xpos.toNat 168)
      · rfl
      simp only [if_true]
      have w : (p.win_draw_state &&& ~~~WIN_DRAW_STARTED).toNat = Nat.land p.win_draw_state.toNat 253 := by
        rw [UInt8.toNat_and, show (~~~WIN_DRAW_STARTED).toNat = 253 by decide]; rfl
      rw [← w]; rfl
  have h3 : absCore q = sq := by
    dsimp only [q, sq]
    rw [r]
    cases (!(Nat.beq (Nat.land (Nat.land (Nat.xor p.lcdc.toNat lcdc.toNat) lcdc.toNat) 128) 0))
    · exact h2
    · exact h1
  have h4 : ∀ q : Core, absCore (last q) = slast (absCore q) := by
    intro q
    have el : (absCore q).lcdc = q.lcdc.toNat := rfl
    have a : ((q.lcdc ^^^ lcdc) &&& 0x04 != 0)
        = !(Nat.beq (Nat.land (Nat.xor q.lcdc.toNat lcdc.toNat) 4) 0) := by
      rw [bit_ne, UInt8.toNat_xor]; rfl
    have b : (q.lcdc &&& lcdc &&& 0x80 != 0)
        = !(Nat.beq (Nat.land (Nat.land q.lcdc.toNat lcdc.toNat) 128) 0) := by
      rw [bit_ne, UInt8.toNat_and]; rfl
    have c : (lcdc &&& 0x04 != 0) = !(Nat.beq (Nat.land lcdc.toNat 4) 0) := bit_ne _ _
    dsimp only [last, slast]
    rw [el, a, b, c]
    cases (!(Nat.beq (Nat.land (Nat.xor q.lcdc.toNat lcdc.toNat) 4) 0))
    · rfl
    simp only [if_true]
    cases (!(Nat.beq (Nat.land (Nat.land q.lcdc.toNat lcdc.toNat) 128) 0))
    · rfl
    simp only [if_true]
    have f : ∀ (z : Core) (v : Bool), absCore { z with large_sprites_src := v }
        = { absCore z with large_sprites_src := v } := fun _ _ => rfl
    rw [f, Ratboy.Ppu.LinkSprites.change_link]
  have fin : ∀ z : Core, absCore { z with lcdc := lcdc } = { absCore z with lcdc := lcdc.toNat } :=
    fun _ => rfl
  rw [m, sm, fin, h4, h3]

end Ratboy.Ppu.LinkRenderTop
