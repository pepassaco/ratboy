/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.LinkPortLcd
import RatboyModel.Ppu.RunMeasure
import RatboyModel.Ppu.GoodKeeps
/-! The run hypotheses of the LCD links (`UpL`, `CatchL` of `LinkLcdOps.lean`) discharged from a
state predicate, `LcdOk`: the renderer bounds `RunBounds.Bnd`, LY at most 153 and, with the LCD on,
the LY time in `[912, 2^61)`. `update_link_gen` is `LinkRenderTop.update_link` without the
budget-overflow hypotheses (the specification wraps the budget the way `Int64` does). -/

namespace Ratboy.Ppu.LinkLcdOk

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Render
open RatboyModel.Spec
open RatboyModel.Prelude
open Ratboy.Ppu.LinkRender
open Ratboy.Ppu.LinkRenderLoops
open Ratboy.Ppu.LinkRenderStates
open Ratboy.Ppu.LinkRenderRun
open Ratboy.Ppu.LinkRenderTop
open Ratboy.Ppu.LinkCore (sub64_link w64_add shl_ds_link)
open Ratboy.Ppu.LinkLcd (intAdd_eq)
open Ratboy.Ppu.LinkLcdOps (UpL CatchL LoopL step ly_first next_time)

/-! ## `update` without the budget bounds -/

theorem update_link_gen (p : Core) (cc : UInt64)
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
  have nw : (p.now + shl_ds p cycles.toUInt64).toNat = PpuLycnt.w64 (p.now.toNat +
      PpuLycnt.shl_ds (absCore p) (intModulo cycles.toInt 18446744073709551616)) := by
    rw [w64_add, shl_ds_link, i64_u64]
  have wr : PpuRenderRun.wrap64 (intAdd p.cycles.toInt cycles.toInt) = (p.cycles + cycles).toInt := by
    rw [wrap64_eq, intAdd_eq, Int64.toInt_add]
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

/-! ## `UpL` from the renderer bounds and the LY time -/

theorem m2_of (q : Core) (hly : q.ly.toNat ≤ 153) (h1 : 6 * CatchUp.stepN q ≤ q.ly_time.toNat)
    (h2 : q.ly_time.toNat < 2 ^ 62) : (next_m2_time q).toNat < 9223372036854775808 := by
  have hm := Ratboy.Ppu.CatchUp.nm2_toNat q (by omega) h1 h2
  have hs : Ratboy.Ppu.CatchUp.stepN q = 1 ∨ Ratboy.Ppu.CatchUp.stepN q = 2 := by
    unfold Ratboy.Ppu.CatchUp.stepN; cases q.ds
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [hm]
  rcases hs with h | h <;> rw [h] <;> (repeat' split) <;> omega

theorem upL_ok (p : Core) (t : UInt64) (hb : RunBounds.Bnd p) (hly : p.ly.toNat ≤ 153)
    (h1 : 6 * CatchUp.stepN p ≤ p.ly_time.toNat) (h2 : p.ly_time.toNat < 2 ^ 62) : UpL p t := by
  unfold UpL
  refine update_link_gen p t (fun q e => ?_)
  subst e
  have hm := m2_of p hly h1 h2
  refine RunBounds.runOk _ _ (hb.congr rfl rfl rfl rfl rfl rfl rfl) ⟨by dsimp only; omega, ?_⟩
  exact Nat.lt_of_lt_of_le hm (Nat.le_add_left _ _)


/-! ## The LY time through the event loop -/

/-- `p` has LY time `L`, LCDC `c` and speed `d`. -/
structure Lt (L : UInt64) (c : UInt8) (d : Bool) (p : Core) : Prop where
  t : p.ly_time = L
  c : p.lcdc = c
  d : p.ds = d

section LtS
variable {L : UInt64} {k : UInt8} {D : Bool}

theorem Lt.of_view {p q : Core} (h : Lt L k D p) (hv : q.lcdView = p.lcdView) : Lt L k D q :=
  ⟨(congrArg LcdView.ly_time hv).trans h.t, (congrArg LcdView.lcdc hv).trans h.c,
    (congrArg LcdView.ds hv).trans h.d⟩

theorem Lt.set_ev {p : Core} (h : Lt L k D p) (i : Nat) (w : UInt64) : Lt L k D (Lcd.set_ev p i w) :=
  ⟨h.t, h.c, h.d⟩

theorem Lt.flag_irq {p : Core} (h : Lt L k D p) (c : UInt8) (t : UInt64) : Lt L k D (Lcd.flag_irq p c t) :=
  ⟨h.t, h.c, h.d⟩

theorem Lt.ite {c0 : Prop} [Decidable c0] {x y : Core} (hx : Lt L k D x) (hy : Lt L k D y) :
    Lt L k D (if c0 then x else y) := by split <;> assumption

theorem Lt.predict {p : Core} (h : Lt L k D p) (x : UInt32) : Lt L k D (Predict.predicted_next_xpos_time p x).1 :=
  h.of_view (Predict.predicted_next_xpos_time_lcdView p x)

theorem Lt.mode3 {p : Core} (h : Lt L k D p) : Lt L k D (Lcd.mode3_cycles_change p) := by
  unfold Lcd.mode3_cycles_change
  dsimp only
  have h0 : Lt L k D { p with next_m0_time := 0 } := ⟨h.t, h.c, h.d⟩
  have key : ∀ q : Core, Lt L k D q → Lt L k D (if (q.evAt EV_HDMA != DISABLED && q.evAt EV_HDMA > q.last_m0_time) = true then
      Lcd.set_ev { (Predict.predicted_next_xpos_time q 167).1 with
        next_m0_time := (Predict.predicted_next_xpos_time q 167).2 } EV_HDMA
        (Predict.predicted_next_xpos_time q 167).2
    else q) := by
    intro q h1
    refine Lt.ite (Lt.set_ev ?_ EV_HDMA _) h1
    exact ⟨(h1.predict 167).t, (h1.predict 167).c, (h1.predict 167).d⟩
  exact key _ (Lt.ite ((h0.predict 166).set_ev EV_M0IRQ _) h0)

theorem Lt.mem_event {p : Core} (h : Lt L k D p) (idx : Nat) (t : UInt64) :
    Lt L k D (Lcd.mem_event p idx t) := by
  unfold Lcd.mem_event
  split
  · exact ⟨h.t, h.c, h.d⟩
  · have h1 : Lt L k D (Irqs.lyc_do_event p).1 := ⟨h.t, h.c, h.d⟩
    exact (Lt.ite (h1.flag_irq 2 t) h1).set_ev _ _
  · have h1 : Lt L k D (Sprites.do_event p t).1 := h.of_view (Sprites.do_event_lcdView p t)
    exact (h1.set_ev _ _).mode3
  · have h1 : Lt L k D (Lcd.flag_hdma_video p) := by
      unfold Lcd.flag_hdma_video; split
      · exact ⟨h.t, h.c, h.d⟩
      · exact h
    have h2 := h1.predict 167
    dsimp only
    refine Lt.set_ev ?_ EV_HDMA _
    exact ⟨h2.t, h2.c, h2.d⟩
  · unfold Lcd.mode2_irq_event
    dsimp only
    refine Lt.set_ev ?_ _ _
    refine Lt.ite (Lt.flag_irq ?_ _ _) ?_ <;> exact ⟨h.t, h.c, h.d⟩
  · dsimp only
    have h1 : Lt L k D (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 := ⟨h.t, h.c, h.d⟩
    have h2 : Lt L k D (if (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).2 = true then
        Lcd.flag_irq (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1 2 t
      else (Irqs.ms_do_m0 p p.ly p.stat_reg p.lyc_src).1) := Lt.ite (h1.flag_irq 2 t) h1
    exact Lt.ite ((h2.predict 166).set_ev _ _) (h2.set_ev _ _)
  · exact (h.flag_irq 2 0).set_ev _ _
  · dsimp only
    refine Lt.set_ev (Lt.mode3 ?_) _ _
    exact ⟨h.t, h.c, h.d⟩

end LtS

theorem mem_lt (p : Core) (idx : Nat) (t : UInt64) : (Lcd.mem_event p idx t).ly_time = p.ly_time :=
  (Lt.mem_event (show Lt p.ly_time p.lcdc p.ds p from ⟨rfl, rfl, rfl⟩) idx t).t

theorem mem_lcdc (p : Core) (idx : Nat) (t : UInt64) : (Lcd.mem_event p idx t).lcdc = p.lcdc :=
  (Lt.mem_event (show Lt p.ly_time p.lcdc p.ds p from ⟨rfl, rfl, rfl⟩) idx t).c

theorem mem_dsp (p : Core) (idx : Nat) (t : UInt64) : (Lcd.mem_event p idx t).ds = p.ds :=
  (Lt.mem_event (show Lt p.ly_time p.lcdc p.ds p from ⟨rfl, rfl, rfl⟩) idx t).d

theorem render_lt (p : Core) (t : UInt64) : (Render.update p t).ly_time = p.ly_time :=
  congrArg LcdView.ly_time (Render.update_lcdView p t)

/-! ## The loop invariant -/

/-- The renderer bounds, LY, and room for `n` more lines. -/
structure Inv (n : Nat) (q : Core) : Prop where
  bnd : RunBounds.Bnd q
  ly : q.ly.toNat ≤ 153
  lo : 6 * CatchUp.stepN q ≤ q.ly_time.toNat
  hi : q.ly_time.toNat + 912 * n < 2 ^ 62

/-- What the loop needs of the events: they keep the renderer bounds. -/
def MemBnd : Prop := ∀ (q : Core) (i : Nat) (t : UInt64), RunBounds.Bnd q → RunBounds.Bnd (Lcd.mem_event q i t)

theorem ly_event_bnd' (q : Core) (h : RunBounds.Bnd q) :
    RunBounds.Bnd { Lycnt.ly_event q with ev_ly := (Lycnt.ly_event q).ly_time } :=
  h.congr rfl rfl rfl rfl rfl rfl rfl

theorem step_ds (q : Core) (idx : Nat) (f : Bool) (t : UInt64) : (step q idx f t).ds = q.ds := by
  cases f
  · exact mem_dsp q idx t
  · have e : (step q idx true t).ds = (Lycnt.ly_event q).ds := rfl
    rw [e]
    unfold Lycnt.ly_event
    rfl

theorem step_inv (mb : MemBnd) (n : Nat) (q : Core) (idx : Nat) (f : Bool) (t : UInt64)
    (h : Inv (n + 1) q) : Inv n (step (Render.update q t) idx f t) ∧
      (step (Render.update q t) idx f t).ly_time.toNat ≤ q.ly_time.toNat + 912 ∧
      q.ly_time.toNat ≤ (step (Render.update q t) idx f t).ly_time.toNat := by
  have hb := RunBounds.update_bnd q t h.bnd
  have hl : (Render.update q t).ly.toNat ≤ 153 := by rw [Ratboy.Ppu.LinkLcdOps.update_ly]; exact h.ly
  have ht := render_lt q t
  have hi := h.hi
  have lo := h.lo
  have rd : (Render.update q t).ds = q.ds := congrArg LcdView.ds (Render.update_lcdView q t)
  have sd : CatchUp.stepN (step (Render.update q t) idx f t) = CatchUp.stepN q := by
    unfold CatchUp.stepN; rw [step_ds, rd]
  cases f
  · have e : step (Render.update q t) idx false t = Lcd.mem_event (Render.update q t) idx t := rfl
    have e2 : (Lcd.mem_event (Render.update q t) idx t).ly_time.toNat = q.ly_time.toNat := by
      rw [mem_lt, ht]
    rw [e]
    rw [e] at sd
    refine ⟨⟨mb _ _ _ hb, ?_, by rw [sd, e2]; exact lo, by rw [e2]; omega⟩, by rw [e2]; omega, by rw [e2]; omega⟩
    rw [bk_mem_ly]; exact hl
  · have et : (Lycnt.ly_event (Render.update q t)).ly_time.toNat = q.ly_time.toNat +
        (if q.ds then 912 else 456) := by
      show ((Render.update q t).ly_time + Lycnt.line_time { Render.update q t with
        ly := (if ((Render.update q t).ly + 1).toUInt64 == LINES_PER_FRAME then 0 else (Render.update q t).ly + 1) }).toNat = _
      have ed : (Render.update q t).ds = q.ds := congrArg LcdView.ds (Render.update_lcdView q t)
      unfold Lycnt.line_time
      dsimp only
      rw [ed, ht, UInt64.toNat_add]
      cases q.ds <;> simp only [Bool.false_eq_true, if_false, if_true, UInt64.reduceToNat] <;> omega
    have elt : (step (Render.update q t) idx true t).ly_time = (Lycnt.ly_event (Render.update q t)).ly_time := rfl
    have ely : (step (Render.update q t) idx true t).ly = (Lycnt.ly_event (Render.update q t)).ly := rfl
    have eb : RunBounds.Bnd (step (Render.update q t) idx true t) := ly_event_bnd' _ hb
    have k : (if q.ds then 912 else 456) ≤ 912 := by split <;> omega
    rw [elt] at ⊢
    refine ⟨⟨eb, ?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [ely]; exact Ratboy.Ppu.LinkLcdOps.ly_event_le _ hl
    · rw [sd, elt, et]; omega
    · rw [elt, et]; omega
    · rw [et]; omega
    · rw [et]; omega

theorem loop_ok (mb : MemBnd) (cc : UInt64) : ∀ (n : Nat) (p : Core), Inv n p →
    LoopL n p cc ∧ Inv 0 (Lcd.update_loop n p cc) ∧
      (Lcd.update_loop n p cc).ly_time.toNat ≤ p.ly_time.toNat + 912 * n ∧
      p.ly_time.toNat ≤ (Lcd.update_loop n p cc).ly_time.toNat
  | 0, p, h => by
    have e0 : Lcd.update_loop 0 p cc = p := rfl
    rw [e0]
    exact ⟨trivial, ⟨h.bnd, h.ly, h.lo, by have := h.hi; omega⟩, by omega, by omega⟩
  | n + 1, p, h => by
    have s := step_inv mb n p (Lcd.next_mem_event p).2 (ly_first p) (next_time p) h
    have r := loop_ok mb cc n _ s.1
    rw [Ratboy.Ppu.LinkLcdOps.update_loop_succ]
    refine ⟨fun _ => ⟨upL_ok p _ h.bnd h.ly h.lo (by have := h.hi; omega), r.1⟩, ?_, ?_, ?_⟩
    · split
      · exact ⟨h.bnd, h.ly, h.lo, by have := h.hi; omega⟩
      · exact r.2.1
    · split
      · omega
      · have := r.2.2.1; have := s.2.1; omega
    · split
      · omega
      · have := r.2.2.2; have := s.2.2; omega

theorem step_lcdc (q : Core) (idx : Nat) (f : Bool) (t : UInt64) : (step q idx f t).lcdc = q.lcdc := by
  cases f
  · exact mem_lcdc q idx t
  · have e : (step q idx true t).lcdc = (Lycnt.ly_event q).lcdc := rfl
    rw [e]
    unfold Lycnt.ly_event
    rfl

theorem loop_lcdc (cc : UInt64) : ∀ (n : Nat) (p : Core), (Lcd.update_loop n p cc).lcdc = p.lcdc
  | 0, _ => rfl
  | n + 1, p => by
    rw [Ratboy.Ppu.LinkLcdOps.update_loop_succ]
    split
    · rfl
    · refine (loop_lcdc cc n _).trans ?_
      have r : (Render.update p (next_time p)).lcdc = p.lcdc :=
        congrArg LcdView.lcdc (Render.update_lcdView _ _)
      exact (step_lcdc _ _ _ _).trans r

theorem loop_ds (cc : UInt64) : ∀ (n : Nat) (p : Core), (Lcd.update_loop n p cc).ds = p.ds
  | 0, _ => rfl
  | n + 1, p => by
    rw [Ratboy.Ppu.LinkLcdOps.update_loop_succ]
    split
    · rfl
    · refine (loop_ds cc n _).trans ?_
      have r : (Render.update p (next_time p)).ds = p.ds :=
        congrArg LcdView.ds (Render.update_lcdView _ _)
      exact (step_ds _ _ _ _).trans r

theorem update_ds (p : Core) (cc : UInt64) : (Lcd.update p cc).ds = p.ds := by
  unfold Lcd.update
  split
  · rfl
  · exact (congrArg LcdView.ds (Render.update_lcdView _ cc)).trans (loop_ds cc 10000 p)

/-! ## `CatchL` -/

/-- With the LCD on: LY time in `[912, 2^61)`. -/
def LtOk (p : Core) : Prop :=
  (p.lcdc &&& 0x80 == 0) = false → 6 * CatchUp.stepN p ≤ p.ly_time.toNat ∧ p.ly_time.toNat < 2 ^ 61

theorem catchL_ok (mb : MemBnd) (p : Core) (cc : UInt64) (hb : RunBounds.Bnd p)
    (hl : p.ly.toNat ≤ 153) (ht : LtOk p) : CatchL p cc := by
  by_cases o : (p.lcdc &&& 0x80 == 0) = true
  · exact Ratboy.Ppu.LinkLcdOps.catchL_off p cc o
  · obtain ⟨t1, t2⟩ := ht (Bool.eq_false_iff.mpr o)
    have r := loop_ok mb cc 10000 p ⟨hb, hl, t1, by omega⟩
    refine Ratboy.Ppu.LinkLcdOps.catch_up_link p cc hl r.1 ?_
    exact upL_ok _ cc r.2.1.bnd r.2.1.ly r.2.1.lo (by have := r.2.1.hi; omega)

/-- What `Lcd.update` leaves: the bounds, LY, and an LY time that moved forward by less than
`2^24`. -/
theorem update_ok (mb : MemBnd) (p : Core) (cc : UInt64) (hb : RunBounds.Bnd p)
    (hl : p.ly.toNat ≤ 153) (ht : (p.lcdc &&& 0x80 == 0) = false → 6 * CatchUp.stepN p ≤ p.ly_time.toNat ∧
      p.ly_time.toNat < 2 ^ 62 - 2 ^ 24) :
    RunBounds.Bnd (Lcd.update p cc) ∧ (Lcd.update p cc).ly.toNat ≤ 153 ∧
      (Lcd.update p cc).lcdc = p.lcdc ∧
      ((p.lcdc &&& 0x80 == 0) = false → p.ly_time.toNat ≤ (Lcd.update p cc).ly_time.toNat ∧
        (Lcd.update p cc).ly_time.toNat < p.ly_time.toNat + 2 ^ 24) := by
  by_cases o : (p.lcdc &&& 0x80 == 0) = true
  · have e : Lcd.update p cc = p := by unfold Lcd.update; rw [if_pos o]
    rw [e]
    exact ⟨hb, hl, rfl, fun k => by rw [o] at k; exact absurd k (by decide)⟩
  · obtain ⟨t1, t2⟩ := ht (Bool.eq_false_iff.mpr o)
    have r := loop_ok mb cc 10000 p ⟨hb, hl, t1, by omega⟩
    have e : Lcd.update p cc = Render.update (Lcd.update_loop 10000 p cc) cc := by
      unfold Lcd.update; rw [if_neg o]
    have elc : (Lcd.update p cc).lcdc = p.lcdc := by
      rw [e]; exact (congrArg LcdView.lcdc (Render.update_lcdView _ cc)).trans (loop_lcdc cc 10000 p)
    refine ⟨?_, ?_, elc, fun _ => ?_⟩
    · rw [e]; exact RunBounds.update_bnd _ _ r.2.1.bnd
    · exact Ratboy.Ppu.LinkLcdOps.catch_ly p cc hl
    · rw [e, render_lt]
      exact ⟨r.2.2.2, by have := r.2.2.1; omega⟩


/-! ## `Ok n`: room for `n` more catch-ups -/

/-- What the events and the predictor need to keep: the renderer bounds. -/
def PredBnd : Prop := ∀ (q : Core) (x : UInt32), RunBounds.Bnd q →
  RunBounds.Bnd (Predict.predicted_next_xpos_time q x).1

structure Keeps : Prop where
  mem : MemBnd
  pred : PredBnd

/-- The renderer bounds, LY at most 153 and, with the LCD on, an LY time in `[912, 2^62)` with
room for `n` catch-ups of `2^24` each. -/
structure Ok (n : Nat) (p : Core) : Prop where
  bnd : RunBounds.Bnd p
  ly : p.ly.toNat ≤ 153
  lt : (p.lcdc &&& 0x80 == 0) = false → 6 * CatchUp.stepN p ≤ p.ly_time.toNat ∧ p.ly_time.toNat + n * 2 ^ 24 < 2 ^ 62

/-- `GoodKeeps` gives both. -/
theorem keeps : Keeps :=
  ⟨fun q i t h => GoodKeeps.mem_event_bnd q i t h,
   fun q x h => GoodKeeps.Bnd.pres h (GoodKeeps.predicted_pres q x)⟩

theorem Ok.mono {m n : Nat} {p : Core} (h : Ok n p) (k : m ≤ n) : Ok m p :=
  ⟨h.bnd, h.ly, fun o => by
    have a := h.lt o
    have : m * 2 ^ 24 ≤ n * 2 ^ 24 := Nat.mul_le_mul_right _ k
    exact ⟨a.1, by omega⟩⟩

/-- `q` has `p`'s LY, LY time and LCDC, and keeps its renderer bounds. -/
structure Ko (p q : Core) : Prop where
  ly : q.ly = p.ly
  lt : q.ly_time = p.ly_time
  lcdc : q.lcdc = p.lcdc
  ds : q.ds = p.ds
  bnd : RunBounds.Bnd p → RunBounds.Bnd q

theorem Ko.refl (p : Core) : Ko p p := ⟨rfl, rfl, rfl, rfl, id⟩

theorem Ko.trans {a b c : Core} (h : Ko a b) (k : Ko b c) : Ko a c :=
  ⟨k.ly.trans h.ly, k.lt.trans h.lt, k.lcdc.trans h.lcdc, k.ds.trans h.ds, fun x => k.bnd (h.bnd x)⟩

/-- A write to fields `Bnd`, LY, the LY time and LCDC do not read. -/
theorem Ko.of {p q : Core} (a : q.ly = p.ly) (b : q.ly_time = p.ly_time) (c : q.lcdc = p.lcdc) (s : q.ds = p.ds)
    (d1 : q.sprite_num = p.sprite_num) (d2 : q.sp_x = p.sp_x) (d3 : q.next_sprite = p.next_sprite)
    (d4 : q.xpos = p.xpos) (d5 : q.endx = p.endx) (d6 : q.current_sprite = p.current_sprite)
    (d7 : q.state = p.state) : Ko p q :=
  ⟨a, b, c, s, fun h => h.congr d1 d2 d3 d4 d5 d6 d7⟩

theorem Ko.ite {c0 : Prop} [Decidable c0] {p x y : Core} (hx : Ko p x) (hy : Ko p y) :
    Ko p (if c0 then x else y) := by split <;> assumption

theorem Ko.set_ev (p : Core) (i : Nat) (w : UInt64) : Ko p (Lcd.set_ev p i w) :=
  Ko.of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem Ko.flag_irq (p : Core) (c : UInt8) (t : UInt64) : Ko p (Lcd.flag_irq p c t) :=
  Ko.of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem Ko.predict (kb : Keeps) (p : Core) (x : UInt32) : Ko p (Predict.predicted_next_xpos_time p x).1 :=
  have hv := Predict.predicted_next_xpos_time_lcdView p x
  ⟨congrArg LcdView.ly hv, congrArg LcdView.ly_time hv, congrArg LcdView.lcdc hv, congrArg LcdView.ds hv, kb.pred p x⟩

theorem Ok.ko {n : Nat} {p q : Core} (h : Ok n p) (k : Ko p q) : Ok n q :=
  ⟨k.bnd h.bnd, by rw [k.ly]; exact h.ly, by
    have e : CatchUp.stepN q = CatchUp.stepN p := by unfold CatchUp.stepN; rw [k.ds]
    rw [k.lt, k.lcdc, e]; exact h.lt⟩

theorem catchL_of (kb : Keeps) {n : Nat} (p : Core) (cc : UInt64) (h : Ok (n + 1) p) : CatchL p cc := by
  by_cases o : (p.lcdc &&& 0x80 == 0) = true
  · exact Ratboy.Ppu.LinkLcdOps.catchL_off p cc o
  · obtain ⟨t1, t2⟩ := h.lt (Bool.eq_false_iff.mpr o)
    have : 2 ^ 24 ≤ (n + 1) * 2 ^ 24 := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    have r := loop_ok kb.mem cc 10000 p ⟨h.bnd, h.ly, t1, by omega⟩
    refine Ratboy.Ppu.LinkLcdOps.catch_up_link p cc h.ly r.1 ?_
    exact upL_ok _ cc r.2.1.bnd r.2.1.ly r.2.1.lo (by have := r.2.1.hi; omega)

theorem upL_of {n : Nat} (p : Core) (t : UInt64) (h : Ok n p) (o : (p.lcdc &&& 0x80 == 0) = false) :
    UpL p t := by
  obtain ⟨t1, t2⟩ := h.lt o
  exact upL_ok p t h.bnd h.ly t1 (by omega)

theorem ok_update (kb : Keeps) {n : Nat} (p : Core) (cc : UInt64) (h : Ok (n + 1) p) :
    Ok n (Lcd.update p cc) := by
  have r := update_ok kb.mem p cc h.bnd h.ly (fun o => by
    have a := h.lt o
    have : 2 ^ 24 ≤ (n + 1) * 2 ^ 24 := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
    exact ⟨a.1, by omega⟩)
  refine ⟨r.1, r.2.1, fun o => ?_⟩
  rw [r.2.2.1] at o
  have a := h.lt o
  have b := r.2.2.2 o
  have : (n + 1) * 2 ^ 24 = n * 2 ^ 24 + 2 ^ 24 := Nat.succ_mul n _
  have e : CatchUp.stepN (Lcd.update p cc) = CatchUp.stepN p := by unfold CatchUp.stepN; rw [update_ds]
  rw [e]
  exact ⟨by omega, by omega⟩

theorem ok_m0 (kb : Keeps) {n : Nat} (p : Core) (cc : UInt64) (h : Ok (n + 1) p) :
    Ok n (Lcd.m0_time_of_current_line p cc).1 := by
  unfold Lcd.m0_time_of_current_line
  dsimp only
  split
  · have u := ok_update kb p cc h
    exact u.ko ((Ko.predict kb _ 167).trans (Ko.of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl))
  · exact h.mono (Nat.le_succ n)


/-! ## The states the blocking queries leave -/

section Blk
variable {n : Nat}

theorem ok_vram_readable (kb : Keeps) (p : Core) (cc : UInt64) (h : Ok (n + 2) p) : Ok n (Lcd.vram_readable p cc).1 := by
  unfold Lcd.vram_readable; dsimp only; (repeat' split) <;> (try dsimp only) <;> first
    | exact ((ok_update kb _ _ h).mono (Nat.le_succ _))
    | exact ok_m0 kb _ _ (ok_update kb _ _ h)
    | exact (h.mono (by omega))

theorem ok_vram_writable (kb : Keeps) (p : Core) (cc : UInt64) (h : Ok (n + 2) p) : Ok n (Lcd.vram_writable p cc).1 := by
  unfold Lcd.vram_writable; dsimp only; (repeat' split) <;> (try dsimp only) <;> first
    | exact ((ok_update kb _ _ h).mono (Nat.le_succ _))
    | exact ok_m0 kb _ _ (ok_update kb _ _ h)
    | exact (h.mono (by omega))

theorem ok_cgbp (kb : Keeps) (p : Core) (cc : UInt64) (h : Ok (n + 2) p) : Ok n (Lcd.cgbp_accessible p cc).1 := by
  unfold Lcd.cgbp_accessible; dsimp only; (repeat' split) <;> (try dsimp only) <;> first
    | exact ((ok_update kb _ _ h).mono (Nat.le_succ _))
    | exact ok_m0 kb _ _ (ok_update kb _ _ h)
    | exact (h.mono (by omega))

theorem ok_oam_readable (kb : Keeps) (p : Core) (cc : UInt64) (h : Ok (n + 2) p) : Ok n (Lcd.oam_readable p cc).1 := by
  unfold Lcd.oam_readable; dsimp only; (repeat' split) <;> (try dsimp only) <;> first
    | exact ((ok_update kb _ _ h).mono (Nat.le_succ _))
    | exact ok_m0 kb _ _ (ok_update kb _ _ h)
    | exact (h.mono (by omega))

theorem ok_oam_writable (kb : Keeps) (p : Core) (cc : UInt64) (h : Ok (n + 2) p) : Ok n (Lcd.oam_writable p cc).1 := by
  unfold Lcd.oam_writable; dsimp only; (repeat' split) <;> (try dsimp only) <;> first
    | exact ((ok_update kb _ _ h).mono (Nat.le_succ _))
    | exact ok_m0 kb _ _ (ok_update kb _ _ h)
    | exact (h.mono (by omega))

theorem ok_is_hdma (kb : Keeps) (p : Core) (cc : UInt64) (h : Ok (n + 2) p) : Ok n (Lcd.is_hdma_period p cc).1 := by
  unfold Lcd.is_hdma_period; dsimp only; (repeat' split) <;> (try dsimp only) <;> first
    | exact ((ok_update kb _ _ h).mono (Nat.le_succ _))
    | exact ok_m0 kb _ _ (ok_update kb _ _ h)
    | exact (h.mono (by omega))


theorem ok_fst {α : Type} {a : Core} {b : α} (h : Ok n a) : Ok n (a, b).1 := h

theorem ok_ite {α : Type} {c0 : Prop} [Decidable c0] {x y : Core × α} (hx : Ok n x.1) (hy : Ok n y.1) :
    Ok n (if c0 then x else y).1 := by split <;> assumption

theorem ok_get_stat (kb : Keeps) (p : Core) (lyc : UInt8) (cc : UInt64) (h : Ok (n + 2) p) :
    Ok n (Lcd.get_stat p lyc cc).1 := by
  unfold Lcd.get_stat
  cases o : p.lcdc &&& 0x80 == 0
  case true =>
    simp only [if_true]
    exact h.mono (by omega)
  simp only [Bool.false_eq_true, if_false]
  have hq := ok_update kb p cc h
  generalize Lcd.update p cc = q at hq ⊢
  generalize (456 : Int64) - (if q.ds then Lcd.time_to_next_ly q cc >>> (1 : Int64)
    else Lcd.time_to_next_ly q cc) = line
  generalize q.ly.toUInt64.toInt64 * 456 + line = frame
  refine ok_fst (ok_ite ?_ ?_)
  · exact ok_m0 kb _ _ hq
  · exact hq.mono (Nat.le_succ _)

theorem ok_get_ly_reg (kb : Keeps) (p : Core) (cc : UInt64) (h : Ok (n + 1) p) : Ok n (Lcd.get_ly_reg p cc).1 := by
  unfold Lcd.get_ly_reg; dsimp only; (repeat' split) <;> (try dsimp only) <;>
    first | exact ok_update kb _ _ h | exact h.mono (Nat.le_succ _)

end Blk


/-! ## `set_lcdc` without a rising enable -/

set_option maxRecDepth 100000 in
theorem msb80 : ∀ x : UInt8, (x &&& 0x80 != 0) = x.toBitVec.msb :=
  Ratboy.Ppu.LinkLcdRegs.all_u8 (P := fun x : UInt8 => (x &&& 0x80 != 0) = x.toBitVec.msb) (by decide)

theorem not_rising (a L : UInt8) (h : (a &&& 0x80 != 0) = true) : ((a ^^^ L) &&& L &&& 0x80 != 0) = false := by
  rw [msb80] at h ⊢
  rw [UInt8.toBitVec_and, UInt8.toBitVec_xor, BitVec.msb_and, BitVec.msb_xor, h]
  cases L.toBitVec.msb <;> rfl

theorem on_ne (p : Core) (o : (p.lcdc &&& 0x80 == 0) = false) : (p.lcdc &&& 0x80 != 0) = true := by
  show (!(p.lcdc &&& 0x80 == 0)) = true
  rw [o]; rfl

set_option maxRecDepth 100000 in
/-- With the LCD on, `set_lcdc` keeps LY and the LY time. -/
theorem set_lcdc_lt (p : Core) (d : UInt8) (cc : UInt64) (o : (p.lcdc &&& 0x80 == 0) = false) :
    (Render.set_lcdc p d cc).ly = p.ly ∧ (Render.set_lcdc p d cc).ly_time = p.ly_time ∧
      (Render.set_lcdc p d cc).ds = p.ds := by
  let rising : Core :=
    let a := { p with now := cc, last_m0_time := 0 }
    let b := Sprites.enable_display (Lycnt.reset a 0 cc) cc
    let c := { b with we_master := d &&& 0x20 != 0 && b.wy == 0, win_draw_state := 0,
                      state := PState.M3StartF0 }
    { c with cycles := Int64.neg (Render.m3_start_line_cycle c + 2) }
  let other : Core :=
    if (p.lcdc ^^^ d) &&& 0x20 != 0 then
      if d &&& 0x20 == 0 then
        if p.win_draw_state == Ratboy.Ppu.Render.WIN_DRAW_STARTED || p.xpos.toUInt32 == Ratboy.Ppu.Render.XPOS_END then
          { p with win_draw_state := p.win_draw_state &&& ~~~Ratboy.Ppu.Render.WIN_DRAW_STARTED }
        else p
      else if p.win_draw_state == Ratboy.Ppu.Render.WIN_DRAW_START then
        { p with win_draw_state := p.win_draw_state ||| Ratboy.Ppu.Render.WIN_DRAW_STARTED, win_ypos := p.win_ypos + 1 }
      else p
    else p
  let q : Core := if (p.lcdc ^^^ d) &&& d &&& 0x80 != 0 then rising else other
  let last : Core → Core := fun q =>
    if (q.lcdc ^^^ d) &&& 0x04 != 0 then
      let s := if q.lcdc &&& d &&& 0x80 != 0 then Sprites.change q cc else q
      { s with large_sprites_src := d &&& 0x04 != 0 }
    else q
  have nr := not_rising p.lcdc d (on_ne p o)
  have m : Render.set_lcdc p d cc = { last q with lcdc := d } := rfl
  have eq : q = other := by
    dsimp only [q]
    rw [nr]; rfl
  rw [eq] at m
  have ho : other.ly = p.ly ∧ other.ly_time = p.ly_time ∧ other.ds = p.ds := by
    dsimp only [other]
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl⟩
  have hl : ∀ q : Core, (last q).ly = q.ly ∧ (last q).ly_time = q.ly_time ∧ (last q).ds = q.ds := by
    intro q
    dsimp only [last]
    split
    · show (if (q.lcdc &&& d &&& 0x80 != 0) = true then Sprites.change q cc else q).ly = q.ly ∧
        (if (q.lcdc &&& d &&& 0x80 != 0) = true then Sprites.change q cc else q).ly_time = q.ly_time ∧
        (if (q.lcdc &&& d &&& 0x80 != 0) = true then Sprites.change q cc else q).ds = q.ds
      split
      · exact ⟨congrArg LcdView.ly (Sprites.change_lcdView q cc),
          congrArg LcdView.ly_time (Sprites.change_lcdView q cc),
          congrArg LcdView.ds (Sprites.change_lcdView q cc)⟩
      · exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  rw [m]
  exact ⟨(hl other).1.trans ho.1, (hl other).2.1.trans ho.2.1, (hl other).2.2.trans ho.2.2⟩

theorem ok_set_lcdc {n : Nat} (p : Core) (d : UInt8) (cc : UInt64) (h : Ok n p)
    (o : (p.lcdc &&& 0x80 == 0) = false) : Ok n (Render.set_lcdc p d cc) := by
  have e := set_lcdc_lt p d cc o
  refine ⟨RunBounds.set_lcdc_bnd p d cc h.bnd, by rw [e.1]; exact h.ly, fun _ => ?_⟩
  have es : CatchUp.stepN (Render.set_lcdc p d cc) = CatchUp.stepN p := by unfold CatchUp.stepN; rw [e.2.2]
  rw [e.2.1, es]; exact h.lt o

/-! ## The run hypotheses of the LCD links -/

section Hyps
open Ratboy.Ppu.LinkLcdRegs Ratboy.Ppu.LinkLcdWrite Ratboy.Ppu.LinkPortLcd
variable {n : Nat}

theorem m0L_of (kb : Keeps) (p : Core) (cc : UInt64) (h : Ok (n + 2) p) : M0L p cc :=
  ⟨catchL_of kb p cc h, fun _ => catchL_of kb _ cc (ok_update kb p cc h)⟩

theorem regReadL_of (kb : Keeps) (p : Core) (addr : UInt16) (cc : UInt64) (h : Ok (n + 2) p) :
    RegReadL p addr cc :=
  ⟨fun _ => m0L_of kb p cc h, fun _ _ => catchL_of kb p cc h, fun _ _ => m0L_of kb p cc h⟩

theorem readL_of (kb : Keeps) (p : Core) (addr : UInt16) (h : Ok (n + 2) p) : ReadL p addr := by
  unfold ReadL
  split
  · exact m0L_of kb p _ h
  · split
    · exact m0L_of kb p _ h
    · exact regReadL_of kb p addr _ h

theorem ok_wy (kb : Keeps) (p : Core) (v : UInt8) (cc : UInt64) (h : Ok (n + 1) p) : Ok n (wy_q p v cc) :=
  (ok_update kb p _ h).ko (Ko.of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem wyL_of (kb : Keeps) (p : Core) (v : UInt8) (cc : UInt64) (h : Ok (n + 2) p) : WyL p v cc :=
  ⟨catchL_of kb p _ h, fun _ => catchL_of kb _ _ (ok_wy kb p v cc h)⟩

theorem dmgL_of (kb : Keeps) (p : Core) (cc : UInt64) (h : Ok (n + 1) p) : DmgL p cc :=
  fun _ => catchL_of kb p cc h

theorem colorL_of (kb : Keeps) (p : Core) (bg : Bool) (v : UInt8) (cc : UInt64) (h : Ok (n + 3) p) :
    ColorL p bg v cc :=
  fun _ _ => ⟨m0L_of kb p cc (n := n + 1) (h.mono (by omega)), fun _ => catchL_of kb _ cc (ok_cgbp kb p cc h)⟩

theorem ko_lyc_reg (p : Core) (stat lyc : UInt8) (cc : UInt64) : Ko p (Irqs.lyc_reg_change p stat lyc cc) := by
  unfold Irqs.lyc_reg_change
  dsimp only
  (repeat' split) <;> exact Ko.of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem ok_stat_mid (kb : Keeps) (p : Core) (data : UInt8) (cc : UInt64) (h : Ok (n + 1) p) :
    Ok n (stat_mid p data cc) := by
  have a : Ok n ({ Lcd.update p cc with stat_reg := data } : Core) :=
    (ok_update kb p cc h).ko (Ko.of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  exact a.ko (ko_lyc_reg _ _ _ _)

theorem ok_stat_m0 (kb : Keeps) (q : Core) (data : UInt8) (cc : UInt64) (h : Ok (n + 1) q) :
    Ok n (stat_m0 q data cc) := by
  unfold stat_m0
  split
  · exact (ok_update kb q cc h).ko ((Ko.predict kb _ 166).trans (Ko.set_ev _ _ _))
  · exact h.mono (Nat.le_succ n)

theorem ok_stat_ev (q : Core) (data : UInt8) (cc : UInt64) (h : Ok n q) : Ok n (stat_ev q data cc) :=
  h.ko ((Ko.set_ev _ _ _).trans (Ko.set_ev _ _ _))

theorem lcdStatL_of (kb : Keeps) (p : Core) (data : UInt8) (cc : UInt64) (h : Ok (n + 3) p) :
    LcdStatL p data cc :=
  ⟨catchL_of kb p cc h, fun _ =>
    ⟨fun _ => catchL_of kb _ cc (ok_stat_mid kb p data cc (n := n + 1) (h.mono (by omega))),
     fun _ => catchL_of kb _ cc (ok_stat_ev _ data cc (ok_stat_m0 kb _ data cc (ok_stat_mid kb p data cc h)))⟩⟩

theorem lycL_of (kb : Keeps) (p : Core) (data : UInt8) (cc : UInt64) (h : Ok (n + 1) p) : LycL p data cc :=
  fun _ => catchL_of kb p cc h

theorem update_lcdc (p : Core) (cc : UInt64) :
    (Lcd.update p cc).lcdc = p.lcdc := by
  unfold Lcd.update
  split
  · rfl
  · exact (congrArg LcdView.lcdc (Render.update_lcdView _ cc)).trans (loop_lcdc cc 10000 p)

theorem lcdcL_of (kb : Keeps) (p : Core) (data : UInt8) (cc : UInt64) (h : Ok (n + 2) p) :
    LcdcL p data cc := by
  unfold LcdcL
  split
  · exact catchL_of kb p cc h
  · rename_i c1
    split
    · rename_i c2
      have on : (p.lcdc &&& 0x80 == 0) = false := by
        have k : ((p.lcdc ^^^ data) &&& 0x80 != 0) = false := Bool.eq_false_iff.mpr c1
        rw [msb80] at k c2
        rw [UInt8.toBitVec_xor, BitVec.msb_xor] at k
        have m : (p.lcdc &&& 0x80 != 0) = true := by
          rw [msb80]
          revert k c2
          cases p.lcdc.toBitVec.msb <;> cases data.toBitVec.msb <;> decide
        have e : (p.lcdc &&& 0x80 != 0) = !(p.lcdc &&& 0x80 == 0) := rfl
        rw [e] at m
        revert m
        cases p.lcdc &&& 0x80 == 0 <;> decide
      have u := ok_update kb p cc (n := n + 1) h
      have u1 := ok_update kb p (cc + 1) (n := n + 1) h
      have on' : ((Lcd.update p cc).lcdc &&& 0x80 == 0) = false := by
        rw [update_lcdc p cc]; exact on
      have on1 : ((Lcd.update p (cc + 1)).lcdc &&& 0x80 == 0) = false := by
        rw [update_lcdc p (cc + 1)]; exact on
      split
      · exact ⟨catchL_of kb p _ h, catchL_of kb _ _ (ok_set_lcdc _ _ _ u1 on1)⟩
      · exact ⟨catchL_of kb p _ h, fun _ => catchL_of kb _ _ (ok_set_lcdc _ _ _ u on')⟩
    · exact catchL_of kb p cc h


theorem wlcdcL_of (kb : Keeps) (p : Core) (data : UInt8) (cc : UInt64) (h : Ok (n + 4) p) :
    WlcdcL p data cc := by
  intro _
  split
  · split
    · exact lcdcL_of kb p data cc (n := n + 2) h
    · exact ⟨m0L_of kb p cc (n := n + 2) h, lcdcL_of kb _ data cc (ok_get_stat kb p p.io_lyc cc h)⟩
  · exact lcdcL_of kb p data cc (n := n + 2) h

theorem regWriteL_of (kb : Keeps) (p : Core) (addr : UInt16) (v : UInt8) (cc : UInt64) (h : Ok (n + 4) p) :
    RegWriteL p addr v cc :=
  have h3 : Ok (n + 3) p := h.mono (by omega)
  have h2 : Ok (n + 2) p := h.mono (by omega)
  ⟨fun _ => wlcdcL_of kb p v cc h, fun _ => lcdStatL_of kb p v cc h3,
   fun _ => catchL_of kb p _ h, fun _ => catchL_of kb p _ h,
   fun _ => lycL_of kb p v cc h, fun _ => dmgL_of kb p cc h,
   fun _ => wyL_of kb p v cc h2, fun _ => catchL_of kb p _ h,
   fun _ => colorL_of kb p true v cc h3, fun _ => colorL_of kb p false v cc h3⟩

theorem writeL_of (kb : Keeps) (p : Core) (addr : UInt16) (v : UInt8) (h : Ok (n + 4) p) :
    WriteL p addr v := by
  have h3 : Ok (n + 3) p := h.mono (by omega)
  unfold WriteL
  split
  · exact ⟨m0L_of kb p _ h, fun _ => catchL_of kb _ _ (ok_vram_writable kb p p.cc h3)⟩
  · split
    · exact ⟨m0L_of kb p _ h, fun _ => catchL_of kb _ _ (ok_oam_writable kb p p.cc h3)⟩
    · exact regWriteL_of kb p addr v p.cc h

theorem ok_clocked (p : Core) (h : Ok n p) : Ok n (clocked p) :=
  h.ko (Ko.of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem dotL_of (kb : Keeps) (p : Core) (h : Ok (n + 1) p) : DotL p := by
  intro o
  have hc := ok_clocked p h
  split
  · exact upL_of _ _ hc o
  · exact catchL_of kb _ _ hc

end Hyps


/-! ## The port methods without run hypotheses

`LcdOk` is what a caller supplies: the renderer bounds, LY at most 153 and, with the LCD on, an
LY time in `[912, 2^61)`. lean-ppu's `Good` with the clock room implies it. -/

structure LcdOk (p : Core) : Prop where
  bnd : RunBounds.Bnd p
  ly : p.ly.toNat ≤ 153
  lt : (p.lcdc &&& 0x80 == 0) = false → 6 * CatchUp.stepN p ≤ p.ly_time.toNat ∧ p.ly_time.toNat < 2 ^ 61

theorem LcdOk.ok {p : Core} (h : LcdOk p) : Ok 8 p :=
  ⟨h.bnd, h.ly, fun o => by have := h.lt o; exact ⟨this.1, by omega⟩⟩

section Port
open Ratboy.Ppu.LinkLcdRegs Ratboy.Ppu.LinkLcdWrite Ratboy.Ppu.LinkPortLcd

theorem read_ok (p : Ratboy.Ppu.Ppu) (addr : UInt16) (h : LcdOk p.toCore) :
    (absCore (Ratboy.Ppu.Ppu.read p addr).1.toCore, (Ratboy.Ppu.Ppu.read p addr).2.toNat) =
      PpuPortLcd.read (absCore p.toCore) addr.toNat :=
  read_link p addr h.ly (readL_of keeps _ addr (n := 6) h.ok)

theorem peek_ok (p : Ratboy.Ppu.Ppu) (addr : UInt16) (h : LcdOk p.toCore) :
    (Ratboy.Ppu.Ppu.peek p addr).toNat = (PpuPortLcd.read (absCore p.toCore) addr.toNat).2 :=
  peek_link p addr h.ly (readL_of keeps _ addr (n := 6) h.ok)

theorem hdma_period_ok (p : Ratboy.Ppu.Ppu) (h : LcdOk p.toCore) :
    (absCore (Ratboy.Ppu.Ppu.hdma_period p).1.toCore, (Ratboy.Ppu.Ppu.hdma_period p).2) =
      PpuPortLcd.hdma_period (absCore p.toCore) :=
  hdma_period_link p h.ly (catchL_of keeps _ _ h.ok) (fun _ => catchL_of keeps _ _ (ok_update keeps _ _ (n := 1) (h.ok.mono (by omega))))

theorem enable_hdma_ok (p : Ratboy.Ppu.Ppu) (h : LcdOk p.toCore) :
    absCore (Ratboy.Ppu.Ppu.enable_hdma p).toCore = PpuPortLcd.enable_hdma_port (absCore p.toCore) :=
  enable_hdma_link p h.ly (catchL_of keeps _ _ h.ok) (fun _ => catchL_of keeps _ _ (ok_update keeps _ _ (n := 1) (h.ok.mono (by omega))))

theorem oam_read_blocked_ok (p : Ratboy.Ppu.Ppu) (h : LcdOk p.toCore) :
    (absCore (Ratboy.Ppu.Ppu.oam_read_blocked p).1.toCore, (Ratboy.Ppu.Ppu.oam_read_blocked p).2) =
      PpuPortLcd.oam_read_blocked (absCore p.toCore) :=
  oam_read_blocked_link p h.ly (m0L_of keeps _ _ (n := 6) h.ok)

theorem oam_write_blocked_ok (p : Ratboy.Ppu.Ppu) (h : LcdOk p.toCore) :
    (absCore (Ratboy.Ppu.Ppu.oam_write_blocked p).1.toCore, (Ratboy.Ppu.Ppu.oam_write_blocked p).2) =
      PpuPortLcd.oam_write_blocked (absCore p.toCore) :=
  oam_write_blocked_link p h.ly (m0L_of keeps _ _ (n := 6) h.ok)

theorem sync_ahead_ok (p : Ratboy.Ppu.Ppu) (ahead : UInt8) (v : Video) (h : LcdOk p.toCore) :
    absCore (Ratboy.Ppu.Ppu.sync_ahead p ahead v).1.toCore =
      PpuPort.flush (PpuPortLcd.synced (absCore p.toCore) ahead.toNat) ∧
    absVideo (Ratboy.Ppu.Ppu.sync_ahead p ahead v).2 =
      PpuPort.flush_result (PpuPortLcd.synced (absCore p.toCore) ahead.toNat) (absVideo v) :=
  sync_ahead_link p ahead v (catchL_of keeps _ _ h.ok)

/-- `write`; `p.cc < 2^60` is the clock room. -/
theorem write_ok (p : Ratboy.Ppu.Ppu) (addr : UInt16) (v : UInt8) (h : LcdOk p.toCore)
    (hcc : p.cc.toNat < 2 ^ 60) :
    absCore (Ratboy.Ppu.Ppu.write p addr v).toCore =
      PpuPortLcd.write (absCore p.toCore) addr.toNat v.toNat ∧
    absFifo (Ratboy.Ppu.Ppu.write p addr v).fifo =
      PpuPortLcd.write_fifo (PpuPortLcd.write (absCore p.toCore) addr.toNat v.toNat) p.render
        (absFifo p.fifo) addr.toNat v.toNat ∧
    (Ratboy.Ppu.Ppu.write p addr v).render = p.render :=
  write_link p addr v h.ly (by omega) (writeL_of keeps _ addr v (n := 4) h.ok)

theorem oam_bug_ok (p : Ratboy.Ppu.Ppu) (addr : UInt16) (kind : UInt8) (h : LcdOk p.toCore) :
    absCore (Ratboy.Ppu.Ppu.oam_bug p addr kind).toCore =
      PpuPortLcd.oam_bug (absCore p.toCore) addr.toNat kind.toNat := by
  let q : Core := { p.toCore with accessed_oam_row := Ratboy.Ppu.OamBug.accessed_row p.toCore }
  have hq : Ok 8 q := h.ok.ko (Ko.of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  exact oam_bug_link p addr kind q rfl h.ly (m0L_of keeps q q.cc (n := 6) hq)
    (m0L_of keeps _ q.cc (n := 4) (ok_oam_writable keeps q q.cc hq))

theorem set_oam_dma_ok (p : Ratboy.Ppu.Ppu) (active : Bool) (h : LcdOk p.toCore) :
    absCore (Ratboy.Ppu.Ppu.set_oam_dma p active).toCore =
      PpuPortLcd.set_oam_dma (absCore p.toCore) active ∧
    absFifo (Ratboy.Ppu.Ppu.set_oam_dma p active).fifo =
      PpuPortLcd.oam_dma_fifo (absCore p.toCore) (absFifo p.fifo) active ∧
    (Ratboy.Ppu.Ppu.set_oam_dma p active).render = p.render :=
  set_oam_dma_link p active (fun _ => catchL_of keeps _ _ h.ok)

/-- `set_double_speed`: the frame position after the catch-up is still a hypothesis (lean-ppu
supplies it from `Good`). -/
theorem set_double_speed_ok (p : Ratboy.Ppu.Ppu) (on : Bool) (h : LcdOk p.toCore)
    (hv : on ≠ p.ds →
      (speed_vc (Lcd.update p.toCore (if p.ds then p.cc else p.cc + 8))).toNat < 70224) :
    absCore (Ratboy.Ppu.Ppu.set_double_speed p on).toCore =
      PpuPortLcd.set_double_speed (absCore p.toCore) on ∧
    absFifo (Ratboy.Ppu.Ppu.set_double_speed p on).fifo =
      PpuPortLcd.set_double_speed_fifo (absCore p.toCore) on (absFifo p.fifo) ∧
    (Ratboy.Ppu.Ppu.set_double_speed p on).render = p.render :=
  set_double_speed_link p on (fun ne => ⟨catchL_of keeps _ _ h.ok, hv ne⟩)

theorem dot_ok (p : Ratboy.Ppu.Ppu) (v : Video) (h : LcdOk p.toCore) :
    absCore (Ratboy.Ppu.Ppu.dot p v).1.toCore = PpuPortLcd.dot_core (absCore p.toCore) ∧
    absFifo (Ratboy.Ppu.Ppu.dot p v).1.fifo =
      PpuPortLcd.dot_fifo (absCore p.toCore) p.render (absFifo p.fifo) (absVideo v) ∧
    absVideo (Ratboy.Ppu.Ppu.dot p v).2 =
      PpuPortLcd.dot_picture (absCore p.toCore) p.render (absFifo p.fifo) (absVideo v) ∧
    (Ratboy.Ppu.Ppu.dot p v).1.render = p.render :=
  dot_link p v (dotL_of keeps _ (n := 7) h.ok)

end Port


/-! ## The functions of lcd.rt without run hypotheses -/

section Lcd
open Ratboy.Ppu.LinkLcdRegs Ratboy.Ppu.LinkLcdWrite

/-- `LCD::update`. -/
theorem catch_up_ok (p : Core) (cc : UInt64) (h : LcdOk p) :
    absCore (Lcd.update p cc) = PpuLcd.catch_up (absCore p) cc.toNat :=
  catchL_of keeps p cc (n := 7) h.ok

theorem m0_time_ok (p : Core) (cc : UInt64) (h : LcdOk p) :
    (absCore (Lcd.m0_time_of_current_line p cc).1, (Lcd.m0_time_of_current_line p cc).2.toNat) =
      PpuLcd.m0_time (absCore p) cc.toNat :=
  Ratboy.Ppu.LinkLcdOps.m0_time_link p cc h.ly (fun _ => catchL_of keeps p cc h.ok)

theorem vram_readable_ok (p : Core) (cc : UInt64) (h : LcdOk p) :
    (absCore (Lcd.vram_readable p cc).1, (Lcd.vram_readable p cc).2) = PpuLcd.vram_readable (absCore p) cc.toNat :=
  Ratboy.Ppu.LinkLcdOps.vram_readable_link p cc h.ly (catchL_of keeps p cc h.ok)
    (fun _ => catchL_of keeps _ cc (ok_update keeps p cc (n := 1) (h.ok.mono (by omega))))

theorem vram_writable_ok (p : Core) (cc : UInt64) (h : LcdOk p) :
    (absCore (Lcd.vram_writable p cc).1, (Lcd.vram_writable p cc).2) = PpuLcd.vram_writable (absCore p) cc.toNat :=
  Ratboy.Ppu.LinkLcdOps.vram_writable_link p cc h.ly (catchL_of keeps p cc h.ok)
    (fun _ => catchL_of keeps _ cc (ok_update keeps p cc (n := 1) (h.ok.mono (by omega))))

theorem cgbp_accessible_ok (p : Core) (cc : UInt64) (h : LcdOk p) :
    (absCore (Lcd.cgbp_accessible p cc).1, (Lcd.cgbp_accessible p cc).2) = PpuLcd.cgbp_accessible (absCore p) cc.toNat :=
  Ratboy.Ppu.LinkLcdOps.cgbp_accessible_link p cc h.ly (catchL_of keeps p cc h.ok)
    (fun _ => catchL_of keeps _ cc (ok_update keeps p cc (n := 1) (h.ok.mono (by omega))))

theorem oam_readable_ok (p : Core) (cc : UInt64) (h : LcdOk p) :
    (absCore (Lcd.oam_readable p cc).1, (Lcd.oam_readable p cc).2) = PpuLcd.oam_readable (absCore p) cc.toNat :=
  Ratboy.Ppu.LinkLcdOps.oam_readable_link p cc h.ly (catchL_of keeps p cc h.ok)
    (fun _ => catchL_of keeps _ cc (ok_update keeps p cc (n := 1) (h.ok.mono (by omega))))

theorem oam_writable_ok (p : Core) (cc : UInt64) (h : LcdOk p) :
    (absCore (Lcd.oam_writable p cc).1, (Lcd.oam_writable p cc).2) = PpuLcd.oam_writable (absCore p) cc.toNat :=
  Ratboy.Ppu.LinkLcdOps.oam_writable_link p cc h.ly (catchL_of keeps p cc h.ok)
    (fun _ => catchL_of keeps _ cc (ok_update keeps p cc (n := 1) (h.ok.mono (by omega))))

theorem is_hdma_period_ok (p : Core) (cc : UInt64) (h : LcdOk p) :
    (absCore (Lcd.is_hdma_period p cc).1, (Lcd.is_hdma_period p cc).2) = PpuLcd.is_hdma_period (absCore p) cc.toNat :=
  Ratboy.Ppu.LinkLcdOps.is_hdma_period_link p cc h.ly (catchL_of keeps p cc h.ok)
    (fun _ => catchL_of keeps _ cc (ok_update keeps p cc (n := 1) (h.ok.mono (by omega))))

theorem lcd_enable_hdma_ok (p : Core) (h : LcdOk p) :
    absCore (Lcd.enable_hdma p) = PpuLcd.enable_hdma (absCore p) :=
  Ratboy.Ppu.LinkLcdOps.enable_hdma_link p h.ly (catchL_of keeps p _ h.ok)
    (fun _ => catchL_of keeps _ _ (ok_update keeps p _ (n := 1) (h.ok.mono (by omega))))

theorem get_stat_ok (p : Core) (lyc : UInt8) (cc : UInt64) (h : LcdOk p) :
    (absCore (Lcd.get_stat p lyc cc).1, (Lcd.get_stat p lyc cc).2.toNat) =
      PpuLcd.get_stat (absCore p) lyc.toNat cc.toNat :=
  get_stat_link p lyc cc h.ly (m0L_of keeps p cc (n := 6) h.ok)

theorem get_ly_reg_ok (p : Core) (cc : UInt64) (h : LcdOk p) :
    (absCore (Lcd.get_ly_reg p cc).1, (Lcd.get_ly_reg p cc).2.toNat) =
      PpuLcd.get_ly_reg (absCore p) cc.toNat :=
  get_ly_reg_link p cc (fun _ => catchL_of keeps p cc h.ok)

theorem cpu_read_ok (p : Core) (addr : UInt16) (h : LcdOk p) :
    (absCore (Lcd.cpu_read p addr).1, (Lcd.cpu_read p addr).2.toNat) =
      PpuLcd.cpu_read (absCore p) addr.toNat :=
  cpu_read_link p addr h.ly (readL_of keeps p addr (n := 6) h.ok)

/-- `cpu_write`; `p.cc < 2^60` is the clock room. -/
theorem cpu_write_ok (p : Core) (addr : UInt16) (v : UInt8) (h : LcdOk p) (hcc : p.cc.toNat < 2 ^ 60) :
    absCore (Lcd.cpu_write p addr v) = PpuLcd.cpu_write (absCore p) addr.toNat v.toNat :=
  cpu_write_link p addr v h.ly (by omega) (writeL_of keeps p addr v (n := 4) h.ok)

/-- `speed_change`: the frame position after the catch-up stays a hypothesis. -/
theorem speed_change_ok (p : Core) (cc : UInt64) (h : LcdOk p)
    (hv : (speed_vc (Lcd.update p cc)).toNat < 70224) :
    absCore (Lcd.speed_change p cc) = PpuLcd.speed_change (absCore p) cc.toNat :=
  speed_change_link p cc (catchL_of keeps p cc h.ok) hv

/-- `LinkOamBug.trigger_link` with its LCD hypotheses discharged. -/
theorem trigger_ok (p : Core) (addr : UInt16) (kind : UInt8) (h : LcdOk p) :
    absCore (Ratboy.Ppu.OamBug.trigger p addr kind) =
      PpuOamBug.trigger (absCore p) addr.toNat kind.toNat := by
  let q : Core := { p with accessed_oam_row := Ratboy.Ppu.OamBug.accessed_row p }
  have hq : Ok 8 q := h.ok.ko (Ko.of rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  exact Ratboy.Ppu.LinkPortLcd.trigger_link_lcd p addr kind q rfl h.ly (m0L_of keeps q q.cc (n := 6) hq)
    (m0L_of keeps _ q.cc (n := 4) (ok_oam_writable keeps q q.cc hq))

end Lcd

end Ratboy.Ppu.LinkLcdOk
