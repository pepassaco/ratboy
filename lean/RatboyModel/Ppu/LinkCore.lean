/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Ppu.Ppu
import RatboyModel.Ppu.AbsCore
import RatboyModel.Spec.PpuLycnt
import RatboyModel.Spec.PpuIrqs
/-! # The formal link of the timing core (crates/ppu)

The chain (docs/lean.md, "The formal link"): each Rattle function of the timing core carries an
`ensures` saying it computes its specification (`crates/ppu/specs/Ppu*.antt`, proved by the Rattle
compiler); `tools/lean/export.py` translates the specifications to `RatboyModel/Spec/Ppu*.lean`; and
here the model of `RatboyModel/Ppu/` is proved equal to them through `PortLink.absCore` (the Lean
twin of `specs/PpuAbs.antt`).

Linked: `lycnt.rt` (all functions, `Render.shl_ds`) and `irqs.rt` (all functions). -/

namespace Ratboy.Ppu.LinkCore


/- Older names, used by files this pass left alone. -/
theorem u8_beq (a b : UInt8) : (a == b) = Nat.beq a.toNat b.toNat := Ratboy.beq8 a b
theorem u8_and (a b : UInt8) : (a &&& b).toNat = Nat.land a.toNat b.toNat := Ratboy.and8 a b
theorem u16_beq (a b : UInt16) : (a == b) = Nat.beq a.toNat b.toNat := Ratboy.beq16 a b
open Ratboy.Ppu Ratboy.Ppu.PortLink
open RatboyModel.Spec

/-! ## Arithmetic -/

theorem sub_toNat (a b : UInt64) :
    (a - b).toNat = (a.toNat + 18446744073709551616 - b.toNat) % 18446744073709551616 := by
  rw [UInt64.toNat_sub]
  have := b.toNat_lt
  omega

theorem add_toNat (a b : UInt64) : (a + b).toNat = (a.toNat + b.toNat) % 18446744073709551616 := by
  rw [UInt64.toNat_add]

/-! ## lycnt.rt -/

theorem line_time_link (p : Core) :
    (Lycnt.line_time p).toNat = PpuLycnt.line_time (absCore p) := by
  simp only [Lycnt.line_time, PpuLycnt.line_time, absCore]
  cases p.ds <;> rfl

theorem line_cycles_link (p : Core) (cc : UInt64) :
    (Lycnt.line_cycles p cc).toNat = PpuLycnt.line_cycles (absCore p) cc.toNat := by
  have := p.ly_time.toNat_lt
  have := cc.toNat_lt
  simp only [Lycnt.line_cycles, PpuLycnt.line_cycles, PpuLycnt.sub64, PpuLycnt.w64, absCore]
  cases p.ds
  · simp only [Bool.false_eq_true, if_false, UInt64.toNat_toUInt32, sub_toNat, UInt64.reduceToNat]
  · simp only [if_true, UInt64.toNat_toUInt32, sub_toNat, UInt64.toNat_shiftRight,
      UInt64.reduceToNat, Nat.shiftRight_eq_div_pow]

theorem frame_cycles_link (p : Core) (cc : UInt64) :
    (Lycnt.frame_cycles p cc).toNat = PpuLycnt.frame_cycles (absCore p) cc.toNat := by
  have h := line_cycles_link p cc
  simp only [Lycnt.frame_cycles, PpuLycnt.frame_cycles, add_toNat, UInt64.toNat_mul,
    UInt8.toNat_toUInt64, UInt32.toNat_toUInt64, h]
  simp only [absCore, UInt64.reduceToNat]
  have := p.ly.toNat_lt
  have : PpuLycnt.line_cycles (absCore p) cc.toNat < 4294967296 := by
    simp only [PpuLycnt.line_cycles]; exact Nat.mod_lt _ (by decide)
  simp only [absCore] at this
  omega

theorem absCore_ly (p : Core) (a : UInt8) (b : UInt64) :
    absCore { p with ly := a, ly_time := b } = { absCore p with ly := a.toNat, ly_time := b.toNat } :=
  rfl

theorem ly_step (x : UInt8) :
    (if (x + 1).toUInt64 == LINES_PER_FRAME then (0 : UInt8) else x + 1).toNat =
      (match Nat.beq ((x.toNat + 1) % 256) 154 with | true => 0 | false => (x.toNat + 1) % 256) := by
  have hx := x.toNat_lt
  have e1 : (x + 1).toNat = (x.toNat + 1) % 256 := by simp [UInt8.toNat_add]
  have e2 : ((x + 1).toUInt64 == LINES_PER_FRAME) = Nat.beq ((x.toNat + 1) % 256) 154 := by
    rw [← e1]
    cases h : Nat.beq (x + 1).toNat 154
    · have h' : (x + 1).toNat ≠ 154 := Nat.ne_of_beq_eq_false h
      apply Bool.eq_false_iff.mpr
      intro hb
      apply h'
      have := congrArg UInt64.toNat (beq_iff_eq.mp hb)
      simpa [LINES_PER_FRAME] using this
    · have h' : (x + 1).toNat = 154 := Nat.eq_of_beq_eq_true h
      apply beq_iff_eq.mpr
      apply UInt64.toNat_inj.mp
      simp [LINES_PER_FRAME]; omega
  rw [e2]
  cases Nat.beq ((x.toNat + 1) % 256) 154
  · simp only [Bool.false_eq_true, if_false, e1]
  · simp only [if_true]; rfl

theorem ly_event_link (p : Core) : absCore (Lycnt.ly_event p) = PpuLycnt.ly_event (absCore p) := by
  have e : Lycnt.ly_event p =
      { p with ly := if (p.ly + 1).toUInt64 == LINES_PER_FRAME then 0 else p.ly + 1,
               ly_time := p.ly_time + Lycnt.line_time p } := by
    simp only [Lycnt.ly_event]; split <;> rfl
  rw [e, absCore_ly, ly_step, add_toNat, line_time_link]
  rfl

theorem w64_add (a b : UInt64) : (a + b).toNat = PpuLycnt.w64 (a.toNat + b.toNat) := by
  simp only [PpuLycnt.w64, add_toNat]

theorem sub64_link (a b : UInt64) : (a - b).toNat = PpuLycnt.sub64 a.toNat b.toNat := by
  simp only [PpuLycnt.sub64, PpuLycnt.w64]; exact sub_toNat a b

theorem shl_ds_link (p : Core) (x : UInt64) :
    (Render.shl_ds p x).toNat = PpuLycnt.shl_ds (absCore p) x.toNat := by
  simp only [Render.shl_ds, PpuLycnt.shl_ds, PpuLycnt.w64, absCore]
  cases p.ds
  · rfl
  · simp only [if_true, add_toNat]

theorem u64_blt (a b : UInt64) : decide (a < b) = Nat.blt a.toNat b.toNat := by
  cases h : Nat.blt a.toNat b.toNat
  · apply decide_eq_false
    intro hc
    have := Nat.blt_eq.mpr (UInt64.lt_iff_toNat_lt.mp hc)
    rw [h] at this; exact Bool.noConfusion this
  · exact decide_eq_true (UInt64.lt_iff_toNat_lt.mpr (Nat.blt_eq.mp h))

/-- A model `if a < b` is the specification's `match Nat.blt`. -/
theorem u64_ite {α : Sort u} (a b : UInt64) (x y : α) :
    (if a < b then x else y) = cond (Nat.blt a.toNat b.toNat) x y := by
  rw [← u64_blt]
  by_cases h : a < b
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

/-- `if`, as a plain (not reducible) function. -/
def pick (b : Bool) (x y : Nat) : Nat := if b = true then x else y

/-- The "wrap the event into the next period" step shared by the two `next_*_cycle`. -/
theorem wrap_link (tmp per cc : UInt64) :
    (if tmp - cc > per then tmp - per else tmp).toNat =
      pick (Nat.blt per.toNat (PpuLycnt.sub64 tmp.toNat cc.toNat))
        (PpuLycnt.sub64 tmp.toNat per.toNat) tmp.toNat := by
  rw [← sub64_link, ← sub64_link]
  show (if per < tmp - cc then tmp - per else tmp).toNat = _
  rw [u64_ite]
  cases Nat.blt per.toNat (tmp - cc).toNat <;> simp only [pick, cond_true, cond_false, Bool.false_eq_true, if_true, if_false]

/-! ### `next_line_cycle`, `next_frame_cycle`

Their specifications branch on `Nat.blt .. (sub64 ..)`, and `sub64` adds `2^64`. A definitional
comparison of the specification with a restatement of its body makes the kernel evaluate that
discriminant and overflow its stack. So the body is restated verbatim (identical terms), and the
matchers are then replaced by rewriting closed equations between functions. -/

theorem match_pick : @PpuLycnt.shl_ds.match_1 (fun _ => Nat) = fun b x y => pick b (x ()) (y ()) := by
  funext b x y; cases b <;> rfl

theorem match_args :
    @PpuLycnt.next_line_cycle.match_1 (fun _ _ _ => Nat) = fun x y z F => F x y z := rfl

theorem next_line_cycle_body : PpuLycnt.next_line_cycle = fun x y z =>
    PpuLycnt.next_line_cycle.match_1 (fun _ _ _ => Nat) x y z fun p lc t =>
      have tmp := PpuLycnt.w64 (p.ly_time + PpuLycnt.shl_ds p lc)
      PpuLycnt.shl_ds.match_1 (fun _ => Nat) ((PpuLycnt.line_time p).blt (PpuLycnt.sub64 tmp t))
        (fun _ => PpuLycnt.sub64 tmp (PpuLycnt.line_time p)) fun _ => tmp := rfl

theorem next_frame_cycle_body : PpuLycnt.next_frame_cycle = fun x y z =>
    PpuLycnt.next_line_cycle.match_1 (fun _ _ _ => Nat) x y z fun p fc t =>
      have tmp := PpuLycnt.w64 (p.ly_time + PpuLycnt.shl_ds p ((153 - p.ly) * 456 + fc))
      have frame := PpuLycnt.shl_ds p 70224
      PpuLycnt.shl_ds.match_1 (fun _ => Nat) (frame.blt (PpuLycnt.sub64 tmp t))
        (fun _ => PpuLycnt.sub64 tmp frame) fun _ => tmp := rfl

theorem next_line_cycle_spec : PpuLycnt.next_line_cycle = fun q lc t =>
    pick (Nat.blt (PpuLycnt.line_time q)
        (PpuLycnt.sub64 (PpuLycnt.w64 (q.ly_time + PpuLycnt.shl_ds q lc)) t))
      (PpuLycnt.sub64 (PpuLycnt.w64 (q.ly_time + PpuLycnt.shl_ds q lc)) (PpuLycnt.line_time q))
      (PpuLycnt.w64 (q.ly_time + PpuLycnt.shl_ds q lc)) := by
  refine next_line_cycle_body.trans ?_
  rw [match_args, match_pick]

theorem next_frame_cycle_spec : PpuLycnt.next_frame_cycle = fun q fc t =>
    pick (Nat.blt (PpuLycnt.shl_ds q 70224)
        (PpuLycnt.sub64 (PpuLycnt.w64 (q.ly_time + PpuLycnt.shl_ds q ((153 - q.ly) * 456 + fc))) t))
      (PpuLycnt.sub64 (PpuLycnt.w64 (q.ly_time + PpuLycnt.shl_ds q ((153 - q.ly) * 456 + fc)))
        (PpuLycnt.shl_ds q 70224))
      (PpuLycnt.w64 (q.ly_time + PpuLycnt.shl_ds q ((153 - q.ly) * 456 + fc))) := by
  refine next_frame_cycle_body.trans ?_
  rw [match_args, match_pick]

theorem next_line_cycle_link (p : Core) (lc cc : UInt64) :
    (Lycnt.next_line_cycle p lc cc).toNat =
      PpuLycnt.next_line_cycle (absCore p) lc.toNat cc.toNat := by
  have htmp : (p.ly_time + Render.shl_ds p lc).toNat =
      PpuLycnt.w64 ((absCore p).ly_time + PpuLycnt.shl_ds (absCore p) lc.toNat) := by
    rw [w64_add, shl_ds_link]; simp only [absCore]
  rw [congrFun (congrFun (congrFun next_line_cycle_spec _) _) _, ← htmp, ← line_time_link]
  exact wrap_link (p.ly_time + Render.shl_ds p lc) (Lycnt.line_time p) cc

theorem next_frame_cycle_link (p : Core) (fc cc : UInt64) (hly : p.ly.toNat ≤ 153) :
    (Lycnt.next_frame_cycle p fc cc).toNat =
      PpuLycnt.next_frame_cycle (absCore p) fc.toNat cc.toNat := by
  have hfc := fc.toNat_lt
  have ha : ((153 - p.ly.toUInt64) * 456 + fc).toNat =
      ((153 - p.ly.toNat) * 456 + fc.toNat) % 18446744073709551616 := by
    simp only [add_toNat, UInt64.toNat_mul, sub_toNat, UInt8.toNat_toUInt64, UInt64.reduceToNat]
    omega
  have htmp : (p.ly_time + Render.shl_ds p ((153 - p.ly.toUInt64) * 456 + fc)).toNat =
      PpuLycnt.w64 ((absCore p).ly_time + PpuLycnt.shl_ds (absCore p)
        ((153 - (absCore p).ly) * 456 + fc.toNat)) := by
    have e1 : (absCore p).ly = p.ly.toNat := by simp only [absCore]
    have e2 : (absCore p).ly_time = p.ly_time.toNat := by simp only [absCore]
    have e3 : (absCore p).ds = p.ds := by simp only [absCore]
    rw [add_toNat, shl_ds_link, ha, e1, e2]
    simp only [PpuLycnt.shl_ds, PpuLycnt.w64, e3]
    generalize (153 - p.ly.toNat) * 456 + fc.toNat = s
    cases p.ds <;> dsimp only <;> omega
  have hframe : (Render.shl_ds p FRAME_CYCLES).toNat = PpuLycnt.shl_ds (absCore p) 70224 := by
    have e : FRAME_CYCLES.toNat = 70224 := by simp [FRAME_CYCLES]
    rw [shl_ds_link, e]
  rw [congrFun (congrFun (congrFun next_frame_cycle_spec _) _) _, ← htmp, ← hframe]
  exact wrap_link (p.ly_time + Render.shl_ds p ((153 - p.ly.toUInt64) * 456 + fc))
    (Render.shl_ds p FRAME_CYCLES) cc

theorem reset_link (p : Core) (vc lu : UInt64) :
    absCore (Lycnt.reset p vc lu) = PpuLycnt.reset (absCore p) vc.toNat lu.toNat := by
  have hvc := vc.toNat_lt
  have hq : (vc / 456).toNat = vc.toNat / 456 := by
    rw [UInt64.toNat_div]; rfl
  have hrest : (456 - (vc - vc / 456 * 456)).toNat = 456 - (vc.toNat - vc.toNat / 456 * 456) := by
    simp only [sub_toNat, UInt64.toNat_mul, hq, UInt64.reduceToNat]
    omega
  have e : Lycnt.reset p vc lu =
      { p with ly := (vc / 456).toUInt8,
               ly_time := lu + Render.shl_ds p (456 - (vc - vc / 456 * 456)) } := rfl
  have h1 : (vc / 456).toUInt8.toNat = vc.toNat / 456 % 256 := by
    rw [UInt64.toNat_toUInt8, hq]
  rw [e, absCore_ly, h1, add_toNat, shl_ds_link, hrest]
  rfl

/-! ## irqs.rt -/

theorem bool_set! (a : Array Bool) (i : Nat) (v : Bool) :
    (a.set! i v).toList = a.toList.set i v := by
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]

theorem u64_beq (a b : UInt64) : (a == b) = Nat.beq a.toNat b.toNat := by
  cases h : Nat.beq a.toNat b.toNat
  · apply Bool.eq_false_iff.mpr
    intro hb
    exact Nat.ne_of_beq_eq_false h (congrArg UInt64.toNat (beq_iff_eq.mp hb))
  · exact beq_iff_eq.mpr (UInt64.toNat_inj.mp (Nat.eq_of_beq_eq_true h))

theorem bit_or_ne (x y m : UInt8) :
    ((x ||| y) &&& m != 0) = !(Nat.beq (Nat.land (Nat.lor x.toNat y.toNat) m.toNat) 0) := by
  rw [Ratboy.some8, UInt8.toNat_or]; rfl

theorem evAt_link (p : Core) (i : Nat) : (p.evAt i).toNat = PpuIrqs.ev_at (absCore p) i := by
  have hg : ∀ (l : List Nat) (i : Nat), RatboyModel.Prelude.listGetElem? l i = l[i]? := by
    intro l
    induction l with
    | nil => intro i; cases i <;> rfl
    | cons a l ih =>
      intro i
      cases i with
      | zero => rfl
      | succ i => rw [List.getElem?_cons_succ]; exact ih i
  show (p.ev.getD i DISABLED).toNat =
    PpuIrqs.opt_time (RatboyModel.Prelude.listGetElem? (p.ev.toList.map UInt64.toNat) i)
  rw [hg, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  cases p.ev[i]?
  · show DISABLED.toNat = PpuIrqs.disabled
    simp [DISABLED, PpuIrqs.disabled]
  · rfl

theorem schedule_link (p : Core) (stat lyc : UInt8) (cc : UInt64) (hly : p.ly.toNat ≤ 153) :
    (Irqs.schedule p stat lyc cc).toNat =
      PpuIrqs.schedule (absCore p) stat.toNat lyc.toNat cc.toNat := by
  have hl := lyc.toNat_lt
  have hc : (stat &&& 0x40 != 0 && decide (lyc.toUInt64 < LINES_PER_FRAME)) =
      (!(Nat.beq (Nat.land stat.toNat 64) 0) && Nat.blt lyc.toNat 154) := by
    rw [Ratboy.some8, u64_blt, UInt8.toNat_toUInt64]
    simp [LINES_PER_FRAME]
  have hz : (lyc != 0) = !(Nat.beq lyc.toNat 0) := by
    unfold bne; rw [Ratboy.beq8]; rfl
  simp only [Irqs.schedule, PpuIrqs.schedule]
  rw [hc, hz]
  cases (!(Nat.beq (Nat.land stat.toNat 64) 0) && Nat.blt lyc.toNat 154)
  · simp only [Bool.false_eq_true, if_false]
    simp [DISABLED, PpuIrqs.disabled]
  · simp only [if_true]
    rw [next_frame_cycle_link p _ cc hly]
    congr 1
    cases h : Nat.beq lyc.toNat 0
    · have h' : lyc.toNat ≠ 0 := Nat.ne_of_beq_eq_false h
      show (lyc.toUInt64 * 456 - 2).toNat = lyc.toNat * 456 - 2
      simp only [sub_toNat, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.reduceToNat]
      omega
    · rfl

theorem blocked_by_m2_or_m1_link (ly stat : UInt8) :
    Irqs.blocked_by_m2_or_m1 ly stat = PpuIrqs.blocked_by_m2_or_m1 ly.toNat stat.toNat := by
  have hc : (decide (ly ≤ 144) && decide (ly > 0)) =
      (Nat.ble ly.toNat 144 && Nat.blt 0 ly.toNat) := by
    have h1 : decide (ly ≤ 144) = Nat.ble ly.toNat 144 := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq, UInt8.le_iff_toNat_le]; rfl
    have h2 : decide (ly > 0) = Nat.blt 0 ly.toNat := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq, gt_iff_lt, UInt8.lt_iff_toNat_lt]; rfl
    rw [h1, h2]
  simp only [Irqs.blocked_by_m2_or_m1, PpuIrqs.blocked_by_m2_or_m1]
  rw [hc, Ratboy.some8, Ratboy.some8]
  cases (Nat.ble ly.toNat 144 && Nat.blt 0 ly.toNat) <;> rfl

theorem match_pick_irqs :
    @PpuIrqs.schedule.match_1 (fun _ => Nat) = fun b x y => pick b (x ()) (y ()) := by
  funext b x y; cases b <;> rfl

theorem match_args_irqs :
    @PpuIrqs.schedule.match_3 (fun _ _ _ _ => PpuState.PpuCore) = fun a b c d F => F a b c d := rfl

/-- `regChange`'s specification, its `match`es as `pick` (see `next_line_cycle_spec`). -/
theorem lyc_reg_change_spec : PpuIrqs.lyc_reg_change = fun p stat lyc t =>
    have time_src := PpuIrqs.schedule p stat lyc t
    have lyc_time := pick (time_src.blt p.lyc_time) time_src p.lyc_time
    have ahead := PpuLycnt.w64 (lyc_time + 18446744073709551616 - t)
    have lyc_cur := pick p.cgb
      (pick (((pick p.ds 10 6).blt ahead).or ((time_src.beq lyc_time).not.and (Nat.blt 2 ahead)))
        lyc p.lyc_cur)
      (pick ((Nat.blt 4 ahead).or (time_src.beq lyc_time).not) lyc p.lyc_cur)
    have lyc_stat_cur := pick p.cgb (pick (Nat.blt 2 ahead) stat p.lyc_stat_cur) stat
    { p with lyc_stat_src := stat, lyc_src := lyc, lyc_time := lyc_time, lyc_cur := lyc_cur,
             lyc_stat_cur := lyc_stat_cur } := by
  delta PpuIrqs.lyc_reg_change
  rw [match_args_irqs, match_pick_irqs]

theorem pick_ite (b : Bool) (x y : UInt8) : pick b x.toNat y.toNat = (if b = true then x else y).toNat := by
  cases b <;> rfl

set_option linter.unusedSimpArgs false in
/-- The model's `regChange` as one record update. -/
theorem lyc_reg_change_eq (p : Core) (stat lyc : UInt8) (cc ts lt : UInt64)
    (hts : ts = Irqs.schedule p stat lyc cc)
    (hlt : lt = if ts < p.lyc_time then ts else p.lyc_time) :
    Irqs.lyc_reg_change p stat lyc cc =
      { p with
        lyc_stat_src := stat, lyc_src := lyc, lyc_time := lt,
        lyc_cur :=
          if (if p.cgb then
                (decide (lt - cc > if p.ds then 10 else 6) || (ts != lt && decide (lt - cc > 2)))
              else (decide (lt - cc > 4) || ts != lt)) = true then lyc else p.lyc_cur,
        lyc_stat_cur :=
          if p.cgb then (if lt - cc > 2 then stat else p.lyc_stat_cur) else stat } := by
  unfold Irqs.lyc_reg_change
  rw [← hts]
  have h1 : (if ts < p.lyc_time then
        { { p with lyc_stat_src := stat, lyc_src := lyc } with lyc_time := ts }
      else { p with lyc_stat_src := stat, lyc_src := lyc }) =
      { p with lyc_stat_src := stat, lyc_src := lyc, lyc_time := lt } := by
    rw [hlt]; split <;> rfl
  simp only [h1]
  cases hg : p.cgb
  · simp only [Bool.false_eq_true, if_false]
    by_cases c : (decide (lt - cc > 4) || ts != lt) = true
    · simp only [if_pos c, hg, Bool.false_eq_true, if_false, if_true]
    · simp only [if_neg c, hg, Bool.false_eq_true, if_false, if_true]
  · simp only [if_true]
    by_cases c : (decide (lt - cc > if p.ds then 10 else 6) ||
        (ts != lt && decide (lt - cc > 2))) = true
    · by_cases d : lt - cc > 2
      · simp only [if_pos c, if_pos d, hg, if_true]
      · simp only [if_pos c, if_neg d, hg, if_true]
    · by_cases d : lt - cc > 2
      · simp only [if_neg c, if_pos d, hg, if_true]
      · simp only [if_neg c, if_neg d, hg, if_true]

theorem lyc_reg_change_link (p : Core) (stat lyc : UInt8) (cc : UInt64) (hly : p.ly.toNat ≤ 153) :
    absCore (Irqs.lyc_reg_change p stat lyc cc) =
      PpuIrqs.lyc_reg_change (absCore p) stat.toNat lyc.toNat cc.toNat := by
  have hs := schedule_link p stat lyc cc hly
  generalize hts : Irqs.schedule p stat lyc cc = ts at hs
  generalize hlt : (if ts < p.lyc_time then ts else p.lyc_time) = lt
  have htime : pick (Nat.blt ts.toNat p.lyc_time.toNat) ts.toNat p.lyc_time.toNat = lt.toNat := by
    rw [← hlt, u64_ite]
    cases Nat.blt ts.toNat p.lyc_time.toNat <;> rfl
  have hahead : PpuLycnt.w64 (lt.toNat + 18446744073709551616 - cc.toNat) = (lt - cc).toNat := by
    rw [sub64_link]; simp only [PpuLycnt.sub64]
  have hgt : ∀ a k : UInt64, decide (a > k) = Nat.blt k.toNat a.toNat := fun a k => u64_blt k a
  have hne : (ts != lt) = (Nat.beq ts.toNat lt.toNat).not := by
    unfold bne; rw [u64_beq]
  have h10 : pick p.ds 10 6 = (if p.ds then (10 : UInt64) else 6).toNat := by
    cases p.ds <;> rfl
  have hcur : pick p.cgb
        (pick (((pick p.ds 10 6).blt (lt - cc).toNat).or
            ((Nat.beq ts.toNat lt.toNat).not.and (Nat.blt 2 (lt - cc).toNat))) lyc.toNat p.lyc_cur.toNat)
        (pick ((Nat.blt 4 (lt - cc).toNat).or (Nat.beq ts.toNat lt.toNat).not) lyc.toNat p.lyc_cur.toNat) =
      (if (if p.cgb then
            (decide (lt - cc > if p.ds then 10 else 6) || (ts != lt && decide (lt - cc > 2)))
          else (decide (lt - cc > 4) || ts != lt)) = true then lyc else p.lyc_cur).toNat := by
    have c1 : (decide (lt - cc > if p.ds then 10 else 6) || (ts != lt && decide (lt - cc > 2))) =
        (((pick p.ds 10 6).blt (lt - cc).toNat).or
          ((Nat.beq ts.toNat lt.toNat).not.and (Nat.blt 2 (lt - cc).toNat))) := by
      rw [h10, hgt, hgt, hne]; rfl
    have c2 : (decide (lt - cc > 4) || ts != lt) =
        ((Nat.blt 4 (lt - cc).toNat).or (Nat.beq ts.toNat lt.toNat).not) := by
      rw [hgt, hne]; rfl
    rw [c1, c2, pick_ite, pick_ite]
    cases p.cgb <;> simp only [pick, Bool.false_eq_true, if_false, if_true]
  have hst : pick p.cgb (pick (Nat.blt 2 (lt - cc).toNat) stat.toNat p.lyc_stat_cur.toNat) stat.toNat =
      (if p.cgb then (if lt - cc > 2 then stat else p.lyc_stat_cur) else stat).toNat := by
    have c : (lt - cc > 2) = (Nat.blt 2 (lt - cc).toNat = true) := by
      rw [Nat.blt_eq]; exact propext UInt64.lt_iff_toNat_lt
    simp only [c]
    rw [pick_ite]
    cases p.cgb <;> simp only [pick, Bool.false_eq_true, if_false, if_true]
  rw [lyc_reg_change_eq p stat lyc cc ts lt hts.symm hlt.symm,
    congrFun (congrFun (congrFun (congrFun lyc_reg_change_spec _) _) _) _]
  have e1 : (absCore p).lyc_time = p.lyc_time.toNat := by simp only [absCore]
  have e2 : (absCore p).cgb = p.cgb := by simp only [absCore]
  have e3 : (absCore p).ds = p.ds := by simp only [absCore]
  have e4 : (absCore p).lyc_cur = p.lyc_cur.toNat := by simp only [absCore]
  have e5 : (absCore p).lyc_stat_cur = p.lyc_stat_cur.toNat := by simp only [absCore]
  dsimp only
  simp only [← hs, e1, e2, e3, e4, e5, htime, hahead]
  rw [hcur, hst]
  rfl

theorem lyc_stat_change_link (p : Core) (stat : UInt8) (cc : UInt64) (hly : p.ly.toNat ≤ 153) :
    absCore (Irqs.lyc_stat_change p stat cc) =
      PpuIrqs.lyc_stat_change (absCore p) stat.toNat cc.toNat :=
  lyc_reg_change_link p stat p.lyc_src cc hly

theorem lyc_lyc_change_link (p : Core) (lyc : UInt8) (cc : UInt64) (hly : p.ly.toNat ≤ 153) :
    absCore (Irqs.lyc_lyc_change p lyc cc) =
      PpuIrqs.lyc_lyc_change (absCore p) lyc.toNat cc.toNat :=
  lyc_reg_change_link p p.lyc_stat_src lyc cc hly

theorem lyc_do_event_flag_link (p : Core) :
    (Irqs.lyc_do_event p).2 = PpuIrqs.lyc_flag (absCore p) := by
  have hx := p.ly.toNat_lt
  have hcmp : (if p.ly.toUInt64 == LINES_PER_FRAME - 1 then (0 : UInt8) else p.ly + 1).toNat =
      (match Nat.beq p.ly.toNat 153 with | true => 0 | false => (p.ly.toNat + 1) % 256) := by
    have h153 : (LINES_PER_FRAME - 1).toNat = 153 := by simp [LINES_PER_FRAME]
    rw [u64_beq, h153, UInt8.toNat_toUInt64]
    cases Nat.beq p.ly.toNat 153
    · simp [UInt8.toNat_add]
    · rfl
  show (if (p.lyc_stat_cur ||| p.lyc_stat_src) &&& 0x40 != 0 then
      p.lyc_cur == (if p.ly.toUInt64 == LINES_PER_FRAME - 1 then (0 : UInt8) else p.ly + 1) &&
        !Irqs.blocked_by_m2_or_m1 p.lyc_cur p.lyc_stat_cur
    else false) =
    ((!(Nat.beq (Nat.land (Nat.lor p.lyc_stat_cur.toNat p.lyc_stat_src.toNat) 64) 0) &&
      Nat.beq p.lyc_cur.toNat
        (match Nat.beq p.ly.toNat 153 with | true => 0 | false => (p.ly.toNat + 1) % 256)) &&
      !PpuIrqs.blocked_by_m2_or_m1 p.lyc_cur.toNat p.lyc_stat_cur.toNat)
  rw [bit_or_ne, Ratboy.beq8, hcmp, blocked_by_m2_or_m1_link]
  have h64 : (0x40 : UInt8).toNat = 64 := rfl
  rw [h64]
  cases (!(Nat.beq (Nat.land (Nat.lor p.lyc_stat_cur.toNat p.lyc_stat_src.toNat) 64) 0)) <;> rfl

theorem lyc_do_event_state_link (p : Core) (hly : p.ly.toNat ≤ 153) :
    absCore (Irqs.lyc_do_event p).1 = PpuIrqs.lyc_do_event_state (absCore p) := by
  have h := schedule_link { p with lyc_cur := p.lyc_src, lyc_stat_cur := p.lyc_stat_src }
    p.lyc_stat_src p.lyc_src p.lyc_time hly
  show { absCore { p with lyc_cur := p.lyc_src, lyc_stat_cur := p.lyc_stat_src } with
      lyc_time := (Irqs.schedule { p with lyc_cur := p.lyc_src, lyc_stat_cur := p.lyc_stat_src }
        p.lyc_stat_src p.lyc_src p.lyc_time).toNat } = _
  rw [h]
  rfl

theorem lyc_reschedule_link (p : Core) (cc : UInt64) (hly : p.ly.toNat ≤ 153) :
    absCore (Irqs.lyc_reschedule p cc) = PpuIrqs.lyc_reschedule (absCore p) cc.toNat := by
  have ha := schedule_link p p.lyc_stat_cur p.lyc_cur cc hly
  have hb := schedule_link p p.lyc_stat_src p.lyc_src cc hly
  show { absCore p with
      lyc_time := (if Irqs.schedule p p.lyc_stat_cur p.lyc_cur cc <
          Irqs.schedule p p.lyc_stat_src p.lyc_src cc
        then Irqs.schedule p p.lyc_stat_cur p.lyc_cur cc
        else Irqs.schedule p p.lyc_stat_src p.lyc_src cc).toNat } =
    { absCore p with
      lyc_time :=
        (match Nat.blt (PpuIrqs.schedule (absCore p) p.lyc_stat_cur.toNat p.lyc_cur.toNat cc.toNat)
            (PpuIrqs.schedule (absCore p) p.lyc_stat_src.toNat p.lyc_src.toNat cc.toNat) with
          | true => PpuIrqs.schedule (absCore p) p.lyc_stat_cur.toNat p.lyc_cur.toNat cc.toNat
          | false => PpuIrqs.schedule (absCore p) p.lyc_stat_src.toNat p.lyc_src.toNat cc.toNat) }
  rw [← ha, ← hb, u64_ite]
  cases Nat.blt (Irqs.schedule p p.lyc_stat_cur p.lyc_cur cc).toNat
    (Irqs.schedule p p.lyc_stat_src p.lyc_src cc).toNat <;> rfl

theorem lyc_lcd_reset_link (p : Core) :
    absCore (Irqs.lyc_lcd_reset p) = PpuIrqs.lyc_lcd_reset (absCore p) := rfl

theorem min2_link (a b : UInt64) :
    (if a < b then a else b).toNat = PpuIrqs.min2 a.toNat b.toNat := by
  rw [u64_ite]
  unfold PpuIrqs.min2
  cases h : Nat.blt a.toNat b.toNat <;> simp only [h, cond_true, cond_false]

theorem min3_link (a b c : UInt64) :
    (Irqs.min3 a b c).toNat = PpuIrqs.min3 a.toNat b.toNat c.toNat := by
  show (if (if a < b then a else b) < c then (if a < b then a else b) else c).toNat =
    PpuIrqs.min2 (PpuIrqs.min2 a.toNat b.toNat) c.toNat
  rw [min2_link, min2_link]

theorem ms_lyc_change_link (p : Core) (lyc : UInt8) (cc : UInt64)
    (hcc : cc.toNat + 6 < 18446744073709551616) :
    absCore (Irqs.ms_lyc_change p lyc cc) =
      PpuIrqs.ms_lyc_change (absCore p) lyc.toNat cc.toNat := by
  have ht : (cc + (if p.cgb then 5 else 0) + 1 - (if p.ds then 1 else 0)).toNat =
      cc.toNat + (match p.cgb with | true => 5 | false => 0) + 1 -
        (match p.ds with | true => 1 | false => 0) := by
    cases p.cgb <;> cases p.ds <;>
      simp only [Bool.false_eq_true, if_false, if_true, sub_toNat, add_toNat, UInt64.reduceToNat] <;>
      omega
  have hf : (if p.evAt EV_M0IRQ < p.evAt EV_M2IRQ then p.evAt EV_M0IRQ else p.evAt EV_M2IRQ).toNat =
      PpuIrqs.min2 (PpuIrqs.ev_at (absCore p) 7) (PpuIrqs.ev_at (absCore p) 6) := by
    rw [min2_link, evAt_link, evAt_link]; rfl
  unfold Irqs.ms_lyc_change PpuIrqs.ms_lyc_change
  show absCore (if (cc + (if p.cgb then 5 else 0) + 1 - (if p.ds then 1 else 0)) <
        (if p.evAt EV_M0IRQ < p.evAt EV_M2IRQ then p.evAt EV_M0IRQ else p.evAt EV_M2IRQ)
      then { p with ms_lyc := lyc } else p) =
    (match Nat.blt (cc.toNat + (match p.cgb with | true => 5 | false => 0) + 1 -
          (match p.ds with | true => 1 | false => 0))
        (PpuIrqs.min2 (PpuIrqs.ev_at (absCore p) 7) (PpuIrqs.ev_at (absCore p) 6)) with
      | true => { absCore p with ms_lyc := lyc.toNat }
      | false => absCore p)
  rw [← ht, ← hf, u64_ite]
  cases Nat.blt (cc + (if p.cgb then 5 else 0) + 1 - (if p.ds then 1 else 0)).toNat
    (if p.evAt EV_M0IRQ < p.evAt EV_M2IRQ then p.evAt EV_M0IRQ else p.evAt EV_M2IRQ).toNat <;> rfl

theorem ms_stat_change_link (p : Core) (stat : UInt8) (cc : UInt64)
    (hcc : cc.toNat + 2 < 18446744073709551616) :
    absCore (Irqs.ms_stat_change p stat cc) =
      PpuIrqs.ms_stat_change (absCore p) stat.toNat cc.toNat := by
  have ht : (cc + (if p.cgb then 2 else 0)).toNat =
      cc.toNat + (match p.cgb with | true => 2 | false => 0) := by
    cases p.cgb <;>
      simp only [Bool.false_eq_true, if_false, if_true, add_toNat, UInt64.reduceToNat] <;>
      omega
  have hf : (Irqs.min3 (p.evAt EV_M0IRQ) (p.evAt EV_M1IRQ) (p.evAt EV_M2IRQ)).toNat =
      PpuIrqs.min3 (PpuIrqs.ev_at (absCore p) 7) (PpuIrqs.ev_at (absCore p) 2)
        (PpuIrqs.ev_at (absCore p) 6) := by
    rw [min3_link, evAt_link, evAt_link, evAt_link]; rfl
  unfold Irqs.ms_stat_change PpuIrqs.ms_stat_change
  show absCore (if (cc + (if p.cgb then 2 else 0)) <
        Irqs.min3 (p.evAt EV_M0IRQ) (p.evAt EV_M1IRQ) (p.evAt EV_M2IRQ)
      then { p with ms_stat := stat } else p) =
    (match Nat.blt (cc.toNat + (match p.cgb with | true => 2 | false => 0))
        (PpuIrqs.min3 (PpuIrqs.ev_at (absCore p) 7) (PpuIrqs.ev_at (absCore p) 2)
          (PpuIrqs.ev_at (absCore p) 6)) with
      | true => { absCore p with ms_stat := stat.toNat }
      | false => absCore p)
  rw [← ht, ← hf, u64_ite]
  cases Nat.blt (cc + (if p.cgb then 2 else 0)).toNat
    (Irqs.min3 (p.evAt EV_M0IRQ) (p.evAt EV_M1IRQ) (p.evAt EV_M2IRQ)).toNat <;> rfl

theorem ms_do_m0_state_link (p : Core) (ly stat lyc : UInt8) :
    absCore (Irqs.ms_do_m0 p ly stat lyc).1 =
      PpuIrqs.ms_set (absCore p) lyc.toNat stat.toNat := rfl

theorem ms_do_m0_flag_link (p : Core) (ly stat lyc : UInt8) :
    (Irqs.ms_do_m0 p ly stat lyc).2 =
      PpuIrqs.ms_do_m0_flag (absCore p) ly.toNat stat.toNat := by
  show ((stat ||| p.ms_stat) &&& 0x08 != 0 && (p.ms_stat &&& 0x40 == 0 || ly != p.ms_lyc)) =
    (!(Nat.beq (Nat.land (Nat.lor stat.toNat p.ms_stat.toNat) 8) 0) &&
      (Nat.beq (Nat.land p.ms_stat.toNat 64) 0 || !(Nat.beq ly.toNat p.ms_lyc.toNat)))
  have h : (ly != p.ms_lyc) = !(Nat.beq ly.toNat p.ms_lyc.toNat) := by
    unfold bne; rw [Ratboy.beq8]
  rw [bit_or_ne, Ratboy.zero8, h]; rfl

theorem ms_do_m1_state_link (p : Core) (stat : UInt8) :
    absCore (Irqs.ms_do_m1 p stat).1 =
      PpuIrqs.ms_set (absCore p) (absCore p).ms_lyc stat.toNat := rfl

theorem ms_do_m1_flag_link (p : Core) (stat : UInt8) :
    (Irqs.ms_do_m1 p stat).2 = PpuIrqs.ms_do_m1_flag (absCore p) stat.toNat := by
  show (stat &&& 0x10 != 0 && p.ms_stat &&& (0x20 ||| 0x08) == 0) =
    (!(Nat.beq (Nat.land stat.toNat 16) 0) && Nat.beq (Nat.land p.ms_stat.toNat 40) 0)
  rw [Ratboy.some8, Ratboy.zero8]; rfl

theorem ms_do_m2_state_link (p : Core) (ly stat lyc : UInt8) :
    absCore (Irqs.ms_do_m2 p ly stat lyc).1 =
      PpuIrqs.ms_set (absCore p) lyc.toNat stat.toNat := rfl

theorem ms_do_m2_flag_link (p : Core) (ly stat lyc : UInt8) :
    (Irqs.ms_do_m2 p ly stat lyc).2 = PpuIrqs.ms_do_m2_flag (absCore p) ly.toNat := by
  show (!(ly == 0 && p.ms_stat &&& 0x10 != 0) &&
      !(p.ms_stat &&& 0x40 != 0 && (if ly == 0 then (0 : UInt8) else ly - 1) == p.ms_lyc)) =
    (!(Nat.beq ly.toNat 0 && !(Nat.beq (Nat.land p.ms_stat.toNat 16) 0)) &&
      !(!(Nat.beq (Nat.land p.ms_stat.toNat 64) 0) &&
        Nat.beq (match Nat.beq ly.toNat 0 with | true => 0 | false => ly.toNat - 1) p.ms_lyc.toNat))
  have hz : (ly == 0) = Nat.beq ly.toNat 0 := by rw [Ratboy.beq8]; rfl
  have hprev : (if ly == 0 then (0 : UInt8) else ly - 1).toNat =
      (match Nat.beq ly.toNat 0 with | true => 0 | false => ly.toNat - 1) := by
    have := ly.toNat_lt
    rw [hz]
    cases h : Nat.beq ly.toNat 0
    · have h' : ly.toNat ≠ 0 := Nat.ne_of_beq_eq_false h
      have h1 : (1 : UInt8) ≤ ly := by
        rw [UInt8.le_iff_toNat_le]
        have : (1 : UInt8).toNat = 1 := rfl
        omega
      simp only [Bool.false_eq_true, if_false, UInt8.toNat_sub_of_le _ _ h1, UInt8.reduceToNat]
    · rfl
  rw [Ratboy.beq8 _ p.ms_lyc, hprev, hz, Ratboy.some8, Ratboy.some8]; rfl

end Ratboy.Ppu.LinkCore
