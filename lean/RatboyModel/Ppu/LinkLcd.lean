/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Lcd
import RatboyModel.Ppu.LinkCore
import RatboyModel.Spec.PpuLcd
import Lean.Elab.Term
/-! The formal link of `crates/ppu/src/lcd.rt`: the model of `Ppu/Lcd.lean` is equal to the
exported `specs/PpuLcd.antt` (docs/lean.md, "PPU link conventions"). -/

namespace Ratboy.Ppu.LinkLcd

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.LinkCore
open RatboyModel.Spec
open RatboyModel.Prelude

/-! ## Unfolding specifications whose `match` decides on 64-bit arithmetic

The kernel cannot compare such a definition with its body: it evaluates the condition and counts up
to 2^64 (`deep recursion`). The definitions are therefore unfolded by syntactic equalities only, and
their `match`es replaced by lemmas about the matchers with variables. -/

/-- The body of a definition compiled as `fun x … => matcher motive x … arm`: the `arm`. -/
elab "spec_arm% " n:ident : term => do
  let c ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let some v := (← Lean.getConstInfo c).value? | throwError "no value"
  let rec body : Lean.Expr → Lean.Expr
    | .lam _ _ b _ => body b
    | e => e
  return (body v).appArg!

/-- The value of a definition. -/
elab "spec_value% " n:ident : term => do
  let c ← Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let some v := (← Lean.getConstInfo c).value? | throwError "no value"
  return v

theorem match2 {α : Type} (h : PpuState.PpuCore → Nat → α) (p : PpuState.PpuCore) (a : Nat) :
    PpuLcd.time_to_next_ly.match_1 (fun _ _ => α) p a h = h p a := rfl

theorem match3 (h : PpuState.PpuCore → Nat → Nat → Nat) (p : PpuState.PpuCore) (a b : Nat) :
    PpuLycnt.next_line_cycle.match_1 (fun _ _ _ => Nat) p a b h = h p a b := rfl

theorem bool_lycnt {α : Type} (c : Bool) (a b : Unit → α) :
    PpuLycnt.shl_ds.match_1 (fun _ => α) c a b = bif c then a () else b () := by cases c <;> rfl

theorem bool_lcd {α : Type} (c : Bool) (a b : Unit → α) :
    PpuLcd.dsu.match_1 (fun _ => α) c a b = bif c then a () else b () := by cases c <;> rfl

theorem next_line_cycle_value :
    @PpuLycnt.next_line_cycle = spec_value% PpuLycnt.next_line_cycle := rfl
theorem next_frame_cycle_value :
    @PpuLycnt.next_frame_cycle = spec_value% PpuLycnt.next_frame_cycle := rfl
theorem time_to_next_ly_value : @PpuLcd.time_to_next_ly = spec_value% PpuLcd.time_to_next_ly := rfl
theorem mode2_irq_ly_value : @PpuLcd.mode2_irq_ly = spec_value% PpuLcd.mode2_irq_ly := rfl
theorem mode2_irq_flagged_value :
    @PpuLcd.mode2_irq_flagged = spec_value% PpuLcd.mode2_irq_flagged := rfl

theorem next_line_cycle_def (q : PpuState.PpuCore) (lc t : Nat) :
    PpuLycnt.next_line_cycle q lc t =
      (let tmp := PpuLycnt.w64 (q.ly_time + PpuLycnt.shl_ds q lc)
       bif Nat.blt (PpuLycnt.line_time q) (PpuLycnt.sub64 tmp t)
       then PpuLycnt.sub64 tmp (PpuLycnt.line_time q) else tmp) :=
  have h := congrFun (congrFun (congrFun next_line_cycle_value q) lc) t
  (h.trans (match3 (spec_arm% PpuLycnt.next_line_cycle) q lc t)).trans (bool_lycnt _ _ _)

theorem next_frame_cycle_def (q : PpuState.PpuCore) (fc t : Nat) :
    PpuLycnt.next_frame_cycle q fc t =
      (let tmp := PpuLycnt.w64 (q.ly_time + PpuLycnt.shl_ds q ((153 - q.ly) * 456 + fc))
       let frame := PpuLycnt.shl_ds q 70224
       bif Nat.blt frame (PpuLycnt.sub64 tmp t) then PpuLycnt.sub64 tmp frame else tmp) :=
  have h := congrFun (congrFun (congrFun next_frame_cycle_value q) fc) t
  (h.trans (match3 (spec_arm% PpuLycnt.next_frame_cycle) q fc t)).trans (bool_lycnt _ _ _)

theorem time_to_next_ly_def (q : PpuState.PpuCore) (t : Nat) :
    PpuLcd.time_to_next_ly q t =
      (let d := PpuLycnt.sub64 q.ly_time t % 4294967296
       bif Nat.blt d 2147483648 then Int.ofNat d else intDifference d 4294967296) :=
  have h := congrFun (congrFun time_to_next_ly_value q) t
  (h.trans (match2 (spec_arm% PpuLcd.time_to_next_ly) q t)).trans (bool_lcd _ _ _)

theorem mode2_irq_ly_def (q : PpuState.PpuCore) (t : Nat) :
    PpuLcd.mode2_irq_ly q t =
      (bif Nat.blt (PpuLycnt.sub64 q.ev_ly t) 16 then PpuLcd.inc_ly q.ly else q.ly) :=
  have h := congrFun (congrFun mode2_irq_ly_value q) t
  (h.trans (match2 (spec_arm% PpuLcd.mode2_irq_ly) q t)).trans (bool_lcd _ _ _)

theorem mode2_irq_flagged_def (q : PpuState.PpuCore) (t : Nat) :
    PpuLcd.mode2_irq_flagged q t =
      (let r := PpuIrqs.ms_set q q.lyc_src q.stat_reg
       bif PpuIrqs.ms_do_m2_flag q (PpuLcd.mode2_irq_ly q t) then PpuLcd.flag_irq r 2 t else r) :=
  have h := congrFun (congrFun mode2_irq_flagged_value q) t
  (h.trans (match2 (spec_arm% PpuLcd.mode2_irq_flagged) q t)).trans (bool_lcd _ _ _)

/-! ## Comparisons on the specification's side -/

theorem nbeq_of (a b : Nat) (c : Bool) (h : c = true ↔ a = b) : Nat.beq a b = c := by
  cases c
  · cases hb : Nat.beq a b
    · rfl
    · exact absurd (h.mpr (Nat.eq_of_beq_eq_true hb)) Bool.false_ne_true
  · rw [h.mp rfl]; exact Nat.beq_refl b

theorem nble_of (a b : Nat) (c : Bool) (h : c = true ↔ a ≤ b) : Nat.ble a b = c := by
  cases c
  · cases hb : Nat.ble a b
    · rfl
    · exact absurd (h.mpr (Nat.le_of_ble_eq_true hb)) Bool.false_ne_true
  · exact Nat.ble_eq_true_of_le (h.mp rfl)

theorem nblt_of (a b : Nat) (c : Bool) (h : c = true ↔ a < b) : Nat.blt a b = c :=
  nble_of (a + 1) b c h

theorem nblt (a b : Nat) : Nat.blt a b = decide (a < b) := nblt_of _ _ _ decide_eq_true_iff
theorem nble (a b : Nat) : Nat.ble a b = decide (a ≤ b) := nble_of _ _ _ decide_eq_true_iff
theorem nbeq (a b : Nat) : Nat.beq a b = decide (a = b) := nbeq_of _ _ _ decide_eq_true_iff

theorem u8_beq (a b : UInt8) : (a == b) = decide (a.toNat = b.toNat) := by
  by_cases h : a = b
  · subst h; rw [decide_eq_true rfl]; exact beq_iff_eq.mpr rfl
  · have h' : a.toNat ≠ b.toNat := fun e => h (UInt8.toNat_inj.mp e)
    rw [decide_eq_false h']; exact beq_eq_false_iff_ne.mpr h

theorem u8_bne (a b : UInt8) : (a != b) = !decide (a.toNat = b.toNat) := by
  rw [bne, u8_beq]

theorem u64_beq (a b : UInt64) : (a == b) = decide (a.toNat = b.toNat) := by
  by_cases h : a = b
  · subst h; rw [decide_eq_true rfl]; exact beq_iff_eq.mpr rfl
  · have h' : a.toNat ≠ b.toNat := fun e => h (UInt64.toNat_inj.mp e)
    rw [decide_eq_false h']; exact beq_eq_false_iff_ne.mpr h

/-! ## `Int` and `Int64` -/

theorem intAdd_eq (a b : Int) : intAdd a b = a + b := by
  cases a <;> cases b <;> simp only [intAdd, intDifference, Int.ofNat_eq_natCast] <;>
    (try split) <;> (try rename_i h; first
      | have := Nat.le_of_ble_eq_true h
      | have : ¬ _ := fun c => by rw [Nat.ble_eq_true_of_le c] at h; exact Bool.noConfusion h) <;>
    omega

theorem intSub_eq (a b : Int) : intSub a b = a - b := by
  have : intNeg b = -b := by
    cases b with
    | ofNat n => cases n <;> simp only [intNeg, intNegative] <;> rfl
    | negSucc n => rfl
  rw [intSub, intAdd_eq, this, Int.sub_eq_add_neg]

theorem isub (a b : Int64) (h : -4611686018427387904 ≤ a.toInt - b.toInt)
    (h' : a.toInt - b.toInt < 4611686018427387904) : (a - b).toInt = a.toInt - b.toInt := by
  rw [Int64.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem iadd (a b : Int64) (h : -4611686018427387904 ≤ a.toInt + b.toInt)
    (h' : a.toInt + b.toInt < 4611686018427387904) : (a + b).toInt = a.toInt + b.toInt := by
  rw [Int64.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-! ## Indexing -/

theorem listGet_eq (l : List Nat) (i : Nat) : listGetElem? l i = l[i]? := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih => cases i with
    | zero => rfl
    | succ i => simp only [listGetElem?, List.getElem?_cons_succ, ih]

theorem ev_abs (p : Core) (i : Nat) : PpuIrqs.ev_at (absCore p) i = (p.evAt i).toNat := by
  have e : (absCore p).ev = p.ev.toList.map UInt64.toNat := rfl
  rw [PpuIrqs.ev_at, e, listGet_eq, List.getElem?_map, Array.getElem?_toList, Core.evAt,
    Array.getD_eq_getD_getElem?]
  cases p.ev[i]? <;> rfl

/-! ## lycnt.rt, as the schedules need it -/

/- `sub64` is unfolded by rewriting, never by definitional unfolding: the kernel would count up to
2^64. -/
theorem sub64_toNat (a b : UInt64) : PpuLycnt.sub64 a.toNat b.toNat = (a - b).toNat := by
  simp only [PpuLycnt.sub64, PpuLycnt.w64, sub_toNat]

theorem shl_ds_link (p : Core) (x : UInt64) :
    (Render.shl_ds p x).toNat = PpuLycnt.shl_ds (absCore p) x.toNat := by
  have e : (absCore p).ds = p.ds := rfl
  simp only [Render.shl_ds, PpuLycnt.shl_ds, e]
  cases p.ds
  · rfl
  · exact add_toNat x x

theorem next_line_cycle_link (p : Core) (lc cc : UInt64) :
    (Lycnt.next_line_cycle p lc cc).toNat = PpuLycnt.next_line_cycle (absCore p) lc.toNat cc.toNat := by
  have t : (p.ly_time + Render.shl_ds p lc).toNat =
      PpuLycnt.w64 ((absCore p).ly_time + PpuLycnt.shl_ds (absCore p) lc.toNat) := by
    have e : (absCore p).ly_time = p.ly_time.toNat := rfl
    rw [add_toNat, shl_ds_link, e]; simp only [PpuLycnt.w64]
  rw [next_line_cycle_def]
  simp only [Lycnt.next_line_cycle]
  rw [← t, ← line_time_link, sub64_toNat, sub64_toNat, nblt]
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt]
  by_cases h : (Lycnt.line_time p).toNat < (p.ly_time + Render.shl_ds p lc - cc).toNat
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

/-- `ly ≤ 153` is what Rattle's `153 - ly` needs; `fc` is a frame cycle. -/
theorem next_frame_cycle_link (p : Core) (fc cc : UInt64) (hly : p.ly.toNat ≤ 153)
    (hfc : fc.toNat < 4294967296) :
    (Lycnt.next_frame_cycle p fc cc).toNat =
      PpuLycnt.next_frame_cycle (absCore p) fc.toNat cc.toNat := by
  have ahead : ((153 - p.ly.toUInt64) * 456 + fc).toNat = (153 - (absCore p).ly) * 456 + fc.toNat := by
    have e : (absCore p).ly = p.ly.toNat := rfl
    have l : p.ly.toUInt64.toNat = p.ly.toNat := UInt8.toNat_toUInt64 _
    have d : (153 - p.ly.toUInt64 : UInt64).toNat = 153 - p.ly.toNat := by
      rw [sub_toNat, l]; simp only [UInt64.reduceToNat]; omega
    rw [add_toNat, UInt64.toNat_mul, d, e]; simp only [UInt64.reduceToNat]; omega
  have t : (p.ly_time + Render.shl_ds p ((153 - p.ly.toUInt64) * 456 + fc)).toNat =
      PpuLycnt.w64 ((absCore p).ly_time +
        PpuLycnt.shl_ds (absCore p) ((153 - (absCore p).ly) * 456 + fc.toNat)) := by
    have e : (absCore p).ly_time = p.ly_time.toNat := rfl
    rw [add_toNat, shl_ds_link, ahead, e]; simp only [PpuLycnt.w64]
  have f : (Render.shl_ds p FRAME_CYCLES).toNat = PpuLycnt.shl_ds (absCore p) 70224 := by
    rw [shl_ds_link]; rfl
  rw [next_frame_cycle_def]
  simp only [Lycnt.next_frame_cycle]
  rw [← t, ← f, sub64_toNat, sub64_toNat, nblt]
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt]
  by_cases h : (Render.shl_ds p FRAME_CYCLES).toNat <
      (p.ly_time + Render.shl_ds p ((153 - p.ly.toUInt64) * 456 + fc) - cc).toNat
  · rw [if_pos h, decide_eq_true h]; rfl
  · rw [if_neg h, decide_eq_false h]; rfl

/-! ## lcd.rt -/

theorem dsu_link (p : Core) : (Lcd.dsu p).toNat = PpuLcd.dsu (absCore p) := by
  have e : (absCore p).ds = p.ds := rfl
  simp only [Lcd.dsu, PpuLcd.dsu, e]; cases p.ds <;> rfl

theorem cgbu_link (p : Core) : (Lcd.cgbu p).toNat = PpuLcd.cgbu (absCore p) := by
  have e : (absCore p).cgb = p.cgb := rfl
  simp only [Lcd.cgbu, PpuLcd.cgbu, e]; cases p.cgb <;> rfl

theorem flag_irq_link (p : Core) (bits : UInt8) (time : UInt64) :
    absCore (Lcd.flag_irq p bits time) = PpuLcd.flag_irq (absCore p) bits.toNat time.toNat := by
  have i : (p.irq ||| bits).toNat = Nat.lor (absCore p).irq bits.toNat := UInt8.toNat_or _ _
  have e : (absCore p).irq_time = p.irq_time.toNat := rfl
  simp only [PpuLcd.flag_irq, ← i]
  rw [e, nblt]
  by_cases h : time < p.irq_time
  · rw [decide_eq_true (UInt64.lt_iff_toNat_lt.mp h)]
    unfold Lcd.flag_irq absCore
    simp only [if_pos h]
  · rw [decide_eq_false (fun c => h (UInt64.lt_iff_toNat_lt.mpr c))]
    unfold Lcd.flag_irq absCore
    simp only [if_neg h]

theorem flag_hdma_video_link (p : Core) :
    absCore (Lcd.flag_hdma_video p) = PpuLcd.flag_hdma_video (absCore p) := by
  have e : (absCore p).cpu_halted = p.cpu_halted := rfl
  simp only [Lcd.flag_hdma_video, PpuLcd.flag_hdma_video, e]
  cases h : p.cpu_halted <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true,
    if_false, if_true] <;> rfl

theorem inc_ly_link (ly : UInt8) : (Lcd.inc_ly ly).toNat = PpuLcd.inc_ly ly.toNat := by
  have := ly.toNat_lt
  simp only [Lcd.inc_ly, PpuLcd.inc_ly, u8_beq, nbeq, UInt8.reduceToNat]
  by_cases h : ly.toNat = 153
  · simp only [decide_eq_true h, if_true]; rfl
  · simp only [decide_eq_false h, Bool.false_eq_true, if_false, UInt8.toNat_add, UInt8.reduceToNat]
    try omega

theorem hdma_period_link (p : Core) (m0 cc : UInt64) :
    Lcd.hdma_period p m0 cc = PpuLcd.hdma_period (absCore p) m0.toNat cc.toNat := by
  have a : (cc + 3 + 3 * Lcd.dsu p).toNat =
      PpuLycnt.w64 (cc.toNat + 3 + 3 * PpuLcd.dsu (absCore p)) := by
    rw [← dsu_link]
    have : (Lcd.dsu p).toNat ≤ 1 := by
      unfold Lcd.dsu; cases p.ds <;> decide
    simp only [PpuLycnt.w64, UInt64.toNat_add, UInt64.toNat_mul, UInt64.reduceToNat]
    omega
  have l : (absCore p).ly = p.ly.toNat := rfl
  have t : (absCore p).ly_time = p.ly_time.toNat := rfl
  simp only [Lcd.hdma_period, PpuLcd.hdma_period, ← a, l, t, nblt, nble, ge_iff_le,
    UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64, VRES, UInt64.reduceToNat]

theorem vram_index_link (p : Core) (addr : UInt16) :
    Lcd.vram_index p addr = PpuLcd.vram_index (absCore p) addr.toNat := by
  have b : (absCore p).vram_bank = p.vram_bank.toNat := rfl
  have len : (absCore p).vram.length = p.vram.size := by
    have e : (absCore p).vram = PortLink.bytes p.vram := rfl
    rw [e, PortLink.bytes, List.length_map, Array.length_toList]; rfl
  have a : (addr &&& 0x1FFF).toNat = Nat.land addr.toNat 8191 := UInt16.toNat_and _ _
  simp only [Lcd.vram_index, PpuLcd.vram_index, b, len, a, u8_bne, nbeq, nblt, UInt8.reduceToNat]
  by_cases h : p.vram_bank.toNat = 0 <;> by_cases h' : 8192 < p.vram.size <;>
    simp [h, h']

theorem next_mem_event_go_link (p : Core) (n : Nat) :
    ∀ (i : Nat) (best : UInt64) (idx : Nat),
      (best.toNat, idx) = PpuLcd.next_mem_event_upto (absCore p) i →
      ((Lcd.next_mem_event_go p n i best idx).1.toNat, (Lcd.next_mem_event_go p n i best idx).2) =
        PpuLcd.next_mem_event_upto (absCore p) (i + n) := by
  induction n with
  | zero => intro i best idx h; exact h
  | succ n ih =>
    intro i best idx h
    have step : PpuLcd.next_mem_event_upto (absCore p) (i + 1) =
        if p.evAt i ≤ best then ((p.evAt i).toNat, i) else (best.toNat, idx) := by
      rw [PpuLcd.next_mem_event_upto, ← h]
      simp only [ev_abs, nble]
      by_cases c : p.evAt i ≤ best
      · rw [if_pos c, decide_eq_true (UInt64.le_iff_toNat_le.mp c)]
      · rw [if_neg c, decide_eq_false (fun d => c (UInt64.le_iff_toNat_le.mpr d))]
    have e : i + (n + 1) = (i + 1) + n := by omega
    rw [e, Lcd.next_mem_event_go]
    by_cases c : p.evAt i ≤ best
    · rw [if_pos c]; exact ih (i + 1) _ _ (by rw [step, if_pos c])
    · rw [if_neg c]; exact ih (i + 1) _ _ (by rw [step, if_neg c])

theorem next_mem_event_link (p : Core) :
    ((Lcd.next_mem_event p).1.toNat, (Lcd.next_mem_event p).2) =
      PpuLcd.next_mem_event (absCore p) := by
  exact next_mem_event_go_link p NUM_EVENTS 0 DISABLED 0 rfl

/-! ### Schedules -/

theorem mode1_irq_schedule_link (p : Core) (cc : UInt64) (hly : p.ly.toNat ≤ 153) :
    (Lcd.mode1_irq_schedule p cc).toNat = PpuLcd.mode1_irq_schedule (absCore p) cc.toNat :=
  next_frame_cycle_link p _ cc hly (by decide)

theorem mode2_irq_schedule_link (p : Core) (stat : UInt8) (cc : UInt64) (hly : p.ly.toNat ≤ 153) :
    (Lcd.mode2_irq_schedule p stat cc).toNat =
      PpuLcd.mode2_irq_schedule (absCore p) stat.toNat cc.toNat := by
  have b5 : (stat &&& 0x20).toNat = Nat.land stat.toNat 32 := UInt8.toNat_and _ _
  have b3 : (stat &&& 0x08).toNat = Nat.land stat.toNat 8 := UInt8.toNat_and _ _
  have d : (Lycnt.frame_cycles p cc - (143 * 456 + 452)).toNat =
      PpuLycnt.sub64 (PpuLycnt.frame_cycles (absCore p) cc.toNat) (143 * 456 + 452) := by
    have k : (143 * 456 + 452 : UInt64).toNat = 143 * 456 + 452 := by decide
    rw [← sub64_toNat, frame_cycles_link, k]
  have k : ((153 * 456 + 454 : UInt64) - (143 * 456 + 452)).toNat =
      153 * 456 + 454 - (143 * 456 + 452) := by decide
  have f : (Lycnt.next_frame_cycle p (153 * 456 + 454) cc).toNat =
      PpuLycnt.next_frame_cycle (absCore p) (153 * 456 + 454) cc.toNat :=
    next_frame_cycle_link p _ cc hly (by decide)
  have l : (Lycnt.next_line_cycle p 452 cc).toNat =
      PpuLycnt.next_line_cycle (absCore p) 452 cc.toNat := next_line_cycle_link p _ cc
  simp only [Lcd.mode2_irq_schedule, PpuLcd.mode2_irq_schedule, ← b5, ← b3, ← d, ← k, ← f, ← l,
    u8_beq, u8_bne, nbeq, nblt, UInt8.reduceToNat, UInt64.lt_iff_toNat_lt]
  by_cases h : (stat &&& 0x20).toNat = 0
  · simp only [decide_eq_true h, if_true]; rfl
  · simp only [decide_eq_false h, Bool.false_eq_true, if_false]
    cases decide ((Lycnt.frame_cycles p cc - (143 * 456 + 452)).toNat <
        ((153 * 456 + 454 : UInt64) - (143 * 456 + 452)).toNat) <;>
      cases decide ((stat &&& 0x08).toNat = 0) <;> rfl

theorem ms_do_m2_link (p : Core) (ly stat lyc : UInt8) :
    absCore (Irqs.ms_do_m2 p ly stat lyc).1 = PpuIrqs.ms_set (absCore p) lyc.toNat stat.toNat ∧
    (Irqs.ms_do_m2 p ly stat lyc).2 = PpuIrqs.ms_do_m2_flag (absCore p) ly.toNat := by
  refine ⟨rfl, ?_⟩
  have s : (absCore p).ms_stat = p.ms_stat.toNat := rfl
  have l : (absCore p).ms_lyc = p.ms_lyc.toNat := rfl
  have b4 : (p.ms_stat &&& 0x10).toNat = Nat.land p.ms_stat.toNat 16 := UInt8.toNat_and _ _
  have b6 : (p.ms_stat &&& 0x40).toNat = Nat.land p.ms_stat.toNat 64 := UInt8.toNat_and _ _
  simp only [Irqs.ms_do_m2, PpuIrqs.ms_do_m2_flag, s, l, ← b4, ← b6, u8_beq, u8_bne, nbeq,
    UInt8.reduceToNat]
  by_cases h : ly.toNat = 0
  · simp only [decide_eq_true h, if_true]; rfl
  · have := ly.toNat_lt
    have d : (ly - 1).toNat = ly.toNat - 1 := by
      simp only [UInt8.toNat_sub, UInt8.reduceToNat]; omega
    simp only [decide_eq_false h, Bool.false_eq_true, if_false, d]

theorem mode2_irq_event_link (p : Core) (t : UInt64) :
    absCore (Lcd.mode2_irq_event p t) = PpuLcd.mode2_irq_event (absCore p) t.toNat := by
  -- The line the event is for.
  have ly : (if p.ev_ly - t < 16 then Lcd.inc_ly p.ly else p.ly).toNat =
      PpuLcd.mode2_irq_ly (absCore p) t.toNat := by
    have e : PpuLycnt.sub64 (absCore p).ev_ly t.toNat = (p.ev_ly - t).toNat := by
      have a : (absCore p).ev_ly = p.ev_ly.toNat := rfl
      rw [a, sub64_toNat]
    have l : (absCore p).ly = p.ly.toNat := rfl
    rw [mode2_irq_ly_def, e, l, nblt]
    by_cases h : p.ev_ly - t < 16
    · rw [if_pos h, decide_eq_true (show (p.ev_ly - t).toNat < 16 from UInt64.lt_iff_toNat_lt.mp h)]
      exact inc_ly_link _
    · rw [if_neg h, decide_eq_false (show ¬ (p.ev_ly - t).toNat < 16 from
        fun c => h (UInt64.lt_iff_toNat_lt.mpr c))]
      rfl
  unfold Lcd.mode2_irq_event PpuLcd.mode2_irq_event
  simp only []
  generalize hly : (if p.ev_ly - t < 16 then Lcd.inc_ly p.ly else p.ly) = y at ly ⊢
  -- IF and the blocking state.
  have m := ms_do_m2_link p y p.stat_reg p.lyc_src
  have flagged : absCore (if (Irqs.ms_do_m2 p y p.stat_reg p.lyc_src).2 then
        Lcd.flag_irq (Irqs.ms_do_m2 p y p.stat_reg p.lyc_src).1 2 t
      else (Irqs.ms_do_m2 p y p.stat_reg p.lyc_src).1) =
      PpuLcd.mode2_irq_flagged (absCore p) t.toNat := by
    have a : (absCore p).lyc_src = p.lyc_src.toNat := rfl
    have b : (absCore p).stat_reg = p.stat_reg.toNat := rfl
    rw [mode2_irq_flagged_def]
    simp only [← ly, a, b, ← m.1, ← m.2]
    cases (Irqs.ms_do_m2 p y p.stat_reg p.lyc_src).2
    · rfl
    · exact flag_irq_link _ _ _
  generalize (if (Irqs.ms_do_m2 p y p.stat_reg p.lyc_src).2 then
        Lcd.flag_irq (Irqs.ms_do_m2 p y p.stat_reg p.lyc_src).1 2 t
      else (Irqs.ms_do_m2 p y p.stat_reg p.lyc_src).1) = q at flagged ⊢
  -- The next event.
  have next : (if q.stat_reg &&& 0x08 == 0 then
        (if y == 0 then (456 - 2 : UInt64) else if y == 144 then 456 + 456 * 9 + 2 else 456)
      else FRAME_CYCLES).toNat = PpuLcd.mode2_irq_step (absCore q).stat_reg y.toNat := by
    have b : (absCore q).stat_reg = q.stat_reg.toNat := rfl
    have b3 : (q.stat_reg &&& 0x08).toNat = Nat.land q.stat_reg.toNat 8 := UInt8.toNat_and _ _
    rw [PpuLcd.mode2_irq_step, b, ← b3]
    simp only [u8_beq, nbeq, UInt8.reduceToNat]
    by_cases h3 : (q.stat_reg &&& 0x08).toNat = 0
    · simp only [decide_eq_true h3, if_true]
      by_cases h0 : y.toNat = 0
      · simp only [decide_eq_true h0, if_true]; rfl
      · by_cases h1 : y.toNat = 144
        · simp only [decide_eq_false h0, decide_eq_true h1, Bool.false_eq_true, if_false, if_true]
          rfl
        · simp only [decide_eq_false h0, decide_eq_false h1, Bool.false_eq_true, if_false]; rfl
    · simp only [decide_eq_false h3, Bool.false_eq_true, if_false]; rfl
  generalize (if q.stat_reg &&& 0x08 == 0 then
        (if y == 0 then (456 - 2 : UInt64) else if y == 144 then 456 + 456 * 9 + 2 else 456)
      else FRAME_CYCLES) = n at next ⊢
  have w : (t + Render.shl_ds q n).toNat =
      PpuLycnt.w64 (t.toNat + PpuLycnt.shl_ds (absCore q) n.toNat) := by
    rw [add_toNat, shl_ds_link]; simp only [PpuLycnt.w64]
  have set : absCore (Lcd.set_ev q EV_M2IRQ (t + Render.shl_ds q n)) =
      { absCore q with ev := (absCore q).ev.set 6 (t + Render.shl_ds q n).toNat } := by
    have e : (Lcd.set_ev q EV_M2IRQ (t + Render.shl_ds q n)).ev =
        q.ev.set! 6 (t + Render.shl_ds q n) := rfl
    have l : (q.ev.set! 6 (t + Render.shl_ds q n)).toList.map UInt64.toNat =
        (q.ev.toList.map UInt64.toNat).set 6 (t + Render.shl_ds q n).toNat := by
      rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]
    show _ = _
    unfold Lcd.set_ev absCore EV_M2IRQ
    simp only [l]
  rw [set, w, next, ← ly, flagged]

/-! ### STAT and LY -/

/- `Int32.toInt_toInt64`, `Int32.le_toInt` and `Int32.toInt_lt` use `Classical.choice`. -/
theorem i32_wide (x : Int32) :
    -2147483648 ≤ x.toInt ∧ x.toInt < 2147483648 ∧ x.toInt64.toInt = x.toInt := by
  have h : x.toInt = x.toBitVec.toInt := rfl
  have l := x.toBitVec.isLt
  have b : -2147483648 ≤ x.toInt ∧ x.toInt < 2147483648 := by
    rw [h, BitVec.toInt_eq_toNat_cond]
    by_cases c : 2 * x.toBitVec.toNat < 2 ^ 32
    · rw [if_pos c]; exact ⟨by omega, by omega⟩
    · rw [if_neg c]; exact ⟨by omega, by omega⟩
  have w : x.toInt64.toInt = (BitVec.ofInt 64 x.toBitVec.toInt).toInt := rfl
  refine ⟨b.1, b.2, ?_⟩
  rw [w, BitVec.toInt_ofInt, ← h]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem time_to_next_ly_link (p : Core) (cc : UInt64) :
    (Lcd.time_to_next_ly p cc).toInt = PpuLcd.time_to_next_ly (absCore p) cc.toNat := by
  have d : PpuLycnt.sub64 (absCore p).ly_time cc.toNat % 4294967296 =
      (p.ly_time - cc).toUInt32.toNat := by
    have a : (absCore p).ly_time = p.ly_time.toNat := rfl
    rw [a, sub64_toNat, UInt64.toNat_toUInt32]
  rw [time_to_next_ly_def]
  unfold Lcd.time_to_next_ly
  dsimp only
  rw [d, (i32_wide _).2.2]
  generalize (p.ly_time - cc).toUInt32 = x
  have hx := x.toNat_lt
  have i : x.toInt32.toInt = x.toBitVec.toInt := rfl
  rw [i, BitVec.toInt_eq_toNat_cond, UInt32.toNat_toBitVec, nblt]
  by_cases h : x.toNat < 2147483648
  · rw [decide_eq_true h, if_pos (by omega), cond_true]; rfl
  · rw [decide_eq_false h, if_neg (by omega), cond_false]
    have b : Nat.ble 4294967296 x.toNat = false := nble_of _ _ _ (by simp; omega)
    simp only [intDifference, b]
    omega

theorem time_bounds (p : Core) (cc : UInt64) :
    -2147483648 ≤ (Lcd.time_to_next_ly p cc).toInt ∧
    (Lcd.time_to_next_ly p cc).toInt < 2147483648 := by
  unfold Lcd.time_to_next_ly
  have h := i32_wide ((p.ly_time - cc).toUInt32.toInt32)
  rw [h.2.2]
  exact ⟨h.1, h.2.1⟩

theorem dsu_int (p : Core) :
    (Lcd.dsu p).toInt64.toInt = (PpuLcd.dsu (absCore p) : Int) ∧ PpuLcd.dsu (absCore p) ≤ 1 := by
  have e : (absCore p).ds = p.ds := rfl
  simp only [Lcd.dsu, PpuLcd.dsu, e]; cases p.ds <;> decide

theorem cgbu_int (p : Core) :
    (Lcd.cgbu p).toInt64.toInt = (PpuLcd.cgbu (absCore p) : Int) ∧ PpuLcd.cgbu (absCore p) ≤ 1 := by
  have e : (absCore p).cgb = p.cgb := rfl
  simp only [Lcd.cgbu, PpuLcd.cgbu, e]; cases p.cgb <;> decide

theorem intLeb_eq (a b : Int) : intLeb a b = decide (a ≤ b) := by
  unfold intLeb; rw [nble]
  cases a <;> cases b <;> simp only [intPositivePart, intNegativePart, Int.ofNat_eq_natCast] <;>
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

theorem intLtb_eq (a b : Int) : intLtb a b = decide (a < b) := by
  unfold intLtb; rw [nblt]
  cases a <;> cases b <;> simp only [intPositivePart, intNegativePart, Int.ofNat_eq_natCast] <;>
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩

theorem i64_le (a b : Int64) : decide (a ≤ b) = decide (a.toInt ≤ b.toInt) :=
  decide_eq_decide.mpr Int64.le_iff_toInt_le

theorem i64_lt (a b : Int64) : decide (a < b) = decide (a.toInt < b.toInt) :=
  decide_eq_decide.mpr Int64.lt_iff_toInt_lt

theorem lyc_cmp_at_link (ly next : UInt8) (t line : Int64)
    (ht : -8589934592 ≤ t.toInt) (ht' : t.toInt < 8589934592)
    (hl : 0 ≤ line.toInt) (hl' : line.toInt < 8589934592) :
    ((if t ≤ 0 then (next, t + line) else (ly, t)).1.toNat,
      (if t ≤ 0 then (next, t + line) else (ly, t)).2.toInt) =
      PpuLcd.lyc_cmp_at ly.toNat next.toNat line.toInt t.toInt := by
  have z : (0 : Int64).toInt = 0 := by decide
  have c : intLeb t.toInt (Int.ofNat 0) = decide (t ≤ 0) := by
    rw [intLeb_eq, i64_le, z]; rfl
  have a : (t + line).toInt = intAdd t.toInt line.toInt := by
    rw [intAdd_eq]; exact iadd _ _ (by omega) (by omega)
  simp only [PpuLcd.lyc_cmp_at, c]
  by_cases h : t ≤ 0
  · rw [if_pos h, decide_eq_true h, a]
  · rw [if_neg h, decide_eq_false h]

/- The arithmetic of `lyc_cmp_ly` with the times as variables: the kernel must not look inside
them (see above). -/
theorem lyc_cmp_ly_core (ly : UInt8) (T L d : Int64) (dn : Nat)
    (hd : d = 0 ∨ d = 1) (hdn : d.toInt = (dn : Int)) (hdn1 : dn ≤ 1)
    (hT : -2147483648 ≤ T.toInt) (hT' : T.toInt < 2147483648)
    (hL : 0 ≤ L.toInt) (hL' : L.toInt ≤ 912) :
    ((if Nat.beq ly.toNat 153 = true then
          if T - (L - 6 - 6 * d) ≤ 0 then ((0 : UInt8), T - (L - 6 - 6 * d) + L)
          else (ly, T - (L - 6 - 6 * d))
        else
          if T - (2 + 2 * d) ≤ 0 then (ly + 1, T - (2 + 2 * d) + L)
          else (ly, T - (2 + 2 * d))).1.toNat,
      (if Nat.beq ly.toNat 153 = true then
          if T - (L - 6 - 6 * d) ≤ 0 then ((0 : UInt8), T - (L - 6 - 6 * d) + L)
          else (ly, T - (L - 6 - 6 * d))
        else
          if T - (2 + 2 * d) ≤ 0 then (ly + 1, T - (2 + 2 * d) + L)
          else (ly, T - (2 + 2 * d))).2.toInt) =
      (bif Nat.beq ly.toNat 153 then
        PpuLcd.lyc_cmp_at ly.toNat 0 L.toInt (intSub T.toInt (intSub L.toInt (Int.ofNat (6 + 6 * dn))))
      else
        PpuLcd.lyc_cmp_at ly.toNat ((ly.toNat + 1) % 256) L.toInt
          (intSub T.toInt (Int.ofNat (2 + 2 * dn)))) := by
  have six : (6 : Int64).toInt = 6 := by decide
  have s : (L - 6 - 6 * d).toInt = L.toInt - (6 + 6 * d.toInt) ∧
      (2 + 2 * d : Int64).toInt = 2 + 2 * d.toInt := by
    rcases hd with rfl | rfl
    · have m : (6 * 0 : Int64) = 0 := by decide
      have z : (0 : Int64).toInt = 0 := by decide
      have a := isub L 6 (by omega) (by omega)
      have b := isub (L - 6) 0 (by omega) (by omega)
      exact ⟨by rw [m, b, a, six, z]; omega, by decide⟩
    · have m : (6 * 1 : Int64) = 6 := by decide
      have z : (1 : Int64).toInt = 1 := by decide
      have a := isub L 6 (by omega) (by omega)
      have b := isub (L - 6) 6 (by omega) (by omega)
      exact ⟨by rw [m, b, a, six, z]; omega, by decide⟩
  have A : (T - (L - 6 - 6 * d)).toInt =
      intSub T.toInt (intSub L.toInt (Int.ofNat (6 + 6 * dn))) := by
    rw [intSub_eq, intSub_eq, isub _ _ (by omega) (by omega), s.1, hdn]
    simp only [Int.ofNat_eq_natCast]; omega
  have B : (T - (2 + 2 * d)).toInt = intSub T.toInt (Int.ofNat (2 + 2 * dn)) := by
    rw [intSub_eq, isub _ _ (by omega) (by omega), s.2, hdn]
    simp only [Int.ofNat_eq_natCast]; omega
  have n : (ly + 1).toNat = (ly.toNat + 1) % 256 := by
    rw [UInt8.toNat_add]; rfl
  rw [← A, ← B, ← n]
  cases Nat.beq ly.toNat 153
  · have e := isub T (2 + 2 * d) (by omega) (by omega)
    exact lyc_cmp_at_link ly (ly + 1) _ _ (by omega) (by omega) hL (by omega)
  · have e := isub T (L - 6 - 6 * d) (by omega) (by omega)
    exact lyc_cmp_at_link ly 0 _ _ (by omega) (by omega) hL (by omega)

theorem lyc_cmp_ly_value : @PpuLcd.lyc_cmp_ly = spec_value% PpuLcd.lyc_cmp_ly := rfl

theorem lyc_cmp_ly_def (q : PpuState.PpuCore) (t : Nat) :
    PpuLcd.lyc_cmp_ly q t =
      (let n := PpuLcd.time_to_next_ly q t
       let line := Int.ofNat (PpuLycnt.line_time q)
       bif Nat.beq q.ly 153 then
         PpuLcd.lyc_cmp_at q.ly 0 line (intSub n (intSub line (Int.ofNat (6 + 6 * PpuLcd.dsu q))))
       else
         PpuLcd.lyc_cmp_at q.ly ((q.ly + 1) % 256) line
           (intSub n (Int.ofNat (2 + 2 * PpuLcd.dsu q)))) :=
  have h := congrFun (congrFun lyc_cmp_ly_value q) t
  (h.trans (match2 (spec_arm% PpuLcd.lyc_cmp_ly) q t)).trans (bool_lcd _ _ _)

theorem lyc_cmp_ly_link (p : Core) (cc : UInt64) :
    ((Lcd.lyc_cmp_ly p cc).1.toNat, (Lcd.lyc_cmp_ly p cc).2.toInt) =
      PpuLcd.lyc_cmp_ly (absCore p) cc.toNat := by
  have tl := time_to_next_ly_link p cc
  have tb := time_bounds p cc
  have ly : (absCore p).ly = p.ly.toNat := rfl
  have c : (p.ly.toUInt64 == LINES_PER_FRAME - 1) = Nat.beq p.ly.toNat 153 := by
    rw [u64_beq, nbeq, UInt8.toNat_toUInt64]; rfl
  have line : (Lycnt.line_time p).toInt64.toInt = Int.ofNat (PpuLycnt.line_time (absCore p)) ∧
      0 ≤ (Lycnt.line_time p).toInt64.toInt ∧ (Lycnt.line_time p).toInt64.toInt ≤ 912 := by
    have e : (absCore p).ds = p.ds := rfl
    unfold Lycnt.line_time PpuLycnt.line_time
    simp only [e]; cases p.ds <;> decide
  have dd : ((Lcd.dsu p).toInt64 = 0 ∨ (Lcd.dsu p).toInt64 = 1) := by
    unfold Lcd.dsu; cases p.ds
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  have di := dsu_int p
  rw [lyc_cmp_ly_def]
  unfold Lcd.lyc_cmp_ly
  dsimp only
  rw [c, ly, ← tl, ← line.1]
  exact lyc_cmp_ly_core p.ly _ _ _ _ dd di.1 di.2 tb.1 tb.2 line.2.1 line.2.2

theorem cond_ite {α : Type} (c : Bool) (a b : α) : (bif c then a else b) = if c = true then a else b := by
  cases c <;> rfl

theorem stat_triggers_m2_cgb_link (p : Core) (old data ly : UInt8) (t : Int64) :
    Lcd.stat_triggers_m2_cgb p old data ly t =
      PpuLcd.stat_triggers_m2_cgb (absCore p) old.toNat data.toNat ly.toNat t.toInt := by
  have a : (old &&& 0x20).toNat = Nat.land old.toNat 32 := UInt8.toNat_and _ _
  have b : (data &&& (0x20 ||| 0x08)).toNat = Nat.land data.toNat 40 := UInt8.toNat_and _ _
  have l1 : (ly.toUInt64 < VRES - 1) = (ly.toNat < 143) := by
    rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; rfl
  have l2 : (ly.toUInt64 == VRES - 1) = decide (ly.toNat = 143) := by
    rw [u64_beq, UInt8.toNat_toUInt64]; rfl
  have l3 : (ly.toUInt64 == LINES_PER_FRAME - 1) = decide (ly.toNat = 153) := by
    rw [u64_beq, UInt8.toNat_toUInt64]; rfl
  have dd : ((Lcd.dsu p).toInt64 = 0 ∧ PpuLcd.dsu (absCore p) = 0) ∨
      ((Lcd.dsu p).toInt64 = 1 ∧ PpuLcd.dsu (absCore p) = 1) := by
    have e : (absCore p).ds = p.ds := rfl
    unfold Lcd.dsu PpuLcd.dsu
    simp only [e]; cases p.ds
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  have two : (2 : Int64).toInt = Int.ofNat 2 := by decide
  unfold Lcd.stat_triggers_m2_cgb PpuLcd.stat_triggers_m2_cgb
  dsimp only
  simp only [← a, ← b, u8_bne, nbeq, nblt, intLeb_eq, intLtb_eq, l1, l2, l3,
    UInt8.reduceToNat, gt_iff_lt, i64_le, i64_lt, two]
  rcases dd with ⟨x, y⟩ | ⟨x, y⟩
  all_goals
    rw [x, y]
    have k1 : ((456 - 452) * (1 + 0) : Int64).toInt = Int.ofNat (4 * (1 + 0)) := by decide
    have k2 : ((456 - 452) * (1 + 1) : Int64).toInt = Int.ofNat (4 * (1 + 1)) := by decide
    have k3 : ((456 - 454) * (1 + 0) : Int64).toInt = Int.ofNat (2 * (1 + 0)) := by decide
    have k4 : ((456 - 454) * (1 + 1) : Int64).toInt = Int.ofNat (2 * (1 + 1)) := by decide
    have k5 : (4 + 2 * 0 : Int64).toInt = Int.ofNat (4 + 2 * 0) := by decide
    have k6 : (4 + 2 * 1 : Int64).toInt = Int.ofNat (4 + 2 * 1) := by decide
    simp only [k1, k2, k3, k4, k5, k6, decide_eq_true_eq, bool_lycnt, bool_lcd, cond_ite]

theorem ly_value_value : @PpuLcd.ly_value = spec_value% PpuLcd.ly_value := rfl

theorem ly_value_def (q : PpuState.PpuCore) (t : Nat) :
    PpuLcd.ly_value q t =
      (let ahead := PpuLycnt.sub64 q.ly_time t
       bif Nat.beq q.ly 153 then
         bif Nat.ble ahead 910 then 0 else q.ly
       else
         bif Nat.ble ahead 10 && Nat.ble ahead (6 + 4 * PpuLcd.dsu q) then
           bif Nat.beq ahead (6 + 4 * PpuLcd.dsu q) || (!q.ds && Nat.beq ahead 5) then
             Nat.land q.ly ((q.ly + 1) % 256)
           else (q.ly + 1) % 256
         else q.ly) :=
  have h := congrFun (congrFun ly_value_value q) t
  (h.trans (match2 (spec_arm% PpuLcd.ly_value) q t)).trans (by
    simp only [bool_lycnt, bool_lcd])

theorem ly_value_core (ly : UInt8) (ahead d : UInt64) (ds : Bool) (dn : Nat) (hd : d.toNat = dn)
    (hdn : dn ≤ 1) :
    (if (ly.toUInt64 == LINES_PER_FRAME - 1) = true then
        if ahead ≤ 2 * 456 - 2 then 0 else ly
      else if (decide (ahead ≤ 10) && decide (ahead ≤ 6 + 4 * d)) = true then
        if (ahead == 6 + 4 * d || (!ds && ahead == 5)) = true then ly &&& (ly + 1) else ly + 1
      else ly).toNat =
      (bif Nat.beq ly.toNat 153 then
         bif Nat.ble ahead.toNat 910 then 0 else ly.toNat
       else
         bif Nat.ble ahead.toNat 10 && Nat.ble ahead.toNat (6 + 4 * dn) then
           bif Nat.beq ahead.toNat (6 + 4 * dn) || (!ds && Nat.beq ahead.toNat 5) then
             Nat.land ly.toNat ((ly.toNat + 1) % 256)
           else (ly.toNat + 1) % 256
         else ly.toNat) := by
  have c : (ly.toUInt64 == LINES_PER_FRAME - 1) = decide (ly.toNat = 153) := by
    rw [u64_beq, UInt8.toNat_toUInt64]; rfl
  have six : (6 + 4 * d).toNat = 6 + 4 * dn := by
    rw [UInt64.toNat_add, UInt64.toNat_mul, hd]; simp only [UInt64.reduceToNat]; omega
  have n : (ly + 1).toNat = (ly.toNat + 1) % 256 := by rw [UInt8.toNat_add]; rfl
  have l : (ly &&& (ly + 1)).toNat = Nat.land ly.toNat ((ly.toNat + 1) % 256) := by
    rw [UInt8.toNat_and, n]; rfl
  have k910 : (2 * 456 - 2 : UInt64).toNat = 910 := by decide
  have k10 : (10 : UInt64).toNat = 10 := rfl
  have k5 : (5 : UInt64).toNat = 5 := rfl
  have z : (0 : UInt8).toNat = 0 := rfl
  rw [← l, ← n, ← six]
  simp only [c, u64_beq, k5, nbeq, nble, cond_ite, decide_eq_true_eq, UInt64.le_iff_toNat_le, k910, k10]
  by_cases h1 : ly.toNat = 153
  · rw [if_pos h1, if_pos h1]
    by_cases h2 : ahead.toNat ≤ 910
    · rw [if_pos h2, if_pos h2, z]
    · rw [if_neg h2, if_neg h2]
  · rw [if_neg h1, if_neg h1]
    split
    · split <;> rfl
    · rfl

theorem ly_value_link (p : Core) (cc : UInt64) :
    (Lcd.ly_value p cc).toNat = PpuLcd.ly_value (absCore p) cc.toNat := by
  have a : PpuLycnt.sub64 (absCore p).ly_time cc.toNat = (p.ly_time - cc).toNat := by
    have e : (absCore p).ly_time = p.ly_time.toNat := rfl
    rw [e, sub64_toNat]
  have ly : (absCore p).ly = p.ly.toNat := rfl
  have ds : (absCore p).ds = p.ds := rfl
  have dn : PpuLcd.dsu (absCore p) ≤ 1 := (dsu_int p).2
  rw [ly_value_def]
  unfold Lcd.ly_value
  dsimp only
  rw [a, ly, ds]
  exact ly_value_core p.ly (p.ly_time - cc) (Lcd.dsu p) p.ds _ (dsu_link p) dn

theorem lyc_trigger_blocked_link (p : Core) (data : UInt8) (cc : UInt64) :
    Lcd.lyc_trigger_blocked p data cc =
      PpuLcd.lyc_trigger_blocked (absCore p) data.toNat cc.toNat := by
  have tl := time_to_next_ly_link p cc
  have l1 : (p.ly.toUInt64 < VRES) = (p.ly.toNat < 144) := by
    rw [UInt64.lt_iff_toNat_lt, UInt8.toNat_toUInt64]; rfl
  have l3 : (p.ly.toUInt64 == LINES_PER_FRAME - 1) = decide (p.ly.toNat = 153) := by
    rw [u64_beq, UInt8.toNat_toUInt64]; rfl
  have b3 : (p.stat_reg &&& 0x08).toNat = Nat.land p.stat_reg.toNat 8 := UInt8.toNat_and _ _
  have b4 : (p.stat_reg &&& 0x10).toNat = Nat.land p.stat_reg.toNat 16 := UInt8.toNat_and _ _
  have near : (2 + 2 * (Lcd.dsu p).toInt64 + 2 * (Lcd.cgbu p).toInt64 : Int64).toInt =
      Int.ofNat (2 + 2 * PpuLcd.dsu (absCore p) + 2 * PpuLcd.cgbu (absCore p)) := by
    have e : (absCore p).ds = p.ds := rfl
    have f : (absCore p).cgb = p.cgb := rfl
    unfold Lcd.dsu PpuLcd.dsu Lcd.cgbu PpuLcd.cgbu
    simp only [e, f]; cases p.ds <;> cases p.cgb <;> decide
  have r : (absCore p).ly = p.ly.toNat := rfl
  have s : (absCore p).stat_reg = p.stat_reg.toNat := rfl
  have q : (absCore p).ly_time = p.ly_time.toNat := rfl
  unfold Lcd.lyc_trigger_blocked PpuLcd.lyc_trigger_blocked
  dsimp only
  rw [r, s, q, ev_abs, ← tl, ← near]
  generalize Lcd.time_to_next_ly p cc = T
  generalize (2 + 2 * (Lcd.dsu p).toInt64 + 2 * (Lcd.cgbu p).toInt64 : Int64) = N
  simp only [← b3, ← b4, l1, l3, u8_bne, u8_beq, nbeq, nblt, intLeb_eq, bool_lycnt, bool_lcd,
    cond_ite, decide_eq_true_eq, UInt8.reduceToNat, gt_iff_lt, UInt64.lt_iff_toNat_lt,
    EV_M0IRQ, i64_le]

theorem lyc_triggers_link (p : Core) (old data : UInt8) (cc : UInt64) :
    Lcd.lyc_triggers p old data cc =
      PpuLcd.lyc_triggers (absCore p) old.toNat data.toNat cc.toNat := by
  have c := lyc_cmp_ly_link p cc
  have b6 : (p.stat_reg &&& 0x40).toNat = Nat.land p.stat_reg.toNat 64 := UInt8.toNat_and _ _
  have l1 : (data.toUInt64 ≥ LINES_PER_FRAME) = (154 ≤ data.toNat) := by
    rw [ge_iff_le, UInt64.le_iff_toNat_le, UInt8.toNat_toUInt64]; rfl
  have near : (4 + 4 * (Lcd.dsu p).toInt64 + 2 * (Lcd.cgbu p).toInt64 : Int64).toInt =
      Int.ofNat (4 + 4 * PpuLcd.dsu (absCore p) + 2 * PpuLcd.cgbu (absCore p)) := by
    have e : (absCore p).ds = p.ds := rfl
    have f : (absCore p).cgb = p.cgb := rfl
    unfold Lcd.dsu PpuLcd.dsu Lcd.cgbu PpuLcd.cgbu
    simp only [e, f]; cases p.ds <;> cases p.cgb <;> decide
  have two : (2 * (Lcd.cgbu p).toInt64 : Int64).toInt = Int.ofNat (2 * PpuLcd.cgbu (absCore p)) := by
    have f : (absCore p).cgb = p.cgb := rfl
    unfold Lcd.cgbu PpuLcd.cgbu
    simp only [f]; cases p.cgb <;> decide
  have s : (absCore p).stat_reg = p.stat_reg.toNat := rfl
  unfold Lcd.lyc_triggers PpuLcd.lyc_triggers
  dsimp only
  rw [s, ← c, ← near, ← two, ← lyc_trigger_blocked_link, ← b6]
  dsimp only
  generalize Lcd.lyc_cmp_ly p cc = C
  generalize Lcd.lyc_trigger_blocked p data cc = B
  generalize (4 + 4 * (Lcd.dsu p).toInt64 + 2 * (Lcd.cgbu p).toInt64 : Int64) = N
  generalize (2 * (Lcd.cgbu p).toInt64 : Int64) = M
  simp only [← inc_ly_link, l1, u8_beq, nbeq, nble, intLeb_eq, intLtb_eq, bool_lycnt, bool_lcd,
    cond_ite, decide_eq_true_eq, UInt8.reduceToNat, gt_iff_lt, Int64.le_iff_toInt_le,
    Int64.lt_iff_toInt_lt]

theorem stat_triggers_m0_lyc_m1_cgb_link (p : Core) (old data : UInt8) (lycperiod : Bool)
    (cc : UInt64) :
    Lcd.stat_triggers_m0_lyc_m1_cgb p old data lycperiod cc =
      PpuLcd.stat_triggers_m0_lyc_m1_cgb (absCore p) old.toNat data.toNat lycperiod cc.toNat := by
  have tl := time_to_next_ly_link p cc
  have b3o : (old &&& 0x08).toNat = Nat.land old.toNat 8 := UInt8.toNat_and _ _
  have b4o : (old &&& 0x10).toNat = Nat.land old.toNat 16 := UInt8.toNat_and _ _
  have b3 : (data &&& 0x08).toNat = Nat.land data.toNat 8 := UInt8.toNat_and _ _
  have b4 : (data &&& 0x10).toNat = Nat.land data.toNat 16 := UInt8.toNat_and _ _
  have b6 : (data &&& 0x40).toNat = Nat.land data.toNat 64 := UInt8.toNat_and _ _
  have ly : p.ly.toUInt64.toInt64.toInt = (p.ly.toNat : Int) := by
    have h := p.ly.toNat_lt
    have e : p.ly.toUInt64.toInt64.toInt = p.ly.toUInt64.toBitVec.toInt := rfl
    rw [e, BitVec.toInt_eq_toNat_cond, UInt64.toNat_toBitVec, UInt8.toNat_toUInt64,
      if_pos (by omega)]
  have r : (absCore p).ly = p.ly.toNat := rfl
  have q : (absCore p).ly_time = p.ly_time.toNat := rfl
  have l1 : (p.ly.toUInt64.toInt64 < 143) = (p.ly.toNat < 143) := by
    have k : (143 : Int64).toInt = 143 := by decide
    rw [Int64.lt_iff_toInt_lt, ly, k]; exact propext ⟨fun h => by omega, fun h => by omega⟩
  have l2 : (p.ly.toUInt64.toInt64 == 143) = decide (p.ly.toNat = 143) := by
    have k : (143 : Int64).toInt = 143 := by decide
    by_cases h : p.ly.toNat = 143
    · rw [decide_eq_true h]
      exact beq_iff_eq.mpr (Int64.toInt_inj.mp (by rw [ly, k, h]; rfl))
    · rw [decide_eq_false h]
      refine beq_eq_false_iff_ne.mpr (fun c => h ?_)
      have := congrArg Int64.toInt c
      rw [ly, k] at this; omega
  have l3 : (p.ly.toUInt64.toInt64 < 153) = (p.ly.toNat < 153) := by
    have k : (153 : Int64).toInt = 153 := by decide
    rw [Int64.lt_iff_toInt_lt, ly, k]; exact propext ⟨fun h => by omega, fun h => by omega⟩
  have e : (absCore p).ds = p.ds := rfl
  have dd : ((Lcd.dsu p).toInt64 = 0 ∧ PpuLcd.dsu (absCore p) = 0) ∨
      ((Lcd.dsu p).toInt64 = 1 ∧ PpuLcd.dsu (absCore p) = 1) := by
    unfold Lcd.dsu PpuLcd.dsu
    simp only [e]; cases p.ds
    · exact Or.inl (by decide)
    · exact Or.inr (by decide)
  unfold Lcd.stat_triggers_m0_lyc_m1_cgb PpuLcd.stat_triggers_m0_lyc_m1_cgb
  dsimp only
  rw [r, q, ev_abs, ← tl]
  generalize Lcd.time_to_next_ly p cc = T
  rcases dd with ⟨x, y⟩ | ⟨x, y⟩
  all_goals
    rw [x, y]
    have m1 : ((456 - (144 * 456 - 2) % 456) * (1 + 0) : Int64).toInt = Int.ofNat (2 * (1 + 0)) := by
      decide
    have m2 : ((456 - (144 * 456 - 2) % 456) * (1 + 1) : Int64).toInt = Int.ofNat (2 * (1 + 1)) := by
      decide
    have n1 : (4 + 4 * 0 : Int64).toInt = Int.ofNat (4 + 4 * 0) := by decide
    have n2 : (4 + 4 * 1 : Int64).toInt = Int.ofNat (4 + 4 * 1) := by decide
    have n3 : (4 + 2 * 0 : Int64).toInt = Int.ofNat (4 + 2 * 0) := by decide
    have n4 : (4 + 2 * 1 : Int64).toInt = Int.ofNat (4 + 2 * 1) := by decide
    have n5 : (3 + 3 * 0 : Int64).toInt = Int.ofNat (3 + 3 * 0) := by decide
    have n6 : (3 + 3 * 1 : Int64).toInt = Int.ofNat (3 + 3 * 1) := by decide
    have i1 : ∀ c : Prop, [Decidable c] → ∀ a b : Int64,
        (if c then a else b).toInt = (if c then a.toInt else b.toInt) := fun c _ a b => by
      by_cases h : c
      · simp only [if_pos h]
      · simp only [if_neg h]
    have i2 : ∀ c : Prop, [Decidable c] → ∀ a b : Nat,
        (if c then Int.ofNat a else Int.ofNat b) = Int.ofNat (if c then a else b) := fun c _ a b => by
      by_cases h : c
      · simp only [if_pos h]
      · simp only [if_neg h]
    simp only [← b3, ← b4, ← b6, ← b3o, ← b4o, l1, l2, l3, u8_bne, nbeq, nblt, intLeb_eq,
      intLtb_eq, bool_lycnt, bool_lcd, cond_ite, decide_eq_true_eq, UInt8.reduceToNat, gt_iff_lt,
      Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, UInt64.lt_iff_toNat_lt, EV_M0IRQ, i1,
      m1, m2, n1, n2, n3, n4, n5, n6, i2]

theorem stat_triggers_cgb_link (p : Core) (old data : UInt8) (cc : UInt64) :
    Lcd.stat_triggers_cgb p old data cc =
      PpuLcd.stat_triggers_cgb (absCore p) old.toNat data.toNat cc.toNat := by
  have c := lyc_cmp_ly_link p cc
  have tl := time_to_next_ly_link p cc
  have m : (data &&& ~~~old &&& (0x40 ||| 0x20 ||| 0x10 ||| 0x08)).toNat =
      Nat.land (Nat.land data.toNat (255 - old.toNat)) 120 := by
    have n : (~~~old).toNat = 255 - old.toNat := by
      have h : ∀ n : Fin 256, (~~~(UInt8.ofNat n.val)).toNat = 255 - n.val := by
        set_option maxRecDepth 8000 in decide
      have e := h ⟨old.toNat, old.toNat_lt⟩
      rwa [UInt8.ofNat_toNat] at e
    rw [UInt8.toNat_and, UInt8.toNat_and, n]; rfl
  have b6 : (old &&& 0x40).toNat = Nat.land old.toNat 64 := UInt8.toNat_and _ _
  have two : (2 : Int64).toInt = Int.ofNat 2 := by decide
  have r : (absCore p).ly = p.ly.toNat := rfl
  have s : (absCore p).lyc_src = p.lyc_src.toNat := rfl
  unfold Lcd.stat_triggers_cgb PpuLcd.stat_triggers_cgb
  dsimp only
  rw [r, s, ← c, ← tl, ← m, ← stat_triggers_m0_lyc_m1_cgb_link, ← stat_triggers_m2_cgb_link]
  dsimp only
  generalize Lcd.lyc_cmp_ly p cc = C
  generalize Lcd.time_to_next_ly p cc = T
  simp only [← stat_triggers_m0_lyc_m1_cgb_link, ← b6, u8_beq, u8_bne, nbeq, intLtb_eq, bool_lycnt,
    bool_lcd, cond_ite, decide_eq_true_eq, UInt8.reduceToNat, gt_iff_lt, Int64.lt_iff_toInt_lt, two]

end Ratboy.Ppu.LinkLcd
