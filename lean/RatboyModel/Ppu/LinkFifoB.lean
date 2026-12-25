/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- The pipeline is ported from SameBoy Core/display.c (MIT, Copyright (c) 2015-2024 Lior Halphon).
import RatboyModel.Ppu.Fifo
import RatboyModel.Ppu.AbsCore
import RatboyModel.Ppu.AbsFifo
import RatboyModel.Spec.PpuFifoB
/-! The formal link of the pipeline's upper layer (`fifo.rt`, `fifo/line.rt`, `fifo/mode3.rt`):
the model equals `crates/ppu/specs/PpuFifoB.antt`, which the Rattle functions are proved equal to.
Functions that call the queue, pixel and fetcher functions are not linked yet. -/

namespace Ratboy.Ppu.LinkFifoB

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.Fifo
open RatboyModel RatboyModel.Prelude RatboyModel.Spec

/-! ## Comparisons, bits and arrays -/

private theorem beq8 (a b : UInt8) : (a == b) = Nat.beq a.toNat b.toNat := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt8.toNat_inj]

private theorem beq16 (a b : UInt16) : (a == b) = Nat.beq a.toNat b.toNat := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt16.toNat_inj]

private theorem blt8 (a b : UInt8) : decide (a < b) = Nat.blt a.toNat b.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq, UInt8.lt_iff_toNat_lt]

private theorem ble8 (a b : UInt8) : decide (a ≤ b) = Nat.ble a.toNat b.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq, UInt8.le_iff_toNat_le]

private theorem blt16 (a b : UInt16) : decide (a < b) = Nat.blt a.toNat b.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.blt_eq, UInt16.lt_iff_toNat_lt]

private theorem ble16 (a b : UInt16) : decide (a ≤ b) = Nat.ble a.toNat b.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq, UInt16.le_iff_toNat_le]

private theorem and8 (a b : UInt8) : (a &&& b).toNat = Nat.land a.toNat b.toNat := by
  rw [UInt8.toNat_and]; rfl

private theorem bit8 (a b : UInt8) : ((a &&& b) != 0) = !(Nat.beq (Nat.land a.toNat b.toNat) 0) := by
  rw [bne, beq8, and8]; rfl

private theorem at_bytes (b : ByteArray) (i : Nat) : PpuPalette.«at» (PortLink.bytes b) i = (b.get! i).toNat := by
  have g : ∀ (l : List Nat) (i : Nat), listGetElem? l i = l[i]? := by
    intro l
    induction l with
    | nil => intro i; rfl
    | cons a l ih => intro i; cases i with
      | zero => rfl
      | succ i => exact ih i
  have e : b.get! i = b.data.toList[i]?.getD 0 := by
    cases b with
    | mk d =>
      show d[i]! = d.toList[i]?.getD 0
      rw [getElem!_def, Array.getElem?_toList]
      cases d[i]? <;> rfl
  show PpuPalette.byte (listGetElem? (PortLink.bytes b) i) = _
  rw [g, e]
  show PpuPalette.byte ((b.data.toList.map UInt8.toNat)[i]?) = _
  rw [List.getElem?_map]
  cases b.data.toList[i]? <;> rfl

private theorem bytes_set (b : ByteArray) (i : Nat) (v : UInt8) :
    PortLink.bytes (b.set! i v) = (PortLink.bytes b).set i v.toNat := by
  cases b with
  | mk d =>
    show (d.set! i v).toList.map UInt8.toNat = (d.toList.map UInt8.toNat).set i v.toNat
    rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, List.map_set]

/-! ## fifo.rt -/

theorem load_registers_link (p : Ppu) (f : Fifo) :
    absFifo (Fifo.load_registers p f)
      = PpuFifoB.load_registers (absCore p.toCore) (absFifo f) := rfl

/-! ## fifo/line.rt -/

theorem next_line_link (l : UInt8) :
    (Line.next_line l).toNat = PpuFifoB.next_line l.toNat := by
  have h : decide (l ≥ 153) = Nat.ble 153 l.toNat := ble8 153 l
  show _ = (match Nat.ble 153 l.toNat with | true => 0 | false => l.toNat + 1)
  unfold Line.next_line
  rw [← h]
  by_cases c : l ≥ 153
  · rw [if_pos c, decide_eq_true c]; rfl
  · rw [if_neg c, decide_eq_false c]
    have : l.toNat < 153 := by
      rw [ge_iff_le, UInt8.le_iff_toNat_le] at c
      exact Nat.lt_of_not_le c
    show (l + 1).toNat = l.toNat + 1
    rw [UInt8.toNat_add]
    exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right this 1) (by decide))

theorem mode3_start_dot_link (p : Ppu) (f : Fifo) :
    (Line.mode3_start_dot p f).toNat
      = PpuFifoB.mode3_start_dot (absCore p.toCore) (absFifo f) := by
  unfold Line.mode3_start_dot PpuFifoB.mode3_start_dot
  show _ = (match (!f.first_line) with | true => 89 | false => (match p.cgb with | true => 91 | false => 92))
  cases f.first_line <;> cases p.cgb <;> rfl

theorem wy_compare_line_link (p : Ppu) (f : Fifo) :
    (Line.wy_compare_line p f).toNat
      = PpuFifoB.wy_compare_line (absCore p.toCore) (absFifo f) := by
  have h3 : decide (f.dot ≥ 3) = Nat.ble 3 f.dot.toNat := ble16 3 f.dot
  have h0 : (f.line == 0) = Nat.beq f.line.toNat 0 := beq8 f.line 0
  unfold Line.wy_compare_line PpuFifoB.wy_compare_line
  show _ = (match (p.cgb && !p.ds) || Nat.ble 3 f.dot.toNat with
    | true => f.line.toNat
    | false => (match Nat.beq f.line.toNat 0 with | true => 0 | false => f.line.toNat - 1))
  rw [h3, ← h0]
  cases (p.cgb && !p.ds) || Nat.ble 3 f.dot.toNat
  · cases h : f.line == 0
    · have : f.line.toNat ≠ 0 := by
        rw [h0] at h; exact Nat.ne_of_beq_eq_false h
      show (f.line - 1).toNat = f.line.toNat - 1
      rw [UInt8.toNat_sub_of_le]
      · rfl
      · rw [UInt8.le_iff_toNat_le]; exact Nat.one_le_iff_ne_zero.mpr this
    · rfl
  · rfl

theorem wy_check_link (p : Ppu) (f : Fifo) (l : UInt8) :
    absFifo (Line.wy_check p f l) = PpuFifoB.wy_check (absFifo f) l.toNat := by
  unfold Line.wy_check PpuFifoB.wy_check
  show _ = (match (!(Nat.beq (Nat.land f.lcdc.toNat 32) 0)) && Nat.beq f.wy.toNat l.toNat with
    | true => _ | false => _)
  rw [show (32 : Nat) = (32 : UInt8).toNat from rfl, ← bit8, ← beq8]
  cases ((f.lcdc &&& 32) != 0 && f.wy == l) <;> rfl

theorem scheduled_wy_check_link (p : Ppu) (f : Fifo) :
    absFifo (Line.scheduled_wy_check p f)
      = PpuFifoB.scheduled_wy_check (absCore p.toCore) (absFifo f) := by
  have e : absFifo { f with wy_check_pending := false }
      = { absFifo f with wy_check_pending := false } := rfl
  unfold Line.scheduled_wy_check
  dsimp only
  generalize hg : ({ f with wy_check_pending := false } : Fifo) = g
  have es : PpuFifoB.scheduled_wy_check (absCore p.toCore) (absFifo f)
      = (match g.wy_triggered || Nat.ble 144 g.line.toNat with
        | true => absFifo g
        | false => PpuFifoB.scheduled_wy_check_run (absCore p.toCore) (absFifo g)) := by
    subst hg; rfl
  rw [es]
  have h144 : decide (g.line ≥ 144) = Nat.ble 144 g.line.toNat := ble8 144 g.line
  have e1 : f.wy_triggered = g.wy_triggered := by subst hg; rfl
  have e2 : f.line = g.line := by subst hg; rfl
  rw [← h144, e1, e2]
  cases g.wy_triggered || decide (g.line ≥ 144)
  · simp only [Bool.false_eq_true, if_false]
    have er : PpuFifoB.scheduled_wy_check_run (absCore p.toCore) (absFifo g)
        = (let k := absFifo (Line.wy_check p g (Line.wy_compare_line p g))
           match k.wy_triggered && k.m3 && p.cgb && !p.ds with
           | true => { k with wy_just_checked := true }
           | false => k) := by
      rw [wy_check_link, wy_compare_line_link]; rfl
    rw [er]
    generalize Line.wy_check p g (Line.wy_compare_line p g) = k
    show _ = (match k.wy_triggered && k.m3 && p.cgb && !p.ds with
      | true => { absFifo k with wy_just_checked := true }
      | false => absFifo k)
    cases (k.wy_triggered && k.m3 && p.cgb && !p.ds) <;> rfl
  · rfl

theorem idle_dots_link (p : Ppu) (f : Fifo) :
    (Line.idle_dots p f).toNat = PpuFifoB.idle_dots (absCore p.toCore) (absFifo f) := by
  have hm := mode3_start_dot_link p f
  have h455 : decide (f.dot ≥ 455) = Nat.ble 455 f.dot.toNat := ble16 455 f.dot
  unfold Line.idle_dots
  dsimp only
  show _ = (match (!f.synced || f.m3 || f.wy_check_pending || Nat.ble 455 f.dot.toNat) with
    | true => 0
    | false => (match Nat.ble 144 f.line.toNat with
      | true => 456 - (f.dot.toNat + 1)
      | false => (match Nat.blt (f.dot.toNat + 1) 4 with
        | true => 4 - (f.dot.toNat + 1)
        | false => (match Nat.blt 84 (f.dot.toNat + 1)
                        && Nat.blt (f.dot.toNat + 1) (PpuFifoB.mode3_start_dot (absCore p.toCore) (absFifo f)) with
          | true => (PpuFifoB.mode3_start_dot (absCore p.toCore) (absFifo f)) - (f.dot.toNat + 1)
          | false => (match Nat.blt (PpuFifoB.mode3_start_dot (absCore p.toCore) (absFifo f)) (f.dot.toNat + 1) with
            | true => 456 - (f.dot.toNat + 1)
            | false => 0)))))
  rw [← hm]
  rw [← h455]
  cases hc : (!f.synced || f.m3 || f.wy_check_pending || decide (f.dot ≥ 455))
  · simp only [Bool.false_eq_true, if_false]
    have hd : f.dot.toNat < 455 := by
      rw [Bool.or_eq_false_iff] at hc
      have := of_decide_eq_false hc.2
      rw [ge_iff_le, UInt16.le_iff_toNat_le] at this
      exact Nat.lt_of_not_le this
    have hnd : (f.dot + 1).toNat = f.dot.toNat + 1 := by
      rw [UInt16.toNat_add]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_right hd 1) (by decide))
    have h144 : decide (f.line ≥ 144) = Nat.ble 144 f.line.toNat := ble8 144 f.line
    have h4 : decide (f.dot + 1 < 4) = Nat.blt (f.dot.toNat + 1) 4 := by rw [blt16, hnd]; rfl
    have h84 : decide (f.dot + 1 > 84) = Nat.blt 84 (f.dot.toNat + 1) := by
      show decide (84 < f.dot + 1) = _
      rw [blt16, hnd]; rfl
    have hlt : decide (f.dot + 1 < Line.mode3_start_dot p f)
        = Nat.blt (f.dot.toNat + 1) (Line.mode3_start_dot p f).toNat := by rw [blt16, hnd]
    have hgt : decide (f.dot + 1 > Line.mode3_start_dot p f)
        = Nat.blt (Line.mode3_start_dot p f).toNat (f.dot.toNat + 1) := by
      show decide (Line.mode3_start_dot p f < f.dot + 1) = _
      rw [blt16, hnd]
    have sub : ∀ (a b : UInt16), b.toNat ≤ a.toNat → (a - b).toNat = a.toNat - b.toNat :=
      fun a b h => UInt16.toNat_sub_of_le a b (UInt16.le_iff_toNat_le.mpr h)
    rw [← h144, ← h4, ← h84, ← hlt, ← hgt]
    by_cases c1 : f.line ≥ 144
    · rw [if_pos c1, decide_eq_true c1]
      show (456 - (f.dot + 1)).toNat = 456 - (f.dot.toNat + 1)
      rw [sub, hnd]; · rfl
      rw [hnd]; show _ ≤ 456; omega
    rw [if_neg c1, decide_eq_false c1]
    by_cases c2 : f.dot + 1 < 4
    · rw [if_pos c2, decide_eq_true c2]
      show (4 - (f.dot + 1)).toNat = 4 - (f.dot.toNat + 1)
      rw [sub, hnd]; · rfl
      rw [UInt16.lt_iff_toNat_lt, hnd] at c2; rw [hnd]; exact Nat.le_of_lt c2
    rw [if_neg c2, decide_eq_false c2]
    cases c3 : (decide (f.dot + 1 > 84) && decide (f.dot + 1 < Line.mode3_start_dot p f))
    · simp only [Bool.false_eq_true, if_false]
      by_cases c4 : f.dot + 1 > Line.mode3_start_dot p f
      · rw [if_pos c4, decide_eq_true c4]
        show (456 - (f.dot + 1)).toNat = 456 - (f.dot.toNat + 1)
        rw [sub, hnd]; · rfl
        rw [hnd]; show _ ≤ 456; omega
      · rw [if_neg c4, decide_eq_false c4]; rfl
    · simp only [if_true]
      rw [Bool.and_eq_true] at c3
      have c5 := of_decide_eq_true c3.2
      rw [UInt16.lt_iff_toNat_lt] at c5
      rw [sub _ _ (Nat.le_of_lt c5), hnd]
  · rfl

theorem skip_link (p : Ppu) (f : Fifo) (k : UInt16) (h : f.dot.toNat + k.toNat < 65536) :
    absFifo (Line.skip p f k) = PpuFifoB.skip (absFifo f) k.toNat := by
  have e : (f.dot + k).toNat = f.dot.toNat + k.toNat := by
    rw [UInt16.toNat_add]; exact Nat.mod_eq_of_lt h
  show { absFifo f with dot := (f.dot + k).toNat } = { absFifo f with dot := f.dot.toNat + k.toNat }
  rw [e]

/-! ### The line and dot of a clock value -/

/-- `position` for times that do not overflow (the clock never gets near 2^63). -/
theorem position_link (p : Ppu) (t : UInt64) (ht : t.toNat < 2 ^ 63)
    (hl : p.ly_time.toNat < 2 ^ 63) :
    (Line.position p t).1.toNat = PpuFifoB.position_line (absCore p.toCore) t.toNat ∧
    (Line.position p t).2.toNat = PpuFifoB.position_dot (absCore p.toCore) t.toNat := by
  have hly := p.ly.toNat_lt
  have hblt : Nat.blt t.toNat p.ly_time.toNat = decide (t < p.ly_time) := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, UInt64.lt_iff_toNat_lt]
  unfold Line.position PpuFifoB.position_line PpuFifoB.position_dot PpuFifoB.pos_dot0
    PpuFifoB.pos_ly PpuFifoB.pos_d PpuFifoB.pos_far PpuFifoB.pos_k PpuFifoB.pos_lt
  simp only [absCore, hblt]
  have key : ∀ (ly1 d1 : UInt64) (lyN dN : Nat), ly1.toNat = lyN → d1.toNat = dN → lyN < 154 + 256 →
      1 ≤ dN →
      let back : UInt64 := if p.ds then (d1 - 1) >>> 1 else d1 - 1
      let lc := satSub 455 back
      let off : UInt32 := if p.cgb then Fifo.LINE_OFFSET_CGB else Fifo.LINE_OFFSET
      let dot0 := lc + off.toUInt64
      let ly2 : UInt64 := if dot0 ≥ 456 then (ly1 + 1) % 154 else ly1
      let dot : UInt64 := if dot0 ≥ 456 then dot0 - 456 else dot0
      let n0 := 455 - (match p.ds with | true => (dN - 1) / 2 | false => dN - 1) + 8
      ly2.toUInt8.toNat = (match Nat.ble 456 n0 with | true => (lyN + 1) % 154 | false => lyN) % 256 ∧
      dot.toUInt16.toNat = (match Nat.ble 456 n0 with | true => n0 - 456 | false => n0) % 65536 := by
    intro ly1 d1 lyN dN e1 e2 hb h1 back lc off dot0 ly2 dot n0
    have hsub : (d1 - 1).toNat = dN - 1 := by
      rw [UInt64.toNat_sub_of_le, e2]; · rfl
      rw [UInt64.le_iff_toNat_le, e2]; exact h1
    have hback : back.toNat = (match p.ds with | true => (dN - 1) / 2 | false => dN - 1) := by
      show (if p.ds then (d1 - 1) >>> 1 else d1 - 1).toNat = _
      cases p.ds
      · exact hsub
      · show ((d1 - 1) >>> 1).toNat = (dN - 1) / 2
        rw [UInt64.toNat_shiftRight, hsub]
        exact Nat.shiftRight_eq_div_pow _ _
    have hlc : lc.toNat = 455 - back.toNat := by
      show (satSub 455 back).toNat = _
      unfold satSub
      by_cases c : (455 : UInt64) ≥ back
      · rw [if_pos c, UInt64.toNat_sub_of_le _ _ c]; rfl
      · rw [if_neg c]
        rw [ge_iff_le, UInt64.le_iff_toNat_le] at c
        have : 455 < back.toNat := Nat.lt_of_not_le c
        show 0 = _
        omega
    have hoff : off.toUInt64 = 8 := by
      show (if p.cgb then Fifo.LINE_OFFSET_CGB else Fifo.LINE_OFFSET).toUInt64 = 8
      cases p.cgb <;> rfl
    have hdot0 : dot0.toNat = n0 := by
      show (lc + off.toUInt64).toNat = 455 - _ + 8
      rw [hoff, UInt64.toNat_add, hlc, hback]
      show (455 - _ + 8) % 18446744073709551616 = _
      omega
    have hn0 : n0 ≤ 463 := by show 455 - _ + 8 ≤ 463; omega
    have hge : decide (dot0 ≥ 456) = Nat.ble 456 n0 := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq, ge_iff_le, UInt64.le_iff_toNat_le, hdot0]
      rfl
    by_cases c : dot0 ≥ 456
    · have c' : Nat.ble 456 n0 = true := by rw [← hge]; exact decide_eq_true c
      rw [c']
      have e3 : ly2 = (ly1 + 1) % 154 := if_pos c
      have e4 : dot = dot0 - 456 := if_pos c
      rw [e3, e4, UInt64.toNat_toUInt8, UInt64.toNat_toUInt16, UInt64.toNat_sub_of_le _ _ c, hdot0,
        UInt64.toNat_mod, UInt64.toNat_add, e1]
      constructor
      · show ((lyN + 1) % 18446744073709551616 % 154) % 256 = (lyN + 1) % 154 % 256
        omega
      · rfl
    · have c' : Nat.ble 456 n0 = false := by rw [← hge]; exact decide_eq_false c
      rw [c']
      have e3 : ly2 = ly1 := if_neg c
      have e4 : dot = dot0 := if_neg c
      rw [e3, e4, UInt64.toNat_toUInt8, UInt64.toNat_toUInt16, e1, hdot0]
      exact ⟨rfl, rfl⟩
  apply key
  · by_cases c : t < p.ly_time
    · have c' := c
      rw [UInt64.lt_iff_toNat_lt] at c'
      have hd : (p.ly_time - t).toNat = p.ly_time.toNat - t.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt c'))
      rw [if_pos c, decide_eq_true c]
      have hfar : Nat.blt (match p.ds with | true => 912 | false => 456) (p.ly_time.toNat - t.toNat)
          = decide (p.ly_time - t > (if p.ds then 912 else 456)) := by
        rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, gt_iff_lt, UInt64.lt_iff_toNat_lt, hd]
        cases p.ds <;> exact Iff.rfl
      simp only [hfar]
      cases p.ds
      all_goals
        simp only [Bool.false_eq_true, if_false, if_true]
        split
        · rename_i c2
          rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hd] at c2
          simp only [UInt64.reduceToNat] at c2
          rw [Nat.blt_eq.mpr c2]
          dsimp only
          simp only [UInt64.toNat_mod, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_mul,
            UInt64.toNat_div, UInt8.toNat_toUInt64, UInt64.reduceToNat]
          omega
        · rename_i c2
          rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hd] at c2
          simp only [UInt64.reduceToNat] at c2
          simp only [Bool.eq_false_iff.mpr (fun h => c2 (Nat.blt_eq.mp h))]
          exact UInt8.toNat_toUInt64 _
    · have c' := c
      rw [UInt64.lt_iff_toNat_lt] at c'
      have hd : (t - p.ly_time).toNat = t.toNat - p.ly_time.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt c'))
      rw [if_neg c, decide_eq_false c]
      cases p.ds
      all_goals
        simp only [Bool.false_eq_true, if_false, if_true, UInt64.toNat_mod, UInt64.toNat_add,
          UInt64.toNat_div, UInt8.toNat_toUInt64, UInt64.reduceToNat, hd]
        omega
  · by_cases c : t < p.ly_time
    · have c' := c
      rw [UInt64.lt_iff_toNat_lt] at c'
      have hd : (p.ly_time - t).toNat = p.ly_time.toNat - t.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt c'))
      rw [if_pos c, decide_eq_true c]
      have hfar : Nat.blt (match p.ds with | true => 912 | false => 456) (p.ly_time.toNat - t.toNat)
          = decide (p.ly_time - t > (if p.ds then 912 else 456)) := by
        rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, gt_iff_lt, UInt64.lt_iff_toNat_lt, hd]
        cases p.ds <;> exact Iff.rfl
      simp only [hfar]
      cases p.ds
      all_goals
        simp only [Bool.false_eq_true, if_false, if_true]
        split
        · rename_i c2
          rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hd] at c2
          simp only [UInt64.reduceToNat] at c2
          rw [Nat.blt_eq.mpr c2]
          dsimp only
          simp only [UInt64.toNat_sub, UInt64.toNat_mul, UInt64.toNat_div, UInt64.reduceToNat]
          omega
        · rename_i c2
          rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hd] at c2
          simp only [UInt64.reduceToNat] at c2
          simp only [Bool.eq_false_iff.mpr (fun h => c2 (Nat.blt_eq.mp h))]
          exact hd
    · have c' := c
      rw [UInt64.lt_iff_toNat_lt] at c'
      have hd : (t - p.ly_time).toNat = t.toNat - p.ly_time.toNat :=
        UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt c'))
      rw [if_neg c, decide_eq_false c]
      cases p.ds
      all_goals
        simp only [Bool.false_eq_true, if_false, if_true, UInt64.toNat_sub, UInt64.toNat_add,
          UInt64.toNat_mul, UInt64.toNat_div, UInt64.reduceToNat, hd]
        omega
  · cases decide (t < p.ly_time)
    · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    · cases Nat.blt _ _
      · exact Nat.lt_of_lt_of_le hly (by decide)
      · exact Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  · by_cases c : t < p.ly_time
    · have c' := c
      rw [UInt64.lt_iff_toNat_lt] at c'
      rw [decide_eq_true c]
      cases hf : Nat.blt _ _
      · show 1 ≤ p.ly_time.toNat - t.toNat
        omega
      · rw [Nat.blt_eq] at hf
        show 1 ≤ p.ly_time.toNat - t.toNat - _ * _
        cases p.ds
        all_goals
          simp only [Bool.false_eq_true, if_false, if_true] at hf ⊢
          omega
    · have c' := c
      rw [UInt64.lt_iff_toNat_lt] at c'
      rw [decide_eq_false c]
      show 1 ≤ p.ly_time.toNat + _ * _ - t.toNat
      cases p.ds
      all_goals
        simp only [Bool.false_eq_true, if_false, if_true]
        omega

/-! ### The OAM scan -/

theorem find_slot_link (f : Fifo) (x : UInt8) (n : Nat) :
    Line.find_slot x n n 0 f = PpuFifoB.find_slot (absFifo f) x.toNat n := by
  have h : ∀ fuel j, fuel + j = n →
      Line.find_slot x n fuel j f = PpuFifoB.slot_from fuel x.toNat j (PortLink.bytes f.vis_x) := by
    intro fuel
    induction fuel with
    | zero => intro j _; rfl
    | succ fuel ih =>
      intro j hj
      have hlt : j < n := by omega
      unfold Line.find_slot PpuFifoB.slot_from
      rw [if_pos hlt, at_bytes, ← ble8]
      by_cases c : f.vis_x.get! j ≤ x
      · rw [if_pos c, decide_eq_true c]
      · rw [if_neg c, decide_eq_false c]
        exact ih (j + 1) (by omega)
  exact h n 0 rfl

theorem shift_up_link (f : Fifo) (j n : Nat) :
    absFifo (Line.shift_up j n n f) = PpuFifoB.shift_up (absFifo f) j n := by
  have h : ∀ fuel k (f : Fifo), k - j ≤ fuel →
      absFifo (Line.shift_up j fuel k f) =
        { absFifo f with vis_idx := PpuFifoB.shifted (k - j) k (PortLink.bytes f.vis_idx),
                         vis_x := PpuFifoB.shifted (k - j) k (PortLink.bytes f.vis_x),
                         vis_y := PpuFifoB.shifted (k - j) k (PortLink.bytes f.vis_y) } := by
    intro fuel
    induction fuel with
    | zero =>
      intro k f hk
      rw [Nat.le_zero.mp hk]
      rfl
    | succ fuel ih =>
      intro k f hk
      unfold Line.shift_up
      by_cases c : k > j
      · have e : k - j = (k - 1 - j) + 1 := by omega
        rw [if_pos c, ih (k - 1) _ (by omega), e]
        simp only [bytes_set, ← at_bytes]
        rfl
      · have e : k - j = 0 := by omega
        rw [if_neg c, e]
        rfl
  exact h n n f (by omega)

private theorem oam_at_link (p : Core) (i : Nat) :
    (Render.oam_at p i).toNat = PpuRender.oam_at (absCore p) i := by
  unfold Render.oam_at PpuRender.oam_at
  show _ = (match (p.oam_dma || Nat.ble 160 i) with
    | true => 255 | false => PpuPalette.«at» (PortLink.bytes p.oam) i)
  have h : decide (i ≥ 160) = Nat.ble 160 i := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.ble_eq]
  rw [← h, at_bytes]
  cases (p.oam_dma || decide (i ≥ 160)) <;> rfl

/-- The part of `add_object` after the Y/X read. -/
private def entry (f : Fifo) (index : Nat) (x y : UInt8) : Fifo :=
  if f.n_vis == 10 then f
  else
    let h : Int := if (f.lcdc &&& 0x04) != 0 then 16 else 8
    let top : Int := (y.toNat : Int) - 16
    let line : Int := (f.line.toNat : Int)
    if top > line || top + h ≤ line then f
    else
      let n := f.n_vis.toNat
      let j := Line.find_slot x n n 0 f
      let f := Line.shift_up j n n f
      { f with vis_idx := f.vis_idx.set! j index.toUInt8, vis_x := f.vis_x.set! j x,
               vis_y := f.vis_y.set! j y, n_vis := (n + 1).toUInt8 }

private theorem entry_link (f : Fifo) (index : Nat) (x y : UInt8) :
    absFifo (entry f index x y) = PpuFifoB.add_entry (absFifo f) index x.toNat y.toNat := by
  unfold entry PpuFifoB.add_entry
  show _ = (match Nat.beq f.n_vis.toNat 10 with
    | true => absFifo f
    | false => (match PpuFifoB.covers_line f.line.toNat y.toNat
          (!(Nat.beq (Nat.land f.lcdc.toNat 4) 0)) with
      | true => PpuFifoB.insert_at (absFifo f)
          (PpuFifoB.find_slot (absFifo f) x.toNat f.n_vis.toNat) index x.toNat y.toNat
      | false => absFifo f))
  have h10 : (f.n_vis == 10) = Nat.beq f.n_vis.toNat 10 := beq8 f.n_vis 10
  have h4 : ((f.lcdc &&& 0x04) != 0) = !(Nat.beq (Nat.land f.lcdc.toNat 4) 0) := bit8 f.lcdc 4
  rw [← h10, ← h4, ← find_slot_link]
  cases f.n_vis == 10
  · simp only [Bool.false_eq_true, if_false]
    have hc : PpuFifoB.covers_line f.line.toNat y.toNat ((f.lcdc &&& 0x04) != 0)
        = !(decide ((y.toNat : Int) - 16 > (f.line.toNat : Int))
            || decide ((y.toNat : Int) - 16 + (if (f.lcdc &&& 0x04) != 0 then 16 else 8)
                  ≤ (f.line.toNat : Int))) := by
      unfold PpuFifoB.covers_line
      dsimp only
      congr 2
      · rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
        exact ⟨fun h => by omega, fun h => by omega⟩
      · cases ((f.lcdc &&& 0x04) != 0)
        all_goals
          rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
          simp only [Bool.false_eq_true, if_false, if_true]
          exact ⟨fun h => by omega, fun h => by omega⟩
    rw [hc]
    cases (decide ((y.toNat : Int) - 16 > (f.line.toNat : Int))
        || decide ((y.toNat : Int) - 16 + (if (f.lcdc &&& 0x04) != 0 then 16 else 8)
              ≤ (f.line.toNat : Int)))
    · simp only [Bool.false_eq_true, if_false, Bool.not_false]
      have es : PpuFifoB.insert_at (absFifo f) (Line.find_slot x f.n_vis.toNat f.n_vis.toNat 0 f) index
            x.toNat y.toNat
          = (let g := absFifo (Line.shift_up (Line.find_slot x f.n_vis.toNat f.n_vis.toNat 0 f)
                f.n_vis.toNat f.n_vis.toNat f)
             { g with vis_idx := g.vis_idx.set (Line.find_slot x f.n_vis.toNat f.n_vis.toNat 0 f) (index % 256),
                      vis_x := g.vis_x.set (Line.find_slot x f.n_vis.toNat f.n_vis.toNat 0 f) x.toNat,
                      vis_y := g.vis_y.set (Line.find_slot x f.n_vis.toNat f.n_vis.toNat 0 f) y.toNat,
                      n_vis := (f.n_vis.toNat + 1) % 256 }) := by
        rw [shift_up_link]; rfl
      rw [es]
      generalize Line.find_slot x f.n_vis.toNat f.n_vis.toNat 0 f = j
      generalize Line.shift_up j f.n_vis.toNat f.n_vis.toNat f = g
      have ei : index.toUInt8.toNat = index % 256 := by
        show (UInt8.ofNat index).toNat = _
        exact UInt8.toNat_ofNat'
      have en' : (f.n_vis.toNat + 1).toUInt8.toNat = (f.n_vis.toNat + 1) % 256 := by
        show (UInt8.ofNat _).toNat = _
        exact UInt8.toNat_ofNat'
      show { absFifo g with
          vis_idx := PortLink.bytes (g.vis_idx.set! j index.toUInt8), vis_x := PortLink.bytes (g.vis_x.set! j x),
          vis_y := PortLink.bytes (g.vis_y.set! j y), n_vis := (f.n_vis.toNat + 1).toUInt8.toNat } = _
      rw [bytes_set, bytes_set, bytes_set, ei, en']
      rfl
    · rfl
  · rfl

theorem add_object_link (p : Ppu) (f : Fifo) (index : Nat) :
    absFifo (Line.add_object p f index)
      = PpuFifoB.add_object (absCore p.toCore) (absFifo f) index := by
  unfold PpuFifoB.add_object
  show _ = (match (p.oam_dma && !p.cpu_halted) with
    | true => PpuFifoB.add_entry (absFifo f) index f.scan_x.toNat f.scan_y.toNat
    | false => PpuFifoB.add_entry
        { absFifo f with
            scan_y := PpuRender.oam_at (absCore p.toCore) (index * 4),
            scan_x := PpuRender.oam_at (absCore p.toCore) (index * 4 + 1) }
        index (PpuRender.oam_at (absCore p.toCore) (index * 4 + 1))
        (PpuRender.oam_at (absCore p.toCore) (index * 4)))
  have e : Line.add_object p f index =
      if p.oam_dma && !p.cpu_halted then entry f index f.scan_x f.scan_y
      else entry { f with scan_y := Render.oam_at p.toCore (index * 4),
                          scan_x := Render.oam_at p.toCore (index * 4 + 1) }
        index (Render.oam_at p.toCore (index * 4 + 1)) (Render.oam_at p.toCore (index * 4)) := by
    unfold Line.add_object entry
    cases (p.oam_dma && !p.cpu_halted) <;> rfl
  rw [e, ← oam_at_link, ← oam_at_link]
  cases (p.oam_dma && !p.cpu_halted)
  · simp only [Bool.false_eq_true, if_false]
    exact entry_link _ _ _ _
  · simp only [if_true]
    exact entry_link _ _ _ _

/-- `scan_dot` is only called with `d` in 4..=84. -/
theorem scan_dot_link (p : Ppu) (f : Fifo) (d : UInt16) (hd : 4 ≤ d.toNat) :
    absFifo (Line.scan_dot p f d) = PpuFifoB.scan_dot (absCore p.toCore) (absFifo f) d.toNat := by
  unfold Line.scan_dot PpuFifoB.scan_dot
  have start : absFifo (if d == 4 then { Line.wy_check p f f.line with n_vis := 0 } else f)
      = PpuFifoB.scan_start (absFifo f) d.toNat := by
    have h4 : (d == 4) = Nat.beq d.toNat 4 := beq16 d 4
    have es : PpuFifoB.scan_start (absFifo f) d.toNat
        = (match Nat.beq d.toNat 4 with
          | true => { PpuFifoB.wy_check (absFifo f) f.line.toNat with n_vis := 0 }
          | false => absFifo f) := rfl
    rw [es, ← h4, ← wy_check_link p]
    cases d == 4 <;> rfl
  dsimp only
  rw [← start]
  generalize (if d == 4 then { Line.wy_check p f f.line with n_vis := 0 } else f) = g
  unfold PpuFifoB.scan_entry
  show _ = (match g.first_line with
    | true => absFifo g
    | false => (match p.cgb with
      | true => (match Nat.blt ((d.toNat - 4) / 2) 40 with
        | true => PpuFifoB.add_object (absCore p.toCore) (absFifo g) ((d.toNat - 4) / 2)
        | false => absFifo g)
      | false => (match Nat.ble 6 d.toNat with
        | true => PpuFifoB.add_object (absCore p.toCore) (absFifo g) ((d.toNat - 6) / 2)
        | false => absFifo g)))
  have sub : ∀ (a b : UInt16), b.toNat ≤ a.toNat → (a - b).toNat = a.toNat - b.toNat :=
    fun a b h => UInt16.toNat_sub_of_le a b (UInt16.le_iff_toNat_le.mpr h)
  have e4 : ((d - 4) / 2).toNat = (d.toNat - 4) / 2 := by
    rw [UInt16.toNat_div, sub d 4 hd]; rfl
  cases g.first_line
  · simp only [Bool.false_eq_true, if_false]
    cases p.cgb
    · simp only [Bool.false_eq_true, if_false]
      have h6 : decide (d ≥ 6) = Nat.ble 6 d.toNat := ble16 6 d
      rw [← h6]
      by_cases c : d ≥ 6
      · rw [if_pos c, decide_eq_true c]
        have c' : (6 : UInt16).toNat ≤ d.toNat := UInt16.le_iff_toNat_le.mp c
        have e6 : ((d - 6) / 2).toNat = (d.toNat - 6) / 2 := by
          rw [UInt16.toNat_div, sub d 6 c']; rfl
        rw [e6]
        exact add_object_link _ _ _
      · rw [if_neg c, decide_eq_false c]
    · simp only [if_true]
      have h40 : decide ((d - 4) / 2 < 40) = Nat.blt ((d.toNat - 4) / 2) 40 := by
        rw [blt16, e4]; rfl
      rw [← h40]
      by_cases c : (d - 4) / 2 < 40
      · rw [if_pos c, decide_eq_true c, e4]
        exact add_object_link _ _ _
      · rw [if_neg c, decide_eq_false c]
  · rfl

/-! ## fifo/mode3.rt -/

theorem sleep_link (p : Ppu) (f : Fifo) (next : UInt8) (dots : UInt16) :
    absFifo (Mode3.sleep p f next dots) = PpuFifoB.sleep (absFifo f) next.toNat dots.toNat := rfl

theorem window_tail_link (p : Ppu) (f : Fifo) :
    absFifo (Mode3.window_tail p f) = PpuFifoB.window_tail (absFifo f) := rfl

theorem priority_by_x_link (p : Ppu) :
    Mode3.priority_by_x p = PpuFifoB.priority_by_x (absCore p.toCore) := by
  show _ = (!p.cgb || p.cgb_dmg || !(Nat.beq (Nat.land p.io_opri.toNat 1) 0))
  unfold Mode3.priority_by_x
  rw [bit8]; rfl

theorem x_match_link (p : Ppu) (f : Fifo) :
    (Mode3.x_match p f).toNat = PpuFifoB.x_match (absFifo f) := by
  unfold Mode3.x_match PpuFifoB.x_match PpuFifoB.x_match_of
  have e : (f.position_in_line + 8).toNat = (f.position_in_line.toNat + 8) % 256 := by
    rw [UInt8.toNat_add]; rfl
  show _ = (match Nat.blt 240 ((f.position_in_line.toNat + 8) % 256) with
    | true => 0 | false => (f.position_in_line.toNat + 8) % 256)
  rw [← e]
  have h : decide (f.position_in_line + 8 > 0xF0) = Nat.blt 240 (f.position_in_line + 8).toNat :=
    blt8 240 _
  rw [← h]
  dsimp only
  by_cases c : f.position_in_line + 8 > 0xF0
  · rw [if_pos c, decide_eq_true c]; rfl
  · rw [if_neg c, decide_eq_false c]

theorem object_due_link (p : Ppu) (f : Fifo) :
    Mode3.object_due p f = PpuFifoB.object_due (absCore p.toCore) (absFifo f) := by
  unfold Mode3.object_due PpuFifoB.object_due
  show _ = (match Nat.beq f.n_vis.toNat 0 with
    | true => false
    | false => (match Nat.beq (Nat.land f.lcdc.toNat 2) 0 && !p.cgb with
      | true => false
      | false => Nat.beq (PpuPalette.«at» (PortLink.bytes f.vis_x) (f.n_vis.toNat - 1))
          (PpuFifoB.x_match (absFifo f))))
  have h0 : (f.n_vis == 0) = Nat.beq f.n_vis.toNat 0 := beq8 f.n_vis 0
  have h2 : ((f.lcdc &&& 0x02) == 0) = Nat.beq (Nat.land f.lcdc.toNat 2) 0 := by
    rw [beq8, and8]; rfl
  rw [← h0, ← h2, at_bytes, ← x_match_link p]
  dsimp only
  cases hn : f.n_vis == 0
  · simp only [Bool.false_eq_true, if_false]
    have hne : f.n_vis.toNat ≠ 0 := by
      rw [h0] at hn; exact Nat.ne_of_beq_eq_false hn
    have e : (f.n_vis - 1).toNat = f.n_vis.toNat - 1 := by
      rw [UInt8.toNat_sub_of_le]; · rfl
      rw [UInt8.le_iff_toNat_le]; exact Nat.one_le_iff_ne_zero.mpr hne
    rw [e]
    cases ((f.lcdc &&& 0x02) == 0 && !p.cgb)
    · exact beq8 _ _
    · rfl
  · rfl

/-- `obj_oam` for times that do not overflow. -/
theorem obj_oam_link (p : Ppu) (f : Fifo) (addr : Nat) (h : f.cc.toNat < 2 ^ 63) :
    (Mode3.obj_oam p f addr).toNat
      = PpuFifoB.obj_oam (absCore p.toCore) (absFifo f) addr := by
  unfold Mode3.obj_oam PpuFifoB.obj_oam
  show _ = (match (!p.oam_dma) with
    | true => PpuRender.oam_at (absCore p.toCore) addr
    | false => PpuFifoB.obj_oam_dma (absCore p.toCore) (absFifo f) (PpuFifoB.dma_dest (absFifo f))
        (PpuFifoB.dma_dest (absFifo f) / 2 * 2 + addr % 2))
  cases p.oam_dma
  · simp only [Bool.not_false, if_true]
    exact oam_at_link _ _
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    have done_eq : (if f.cc < f.dma_t0 then (0 : UInt64) else (f.cc - f.dma_t0) / 4 + 1).toNat
        = PpuFifoB.dma_done (absFifo f) := by
      unfold PpuFifoB.dma_done
      show _ = (match Nat.blt f.cc.toNat f.dma_t0.toNat with
        | true => 0 | false => (f.cc.toNat - f.dma_t0.toNat) / 4 + 1)
      have hb : Nat.blt f.cc.toNat f.dma_t0.toNat = decide (f.cc < f.dma_t0) := by
        rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, UInt64.lt_iff_toNat_lt]
      rw [hb]
      by_cases c : f.cc < f.dma_t0
      · rw [if_pos c, decide_eq_true c]; rfl
      · rw [if_neg c, decide_eq_false c]
        rw [UInt64.lt_iff_toNat_lt] at c
        have hs : (f.cc - f.dma_t0).toNat = f.cc.toNat - f.dma_t0.toNat :=
          UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt c))
        rw [UInt64.toNat_add, UInt64.toNat_div, hs]
        show ((f.cc.toNat - f.dma_t0.toNat) / 4 + 1) % 18446744073709551616
          = (f.cc.toNat - f.dma_t0.toNat) / 4 + 1
        exact Nat.mod_eq_of_lt (by omega)
    generalize hdone : (if f.cc < f.dma_t0 then (0 : UInt64) else (f.cc - f.dma_t0) / 4 + 1) = done
      at done_eq ⊢
    have dest_eq : (if done > 160 then 160 else done.toNat) = PpuFifoB.dma_dest (absFifo f) := by
      show _ = (match Nat.blt 160 (PpuFifoB.dma_done (absFifo f)) with
        | true => 160 | false => PpuFifoB.dma_done (absFifo f))
      rw [← done_eq]
      have hb : Nat.blt 160 done.toNat = decide (done > 160) := by
        rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, gt_iff_lt, UInt64.lt_iff_toNat_lt]
        exact Iff.rfl
      rw [hb]
      by_cases c : done > 160
      · rw [if_pos c, decide_eq_true c]
      · rw [if_neg c, decide_eq_false c]
    rw [dest_eq]
    generalize PpuFifoB.dma_dest (absFifo f) = dest
    unfold PpuFifoB.obj_oam_dma
    show _ = (match Nat.ble 160 (dest / 2 * 2 + addr % 2) with
      | true => 255
      | false => (match Nat.blt (dest / 2 * 2 + addr % 2) dest with
        | true => PpuPalette.«at» (PortLink.bytes p.oam) (dest / 2 * 2 + addr % 2)
        | false => PpuPalette.«at» (PortLink.bytes f.oam_old) (dest / 2 * 2 + addr % 2)))
    generalize dest / 2 * 2 + addr % 2 = a
    have h1 : Nat.ble 160 a = decide (a ≥ 160) := by
      rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff]
    have h2 : Nat.blt a dest = decide (a < dest) := by
      rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]
    rw [h1, h2, at_bytes, at_bytes]
    by_cases c1 : a ≥ 160
    · rw [if_pos c1, decide_eq_true c1]; rfl
    · rw [if_neg c1, decide_eq_false c1]
      by_cases c2 : a < dest
      · rw [if_pos c2, decide_eq_true c2]
      · rw [if_neg c2, decide_eq_false c2]

theorem window_should_start_link (p : Ppu) (f : Fifo) :
    absFifo (Mode3.window_should_start p f).1
        = PpuFifoB.window_should_start (absCore p.toCore) (absFifo f) ∧
    (Mode3.window_should_start p f).2
        = PpuFifoB.window_should_start_result (absCore p.toCore) (absFifo f) := by
  have h0 : (f.wx == 0) = Nat.beq f.wx.toNat 0 := beq8 f.wx 0
  have h7 : (f.wx == f.position_in_line + 7)
      = Nat.beq f.wx.toNat ((f.position_in_line.toNat + 7) % 256) := by
    rw [beq8, UInt8.toNat_add]; rfl
  have h6 : (f.wx == f.position_in_line + 6)
      = Nat.beq f.wx.toNat ((f.position_in_line.toNat + 6) % 256) := by
    rw [beq8, UInt8.toNat_add]; rfl
  have hlim : Nat.ble (match p.cgb with | true => 167 | false => 166) f.wx.toNat
      = decide (f.wx ≥ (if p.cgb then 167 else 166)) := by
    cases p.cgb
    · exact (ble8 166 f.wx).symm
    · exact (ble8 167 f.wx).symm
  have hlim' : Nat.blt f.wx.toNat (match p.cgb with | true => 167 | false => 166)
      = !(decide (f.wx ≥ (if p.cgb then 167 else 166))) := by
    rw [← hlim, Bool.eq_iff_iff, Nat.blt_eq, Bool.not_eq_true', ← Bool.not_eq_true, Nat.ble_eq]
    exact Nat.not_le.symm
  have hx : Nat.blt 0 f.lcd_x.toNat = decide (f.lcd_x > 0) := (blt8 0 f.lcd_x).symm
  have zero : PpuFifoB.window_at_zero (absFifo f)
      = (f.position_in_line == 0xF9 || (f.position_in_line == 0xF0 && (f.scx &&& 7) != 0)
          || (decide (f.position_in_line ≥ 0xF1) && decide (f.position_in_line ≤ 0xF8))) := by
    rw [beq8, beq8, bit8]
    have a : decide (f.position_in_line ≥ 0xF1) = Nat.ble 241 f.position_in_line.toNat :=
      ble8 0xF1 f.position_in_line
    have b : decide (f.position_in_line ≤ 0xF8) = Nat.ble f.position_in_line.toNat 248 :=
      ble8 f.position_in_line 0xF8
    rw [a, b]; rfl
  have es : PpuFifoB.window_should_start (absCore p.toCore) (absFifo f)
      = (match (!(Nat.beq f.wx.toNat 0)
            && Nat.blt f.wx.toNat (match p.cgb with | true => 167 | false => 166)
            && !(Nat.beq f.wx.toNat ((f.position_in_line.toNat + 7) % 256))
            && (!p.cgb && Nat.beq f.wx.toNat ((f.position_in_line.toNat + 6) % 256)
                  && !f.wx_just_changed)
            && Nat.blt 0 f.lcd_x.toNat) with
        | true => { absFifo f with lcd_x := f.lcd_x.toNat - 1 }
        | false => absFifo f) := rfl
  have er : PpuFifoB.window_should_start_result (absCore p.toCore) (absFifo f)
      = (match Nat.beq f.wx.toNat 0 with
        | true => PpuFifoB.window_at_zero (absFifo f)
        | false => (match Nat.ble (match p.cgb with | true => 167 | false => 166) f.wx.toNat with
          | true => false
          | false => (match Nat.beq f.wx.toNat ((f.position_in_line.toNat + 7) % 256) with
            | true => true
            | false => (!p.cgb && Nat.beq f.wx.toNat ((f.position_in_line.toNat + 6) % 256)
                  && !f.wx_just_changed)))) := rfl
  rw [es, er, ← h0, ← h7, ← h6, hlim, hlim', hx, zero]
  unfold Mode3.window_should_start
  dsimp only
  cases hw : f.wx == 0
  · simp only [Bool.false_eq_true, if_false, Bool.not_false, Bool.true_and]
    by_cases c : f.wx ≥ (if p.cgb then 167 else 166)
    · rw [if_pos c, decide_eq_true c]
      refine ⟨?_, ?_⟩ <;> first | rfl | trivial
    · rw [if_neg c, decide_eq_false c]
      simp only [Bool.not_false, Bool.true_and]
      cases h70 : f.wx == f.position_in_line + 7
      · simp only [Bool.false_eq_true, if_false, Bool.not_false, Bool.true_and]
        cases (!p.cgb && f.wx == f.position_in_line + 6 && !f.wx_just_changed)
        · simp only [Bool.false_eq_true, if_false, Bool.false_and]
          refine ⟨?_, ?_⟩ <;> first | rfl | trivial
        · simp only [if_true, Bool.true_and]
          by_cases c2 : f.lcd_x > 0
          · rw [if_pos c2, decide_eq_true c2]
            refine ⟨?_, by first | rfl | trivial⟩
            have e : (f.lcd_x - 1).toNat = f.lcd_x.toNat - 1 := by
              have c3 := UInt8.lt_iff_toNat_lt.mp c2
              rw [UInt8.toNat_sub_of_le]; · rfl
              rw [UInt8.le_iff_toNat_le]; exact c3
            show { absFifo f with lcd_x := (f.lcd_x - 1).toNat }
              = { absFifo f with lcd_x := f.lcd_x.toNat - 1 }
            rw [e]
          · rw [if_neg c2, decide_eq_false c2]
            refine ⟨?_, ?_⟩ <;> first | rfl | trivial
      · simp only [if_true, Bool.not_true, Bool.false_and]
        refine ⟨?_, ?_⟩ <;> first | rfl | trivial
  · simp only [if_true, Bool.not_true, Bool.false_and]
    cases hz1 : f.position_in_line == 0xF9
    · simp only [Bool.false_eq_true, if_false, Bool.false_or]
      cases hz2 : (f.position_in_line == 0xF0 && (f.scx &&& 7) != 0)
      · simp only [Bool.false_eq_true, if_false, Bool.false_or]
        refine ⟨?_, ?_⟩ <;> first | rfl | trivial
      · simp only [if_true, Bool.true_or]
        refine ⟨?_, ?_⟩ <;> first | rfl | trivial
    · simp only [if_true, Bool.true_or]
      refine ⟨?_, ?_⟩ <;> first | rfl | trivial

end Ratboy.Ppu.LinkFifoB
