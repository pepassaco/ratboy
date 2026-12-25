/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Sprites
import RatboyModel.Ppu.LinkPalette
import RatboyModel.Spec.PpuSprites
/-! The formal link of `crates/ppu/src/sprites.rt` (see LinkCore.lean): every function of the OAM
scan's model is the specification of `specs/PpuSprites.antt`. No hypotheses on the state. -/

namespace Ratboy.Ppu.LinkSprites

open Ratboy.Ppu Ratboy.Ppu.PortLink Ratboy.Ppu.LinkCore Ratboy.Ppu.LinkPalette
open RatboyModel.Spec

/-! ## Small facts -/

theorem u32_add (a b : UInt32) : (a + b).toNat = PpuSprites.w32 (a.toNat + b.toNat) := by
  simp only [PpuSprites.w32, UInt32.toNat_add]

theorem u32_sub (a b : UInt32) : (a - b).toNat = PpuSprites.sub32 a.toNat b.toNat := by
  have := b.toNat_lt
  simp only [PpuSprites.sub32, PpuSprites.w32, UInt32.toNat_sub]
  omega

theorem u32_blt (a b : UInt32) : decide (a < b) = Nat.blt a.toNat b.toNat := by
  cases h : Nat.blt a.toNat b.toNat
  · apply decide_eq_false
    intro hc
    have := Nat.blt_eq.mpr (UInt32.lt_iff_toNat_lt.mp hc)
    rw [h] at this; exact Bool.noConfusion this
  · exact decide_eq_true (UInt32.lt_iff_toNat_lt.mpr (Nat.blt_eq.mp h))

theorem u32_ble (a b : UInt32) : decide (a ≤ b) = Nat.ble a.toNat b.toNat := by
  cases h : Nat.ble a.toNat b.toNat
  · apply decide_eq_false
    intro hc
    have := Nat.ble_eq.mpr (UInt32.le_iff_toNat_le.mp hc)
    rw [h] at this; exact Bool.noConfusion this
  · exact decide_eq_true (UInt32.le_iff_toNat_le.mpr (Nat.ble_eq.mp h))

theorem u64_ble (a b : UInt64) : decide (a ≤ b) = Nat.ble a.toNat b.toNat := by
  cases h : Nat.ble a.toNat b.toNat
  · apply decide_eq_false
    intro hc
    have := Nat.ble_eq.mpr (UInt64.le_iff_toNat_le.mp hc)
    rw [h] at this; exact Bool.noConfusion this
  · exact decide_eq_true (UInt64.le_iff_toNat_le.mpr (Nat.ble_eq.mp h))

theorem u8_beq (a b : UInt8) : (a == b) = Nat.beq a.toNat b.toNat := by
  cases h : Nat.beq a.toNat b.toNat
  · apply beq_eq_false_iff_ne.mpr
    intro hc
    exact Nat.ne_of_beq_eq_false h (congrArg UInt8.toNat hc)
  · exact beq_iff_eq.mpr (UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true h))

theorem u32_beq (a b : UInt32) : (a == b) = Nat.beq a.toNat b.toNat := by
  cases h : Nat.beq a.toNat b.toNat
  · apply beq_eq_false_iff_ne.mpr
    intro hc
    exact Nat.ne_of_beq_eq_false h (congrArg UInt32.toNat hc)
  · exact beq_iff_eq.mpr (UInt32.toNat_inj.mp (Nat.eq_of_beq_eq_true h))

theorem bytes_replicate (n : Nat) (v : UInt8) :
    PortLink.bytes (Ratboy.Ppu.bytes n v) = List.replicate n v.toNat := by
  simp [PortLink.bytes, Ratboy.Ppu.bytes]

theorem listGetElem?_bool : ∀ (l : List Bool) (i : Nat), RatboyModel.Prelude.listGetElem? l i = l[i]?
  | [], i => by cases i <;> rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by rw [List.getElem?_cons_succ]; exact listGetElem?_bool l i

theorem at_bool (a : Array Bool) (i : Nat) : PpuSprites.at_b a.toList i = a[i]! := by
  unfold PpuSprites.at_b
  dsimp only
  rw [listGetElem?_bool, Array.getElem?_toList, getElem!_def]
  cases a[i]? <;> rfl

theorem bool_set! (a : Array Bool) (i : Nat) (v : Bool) :
    (a.set! i v).toList = a.toList.set i v := by
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]

/-! ## Specification equations

Unfolding the exported definitions with their equation lemmas makes the kernel recurse too deeply,
so their generated matchers are rewritten with `delta`. -/

theorem match_vars {C : Sort u} (a : PpuState.PpuCore) (t : Nat) (f : PpuState.PpuCore → Nat → C) :
    PpuSprites.schedule.match_1 (fun _ _ => C) a t f = f a t := rfl

theorem match_cond {C : Sort u} (c : Bool) (x y : Unit → C) :
    PpuSprites.to_pos_cycles.match_1 (fun _ => C) c x y = cond c (x ()) (y ()) := by
  cases c <;> rfl

theorem map_run_succ (n i : Nat) (q : PpuState.PpuCore) :
    PpuSprites.map_run (n + 1) i q
      = PpuSprites.map_run n (i + 1) (PpuSprites.map_entry q i) := by
  delta PpuSprites.map_run
  exact rfl

theorem reader_update_spec (q : PpuState.PpuCore) (t : Nat) :
    PpuSprites.reader_update q t
      = cond (Nat.ble t q.oam_lu) q
          { cond (Nat.beq q.oam_last_change 255) q (PpuSprites.reader_copy q t) with
            oam_lu := t } := by
  delta PpuSprites.reader_update
  dsimp only [match_vars]
  rw [match_cond, match_cond]

theorem elapsed_of_spec (ds : Bool) (n : Nat) :
    PpuSprites.elapsed_of ds n = cond ds (n / 2) n := by
  delta PpuSprites.elapsed_of
  dsimp only
  cases ds <;> rfl

theorem scan_distance_spec (el cclc lulc pos : Nat) :
    PpuSprites.scan_distance el cclc lulc pos
      = cond (Nat.blt el 456)
          (PpuSprites.w32 (PpuSprites.sub32 (PpuSprites.min_u32 cclc 80) pos
            + cond (Nat.blt cclc lulc) 80 0)) 80 := by
  have h : PpuSprites.scan_distance el cclc lulc pos
      = PpuSprites.to_pos_cycles.match_1 (fun _ => Nat) (Nat.blt el 456)
          (fun _ => PpuSprites.w32 (PpuSprites.sub32 (PpuSprites.min_u32 cclc 80) pos
            + PpuSprites.to_pos_cycles.match_1 (fun _ => Nat) (Nat.blt cclc lulc)
                (fun _ => (80 : Nat)) fun _ => (0 : Nat)))
          fun _ => (80 : Nat) := by
    delta PpuSprites.scan_distance
    exact rfl
  rw [h, match_cond, match_cond]

theorem scan_target_spec (lc pos : Nat) :
    PpuSprites.scan_target lc pos
      = PpuSprites.w32 (PpuSprites.sub32 lc pos + cond (Nat.ble lc pos) 80 0) := by
  have h : PpuSprites.scan_target lc pos
      = PpuSprites.w32 (PpuSprites.sub32 lc pos
          + PpuSprites.to_pos_cycles.match_1 (fun _ => Nat) (Nat.ble lc pos)
              (fun _ => (80 : Nat)) fun _ => (0 : Nat)) := by
    delta PpuSprites.scan_target
    exact rfl
  rw [h, match_cond]

theorem copy_hit_spec (q : PpuState.PpuCore) (pos d tg : Nat) :
    PpuSprites.copy_hit q pos d tg
      = PpuSprites.copy_scanned (cond (Nat.ble tg d) { q with oam_last_change := 255 } q) pos
          (cond (Nat.ble tg d) tg d) := by
  have h : PpuSprites.copy_hit q pos d tg
      = PpuSprites.copy_scanned
          (PpuSprites.to_pos_cycles.match_1 (fun _ => PpuState.PpuCore) (Nat.ble tg d)
            (fun _ => { q with oam_last_change := 255 }) fun _ => q) pos
          (PpuSprites.to_pos_cycles.match_1 (fun _ => Nat) (Nat.ble tg d)
            (fun _ => tg) fun _ => d) := by
    delta PpuSprites.copy_hit
    exact rfl
  rw [h, match_cond, match_cond]

theorem entry_height_spec (large : Bool) :
    PpuSprites.entry_height large = cond large 16 8 := by
  cases large <;> rfl

theorem entry_bottom_spec (y h : Nat) :
    PpuSprites.entry_bottom y h = PpuSprites.w32 (PpuSprites.sub32 y 17 + h) := by
  delta PpuSprites.entry_bottom
  exact rfl

theorem map_from_spec (q : PpuState.PpuCore) (i height bottom : Nat) :
    PpuSprites.map_from q i height bottom
      = cond (Nat.blt bottom (143 + height))
          (PpuSprites.map_lines (PpuSprites.min_u32 bottom 143 + 1 - (bottom + 1 - height)) i
            (bottom + 1 - height) q) q := by
  have h : PpuSprites.map_from q i height bottom
      = PpuSprites.to_pos_cycles.match_1 (fun _ => PpuState.PpuCore)
          (Nat.blt bottom (143 + height))
          (fun _ => PpuSprites.map_lines
            (PpuSprites.min_u32 bottom 143 + 1 - (bottom + 1 - height)) i (bottom + 1 - height) q)
          fun _ => q := by
    delta PpuSprites.map_from
    exact rfl
  rw [h, match_cond]

theorem next_due_spec (last t : Nat) :
    PpuSprites.next_due last t = cond (Nat.beq last 255) 18446744073709551615 t := by
  have h : PpuSprites.next_due last t
      = PpuSprites.to_pos_cycles.match_1 (fun _ => Nat) (Nat.beq last 255)
          (fun _ => (18446744073709551615 : Nat)) fun _ => t := by
    delta PpuSprites.next_due
    exact rfl
  rw [h, match_cond]

theorem reader_copy_spec (q : PpuState.PpuCore) (t : Nat) :
    PpuSprites.reader_copy q t
      = PpuSprites.copy_hit q (PpuSprites.min_u32 (PpuSprites.to_pos_cycles q q.oam_lu) 80)
          (PpuSprites.scan_distance (PpuSprites.elapsed_of q.ds (t - q.oam_lu))
            (PpuSprites.to_pos_cycles q t) (PpuSprites.to_pos_cycles q q.oam_lu)
            (PpuSprites.min_u32 (PpuSprites.to_pos_cycles q q.oam_lu) 80))
          (PpuSprites.scan_target q.oam_last_change
            (PpuSprites.min_u32 (PpuSprites.to_pos_cycles q q.oam_lu) 80)) := by
  delta PpuSprites.reader_copy
  exact rfl

theorem map_entry_spec (q : PpuState.PpuCore) (i : Nat) :
    PpuSprites.map_entry q i
      = PpuSprites.map_from q i (PpuSprites.entry_height (PpuSprites.at_b q.oam_lsbuf i))
          (PpuSprites.entry_bottom (PpuPalette.at q.oam_buf (2 * i))
            (PpuSprites.entry_height (PpuSprites.at_b q.oam_lsbuf i))) := by
  delta PpuSprites.map_entry
  exact rfl

theorem do_event_result_spec (q : PpuState.PpuCore) (t : Nat) :
    PpuSprites.do_event_result q t
      = PpuSprites.next_due (PpuSprites.do_event q t).oam_last_change
          (PpuLycnt.w64 (t + PpuLycnt.line_time (PpuSprites.do_event q t))) := by
  delta PpuSprites.do_event_result
  exact rfl

/-! ## `schedule`, `to_pos_cycles`, `min_u32`, `oam_src` -/

theorem schedule_link (p : Core) (cc : UInt64) :
    (Sprites.schedule p cc).toNat = PpuSprites.schedule (absCore p) cc.toNat := by
  unfold Sprites.schedule PpuSprites.schedule
  dsimp only
  rw [next_line_cycle_link]; rfl

theorem to_pos_cycles_link (p : Core) (cc : UInt64) :
    (Sprites.to_pos_cycles p cc).toNat = PpuSprites.to_pos_cycles (absCore p) cc.toNat := by
  unfold Sprites.to_pos_cycles PpuSprites.to_pos_cycles
  dsimp only
  have h : (Lycnt.line_cycles p cc + 1).toNat
      = PpuSprites.w32 (PpuLycnt.line_cycles (absCore p) cc.toNat + 1) := by
    rw [u32_add, line_cycles_link]; rfl
  simp only [← h]
  generalize Lycnt.line_cycles p cc + 1 = x
  have e : decide (x ≥ 456) = Nat.ble 456 x.toNat := u32_ble 456 x
  rw [← e]
  by_cases hx : x ≥ 456
  · rw [if_pos hx, decide_eq_true hx]
    exact UInt32.toNat_sub_of_le x 456 hx
  · rw [if_neg hx, decide_eq_false hx]

theorem min_u32_link (a b : UInt32) :
    (Sprites.min_u32 a b).toNat = PpuSprites.min_u32 a.toNat b.toNat := by
  unfold Sprites.min_u32 PpuSprites.min_u32
  dsimp only
  rw [← u32_blt]
  by_cases h : a < b
  · rw [if_pos h, decide_eq_true h]
  · rw [if_neg h, decide_eq_false h]

theorem oam_src_link (p : Core) (i : Nat) :
    (Sprites.oam_src p i).toNat = PpuRender.oam_at (absCore p) i := by
  unfold Sprites.oam_src Render.oam_at PpuRender.oam_at
  have e : (absCore p).oam_dma = p.oam_dma := rfl
  have e2 : (absCore p).oam = PortLink.bytes p.oam := rfl
  have e3 : decide (i ≥ 160) = Nat.ble 160 i := by
    cases h : Nat.ble 160 i
    · exact decide_eq_false fun hc => by rw [Nat.ble_eq.mpr hc] at h; exact Bool.noConfusion h
    · exact decide_eq_true (Nat.le_of_ble_eq_true h)
  show _ = (match p.oam_dma || Nat.ble 160 i with
    | true => 255
    | false => PpuPalette.at (PortLink.bytes p.oam) i)
  rw [← e3]
  cases p.oam_dma
  · by_cases h : i ≥ 160
    · simp [h]
    · simp [h, at_bytes]
  · simp

/-! ## `copy_scanned` -/

theorem copy_loop_link : ∀ (left : Nat) (pos : UInt32) (p : Core),
    absCore (Sprites.copy_scanned_loop left pos p)
      = PpuSprites.copy_run left pos.toNat (absCore p)
  | 0, _, _ => rfl
  | left + 1, pos, p => by
    have hb : (pos &&& 1 == 0) = Nat.beq (Nat.land pos.toNat 1) 0 := by
      rw [u32_beq, UInt32.toNat_and]; rfl
    show _ = PpuSprites.copy_run left (PpuSprites.copy_pos pos.toNat)
      (PpuSprites.copy_one (absCore p) pos.toNat)
    unfold Sprites.copy_scanned_loop PpuSprites.copy_pos PpuSprites.copy_one
    dsimp only
    rw [hb]
    cases Nat.beq (Nat.land pos.toNat 1) 0
    · simp only [Bool.false_eq_true, if_false]
      rw [copy_loop_link left, u32_add]
      congr 1
      unfold PpuSprites.copy_odd
      dsimp only
      have hk : (pos / 2).toNat = pos.toNat / 2 := by rw [UInt32.toNat_div]; rfl
      have e1 : (absCore p).oam_lsbuf = p.oam_lsbuf.toList := rfl
      rw [e1, ← hk, at_bool]
      simp only [absCore, bool_set!]
    · simp only [if_true]
      rw [copy_loop_link left, u32_add]
      have hk : (if (pos == 80) = true then (0 : UInt32) else pos).toNat
          = (match Nat.beq pos.toNat 80 with | true => 0 | false => pos.toNat) := by
        rw [u32_beq]
        show (if Nat.beq pos.toNat 80 = true then (0 : UInt32) else pos).toNat = _
        cases Nat.beq pos.toNat 80 <;> rfl
      show _ = PpuSprites.copy_run left
        (PpuSprites.w32 ((match Nat.beq pos.toNat 80 with | true => 0 | false => pos.toNat) + 1))
        (PpuSprites.copy_even (absCore p)
          (match Nat.beq pos.toNat 80 with | true => 0 | false => pos.toNat))
      rw [← hk]
      generalize (if (pos == 80) = true then (0 : UInt32) else pos) = q
      congr 1
      have ho : ∀ (r : PpuState.PpuCore) (i : Nat), r.oam_dma = p.oam_dma →
          r.oam = PortLink.bytes p.oam → PpuRender.oam_at r i = (Sprites.oam_src p i).toNat := by
        intro r i h1 h2
        rw [oam_src_link]
        simp only [PpuRender.oam_at]
        rw [h1, h2]; rfl
      rw [PpuSprites.copy_even, show (absCore p).cgb = p.cgb from rfl]
      cases p.cgb <;> dsimp only <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        simp only [absCore, ho] <;> simp only [bool_set!, bytes_set!] <;> rfl

theorem copy_scanned_link (p : Core) (start distance : UInt32) :
    absCore (Sprites.copy_scanned p start distance)
      = PpuSprites.copy_scanned (absCore p) start.toNat distance.toNat :=
  copy_loop_link _ _ _

/-! ## `reader_update`, `change`, `oam_change_source`, `enable_display` -/

/-- The model's copy step when OAM changed. -/
def reader_copy (p : Core) (cc : UInt64) : Core :=
  let lulc := Sprites.to_pos_cycles p p.oam_lu
  let pos := Sprites.min_u32 lulc 80
  let elapsed := cc - p.oam_lu
  let elapsed := if p.ds then elapsed >>> 1 else elapsed
  let distance : UInt32 :=
    if elapsed < 456 then
      let cclc := Sprites.to_pos_cycles p cc
      let wrap : UInt32 := if cclc < lulc then 80 else 0
      Sprites.min_u32 cclc 80 - pos + wrap
    else 80
  let lc := p.oam_last_change.toUInt32
  let wrap2 : UInt32 := if lc ≤ pos then 80 else 0
  let target := lc - pos + wrap2
  let hit := target ≤ distance
  let distance := if hit then target else distance
  let p := if hit then { p with oam_last_change := 0xFF } else p
  Sprites.copy_scanned p pos distance

theorem reader_update_eq (p : Core) (cc : UInt64) :
    Sprites.reader_update p cc =
      if cc ≤ p.oam_lu then p
      else { (if p.oam_last_change != 0xFF then reader_copy p cc else p) with oam_lu := cc } := rfl

theorem u32_ite (a b : UInt32) (x y : UInt32) :
    (if a < b then x else y).toNat
      = (match Nat.blt a.toNat b.toNat with | true => x.toNat | false => y.toNat) := by
  rw [← u32_blt]
  by_cases h : a < b
  · rw [if_pos h, decide_eq_true h]
  · rw [if_neg h, decide_eq_false h]

theorem u32_ite_le (a b : UInt32) (x y : UInt32) :
    (if a ≤ b then x else y).toNat
      = (match Nat.ble a.toNat b.toNat with | true => x.toNat | false => y.toNat) := by
  rw [← u32_ble]
  by_cases h : a ≤ b
  · rw [if_pos h, decide_eq_true h]
  · rw [if_neg h, decide_eq_false h]

theorem scan_distance_link (el : UInt64) (cclc lulc : UInt32) :
    PpuSprites.scan_distance el.toNat cclc.toNat lulc.toNat (Sprites.min_u32 lulc 80).toNat
      = (if el < 456 then
          Sprites.min_u32 cclc 80 - Sprites.min_u32 lulc 80 + (if cclc < lulc then 80 else 0)
        else (80 : UInt32)).toNat := by
  have hm : PpuSprites.min_u32 cclc.toNat 80 = (Sprites.min_u32 cclc 80).toNat :=
    (min_u32_link cclc 80).symm
  rw [scan_distance_spec, hm, ← show decide (el < 456) = Nat.blt el.toNat 456 from u64_blt el 456,
    ← show decide (cclc < lulc) = Nat.blt cclc.toNat lulc.toNat from u32_blt cclc lulc]
  generalize Sprites.min_u32 cclc 80 = m
  generalize Sprites.min_u32 lulc 80 = pos
  by_cases c1 : el < 456
  · rw [if_pos c1, decide_eq_true c1, cond_true, ← u32_sub]
    by_cases c2 : cclc < lulc
    · rw [if_pos c2, decide_eq_true c2, cond_true]
      exact (u32_add (m - pos) 80).symm
    · rw [if_neg c2, decide_eq_false c2, cond_false]
      exact (u32_add (m - pos) 0).symm
  · rw [if_neg c1, decide_eq_false c1, cond_false]
    rfl

theorem scan_target_link (lc pos : UInt32) :
    PpuSprites.scan_target lc.toNat pos.toNat
      = (lc - pos + (if lc ≤ pos then 80 else 0)).toNat := by
  rw [scan_target_spec, ← show decide (lc ≤ pos) = Nat.ble lc.toNat pos.toNat from u32_ble lc pos,
    ← u32_sub]
  by_cases c : lc ≤ pos
  · rw [if_pos c, decide_eq_true c, cond_true]
    exact (u32_add (lc - pos) 80).symm
  · rw [if_neg c, decide_eq_false c, cond_false]
    exact (u32_add (lc - pos) 0).symm

theorem copy_hit_link (p : Core) (pos d tg : UInt32) :
    absCore (Sprites.copy_scanned (if tg ≤ d then { p with oam_last_change := 0xFF } else p) pos
        (if tg ≤ d then tg else d))
      = PpuSprites.copy_hit (absCore p) pos.toNat d.toNat tg.toNat := by
  rw [copy_hit_spec, show Nat.ble tg.toNat d.toNat = decide (tg ≤ d) from (u32_ble _ _).symm]
  by_cases hc : tg ≤ d
  · rw [if_pos hc, if_pos hc, decide_eq_true hc, cond_true, cond_true, copy_scanned_link]
    rfl
  · rw [if_neg hc, if_neg hc, decide_eq_false hc, cond_false, cond_false, copy_scanned_link]

theorem reader_copy_link (p : Core) (cc : UInt64) (h : ¬ cc ≤ p.oam_lu) :
    absCore (reader_copy p cc) = PpuSprites.reader_copy (absCore p) cc.toNat := by
  have hlt : p.oam_lu.toNat ≤ cc.toNat := by
    have := mt UInt64.le_iff_toNat_le.mpr h
    omega
  have hs : (cc - p.oam_lu).toNat = cc.toNat - p.oam_lu.toNat :=
    UInt64.toNat_sub_of_le cc p.oam_lu (UInt64.le_iff_toNat_le.mpr hlt)
  have el : PpuSprites.elapsed_of p.ds (cc.toNat - p.oam_lu.toNat)
      = (if p.ds then (cc - p.oam_lu) >>> 1 else cc - p.oam_lu).toNat := by
    rw [elapsed_of_spec]
    cases p.ds
    · exact hs.symm
    · simp only [if_true, cond_true, UInt64.toNat_shiftRight, hs, UInt64.reduceToNat,
        Nat.shiftRight_eq_div_pow]
  have elu : (absCore p).oam_lu = p.oam_lu.toNat := rfl
  have eds : (absCore p).ds = p.ds := rfl
  have elc : (absCore p).oam_last_change = p.oam_last_change.toUInt32.toNat :=
    (UInt8.toNat_toUInt32 _).symm
  have hp : ∀ x : UInt32, PpuSprites.min_u32 x.toNat 80 = (Sprites.min_u32 x 80).toNat :=
    fun x => (min_u32_link x 80).symm
  rw [reader_copy_spec, elu, eds, elc, el, ← to_pos_cycles_link, ← to_pos_cycles_link, hp,
    scan_distance_link, scan_target_link, ← copy_hit_link]
  rfl

theorem absCore_oam_lu (q : Core) (x : UInt64) :
    absCore { q with oam_lu := x } = { absCore q with oam_lu := x.toNat } := rfl

theorem absCore_oam_dma (q : Core) (x : Bool) :
    absCore { q with oam_dma := x } = { absCore q with oam_dma := x } := rfl

theorem reader_update_link (p : Core) (cc : UInt64) :
    absCore (Sprites.reader_update p cc) = PpuSprites.reader_update (absCore p) cc.toNat := by
  -- The copy is made a variable first: a projection of it must never be unfolded.
  have key : ∀ (r : PpuState.PpuCore) (m : Core), (¬ cc ≤ p.oam_lu → absCore m = r) →
      absCore (if cc ≤ p.oam_lu then p
        else { (if p.oam_last_change != 0xFF then m else p) with oam_lu := cc })
      = cond (Nat.ble cc.toNat (absCore p).oam_lu) (absCore p)
          { cond (Nat.beq (absCore p).oam_last_change 255) (absCore p) r with
            oam_lu := cc.toNat } := by
    intro r m hcopy
    have e1 : (absCore p).oam_lu = p.oam_lu.toNat := rfl
    have e3 : (absCore p).oam_last_change = p.oam_last_change.toNat := rfl
    rw [e1, e3, ← u64_ble]
    by_cases h : cc ≤ p.oam_lu
    · rw [if_pos h, decide_eq_true h, cond_true]
    · rw [if_neg h, decide_eq_false h, cond_false]
      have hb : (p.oam_last_change != 0xFF) = !Nat.beq p.oam_last_change.toNat 255 := by
        unfold bne; rw [u8_beq]; rfl
      rw [hb]
      cases Nat.beq p.oam_last_change.toNat 255
      · simp only [Bool.not_false, if_true, cond_false]
        rw [absCore_oam_lu, hcopy h]
      · simp only [Bool.not_true, Bool.false_eq_true, if_false, cond_true]
        exact absCore_oam_lu _ _
  rw [reader_update_eq, reader_update_spec]
  exact key (PpuSprites.reader_copy (absCore p) cc.toNat) (reader_copy p cc) (reader_copy_link p cc)

theorem change_link (p : Core) (cc : UInt64) :
    absCore (Sprites.change p cc) = PpuSprites.change (absCore p) cc.toNat := by
  unfold Sprites.change PpuSprites.change
  dsimp only
  simp only [← reader_update_link]
  generalize Sprites.reader_update p cc = q
  have e1 : (absCore q).oam_lu = q.oam_lu.toNat := rfl
  have e : (Sprites.min_u32 (Sprites.to_pos_cycles q q.oam_lu) 80).toUInt8.toNat
      = PpuSprites.min_u32 (PpuSprites.to_pos_cycles (absCore q) q.oam_lu.toNat) 80 % 256 := by
    rw [UInt32.toNat_toUInt8, min_u32_link, to_pos_cycles_link]; rfl
  rw [e1, ← e]
  rfl

theorem oam_change_source_link (p : Core) (dma : Bool) (cc : UInt64) :
    absCore (Sprites.oam_change_source p dma cc)
      = PpuSprites.oam_change_source (absCore p) dma cc.toNat := by
  unfold Sprites.oam_change_source
  rw [PpuSprites.oam_change_source, ← change_link]
  exact absCore_oam_dma _ _

theorem enable_display_link (p : Core) (cc : UInt64) :
    absCore (Sprites.enable_display p cc) = PpuSprites.enable_display (absCore p) cc.toNat := by
  have e : ∀ k : UInt64, PpuLycnt.w64 (cc.toNat + k.toNat + 1) = (cc + k + 1).toNat := by
    intro k
    simp only [PpuLycnt.w64, UInt64.toNat_add, UInt64.reduceToNat]
    omega
  have h160 : PpuLycnt.w64 (cc.toNat + 160 + 1) = (cc + 160 + 1).toNat := e 160
  have h80 : PpuLycnt.w64 (cc.toNat + 80 + 1) = (cc + 80 + 1).toNat := e 80
  have h0 : PortLink.bytes (Ratboy.Ppu.bytes 80 0) = List.replicate 80 0 := bytes_replicate 80 0
  unfold Sprites.enable_display
  rw [PpuSprites.enable_display, show (absCore p).ds = p.ds from rfl]
  cases p.ds <;> dsimp only <;> simp only [Bool.false_eq_true, if_false, if_true, h160, h80] <;>
    simp only [absCore, h0, Array.toList_replicate] <;> rfl

theorem inactive_after_enable_link (p : Core) (cc : UInt64) :
    Sprites.inactive_after_enable p cc = PpuSprites.inactive_after_enable (absCore p) cc.toNat :=
  u64_blt cc p.oam_lu

/-! ## `map_sprites` -/

theorem map_push_step (p : Core) (i ly : Nat) :
    absCore
      (if p.sprite_num.get! ly < 0x80 + 10 then
        let n := (p.sprite_num.get! ly - 0x80).toNat
        let p := { p with sprite_map := p.sprite_map.set! (ly * 10 + n) (2 * i).toUInt8 }
        { p with sprite_num := p.sprite_num.set! ly (p.sprite_num.get! ly + 1) }
      else p)
      = PpuSprites.map_push (absCore p) i ly := by
  have hv : PpuPalette.at (absCore p).sprite_num ly = (p.sprite_num.get! ly).toNat :=
    at_bytes _ _
  unfold PpuSprites.map_push
  dsimp only
  rw [hv]
  have hc : decide (p.sprite_num.get! ly < 0x80 + 10)
      = Nat.blt (p.sprite_num.get! ly).toNat 138 := by
    cases h : Nat.blt (p.sprite_num.get! ly).toNat 138
    · apply decide_eq_false
      intro hc
      have := Nat.blt_eq.mpr (show (p.sprite_num.get! ly).toNat < 138 from
        UInt8.lt_iff_toNat_lt.mp hc)
      rw [h] at this; exact Bool.noConfusion this
    · exact decide_eq_true (UInt8.lt_iff_toNat_lt.mpr (Nat.blt_eq.mp h))
  simp only [← hc]
  by_cases h : p.sprite_num.get! ly < 0x80 + 10
  · rw [if_pos h, decide_eq_true h]
    have hn : (p.sprite_num.get! ly - 0x80).toNat
        = ((p.sprite_num.get! ly).toNat + 256 - 128) % 256 := by
      rw [UInt8.toNat_sub]
      have := (p.sprite_num.get! ly).toNat_lt
      simp only [UInt8.reduceToNat]
      omega
    have hi : (2 * i).toUInt8.toNat = 2 * i % 256 := by simp
    have h1 : (p.sprite_num.get! ly + 1).toNat = ((p.sprite_num.get! ly).toNat + 1) % 256 := by
      simp [UInt8.toNat_add]
    have hv' : PpuPalette.at (PortLink.bytes p.sprite_num) ly = (p.sprite_num.get! ly).toNat :=
      at_bytes _ _
    simp only [absCore, bytes_set!, hn, hi, h1, hv']
  · rw [if_neg h, decide_eq_false h]

theorem map_lines_link : ∀ (fuel i ly end_ : Nat) (p : Core), ly < end_ → end_ - ly ≤ fuel →
    absCore (Sprites.map_lines fuel i ly end_ p)
      = PpuSprites.map_lines (end_ - ly) i ly (absCore p)
  | 0, _, ly, end_, _, h, hf => (show False by omega).elim
  | fuel + 1, i, ly, end_, p, h, hf => by
    have es : end_ - ly = (end_ - (ly + 1)) + 1 := by omega
    rw [es]
    show _ = PpuSprites.map_lines (end_ - (ly + 1)) i (ly + 1) (PpuSprites.map_push (absCore p) i ly)
    rw [← map_push_step]
    unfold Sprites.map_lines
    dsimp only
    generalize (if p.sprite_num.get! ly < 0x80 + 10 then _ else p) = q
    by_cases he : ly + 1 = end_
    · have hb : (ly + 1 == end_) = true := beq_iff_eq.mpr he
      have z : end_ - (ly + 1) = 0 := by omega
      rw [if_pos hb, z]; rfl
    · have hb : ¬ (ly + 1 == end_) = true := fun c => he (beq_iff_eq.mp c)
      rw [if_neg hb]
      exact map_lines_link fuel i (ly + 1) end_ q (by omega) (by omega)

/-- The first line of an entry: the model computes it in `i64`. -/
theorem top_line (h : UInt32) (hh : h = 8 ∨ h = 16) (bottom : UInt32) (hb : bottom < 143 + h) :
    (let top : Int64 := bottom.toUInt64.toInt64 + 1 - h.toUInt64.toInt64
     if top > 0 then top.toUInt64.toNat else 0) = bottom.toNat + 1 - h.toNat := by
  have key : ∀ n, n < 159 → ∀ k, k = (8 : UInt32) ∨ k = 16 →
      (let top : Int64 := (UInt32.ofNat n).toUInt64.toInt64 + 1 - k.toUInt64.toInt64
       if top > 0 then top.toUInt64.toNat else 0) = n + 1 - k.toNat := by
    intro n hn k hk
    rcases hk with rfl | rfl
    · revert n; decide +kernel
    · revert n; decide +kernel
  have hn : bottom.toNat < 159 := by
    have := UInt32.lt_iff_toNat_lt.mp hb
    rcases hh with rfl | rfl
    · have e : ((143 : UInt32) + 8).toNat = 151 := by decide
      omega
    · have e : ((143 : UInt32) + 16).toNat = 159 := by decide
      omega
  have := key bottom.toNat hn h hh
  rwa [UInt32.ofNat_toNat] at this

theorem map_entry_step (p : Core) (i : Nat) :
    absCore
      (let height : UInt32 := if p.oam_lsbuf[i]! then 16 else 8
       let bottom := (p.oam_buf.get! (2 * i)).toUInt32 - 17 + height
       if bottom < 143 + height then
         let top : Int64 := bottom.toUInt64.toInt64 + 1 - height.toUInt64.toInt64
         let ly : Nat := if top > 0 then top.toUInt64.toNat else 0
         let end_ := (Sprites.min_u32 bottom 143 + 1).toNat
         Sprites.map_lines 200 i ly end_ p
       else p)
      = PpuSprites.map_entry (absCore p) i := by
  have e1 : (absCore p).oam_lsbuf = p.oam_lsbuf.toList := rfl
  have e2 : PpuPalette.at (absCore p).oam_buf (2 * i) = (p.oam_buf.get! (2 * i)).toNat :=
    at_bytes _ _
  rw [map_entry_spec, map_from_spec, entry_bottom_spec, entry_height_spec, e1, at_bool, e2]
  dsimp only
  have eh : cond p.oam_lsbuf[i]! 16 8
      = (if p.oam_lsbuf[i]! then (16 : UInt32) else 8).toNat := by
    cases p.oam_lsbuf[i]! <;> rfl
  have hh : (if p.oam_lsbuf[i]! then (16 : UInt32) else 8) = 8
      ∨ (if p.oam_lsbuf[i]! then (16 : UInt32) else 8) = 16 := by
    cases p.oam_lsbuf[i]!
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [eh]
  generalize (if p.oam_lsbuf[i]! then (16 : UInt32) else 8) = h at hh ⊢
  have eb : ((p.oam_buf.get! (2 * i)).toUInt32 - 17 + h).toNat
      = PpuSprites.w32 (PpuSprites.sub32 (p.oam_buf.get! (2 * i)).toNat 17 + h.toNat) := by
    rw [u32_add, u32_sub, UInt8.toNat_toUInt32]; rfl
  rw [← eb]
  generalize (p.oam_buf.get! (2 * i)).toUInt32 - 17 + h = bottom
  have hsum : (143 + h).toNat = 143 + h.toNat := by rcases hh with rfl | rfl <;> decide
  have hc := u32_blt bottom (143 + h)
  rw [hsum] at hc
  rw [← hc]
  by_cases hb : bottom < 143 + h
  · rw [if_pos hb, decide_eq_true hb, cond_true]
    have ht := top_line h hh bottom hb
    dsimp only at ht ⊢
    rw [ht]
    have hb' := UInt32.lt_iff_toNat_lt.mp hb
    rw [hsum] at hb'
    have hhn : h.toNat = 8 ∨ h.toNat = 16 := by
      rcases hh with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hmin : PpuSprites.min_u32 bottom.toNat 143 = min bottom.toNat 143 := by
      unfold PpuSprites.min_u32
      dsimp only
      cases hm : Nat.blt bottom.toNat 143
      · have : ¬ bottom.toNat < 143 := fun c => by
          rw [Nat.blt_eq.mpr c] at hm; exact Bool.noConfusion hm
        show 143 = _
        omega
      · have := Nat.blt_eq.mp hm
        show bottom.toNat = _
        omega
    have hend : (Sprites.min_u32 bottom 143 + 1).toNat = min bottom.toNat 143 + 1 := by
      rw [u32_add, min_u32_link]
      show PpuSprites.w32 (PpuSprites.min_u32 bottom.toNat 143 + 1) = _
      rw [hmin]
      unfold PpuSprites.w32
      dsimp only
      omega
    rw [hend, hmin]
    exact map_lines_link 200 i _ _ p (by omega) (by omega)
  · rw [if_neg hb, decide_eq_false hb, cond_false]

theorem map_entries_link : ∀ (n i : Nat) (p : Core), i + n ≤ 40 →
    absCore (Sprites.map_entries n i p) = PpuSprites.map_run n i (absCore p)
  | 0, _, _, _ => rfl
  | n + 1, i, p, h => by
    rw [map_run_succ, ← map_entry_step]
    unfold Sprites.map_entries
    rw [if_pos (show i < 40 by omega)]
    exact map_entries_link n (i + 1) _ (by omega)

theorem map_sprites_link (p : Core) :
    absCore (Sprites.map_sprites p) = PpuSprites.map_sprites (absCore p) := by
  have e : absCore { p with sprite_num := Ratboy.Ppu.bytes 144 0x80 }
      = { absCore p with sprite_num := List.replicate 144 128 } := by
    have h := bytes_replicate 144 0x80
    simp only [absCore, h]
    rfl
  simp only [Sprites.map_sprites]
  rw [PpuSprites.map_sprites, ← e, ← map_entries_link 40 0 _ (by omega)]
  generalize Sprites.map_entries 40 0 { p with sprite_num := Ratboy.Ppu.bytes 144 0x80 } = q
  rfl

/-! ## `ensure_sorted`, `num_sprites` -/

theorem sort_shift_link (ly : Nat) (e ex : UInt8) : ∀ (fuel b : Nat) (p : Core), b < fuel →
    absCore
      { (Sprites.sort_shift ly ex fuel b p).1 with
        sprite_map := (Sprites.sort_shift ly ex fuel b p).1.sprite_map.set!
          (ly * 10 + (Sprites.sort_shift ly ex fuel b p).2) e }
      = PpuSprites.sort_shift ly e.toNat ex.toNat b (absCore p)
  | 0, b, _, h => (show False by omega).elim
  | fuel + 1, 0, p, _ => by
    have hs : Sprites.sort_shift ly ex (fuel + 1) 0 p = (p, 0) := by
      simp [Sprites.sort_shift]
    rw [hs]
    show _ = { absCore p with sprite_map := List.set (absCore p).sprite_map (ly * 10 + 0) e.toNat }
    simp only [absCore, bytes_set!]
  | fuel + 1, b + 1, p, h => by
    have hi : ly * 10 + (b + 1) - 1 = ly * 10 + b := by omega
    have hm : PpuPalette.at (absCore p).sprite_map (ly * 10 + b)
        = (p.sprite_map.get! (ly * 10 + b)).toNat := at_bytes _ _
    have hx : PpuPalette.at (absCore p).oam_buf ((p.sprite_map.get! (ly * 10 + b)).toNat + 1)
        = (p.oam_buf.get! ((p.sprite_map.get! (ly * 10 + b)).toNat + 1)).toNat := at_bytes _ _
    have hc : decide (ex < p.oam_buf.get! ((p.sprite_map.get! (ly * 10 + b)).toNat + 1))
        = Nat.blt ex.toNat
            (p.oam_buf.get! ((p.sprite_map.get! (ly * 10 + b)).toNat + 1)).toNat := by
      generalize p.oam_buf.get! ((p.sprite_map.get! (ly * 10 + b)).toNat + 1) = y
      cases hh : Nat.blt ex.toNat y.toNat
      · apply decide_eq_false
        intro c
        rw [Nat.blt_eq.mpr (UInt8.lt_iff_toNat_lt.mp c)] at hh; exact Bool.noConfusion hh
      · exact decide_eq_true (UInt8.lt_iff_toNat_lt.mpr (Nat.blt_eq.mp hh))
    rw [PpuSprites.sort_shift]
    rw [hm, hx, ← hc]
    by_cases hlt : ex < p.oam_buf.get! ((p.sprite_map.get! (ly * 10 + b)).toNat + 1)
    · have hs : Sprites.sort_shift ly ex (fuel + 1) (b + 1) p
          = Sprites.sort_shift ly ex fuel b
              { p with sprite_map := p.sprite_map.set! (ly * 10 + (b + 1)) (p.sprite_map.get! (ly * 10 + b)) } := by
        rw [Sprites.sort_shift]
        simp only [hi, hlt, Nat.add_sub_cancel, decide_true, Bool.and_true,
          show b + 1 > 0 by omega, if_true]
      rw [hs, decide_eq_true hlt]
      dsimp only
      rw [sort_shift_link ly e ex fuel b _ (by omega)]
      simp only [absCore, bytes_set!]
    · have hs : Sprites.sort_shift ly ex (fuel + 1) (b + 1) p = (p, b + 1) := by
        rw [Sprites.sort_shift]
        simp only [hi, hlt, decide_false, Bool.and_false, Bool.false_eq_true, if_false]
      rw [hs, decide_eq_false hlt]
      simp only [absCore, bytes_set!]

theorem sort_loop_link (ly n : Nat) : ∀ (fuel a : Nat) (p : Core), n - a ≤ fuel →
    absCore (Sprites.sort_loop ly n fuel a p) = PpuSprites.sort_run (n - a) a ly (absCore p)
  | 0, a, p, h => by
    have z : n - a = 0 := by omega
    rw [z]; rfl
  | fuel + 1, a, p, h => by
    unfold Sprites.sort_loop
    by_cases ha : a < n
    · have es : n - a = (n - (a + 1)) + 1 := by omega
      rw [if_pos ha, es]
      show _ = PpuSprites.sort_run (n - (a + 1)) (a + 1) ly (PpuSprites.sort_down (absCore p) ly a)
      dsimp only
      rw [sort_loop_link ly n fuel (a + 1) _ (by omega),
        sort_shift_link ly _ _ (a + 1) a p (by omega)]
      congr 1
      have h1 : PpuPalette.at (absCore p).sprite_map (ly * 10 + a)
          = (p.sprite_map.get! (ly * 10 + a)).toNat := at_bytes _ _
      have h2 : PpuPalette.at (absCore p).oam_buf ((p.sprite_map.get! (ly * 10 + a)).toNat + 1)
          = (p.oam_buf.get! ((p.sprite_map.get! (ly * 10 + a)).toNat + 1)).toNat := at_bytes _ _
      unfold PpuSprites.sort_down
      dsimp only
      rw [h1]
      rw [h2]
    · have z : n - a = 0 := by omega
      rw [if_neg ha, z]; rfl

theorem u8_and_eq_zero (a b : UInt8) : (a &&& b == 0) = Nat.beq (Nat.land a.toNat b.toNat) 0 := by
  rw [u8_beq, UInt8.toNat_and]; rfl

theorem ensure_sorted_link (p : Core) (ly : Nat) :
    absCore (Sprites.ensure_sorted p ly) = PpuSprites.ensure_sorted (absCore p) ly := by
  have hv : PpuPalette.at (absCore p).sprite_num ly = (p.sprite_num.get! ly).toNat :=
    at_bytes _ _
  have h144 : decide (ly ≥ 144) = Nat.ble 144 ly := by
    cases h : Nat.ble 144 ly
    · exact decide_eq_false fun c => by rw [Nat.ble_eq.mpr c] at h; exact Bool.noConfusion h
    · exact decide_eq_true (Nat.le_of_ble_eq_true h)
  unfold Sprites.ensure_sorted
  rw [PpuSprites.ensure_sorted]
  dsimp only
  rw [hv, u8_and_eq_zero, h144]
  show absCore (if (Nat.ble 144 ly || Nat.beq (Nat.land (p.sprite_num.get! ly).toNat 128) 0) = true
    then p else _) = _
  cases (Nat.ble 144 ly || Nat.beq (Nat.land (p.sprite_num.get! ly).toNat 128) 0)
  · simp only [Bool.false_eq_true, if_false]
    have hw : (p.sprite_num.get! ly &&& 0x7F).toNat
        = Nat.land (p.sprite_num.get! ly).toNat 127 := by rw [UInt8.toNat_and]; rfl
    have hq : absCore { p with sprite_num := p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F) }
        = { absCore p with sprite_num := (absCore p).sprite_num.set ly (Nat.land (p.sprite_num.get! ly).toNat 127) } := by
      simp only [absCore, bytes_set!, hw]
    rw [← hq]
    have hg : PpuPalette.at
          (PortLink.bytes (p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F))) ly
        = ((p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F)).get! ly).toNat := at_bytes _ _
    -- In range, the entry read back is the one written; out of range both sides read 0.
    have hr : ((p.sprite_num.set! ly (p.sprite_num.get! ly &&& 0x7F)).get! ly).toNat
        = Nat.land (p.sprite_num.get! ly).toNat 127 := by
      rw [← hg, bytes_set!, hw, at_eq, listGetElem?_eq, List.getElem?_set]
      by_cases hl : ly < (PortLink.bytes p.sprite_num).length
      · simp [hl, PpuPalette.byte]
      · have h0 : (p.sprite_num.get! ly).toNat = 0 := by
          rw [← at_bytes, at_eq, listGetElem?_eq, List.getElem?_eq_none (by omega)]
          rfl
        simp [hl, h0, PpuPalette.byte]
        rfl
    rw [sort_loop_link ly _ _ 1 _ (by omega), hr]
  · simp only [if_true]

theorem num_sprites_link (p : Core) (ly : Nat) :
    Sprites.num_sprites p ly = PpuSprites.num_sprites (absCore p) ly := by
  have hv : PpuPalette.at (absCore p).sprite_num ly = (p.sprite_num.get! ly).toNat :=
    at_bytes _ _
  unfold Sprites.num_sprites PpuSprites.num_sprites
  dsimp only
  rw [hv]
  by_cases h : ly ≥ 144
  · rw [if_pos h, Nat.ble_eq.mpr h]
  · have : Nat.ble 144 ly = false := by
      cases hh : Nat.ble 144 ly
      · rfl
      · exact absurd (Nat.le_of_ble_eq_true hh) h
    rw [if_neg h, this, UInt8.toNat_and]
    rfl

/-! ## `do_event` -/

theorem do_event_link (p : Core) (t : UInt64) :
    absCore (Sprites.do_event p t).1 = PpuSprites.do_event (absCore p) t.toNat := by
  unfold Sprites.do_event PpuSprites.do_event
  dsimp only
  rw [← reader_update_link, ← map_sprites_link]

theorem do_event_result_link (p : Core) (t : UInt64) :
    (Sprites.do_event p t).2.toNat = PpuSprites.do_event_result (absCore p) t.toNat := by
  have h2 : (Sprites.do_event p t).2
      = if (Sprites.do_event p t).1.oam_last_change != 0xFF
        then t + Lycnt.line_time (Sprites.do_event p t).1 else DISABLED := by
    simp only [Sprites.do_event]
  rw [do_event_result_spec, next_due_spec, ← do_event_link, h2]

  generalize (Sprites.do_event p t).1 = q
  have hw : (t + Lycnt.line_time q).toNat
      = PpuLycnt.w64 (t.toNat + PpuLycnt.line_time (absCore q)) := by
    rw [w64_add, line_time_link]
  generalize PpuLycnt.w64 (t.toNat + PpuLycnt.line_time (absCore q)) = W at hw ⊢
  have hb : (q.oam_last_change != 0xFF) = !Nat.beq (absCore q).oam_last_change 255 := by
    unfold bne; rw [u8_beq]; rfl
  rw [hb]
  cases Nat.beq (absCore q).oam_last_change 255
  · simp only [Bool.not_false, if_true]
    exact hw
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rfl

end Ratboy.Ppu.LinkSprites
