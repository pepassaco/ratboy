/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Fifo.Queue
import RatboyModel.Ppu.AbsFifo
import RatboyModel.Ppu.AbsVideo
import RatboyModel.Ppu.LinkPalette
import RatboyModel.Spec.PpuFifoA
/-! The formal link of the lower layer of the pixel pipeline: `crates/ppu/src/fifo/{queue,pixel,
fetch}.rt` and `mode3::stop` are proved equal to `crates/ppu/specs/PpuFifoA.antt`, and the theorems
here prove the model equal to the same. No size hypotheses. -/

namespace Ratboy.Ppu.LinkFifoA

open Ratboy.Ppu Ratboy.Ppu.Fifo Ratboy.Ppu.PortLink Ratboy.Ppu.LinkPalette
open RatboyModel.Spec

/-- The core as the specification sees it. -/
abbrev core (p : Ppu.Ppu) : PpuState.PpuCore := absCore p.toCore

/-! ## Numbers -/

theorem u8_beq (a b : UInt8) : (a == b) = Nat.beq a.toNat b.toNat := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt8.toNat_inj]

theorem u16_beq (a b : UInt16) : (a == b) = Nat.beq a.toNat b.toNat := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt16.toNat_inj]

theorem u8_bne (a b : UInt8) : (a != b) = !Nat.beq a.toNat b.toNat := by rw [bne, u8_beq]

theorem u8_set (x m : UInt8) : (x &&& m != 0) = PpuFifoA.set_in x.toNat m.toNat := by
  rw [u8_bne, UInt8.toNat_and]; rfl

theorem u8_clear (x m : UInt8) : (x &&& m == 0) = Nat.beq (Nat.land x.toNat m.toNat) 0 := by
  rw [u8_beq, UInt8.toNat_and]; rfl

theorem u8_add (a b : UInt8) : (a + b).toNat = (a.toNat + b.toNat) % 256 := UInt8.toNat_add a b

theorem u8_and (a b : UInt8) : (a &&& b).toNat = Nat.land a.toNat b.toNat := UInt8.toNat_and a b

theorem u8_or (a b : UInt8) : (a ||| b).toNat = Nat.lor a.toNat b.toNat := UInt8.toNat_or a b

theorem u8_xor (a b : UInt8) : (a ^^^ b).toNat = Nat.xor a.toNat b.toNat := UInt8.toNat_xor a b

theorem ite_match {α : Type} (b : Bool) (x y : α) :
    (if b = true then x else y) = (match b with | true => x | false => y) := by
  cases b <;> rfl

theorem getElem?_any {α : Type} : ∀ (l : List α) (i : Nat),
    RatboyModel.Prelude.listGetElem? l i = l[i]?
  | [], i => by cases i <;> rfl
  | _ :: _, 0 => rfl
  | a :: l, i + 1 => by rw [List.getElem?_cons_succ]; exact getElem?_any l i

theorem atb_list (a : Array Bool) (i : Nat) : PpuFifoA.atb a.toList i = a[i]! := by
  show PpuFifoA.bit_value (RatboyModel.Prelude.listGetElem? a.toList i) = _
  rw [getElem?_any, Array.getElem?_toList, getElem!_def]
  cases a[i]? <;> rfl

theorem at_u64 (a : Array UInt64) (i : Nat) :
    PpuPalette.at (a.toList.map UInt64.toNat) i = a[i]!.toNat :=
  at_map UInt64.toNat rfl a i

theorem bool_set! (a : Array Bool) (i : Nat) (v : Bool) :
    (a.set! i v).toList = a.toList.set i v := by
  rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds]

/-! ## `mode3::stop`, `pixel::{bg_clear, ob_clear, insert_blank_bg}` -/

theorem stop_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Mode3.stop p f) = PpuFifoA.stop (absFifo f) := rfl

theorem bg_clear_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Pixel.bg_clear p f) = PpuFifoA.bg_clear (absFifo f) := rfl

theorem ob_clear_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Pixel.ob_clear p f) = PpuFifoA.ob_clear (absFifo f) := rfl

theorem insert_blank_bg_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Pixel.insert_blank_bg p f) = PpuFifoA.insert_blank_bg (absFifo f) := by
  have e : Nat.land ((f.bg_read.toNat + 7) % 256) 7 = ((f.bg_read + 7) &&& 7).toNat := by
    rw [u8_and, u8_add]; rfl
  show _ = PpuFifoA.insert_blank_at (absFifo f) (Nat.land ((f.bg_read.toNat + 7) % 256) 7)
  rw [e]
  unfold Pixel.insert_blank_bg PpuFifoA.insert_blank_at absFifo
  simp only [bytes_set!, bool_set!]
  rfl

/-! ## `push_bg_row` -/

def rowStep (lo hi pal : UInt8) (pri flip : Bool) (g : Fifo) (i : Nat) : Fifo :=
  let bit : UInt8 := if flip then i.toUInt8 else 7 - i.toUInt8
  { g with
    bg_px := g.bg_px.set! i
      (((lo >>> bit) &&& (1 : UInt8)) ||| (((hi >>> bit) &&& (1 : UInt8)) <<< (1 : UInt8))),
    bg_pal := g.bg_pal.set! i pal,
    bg_pri := g.bg_pri.set! i pri }

theorem row_px (lo hi bit : UInt8) (h : bit.toNat < 8) :
    (((lo >>> bit) &&& (1 : UInt8)) ||| (((hi >>> bit) &&& (1 : UInt8)) <<< (1 : UInt8))).toNat =
      PpuFifoA.row_px lo.toNat hi.toNat bit.toNat := by
  show _ = Nat.lor (Nat.land (lo.toNat / 2 ^ bit.toNat) 1)
    (Nat.land (hi.toNat / 2 ^ bit.toNat) 1 * 2 ^ 1 % 256)
  have e : bit.toNat % 8 = bit.toNat := Nat.mod_eq_of_lt h
  rw [u8_or, UInt8.toNat_shiftLeft, u8_and, u8_and, UInt8.toNat_shiftRight,
    UInt8.toNat_shiftRight, e, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  rfl

theorem rowStep_link (lo hi pal : UInt8) (pri flip : Bool) (g : Fifo) (i : Nat) (h : i < 8) :
    absFifo (rowStep lo hi pal pri flip g i) =
      PpuFifoA.bg_row_entry (absFifo g) lo.toNat hi.toNat pal.toNat pri flip i := by
  have key : ∀ j : Fin 8, (if flip then j.val.toUInt8 else 7 - j.val.toUInt8).toNat =
      (match flip with | true => j.val | false => 7 - j.val) := by
    cases flip <;> decide
  have k := key ⟨i, h⟩
  have lt : (if flip then i.toUInt8 else 7 - i.toUInt8).toNat < 8 := by
    rw [k]; cases flip
    · show 7 - i < 8; omega
    · exact h
  have px := row_px lo hi _ lt
  rw [k] at px
  cases flip <;>
    · unfold rowStep PpuFifoA.bg_row_entry absFifo
      simp only [Bool.false_eq_true, if_false, if_true, bytes_set!, bool_set!] at px ⊢
      rw [px]

theorem push_bg_row_link (p : Ppu.Ppu) (f : Fifo) (lo hi pal : UInt8) (pri flip : Bool) :
    absFifo (Pixel.push_bg_row p f lo hi pal pri flip) =
      PpuFifoA.push_bg_row (absFifo f) lo.toNat hi.toNat pal.toNat pri flip := by
  have m : ∀ g, Pixel.push_bg_row_loop lo hi pal pri flip 8 0 g =
      [0, 1, 2, 3, 4, 5, 6, 7].foldl (rowStep lo hi pal pri flip) g := fun _ => rfl
  have s : ∀ g, PpuFifoA.bg_row_upto 8 g lo.toNat hi.toNat pal.toNat pri flip =
      [0, 1, 2, 3, 4, 5, 6, 7].foldl
        (fun g i => PpuFifoA.bg_row_entry g lo.toNat hi.toNat pal.toNat pri flip i) g :=
    fun _ => rfl
  have ind : ∀ (l : List Nat), (∀ i ∈ l, i < 8) → ∀ g : Fifo,
      absFifo (l.foldl (rowStep lo hi pal pri flip) g) = l.foldl
        (fun g i => PpuFifoA.bg_row_entry g lo.toNat hi.toNat pal.toNat pri flip i) (absFifo g) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a l ih =>
      intro h g
      simp only [List.foldl_cons]
      rw [ih (fun i hi => h i (List.mem_cons_of_mem a hi)),
        rowStep_link lo hi pal pri flip g a (h a List.mem_cons_self)]
  show _ = PpuFifoA.bg_row_upto 8 (absFifo { f with bg_size := 8, bg_read := 0 })
    lo.toNat hi.toNat pal.toNat pri flip
  unfold Pixel.push_bg_row
  rw [m, s]
  exact ind _ (by decide) _

/-! ## `overlay_object_row` -/

def padStep (g : Fifo) : Fifo :=
  let s := ((g.ob_read + g.ob_size) &&& 7).toNat
  { g with ob_px := g.ob_px.set! s 0, ob_pal := g.ob_pal.set! s 0,
           ob_pri := g.ob_pri.set! s false, ob_order := g.ob_order.set! s 0,
           ob_size := g.ob_size + 1 }

theorem padStep_link (g : Fifo) :
    absFifo (padStep g) = PpuFifoA.pad_entry (absFifo g)
      (Nat.land ((g.ob_read.toNat + g.ob_size.toNat) % 256) 7) := by
  have e : Nat.land ((g.ob_read.toNat + g.ob_size.toNat) % 256) 7 =
      ((g.ob_read + g.ob_size) &&& 7).toNat := by rw [u8_and, u8_add]; rfl
  have e' : (g.ob_size + 1).toNat = (g.ob_size.toNat + 1) % 256 := u8_add _ _
  rw [e]
  unfold padStep PpuFifoA.pad_entry absFifo
  simp only [bytes_set!, bool_set!, e']
  rfl

theorem blt_size (g : Fifo) : Nat.blt (absFifo g).ob_size 8 = decide (g.ob_size < 8) := by
  show Nat.blt g.ob_size.toNat 8 = _
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, UInt8.lt_iff_toNat_lt]; rfl

theorem overlay_pad_link : ∀ (n k : Nat) (g : Fifo), 8 - g.ob_size.toNat ≤ n →
    8 - g.ob_size.toNat ≤ k →
    absFifo (Pixel.overlay_pad n g) = PpuFifoA.overlay_pad k (absFifo g) := by
  have done_ : ∀ (k : Nat) (g : Fifo), ¬ g.ob_size < 8 →
      PpuFifoA.overlay_pad k (absFifo g) = absFifo g := by
    intro k g h
    cases k with
    | zero => rfl
    | succ k =>
      simp only [PpuFifoA.overlay_pad]
      rw [blt_size, decide_eq_false h]
  intro n
  induction n with
  | zero =>
    intro k g h _
    have : ¬ g.ob_size < 8 := by
      rw [UInt8.lt_iff_toNat_lt]
      exact Nat.not_lt.mpr (Nat.le_of_sub_eq_zero (Nat.le_zero.mp h))
    rw [done_ k g this]; rfl
  | succ n ih =>
    intro k g hn hk
    by_cases h : g.ob_size < 8
    · have h' : g.ob_size.toNat < 8 := h
      cases k with
      | zero => exact absurd (Nat.le_of_sub_eq_zero (Nat.le_zero.mp hk)) (Nat.not_le.mpr h')
      | succ k =>
        have next : (padStep g).ob_size.toNat = g.ob_size.toNat + 1 := by
          show (g.ob_size + 1).toNat = _
          rw [u8_add]
          exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.succ_lt_succ h') (by decide))
        have m : Pixel.overlay_pad (n + 1) g = Pixel.overlay_pad n (padStep g) := by
          show (if g.ob_size < 8 then Pixel.overlay_pad n (padStep g) else g) = _
          rw [if_pos h]
        have less : ∀ j, 8 - g.ob_size.toNat ≤ j + 1 → 8 - (padStep g).ob_size.toNat ≤ j := by
          intro j hj
          rw [next, Nat.sub_add_eq]
          exact Nat.sub_le_of_le_add hj
        rw [m, ih k (padStep g) (less n hn) (less k hk)]
        simp only [PpuFifoA.overlay_pad]
        rw [blt_size, decide_eq_true h, padStep_link]
        rfl
    · have m : Pixel.overlay_pad (n + 1) g = g := by
        show (if g.ob_size < 8 then Pixel.overlay_pad n (padStep g) else g) = _
        rw [if_neg h]
      rw [m, done_ k g h]

def mergeStep (lo hi pal : UInt8) (pri : Bool) (order : UInt8) (flip : Bool) (g : Fifo)
    (i : UInt8) : Fifo :=
  let bit := 7 - i
  let px := ((lo >>> bit) &&& (1 : UInt8)) ||| (((hi >>> bit) &&& (1 : UInt8)) <<< (1 : UInt8))
  let pos := if flip then 7 - i else i
  let s := ((g.ob_read + pos) &&& 7).toNat
  if px != 0 && (g.ob_px.get! s == 0 || g.ob_order.get! s > order) then
    { g with ob_px := g.ob_px.set! s px, ob_pal := g.ob_pal.set! s pal,
             ob_pri := g.ob_pri.set! s pri, ob_order := g.ob_order.set! s order }
  else g

theorem mergeStep_link (lo hi pal : UInt8) (pri : Bool) (order : UInt8) (flip : Bool) (g : Fifo)
    (i : Nat) (h : i < 8) :
    absFifo (mergeStep lo hi pal pri order flip g i.toUInt8) =
      PpuFifoA.overlay_entry (absFifo g) lo.toNat hi.toNat pal.toNat pri order.toNat flip i := by
  have key : ∀ j : Fin 8, (7 - j.val.toUInt8 : UInt8).toNat = 7 - j.val := by decide
  have key' : ∀ j : Fin 8, (j.val.toUInt8).toNat = j.val := by decide
  have k := key ⟨i, h⟩
  have k' := key' ⟨i, h⟩
  have lt : (7 - i.toUInt8 : UInt8).toNat < 8 := by rw [k]; show 7 - i < 8; omega
  have px := row_px lo hi (7 - i.toUInt8) lt
  rw [k] at px
  have put : ∀ s : Nat, s = ((g.ob_read + (if flip then 7 - i.toUInt8 else i.toUInt8)) &&& 7).toNat →
      absFifo (mergeStep lo hi pal pri order flip g i.toUInt8) = PpuFifoA.overlay_put (absFifo g)
        s (PpuFifoA.row_px lo.toNat hi.toNat (7 - i)) pal.toNat pri order.toNat := by
    intro s hs
    subst hs
    rw [← px]
    unfold mergeStep PpuFifoA.overlay_put
    dsimp only
    generalize ((g.ob_read + (if flip then 7 - i.toUInt8 else i.toUInt8)) &&& 7).toNat = s
    generalize (((lo >>> (7 - i.toUInt8)) &&& (1 : UInt8)) |||
      (((hi >>> (7 - i.toUInt8)) &&& (1 : UInt8)) <<< (1 : UInt8))) = c
    have cnd : (c != 0 && (g.ob_px.get! s == 0 || decide (g.ob_order.get! s > order))) =
        (!Nat.beq c.toNat 0 && (Nat.beq (PpuPalette.at (absFifo g).ob_px s) 0
          || Nat.blt order.toNat (PpuPalette.at (absFifo g).ob_order s))) := by
      have a : PpuPalette.at (absFifo g).ob_px s = (g.ob_px.get! s).toNat := at_bytes g.ob_px s
      have b : PpuPalette.at (absFifo g).ob_order s = (g.ob_order.get! s).toNat :=
        at_bytes g.ob_order s
      have l : decide (g.ob_order.get! s > order) =
          Nat.blt order.toNat (g.ob_order.get! s).toNat := by
        rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff]; exact UInt8.lt_iff_toNat_lt
      rw [a, b, u8_bne, u8_beq, l]; rfl
    rw [← cnd]
    cases c != 0 && (g.ob_px.get! s == 0 || decide (g.ob_order.get! s > order))
    · rfl
    · show absFifo _ = _
      unfold absFifo
      simp only [if_true, bytes_set!, bool_set!]
  cases flip
  · refine put _ ?_
    show Nat.land ((g.ob_read.toNat + i) % 256) 7 = ((g.ob_read + i.toUInt8) &&& 7).toNat
    rw [u8_and, u8_add, k']; rfl
  · refine put _ ?_
    show Nat.land ((g.ob_read.toNat + (7 - i)) % 256) 7 = ((g.ob_read + (7 - i.toUInt8)) &&& 7).toNat
    rw [u8_and, u8_add, k]; rfl

theorem overlay_object_row_link (p : Ppu.Ppu) (f : Fifo) (lo hi pal : UInt8) (pri : Bool)
    (order : UInt8) (flip : Bool) :
    absFifo (Pixel.overlay_object_row p f lo hi pal pri order flip) =
      PpuFifoA.overlay_object_row (absFifo f) lo.toNat hi.toNat pal.toNat pri order.toNat flip := by
  have step : ∀ (fuel : Nat) (i : UInt8) (g : Fifo),
      Pixel.overlay_loop lo hi pal pri order flip (fuel + 1) i g =
        if i < 8 then Pixel.overlay_loop lo hi pal pri order flip fuel (i + 1)
          (mergeStep lo hi pal pri order flip g i) else g := fun _ _ _ => rfl
  have zero : ∀ (i : UInt8) (g : Fifo), Pixel.overlay_loop lo hi pal pri order flip 0 i g = g :=
    fun _ _ => rfl
  have m : ∀ g, Pixel.overlay_loop lo hi pal pri order flip 8 0 g =
      [0, 1, 2, 3, 4, 5, 6, 7].foldl
        (fun g (i : Nat) => mergeStep lo hi pal pri order flip g i.toUInt8) g := by
    intro g
    simp only [step, zero, UInt8.reduceLT, ↓reduceIte, UInt8.reduceAdd, List.foldl_cons,
      List.foldl_nil]
    rfl
  have s : ∀ g, PpuFifoA.overlay_upto 8 g lo.toNat hi.toNat pal.toNat pri order.toNat flip =
      [0, 1, 2, 3, 4, 5, 6, 7].foldl
        (fun g i => PpuFifoA.overlay_entry g lo.toNat hi.toNat pal.toNat pri order.toNat flip i) g :=
    fun _ => rfl
  have ind : ∀ (l : List Nat), (∀ i ∈ l, i < 8) → ∀ g : Fifo,
      absFifo (l.foldl (fun g (i : Nat) => mergeStep lo hi pal pri order flip g i.toUInt8) g) =
        l.foldl (fun g i =>
          PpuFifoA.overlay_entry g lo.toNat hi.toNat pal.toNat pri order.toNat flip i)
          (absFifo g) := by
    intro l
    induction l with
    | nil => intro _ _; rfl
    | cons a l ih =>
      intro h g
      simp only [List.foldl_cons]
      rw [ih (fun i hi => h i (List.mem_cons_of_mem a hi)),
        mergeStep_link lo hi pal pri order flip g a (h a List.mem_cons_self)]
  show _ = PpuFifoA.overlay_upto 8 (PpuFifoA.overlay_pad (8 - f.ob_size.toNat) (absFifo f))
    lo.toNat hi.toNat pal.toNat pri order.toNat flip
  unfold Pixel.overlay_object_row
  rw [m, s, ← overlay_pad_link 8 (8 - f.ob_size.toNat) f (Nat.sub_le _ _) (Nat.le_refl _)]
  exact ind _ (by decide) _

/-! ## Colours -/

theorem ram_color_link (ram : ByteArray) (pal px : UInt8) :
    (Pixel.ram_color ram pal px).toNat =
      PpuFifoA.ram_color (PortLink.bytes ram) pal.toNat px.toNat := by
  show _ = Nat.land (Nat.lor
    (PpuPalette.at (PortLink.bytes ram) (Nat.land pal.toNat 7 * 8 + px.toNat * 2))
    (PpuPalette.at (PortLink.bytes ram) (Nat.land pal.toNat 7 * 8 + px.toNat * 2 + 1) * 2 ^ 8
      % 65536)) 32767
  unfold Pixel.ram_color
  rw [at_bytes, at_bytes, UInt16.toNat_and, UInt16.toNat_or, UInt16.toNat_shiftLeft,
    UInt8.toNat_toUInt16, UInt8.toNat_toUInt16, Nat.shiftLeft_eq]
  rfl

theorem shade_link (reg px : UInt8) :
    ((reg >>> (px <<< 1)) &&& 3).toNat = PpuFifoA.shade reg.toNat px.toNat := by
  show _ = Nat.land (reg.toNat / 2 ^ (px.toNat * 2 ^ 1 % 256 % 8)) 3
  rw [u8_and, UInt8.toNat_shiftRight, UInt8.toNat_shiftLeft, Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  rfl

theorem bg_color_link (p : Ppu.Ppu) (f : Fifo) (pal px : UInt8) :
    (Pixel.bg_color p f pal px).toNat =
      PpuFifoA.bg_color (core p) (absFifo f) pal.toNat px.toNat := by
  have s := shade_link f.bgp px
  simp only [Pixel.bg_color, PpuFifoA.bg_color]
  show _ = (match (p.cgb && !p.cgb_dmg) with
    | true => PpuFifoA.ram_color (PortLink.bytes p.bg_pal) pal.toNat px.toNat
    | false => match p.cgb with
      | true => PpuPalette.at (p.dmg_colors.toList.map UInt16.toNat)
          (PpuFifoA.shade f.bgp.toNat px.toNat)
      | false => PpuFifoA.shade f.bgp.toNat px.toNat)
  rw [← s, at_u16]
  cases h : (p.cgb && !p.cgb_dmg)
  · simp only [Bool.false_eq_true, if_false]
    cases p.cgb
    · exact UInt8.toNat_toUInt16 _
    · rfl
  · exact ram_color_link _ _ _

theorem obj_color_link (p : Ppu.Ppu) (f : Fifo) (pal px : UInt8) :
    (Pixel.obj_color p f pal px).toNat =
      PpuFifoA.obj_color (core p) (absFifo f) pal.toNat px.toNat := by
  have r : (match !Nat.beq pal.toNat 0 with
      | true => (absFifo f).obp1 | false => (absFifo f).obp0)
      = (if (pal != 0) = true then f.obp1 else f.obp0).toNat := by
    rw [u8_bne]
    show _ = (if (!Nat.beq pal.toNat 0) = true then f.obp1 else f.obp0).toNat
    cases Nat.beq pal.toNat 0 <;> rfl
  have s := shade_link (if (pal != 0) = true then f.obp1 else f.obp0) px
  show _ = (match (p.cgb && !p.cgb_dmg) with
    | true => PpuFifoA.ram_color (PortLink.bytes p.obj_pal) pal.toNat px.toNat
    | false => match p.cgb with
      | true => PpuPalette.at (p.dmg_colors.toList.map UInt16.toNat)
          (4 + Nat.land pal.toNat 1 * 4 + PpuFifoA.shade (match !Nat.beq pal.toNat 0 with
              | true => (absFifo f).obp1 | false => (absFifo f).obp0) px.toNat)
      | false => PpuFifoA.shade (match !Nat.beq pal.toNat 0 with
              | true => (absFifo f).obp1 | false => (absFifo f).obp0) px.toNat)
  rw [r, ← s, at_u16]
  unfold Pixel.obj_color
  cases h : (p.cgb && !p.cgb_dmg)
  · simp only [Bool.false_eq_true, if_false]
    cases p.cgb
    · exact UInt8.toNat_toUInt16 _
    · rfl
  · exact ram_color_link _ _ _

theorem bg_color0_link (p : Ppu.Ppu) (f : Fifo) :
    (Pixel.bg_color0 p f).toNat = PpuFifoA.bg_color0 (core p) (absFifo f) :=
  bg_color_link p f 0 0

/-! ## `fine_scroll` -/

theorem fine_scroll_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Pixel.fine_scroll p f).1 = PpuFifoA.fine_scroll (absFifo f) ∧
    (Pixel.fine_scroll p f).2 = PpuFifoA.fine_scroll_result (absFifo f) := by
  have h1 : Nat.ble 8 ((f.position_in_line.toNat + 16) % 256) =
      decide (f.position_in_line + 16 ≥ 8) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, ge_iff_le, UInt8.le_iff_toNat_le, u8_add]
    rfl
  have h2 : Nat.beq f.position_in_line.toNat 239 = (f.position_in_line == 0xEF) :=
    (u8_beq f.position_in_line 0xEF).symm
  have h3 : Nat.beq (Nat.land f.position_in_line.toNat 7) (Nat.land f.scx.toNat 7) =
      ((f.position_in_line &&& 7) == (f.scx &&& 7)) := by rw [u8_beq, u8_and, u8_and]; rfl
  have h4 : Nat.beq (Nat.land f.position_in_line.toNat 7) 6 =
      ((f.position_in_line &&& 7) == 6) := by rw [u8_beq, u8_and]; rfl
  have h5 : Nat.beq (Nat.land f.scx.toNat 7) 7 = ((f.scx &&& 7) == 7) := by
    rw [u8_beq, u8_and]; rfl
  have h6 : Nat.beq f.position_in_line.toNat 247 = (f.position_in_line == 0xF7) :=
    (u8_beq f.position_in_line 0xF7).symm
  have e1 : PpuFifoA.fine_scroll (absFifo f) =
      match Nat.ble 8 ((f.position_in_line.toNat + 16) % 256) with
      | true => absFifo f
      | false => match Nat.beq f.position_in_line.toNat 239 with
        | true => { absFifo f with position_in_line := 240 }
        | false => match Nat.beq (Nat.land f.position_in_line.toNat 7) (Nat.land f.scx.toNat 7) with
          | true => { absFifo f with position_in_line := 248 }
          | false => match f.window_is_being_fetched
                && Nat.beq (Nat.land f.position_in_line.toNat 7) 6
                && Nat.beq (Nat.land f.scx.toNat 7) 7 with
            | true => { absFifo f with position_in_line := 248 }
            | false => match Nat.beq f.position_in_line.toNat 247 with
              | true => { absFifo f with position_in_line := 240 }
              | false => { absFifo f with line_has_fractional_scrolling := true } := rfl
  have e2 : PpuFifoA.fine_scroll_result (absFifo f) =
      match Nat.ble 8 ((f.position_in_line.toNat + 16) % 256) with
      | true => true
      | false => match Nat.beq f.position_in_line.toNat 239 with
        | true => true
        | false => match Nat.beq (Nat.land f.position_in_line.toNat 7) (Nat.land f.scx.toNat 7) with
          | true => true
          | false => match f.window_is_being_fetched
                && Nat.beq (Nat.land f.position_in_line.toNat 7) 6
                && Nat.beq (Nat.land f.scx.toNat 7) 7 with
            | true => true
            | false => !Nat.beq f.position_in_line.toNat 247 := rfl
  rw [e1, e2, h1, h2, h3, h4, h5, h6]
  unfold Pixel.fine_scroll
  dsimp only
  by_cases c1 : f.position_in_line + 16 ≥ 8
  · rw [if_pos c1, decide_eq_true c1]; exact ⟨rfl, rfl⟩
  rw [if_neg c1, decide_eq_false c1]
  rcases Bool.eq_false_or_eq_true (f.position_in_line == 0xEF) with c2 | c2 <;> rw [c2]
  · exact ⟨rfl, rfl⟩
  rcases Bool.eq_false_or_eq_true ((f.position_in_line &&& 7) == (f.scx &&& 7)) with c3 | c3 <;>
    rw [c3]
  · exact ⟨rfl, rfl⟩
  rcases Bool.eq_false_or_eq_true (f.window_is_being_fetched && ((f.position_in_line &&& 7) == 6)
      && ((f.scx &&& 7) == 7)) with c4 | c4 <;> rw [c4]
  · exact ⟨rfl, rfl⟩
  rcases Bool.eq_false_or_eq_true (f.position_in_line == 0xF7) with c5 | c5 <;> rw [c5] <;>
    exact ⟨rfl, rfl⟩

/-! ## `render` -/

def popBg (f : Fifo) : Fifo :=
  if f.insert_bg_pixel then { f with insert_bg_pixel := false }
  else { f with bg_read := (f.bg_read + 1) &&& 7, bg_size := f.bg_size - 1 }

def popOb (f : Fifo) : Fifo :=
  if (f.ob_size != 0) = true then
    { f with ob_read := (f.ob_read + 1) &&& 7, ob_size := f.ob_size - 1 }
  else f

/-- What `render` does after the two pops. -/
def renderEnd (p : Ppu.Ppu) (f : Fifo) (v : Video) (bpx bpal : UInt8) (bpri1 take : Bool)
    (opal opx : UInt8) : Fifo × Video :=
    if f.position_in_line ≥ 160 then ({ f with position_in_line := f.position_in_line + 1 }, v)
    else
      let bgoff := (f.lcdc &&& 0x01) == 0
      let cgbm := p.cgb && !p.cgb_dmg
      let bpri := if bgoff && cgbm then false else bpri1
      let bg_enabled := !(bgoff && !cgbm)
      let px := if bg_enabled then bpx else 0
      let draw_obj := if px != 0 && bpri then false else take
      let color := if draw_obj then Pixel.obj_color p f opal opx else Pixel.bg_color p f bpal px
      let v := v.put f.lcd_x.toUInt32 f.line.toUInt32 color
      ({ f with last_color := color, position_in_line := f.position_in_line + 1,
                lcd_x := f.lcd_x + 1 }, v)

def renderTail (p : Ppu.Ppu) (g : Fifo) (v : Video) (bpx bpal : UInt8) (bpri1 take : Bool)
    (opal opx : UInt8) : Fifo × Video :=
  let r := Pixel.fine_scroll p g
  if !r.2 then (r.1, v)
  else renderEnd p { r.1 with window_is_being_fetched := false } v bpx bpal bpri1 take opal opx

def takeOb (f : Fifo) : Bool :=
  (f.ob_size != (0 : UInt8)) && f.ob_px.get! f.ob_read.toNat != 0 && (f.lcdc &&& 0x02) != 0

def waits (p : Ppu.Ppu) (f : Fifo) : Bool :=
  f.n_vis != 0 && ((f.lcdc &&& 0x02) != 0 || p.cgb) && f.vis_x.get! (f.n_vis - 1).toNat == 0

theorem render_model (p : Ppu.Ppu) (f : Fifo) (v : Video) :
    Pixel.render p f v =
      if waits p f then (f, v)
      else if f.bg_size == 0 then (f, v)
      else renderTail p (popOb (popBg f)) v
        (if f.insert_bg_pixel then 0 else f.bg_px.get! f.bg_read.toNat)
        (if f.insert_bg_pixel then 0 else f.bg_pal.get! f.bg_read.toNat)
        (if takeOb f then (if f.insert_bg_pixel then false else f.bg_pri[f.bg_read.toNat]!)
            || f.ob_pri[f.ob_read.toNat]!
          else (if f.insert_bg_pixel then false else f.bg_pri[f.bg_read.toNat]!))
        (takeOb f)
        (if takeOb f then f.ob_pal.get! f.ob_read.toNat else 0)
        (if takeOb f then f.ob_px.get! f.ob_read.toNat else 0) := by
  unfold Pixel.render popBg popOb takeOb waits renderTail renderEnd
  cases f.insert_bg_pixel <;> rfl

theorem popped_link (f : Fifo) (h : f.bg_size ≠ 0) :
    absFifo (popOb (popBg f)) = PpuFifoA.popped (absFifo f) := by
  have a : ∀ g : Fifo, absFifo (popOb g) = PpuFifoA.pop_ob (absFifo g) := by
    intro g
    have e : PpuFifoA.pop_ob (absFifo g) = match !Nat.beq g.ob_size.toNat 0 with
        | true => { absFifo g with
            ob_read := Nat.land ((g.ob_read.toNat + 1) % 256) 7, ob_size := g.ob_size.toNat - 1 }
        | false => absFifo g := rfl
    have b : (!Nat.beq g.ob_size.toNat 0) = (g.ob_size != 0) := (u8_bne g.ob_size 0).symm
    rw [e, b]
    unfold popOb
    cases c : (g.ob_size != 0)
    · rfl
    · have nz : g.ob_size.toNat ≠ 0 := by
        intro z
        have : g.ob_size = 0 := UInt8.toNat_inj.mp z
        rw [this] at c; exact absurd c (by decide)
      have r : Nat.land ((g.ob_read.toNat + 1) % 256) 7 = ((g.ob_read + 1) &&& 7).toNat := by
        rw [u8_and, u8_add]; rfl
      have s : g.ob_size.toNat - 1 = (g.ob_size - 1).toNat := by
        rw [UInt8.toNat_sub_of_le]
        · rfl
        · rw [UInt8.le_iff_toNat_le]; show 1 ≤ g.ob_size.toNat; omega
      rw [r, s]; rfl
  have b : absFifo (popBg f) = PpuFifoA.pop_bg (absFifo f) := by
    have e : PpuFifoA.pop_bg (absFifo f) = match f.insert_bg_pixel with
        | true => { absFifo f with insert_bg_pixel := false }
        | false => { absFifo f with
            bg_read := Nat.land ((f.bg_read.toNat + 1) % 256) 7, bg_size := f.bg_size.toNat - 1 } :=
      rfl
    rw [e]
    unfold popBg
    cases hi : f.insert_bg_pixel
    · have nz : f.bg_size.toNat ≠ 0 := fun z => h (UInt8.toNat_inj.mp z)
      have r : Nat.land ((f.bg_read.toNat + 1) % 256) 7 = ((f.bg_read + 1) &&& 7).toNat := by
        rw [u8_and, u8_add]; rfl
      have s : f.bg_size.toNat - 1 = (f.bg_size - 1).toNat := by
        rw [UInt8.toNat_sub_of_le]
        · rfl
        · rw [UInt8.le_iff_toNat_le]; show 1 ≤ f.bg_size.toNat; omega
      simp only [r, s, Bool.false_eq_true, if_false]
      unfold absFifo
      rw [hi]
    · rfl
  rw [a, b]; rfl

theorem take_link (f : Fifo) : PpuFifoA.take_ob (absFifo f) = takeOb f := by
  have a : PpuPalette.at (absFifo f).ob_px (absFifo f).ob_read =
      (f.ob_px.get! f.ob_read.toNat).toNat := at_bytes _ _
  show (!Nat.beq f.ob_size.toNat 0 && !Nat.beq (PpuPalette.at (absFifo f).ob_px
      (absFifo f).ob_read) 0 && PpuFifoA.set_in f.lcdc.toNat 2) = _
  unfold takeOb
  rw [a, u8_bne, u8_bne, u8_set]; rfl

theorem waits_link (p : Ppu.Ppu) (f : Fifo) :
    PpuFifoA.render_waits (core p) (absFifo f) = (waits p f || f.bg_size == 0) := by
  show ((!Nat.beq f.n_vis.toNat 0 && (PpuFifoA.set_in f.lcdc.toNat 2 || p.cgb)
      && Nat.beq (PpuPalette.at (PortLink.bytes f.vis_x) (f.n_vis.toNat - 1)) 0)
      || Nat.beq f.bg_size.toNat 0) = _
  unfold waits
  rw [at_bytes, u8_bne, u8_set, u8_beq, u8_beq]
  cases c : Nat.beq f.n_vis.toNat 0
  · have nz : f.n_vis.toNat ≠ 0 := Nat.ne_of_beq_eq_false c
    have s : (f.n_vis - 1).toNat = f.n_vis.toNat - 1 := by
      rw [UInt8.toNat_sub_of_le]
      · rfl
      · rw [UInt8.le_iff_toNat_le]; show 1 ≤ f.n_vis.toNat; omega
    have z : (0 : UInt8).toNat = 0 := rfl
    rw [s, z, c]; rfl
  · have z : (0 : UInt8).toNat = 0 := rfl
    rw [z, c]; rfl

set_option maxHeartbeats 1000000 in
theorem render_link (p : Ppu.Ppu) (f : Fifo) (v : Video) :
    absFifo (Pixel.render p f v).1 = PpuFifoA.render (core p) (absFifo f) ∧
    absVideo (Pixel.render p f v).2 =
      PpuFifoA.render_picture (core p) (absFifo f) (absVideo v) := by
  have e1 : PpuFifoA.render (core p) (absFifo f) =
      let g := PpuFifoA.scrolled (absFifo f)
      match PpuFifoA.render_waits (core p) (absFifo f) with
      | true => absFifo f
      | false => match !PpuFifoA.fine_scroll_result (PpuFifoA.popped (absFifo f)) with
        | true => PpuFifoA.fine_scroll (PpuFifoA.popped (absFifo f))
        | false => match Nat.ble 160 g.position_in_line with
          | true => { g with position_in_line := (g.position_in_line + 1) % 256 }
          | false => { g with last_color := PpuFifoA.out_color (core p) (absFifo f),
                              position_in_line := (g.position_in_line + 1) % 256,
                              lcd_x := (g.lcd_x + 1) % 256 } := rfl
  have e2 : PpuFifoA.render_picture (core p) (absFifo f) (absVideo v) =
      let g := PpuFifoA.scrolled (absFifo f)
      match PpuFifoA.render_waits (core p) (absFifo f) with
      | true => absVideo v
      | false => match !PpuFifoA.fine_scroll_result (PpuFifoA.popped (absFifo f)) with
        | true => absVideo v
        | false => match Nat.ble 160 g.position_in_line with
          | true => absVideo v
          | false => PpuVideo.video_put (absVideo v) g.lcd_x g.line
              (PpuFifoA.out_color (core p) (absFifo f)) := rfl
  rw [e1, e2, waits_link, render_model]
  cases w : waits p f
  case true => exact ⟨rfl, rfl⟩
  cases b : f.bg_size == 0
  case true => exact ⟨rfl, rfl⟩
  have nz : f.bg_size ≠ 0 := by
    intro z; rw [z] at b; exact absurd b (by decide)
  simp only [Bool.false_eq_true, if_false, Bool.or_self]
  have hp := popped_link f nz
  have fs := fine_scroll_link p (popOb (popBg f))
  rw [hp] at fs
  have wf : ∀ g : Fifo, absFifo { g with window_is_being_fetched := false }
      = { absFifo g with window_is_being_fetched := false } := fun _ => rfl
  have s0 : PpuFifoA.scrolled (absFifo f) =
      { PpuFifoA.fine_scroll (PpuFifoA.popped (absFifo f)) with
        window_is_being_fetched := false } := by
    unfold PpuFifoA.scrolled
    rfl
  have sc : PpuFifoA.scrolled (absFifo f) =
      absFifo { (Pixel.fine_scroll p (popOb (popBg f))).1 with window_is_being_fetched := false } := by
    rw [s0, wf, fs.1]
  clear s0 wf
  unfold renderTail
  dsimp only
  rw [← fs.1, ← fs.2, sc]
  cases k : (Pixel.fine_scroll p (popOb (popBg f))).2
  case false => exact ⟨rfl, rfl⟩
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  have out : PpuFifoA.out_color (core p) (absFifo f) =
      let g := PpuFifoA.scrolled (absFifo f)
      let bgoff := Nat.beq (Nat.land g.lcdc 1) 0
      let cgbm := p.cgb && !p.cgb_dmg
      let bpri := match bgoff && cgbm with
        | true => false | false => PpuFifoA.shown_bpri (absFifo f)
      let px := match !(bgoff && !cgbm) with
        | true => PpuFifoA.shown_bpx (absFifo f) | false => 0
      match (match !Nat.beq px 0 && bpri with
          | true => false | false => PpuFifoA.take_ob (absFifo f)) with
      | true => PpuFifoA.obj_color (core p) g
          (PpuFifoA.taken_pal (absFifo f)) (PpuFifoA.taken_px (absFifo f))
      | false => PpuFifoA.bg_color (core p) g (PpuFifoA.shown_bpal (absFifo f)) px := rfl
  have bpx : PpuFifoA.shown_bpx (absFifo f) =
      (if f.insert_bg_pixel then 0 else f.bg_px.get! f.bg_read.toNat).toNat := by
    show (match f.insert_bg_pixel with
      | true => 0
      | false => PpuPalette.at (PortLink.bytes f.bg_px) f.bg_read.toNat) = _
    cases f.insert_bg_pixel
    · exact at_bytes _ _
    · rfl
  have bpal : PpuFifoA.shown_bpal (absFifo f) =
      (if f.insert_bg_pixel then 0 else f.bg_pal.get! f.bg_read.toNat).toNat := by
    show (match f.insert_bg_pixel with
      | true => 0
      | false => PpuPalette.at (PortLink.bytes f.bg_pal) f.bg_read.toNat) = _
    cases f.insert_bg_pixel
    · exact at_bytes _ _
    · rfl
  have bpri : PpuFifoA.shown_bpri (absFifo f) =
      (if takeOb f then (if f.insert_bg_pixel then false else f.bg_pri[f.bg_read.toNat]!)
            || f.ob_pri[f.ob_read.toNat]!
          else (if f.insert_bg_pixel then false else f.bg_pri[f.bg_read.toNat]!)) := by
    have b0 : (match f.insert_bg_pixel with
        | true => false
        | false => PpuFifoA.atb f.bg_pri.toList f.bg_read.toNat) =
        (if f.insert_bg_pixel then false else f.bg_pri[f.bg_read.toNat]!) := by
      cases f.insert_bg_pixel
      · exact atb_list _ _
      · rfl
    show (match PpuFifoA.take_ob (absFifo f) with
      | true => (match f.insert_bg_pixel with
          | true => false
          | false => PpuFifoA.atb f.bg_pri.toList f.bg_read.toNat)
          || PpuFifoA.atb f.ob_pri.toList f.ob_read.toNat
      | false => (match f.insert_bg_pixel with
          | true => false
          | false => PpuFifoA.atb f.bg_pri.toList f.bg_read.toNat)) = _
    rw [b0, take_link, atb_list]
    cases takeOb f <;> rfl
  have opal : (takeOb f = true) →
      PpuFifoA.taken_pal (absFifo f) =
        (if takeOb f then f.ob_pal.get! f.ob_read.toNat else 0).toNat := by
    intro t
    rw [if_pos t]
    show (match PpuFifoA.take_ob (absFifo f) with
      | true => PpuPalette.at (PortLink.bytes f.ob_pal) f.ob_read.toNat
      | false => 0) = _
    rw [take_link, t]; exact at_bytes _ _
  have opx : (takeOb f = true) →
      PpuFifoA.taken_px (absFifo f) =
        (if takeOb f then f.ob_px.get! f.ob_read.toNat else 0).toNat := by
    intro t
    rw [if_pos t]
    show (match PpuFifoA.take_ob (absFifo f) with
      | true => PpuPalette.at (PortLink.bytes f.ob_px) f.ob_read.toNat
      | false => 0) = _
    rw [take_link, t]; exact at_bytes _ _
  revert out
  rw [sc, bpx, bpal, bpri, take_link]
  generalize (if takeOb f then (if f.insert_bg_pixel then false else f.bg_pri[f.bg_read.toNat]!)
            || f.ob_pri[f.ob_read.toNat]!
          else (if f.insert_bg_pixel then false else f.bg_pri[f.bg_read.toNat]!)) = bpri1
  generalize (if f.insert_bg_pixel then 0 else f.bg_px.get! f.bg_read.toNat) = x
  generalize (if f.insert_bg_pixel then 0 else f.bg_pal.get! f.bg_read.toNat) = y
  generalize hol : (if takeOb f then f.ob_pal.get! f.ob_read.toNat else 0) = ol at opal ⊢
  generalize hox : (if takeOb f then f.ob_px.get! f.ob_read.toNat else 0) = ox at opx ⊢
  generalize { (Pixel.fine_scroll p (popOb (popBg f))).1 with
    window_is_being_fetched := false } = g
  intro out
  unfold renderEnd
  have pos : Nat.ble 160 (absFifo g).position_in_line = decide (g.position_in_line ≥ 160) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, ge_iff_le, UInt8.le_iff_toNat_le]; rfl
  have next : ((absFifo g).position_in_line + 1) % 256 = (g.position_in_line + 1).toNat :=
    (u8_add g.position_in_line 1).symm
  have nextx : ((absFifo g).lcd_x + 1) % 256 = (g.lcd_x + 1).toNat := (u8_add g.lcd_x 1).symm
  rw [pos, next, nextx]
  by_cases c : g.position_in_line ≥ 160
  · rw [if_pos c, decide_eq_true c]; exact ⟨rfl, rfl⟩
  rw [if_neg c, decide_eq_false c]
  have off : ((g.lcdc &&& 0x01) == 0) = Nat.beq (Nat.land (absFifo g).lcdc 1) 0 := u8_clear _ _
  have colour : PpuFifoA.out_color (core p) (absFifo f) =
      (if (if (if (!(((g.lcdc &&& 0x01) == 0) && !(p.cgb && !p.cgb_dmg))) then x else 0) != 0
            && (if ((g.lcdc &&& 0x01) == 0) && (p.cgb && !p.cgb_dmg) then false else bpri1)
          then false else takeOb f)
        then Pixel.obj_color p g ol ox
        else Pixel.bg_color p g y
          (if (!(((g.lcdc &&& 0x01) == 0) && !(p.cgb && !p.cgb_dmg))) then x else 0)).toNat := by
    rw [out, off]
    dsimp only
    generalize Nat.beq (Nat.land (absFifo g).lcdc 1) 0 = o
    generalize (p.cgb && !p.cgb_dmg) = m
    have bp : (match o && m with | true => false | false => bpri1) =
        (if (o && m) = true then false else bpri1) := by cases o && m <;> rfl
    have pv : (match !(o && !m) with | true => x.toNat | false => 0) =
        (if (!(o && !m)) = true then x else 0).toNat := by cases !(o && !m) <;> rfl
    rw [bp, pv]
    generalize (if (!(o && !m)) = true then x else 0) = px
    generalize (if (o && m) = true then false else bpri1) = pr
    have nz : (!Nat.beq px.toNat 0) = (px != 0) := (u8_bne px 0).symm
    rw [nz]
    cases h : px != 0 && pr
    · simp only [Bool.false_eq_true, if_false]
      cases t : takeOb f
      · exact (bg_color_link p g y px).symm
      · simp only [if_true]
        rw [opal t, opx t]
        exact (obj_color_link p g ol ox).symm
    · exact (bg_color_link p g y px).symm
  rw [colour]
  refine ⟨rfl, ?_⟩
  rw [video_put_link]
  rfl

/-! ## `fetch.rt` -/

theorem vram_read_link (p : Ppu.Ppu) (addr : UInt16) :
    (Fetch.vram_read p addr).toNat = PpuFifoA.vram_read (core p) addr.toNat := by
  have l : (PortLink.bytes p.vram).length = p.vram.size := by
    show (p.vram.data.toList.map UInt8.toNat).length = p.vram.data.size
    rw [List.length_map, Array.length_toList]
  have e : (addr &&& 0x3FFF).toNat = Nat.land addr.toNat 16383 := UInt16.toNat_and _ _
  show _ = (match Nat.blt (Nat.land addr.toNat 16383) (PortLink.bytes p.vram).length with
    | true => PpuPalette.at (PortLink.bytes p.vram) (Nat.land addr.toNat 16383)
    | false => 0)
  rw [l, ← e, at_bytes]
  unfold Fetch.vram_read
  dsimp only
  by_cases c : (addr &&& 0x3FFF).toNat < p.vram.size
  · have b : Nat.blt (addr &&& 0x3FFF).toNat p.vram.size = true := by rw [Nat.blt_eq]; exact c
    rw [if_pos c, b]
  · have b : Nat.blt (addr &&& 0x3FFF).toNat p.vram.size = false := by
      apply Bool.eq_false_iff.mpr; rw [ne_eq, Nat.blt_eq]; exact c
    rw [if_neg c, b]; rfl

theorem vram_byte_link (p : Ppu.Ppu) (addr : UInt16) :
    (Fetch.vram_byte p addr).toNat = PpuFifoA.vram_read (core p) addr.toNat :=
  vram_read_link p addr

theorem fetcher_y_link (p : Ppu.Ppu) (f : Fifo) :
    (Fetch.fetcher_y p f).toNat = PpuFifoA.fetcher_y (absFifo f) := by
  show _ = (match f.wx_triggered with
    | true => f.window_y.toNat
    | false => (f.line.toNat + f.scy.toNat) % 256)
  unfold Fetch.fetcher_y
  cases f.wx_triggered
  · exact u8_add _ _
  · rfl

theorem update_wx_glitch_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Fetch.update_wx_glitch p f) =
      PpuFifoA.update_wx_glitch (core p) (absFifo f) := by
  have e : PpuFifoA.update_wx_glitch (core p) (absFifo f) =
      match !p.cgb with
      | true => absFifo f
      | false => match Nat.beq (Nat.land f.lcdc.toNat 32) 0 || !f.wy_triggered with
        | true => { absFifo f with cgb_wx_glitch := false }
        | false => match Nat.beq f.wx.toNat 0 with
          | true => { absFifo f with cgb_wx_glitch := (Nat.ble ((f.position_in_line.toNat + 16) % 256) 8 || (Nat.beq f.position_in_line.toNat 249 && f.line_has_fractional_scrolling)) }
          | false => { absFifo f with cgb_wx_glitch := (Nat.beq (((f.position_in_line.toNat + 7) % 256 + (match f.window_is_being_fetched with | true => 1 | false => 0)) % 256) f.wx.toNat) } := rfl
  have h1 : Nat.beq (Nat.land f.lcdc.toNat 32) 0 = ((f.lcdc &&& 0x20) == 0) :=
    (u8_clear f.lcdc 0x20).symm
  have h2 : Nat.beq f.wx.toNat 0 = (f.wx == 0) := (u8_beq f.wx 0).symm
  have h3 : Nat.ble ((f.position_in_line.toNat + 16) % 256) 8 =
      decide (f.position_in_line + 16 ≤ 8) := by
    rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, UInt8.le_iff_toNat_le, u8_add]; rfl
  have h4 : Nat.beq f.position_in_line.toNat 249 = (f.position_in_line == 0xF9) :=
    (u8_beq f.position_in_line 0xF9).symm
  have h5 : Nat.beq (((f.position_in_line.toNat + 7) % 256
        + (match f.window_is_being_fetched with | true => 1 | false => 0)) % 256) f.wx.toNat =
      (f.position_in_line + 7 + (if f.window_is_being_fetched then 1 else 0) == f.wx) := by
    rw [u8_beq, u8_add, u8_add]
    cases f.window_is_being_fetched <;> rfl
  rw [e, h1, h2, h3, h4, h5]
  unfold Fetch.update_wx_glitch
  cases p.cgb
  · rfl
  dsimp only
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  rcases Bool.eq_false_or_eq_true ((f.lcdc &&& 0x20) == 0 || !f.wy_triggered) with c | c <;> rw [c]
  · rfl
  simp only [Bool.false_eq_true, if_false]
  rcases Bool.eq_false_or_eq_true (f.wx == 0) with d | d <;> rw [d] <;> rfl

theorem tile_index_toNat (map : UInt16) (x y : UInt8) (hm : map.toNat ≤ 7168) :
    (map + x.toUInt16 + (y.toUInt16 / 8) * 32).toNat = map.toNat + x.toNat + y.toNat / 8 * 32 := by
  have := x.toNat_lt
  have := y.toNat_lt
  have e : (8 : UInt16).toNat = 8 := rfl
  have e' : (32 : UInt16).toNat = 32 := rfl
  have a : y.toNat / 8 ≤ 31 := by omega
  rw [UInt16.toNat_add, UInt16.toNat_add, UInt16.toNat_mul, UInt16.toNat_div,
    UInt8.toNat_toUInt16, UInt8.toNat_toUInt16, e, e',
    Nat.mod_eq_of_lt (a := y.toNat / 8 * 32) (by omega),
    Nat.mod_eq_of_lt (a := map.toNat + x.toNat) (by omega),
    Nat.mod_eq_of_lt (by omega)]

theorem tile_column_link (p : Ppu.Ppu) (f : Fifo) :
    (if f.wx_triggered then f.window_tile_x
      else if f.position_in_line + 16 < 8 then f.scx >>> 3
      else
        let lag : UInt8 := if p.cgb && !f.during_object_fetch then 1 else 0
        ((f.scx + f.position_in_line + 8 - lag) >>> 3) &&& 0x1F).toNat =
      PpuFifoA.tile_column (core p) (absFifo f) := by
  have e : PpuFifoA.tile_column (core p) (absFifo f) =
      match f.wx_triggered with
      | true => f.window_tile_x.toNat
      | false => match Nat.blt ((f.position_in_line.toNat + 16) % 256) 8 with
        | true => f.scx.toNat / 2 ^ 3
        | false => Nat.land ((((f.scx.toNat + f.position_in_line.toNat) % 256 + 8) % 256 + 256
            - (match p.cgb && !f.during_object_fetch with | true => 1 | false => 0)) % 256
              / 2 ^ 3) 31 := rfl
  have h : Nat.blt ((f.position_in_line.toNat + 16) % 256) 8 =
      decide (f.position_in_line + 16 < 8) := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, UInt8.lt_iff_toNat_lt, u8_add]; rfl
  rw [e, h]
  cases f.wx_triggered
  case true => rfl
  simp only [Bool.false_eq_true, if_false]
  by_cases c : f.position_in_line + 16 < 8
  · rw [if_pos c, decide_eq_true c, UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl
  rw [if_neg c, decide_eq_false c]
  dsimp only
  have l : (if (p.cgb && !f.during_object_fetch) = true then (1 : UInt8) else 0).toNat =
      (match p.cgb && !f.during_object_fetch with | true => 1 | false => 0) := by
    cases p.cgb && !f.during_object_fetch <;> rfl
  have le : (match p.cgb && !f.during_object_fetch with | true => 1 | false => 0) ≤ 1 := by
    cases p.cgb && !f.during_object_fetch <;> decide
  rw [← l] at le ⊢
  generalize (if (p.cgb && !f.during_object_fetch) = true then (1 : UInt8) else 0) = lag at le ⊢
  have s : (f.scx + f.position_in_line + 8 - lag).toNat =
      (((f.scx.toNat + f.position_in_line.toNat) % 256 + 8) % 256 + 256 - lag.toNat) % 256 := by
    have e8 : (8 : UInt8).toNat = 8 := rfl
    rw [UInt8.toNat_sub, u8_add, u8_add, e8]
    congr 1
    omega
  show _ = Nat.land ((((f.scx.toNat + f.position_in_line.toNat) % 256 + 8) % 256 + 256
    - lag.toNat) % 256 / 2 ^ 3) 31
  rw [u8_and, UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow, s]; rfl

theorem get_tile_t1_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Fetch.get_tile_t1 p f) = PpuFifoA.get_tile_t1 (core p) (absFifo f) := by
  have w : PpuFifoA.get_tile_t1 (core p) (absFifo f) = PpuFifoA.tile_at (core p)
      (PpuFifoA.window_off (PpuFifoA.update_wx_glitch (core p) (absFifo f))) := rfl
  rw [w, ← update_wx_glitch_link]
  unfold Fetch.get_tile_t1
  dsimp only
  generalize Fetch.update_wx_glitch p f = g
  have off : PpuFifoA.window_off (absFifo g) =
      absFifo (if (g.lcdc &&& 0x20) == 0 then { g with wx_triggered := false } else g) := by
    have e : PpuFifoA.window_off (absFifo g) =
        match Nat.beq (Nat.land g.lcdc.toNat 32) 0 with
        | true => { absFifo g with wx_triggered := false }
        | false => absFifo g := rfl
    have h : Nat.beq (Nat.land g.lcdc.toNat 32) 0 = ((g.lcdc &&& 0x20) == 0) :=
      (u8_clear g.lcdc 0x20).symm
    rw [e, h]
    rcases Bool.eq_false_or_eq_true ((g.lcdc &&& 0x20) == 0) with c | c <;> rw [c] <;> rfl
  have keep : (if (g.lcdc &&& 0x20) == 0 then { g with wx_triggered := false } else g).lcdc
      = g.lcdc := by
    cases (g.lcdc &&& 0x20) == 0 <;> rfl
  rw [off]
  generalize hh : (if (g.lcdc &&& 0x20) == 0 then { g with wx_triggered := false } else g) = h
  have hl : h.lcdc = g.lcdc := by rw [← hh]; exact keep
  rw [← hl]
  have col := tile_column_link p h
  have y := fetcher_y_link p h
  have e : PpuFifoA.tile_at (core p) (absFifo h) =
      { absFifo h with
        tile_index_addr :=
          (match (PpuFifoA.set_in h.lcdc.toNat 8 && !h.wx_triggered)
              || (PpuFifoA.set_in h.lcdc.toNat 64 && h.wx_triggered) with
            | true => 7168
            | false => 6144)
          + PpuFifoA.tile_column (core p) (absFifo h) + PpuFifoA.fetcher_y (absFifo h) / 8 * 32,
        fetcher_state := 1 } := rfl
  have m : (if ((h.lcdc &&& 0x08) != 0 && !h.wx_triggered)
        || ((h.lcdc &&& 0x40) != 0 && h.wx_triggered) then (0x1C00 : UInt16) else 0x1800).toNat =
      (match (PpuFifoA.set_in h.lcdc.toNat 8 && !h.wx_triggered)
          || (PpuFifoA.set_in h.lcdc.toNat 64 && h.wx_triggered) with
        | true => 7168
        | false => 6144) := by
    have a : ((h.lcdc &&& 0x08) != 0) = PpuFifoA.set_in h.lcdc.toNat 8 := u8_set h.lcdc 0x08
    have b : ((h.lcdc &&& 0x40) != 0) = PpuFifoA.set_in h.lcdc.toNat 64 := u8_set h.lcdc 0x40
    rw [a, b]
    cases (PpuFifoA.set_in h.lcdc.toNat 8 && !h.wx_triggered)
      || (PpuFifoA.set_in h.lcdc.toNat 64 && h.wx_triggered) <;> rfl
  have mb : (if ((h.lcdc &&& 0x08) != 0 && !h.wx_triggered)
        || ((h.lcdc &&& 0x40) != 0 && h.wx_triggered) then (0x1C00 : UInt16) else 0x1800).toNat
      ≤ 7168 := by
    rw [m]
    cases (PpuFifoA.set_in h.lcdc.toNat 8 && !h.wx_triggered)
      || (PpuFifoA.set_in h.lcdc.toNat 64 && h.wx_triggered)
    · show 6144 ≤ 7168; omega
    · exact Nat.le_refl _
  rw [e, ← m, ← col, ← y, ← tile_index_toNat _ _ _ mb]
  rfl

theorem get_tile_t2_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Fetch.get_tile_t2 p f) = PpuFifoA.get_tile_t2 (core p) (absFifo f) := by
  have w : PpuFifoA.get_tile_t2 (core p) (absFifo f) =
      { PpuFifoA.read_tile (core p) (PpuFifoA.get_tile_retry (core p) (absFifo f)) with
        fetcher_state := 2 } := rfl
  have retry : PpuFifoA.get_tile_retry (core p) (absFifo f) =
      absFifo (if !p.cgb && f.wx_triggered && (f.lcdc &&& 0x20) == 0 then Fetch.get_tile_t1 p f
        else f) := by
    have e : PpuFifoA.get_tile_retry (core p) (absFifo f) =
        match !p.cgb && f.wx_triggered && Nat.beq (Nat.land f.lcdc.toNat 32) 0 with
        | true => PpuFifoA.get_tile_t1 (core p) (absFifo f)
        | false => absFifo f := rfl
    have h : Nat.beq (Nat.land f.lcdc.toNat 32) 0 = ((f.lcdc &&& 0x20) == 0) :=
      (u8_clear f.lcdc 0x20).symm
    rw [e, h, ← get_tile_t1_link]
    rcases Bool.eq_false_or_eq_true (!p.cgb && f.wx_triggered && (f.lcdc &&& 0x20) == 0)
      with c | c <;> rw [c] <;> rfl
  rw [w, retry]
  unfold Fetch.get_tile_t2
  dsimp only
  generalize (if !p.cgb && f.wx_triggered && (f.lcdc &&& 0x20) == 0 then Fetch.get_tile_t1 p f
    else f) = g
  have e : PpuFifoA.read_tile (core p) (absFifo g) =
      match !g.cgb_wx_glitch with
      | true => { absFifo g with
          cur_tile := PpuFifoA.vram_read (core p) g.tile_index_addr.toNat,
          cur_attr := match p.cgb && !p.cgb_dmg with
            | true => PpuFifoA.vram_read (core p) ((g.tile_index_addr.toNat + 8192) % 65536)
            | false => 0 }
      | false => absFifo g := rfl
  have a : (g.tile_index_addr.toNat + 8192) % 65536 = (g.tile_index_addr + 0x2000).toNat :=
    (UInt16.toNat_add g.tile_index_addr 0x2000).symm
  have attr : (match p.cgb && !p.cgb_dmg with
        | true => PpuFifoA.vram_read (core p) (g.tile_index_addr + 0x2000).toNat
        | false => 0) =
      (if (p.cgb && !p.cgb_dmg) = true then Fetch.vram_read p (g.tile_index_addr + 0x2000)
        else 0).toNat := by
    cases p.cgb && !p.cgb_dmg
    · rfl
    · exact (vram_read_link _ _).symm
  rw [e, a, attr, ← vram_read_link]
  rcases Bool.eq_false_or_eq_true g.cgb_wx_glitch with c | c <;> rw [c] <;>
    simp only [absFifo, c, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false] <;> rfl

theorem row_lt (y flip : UInt8) (h : flip = 0 ∨ flip = 7) :
    ((y &&& 7) ^^^ flip).toNat < 8 := by
  have a : (y &&& 7).toNat < 8 := by
    rw [UInt8.toNat_and]
    exact Nat.lt_succ_of_le Nat.and_le_right
  have key : ∀ i : Fin 8, (i.val.toUInt8 ^^^ 0).toNat < 8 ∧ (i.val.toUInt8 ^^^ 7).toNat < 8 := by
    decide
  have e : (y &&& 7) = (y &&& 7).toNat.toUInt8 := by simp
  have k := key ⟨(y &&& 7).toNat, a⟩
  rw [← e] at k
  rcases h with rfl | rfl
  · exact k.1
  · exact k.2

theorem tile_addr_link (p : Ppu.Ppu) (f : Fifo) (high last : Bool)
    (hl : last = ((f.lcdc &&& 0x10) != 0)) :
    (let t := f.cur_tile.toUInt16
     let addr0 : UInt16 := if last || (t &&& 0x80) != 0 then t * 16 else 0x1000 + t * 16
     let addr : UInt16 := if (f.cur_attr &&& 0x08) != 0 then addr0 + 0x2000 else addr0
     let flip : UInt8 := if (f.cur_attr &&& 0x40) != 0 then 7 else 0
     let extra : UInt16 := if high then 1 else 0
     addr + ((Fetch.fetcher_y p f &&& 7) ^^^ flip).toUInt16 * 2 + extra).toNat =
      PpuFifoA.tile_addr (absFifo f) high := by
  have e : PpuFifoA.tile_addr (absFifo f) high =
      (let addr0 := match PpuFifoA.set_in f.lcdc.toNat 16
              || !Nat.beq (Nat.land f.cur_tile.toNat 128) 0 with
          | true => f.cur_tile.toNat * 16
          | false => 4096 + f.cur_tile.toNat * 16
       let addr := match PpuFifoA.set_in f.cur_attr.toNat 8 with
          | true => addr0 + 8192
          | false => addr0
       addr + Nat.xor (Nat.land (PpuFifoA.fetcher_y (absFifo f)) 7)
          (match PpuFifoA.set_in f.cur_attr.toNat 64 with | true => 7 | false => 0) * 2
        + (match high with | true => 1 | false => 0)) := rfl
  have a : ((f.cur_attr &&& 0x08) != 0) = PpuFifoA.set_in f.cur_attr.toNat 8 :=
    u8_set f.cur_attr 0x08
  have b : ((f.cur_attr &&& 0x40) != 0) = PpuFifoA.set_in f.cur_attr.toNat 64 :=
    u8_set f.cur_attr 0x40
  have c : ((f.cur_tile.toUInt16 &&& 0x80) != 0) = !Nat.beq (Nat.land f.cur_tile.toNat 128) 0 := by
    have z : (0 : UInt16).toNat = 0 := rfl
    have m : (f.cur_tile.toUInt16 &&& 0x80).toNat = Nat.land f.cur_tile.toNat 128 := by
      rw [UInt16.toNat_and, UInt8.toNat_toUInt16]; rfl
    rw [bne, u16_beq, m, z]
  have d : ((f.lcdc &&& 0x10) != 0) = PpuFifoA.set_in f.lcdc.toNat 16 := u8_set f.lcdc 0x10
  subst hl
  dsimp only
  rw [e, a, b, c, d, ← fetcher_y_link p f]
  generalize Fetch.fetcher_y p f = y
  dsimp only
  have t := f.cur_tile.toNat_lt
  have t16 : (f.cur_tile.toUInt16 * 16).toNat = f.cur_tile.toNat * 16 := by
    have s : (16 : UInt16).toNat = 16 := rfl
    rw [UInt16.toNat_mul, UInt8.toNat_toUInt16, s, Nat.mod_eq_of_lt (by omega)]
  have t4 : (0x1000 + f.cur_tile.toUInt16 * 16).toNat = 4096 + f.cur_tile.toNat * 16 := by
    have s : (0x1000 : UInt16).toNat = 4096 := rfl
    rw [UInt16.toNat_add, t16, s, Nat.mod_eq_of_lt (by omega)]
  generalize h0 : (if (PpuFifoA.set_in f.lcdc.toNat 16
      || !Nat.beq (Nat.land f.cur_tile.toNat 128) 0) = true then f.cur_tile.toUInt16 * 16
      else 0x1000 + f.cur_tile.toUInt16 * 16) = a0
  have h0' : (match PpuFifoA.set_in f.lcdc.toNat 16
        || !Nat.beq (Nat.land f.cur_tile.toNat 128) 0 with
      | true => f.cur_tile.toNat * 16
      | false => 4096 + f.cur_tile.toNat * 16) = a0.toNat ∧ a0.toNat ≤ 8176 := by
    rw [← h0]
    cases PpuFifoA.set_in f.lcdc.toNat 16 || !Nat.beq (Nat.land f.cur_tile.toNat 128) 0
    · simp only [Bool.false_eq_true, if_false]
      exact ⟨t4.symm, by rw [t4]; omega⟩
    · simp only [if_true]
      exact ⟨t16.symm, by rw [t16]; omega⟩
  rw [h0'.1]
  have b0 := h0'.2
  generalize h1 : (if (PpuFifoA.set_in f.cur_attr.toNat 8) = true then a0 + 0x2000 else a0) = a1
  have h1' : (match PpuFifoA.set_in f.cur_attr.toNat 8 with
      | true => a0.toNat + 8192
      | false => a0.toNat) = a1.toNat ∧ a1.toNat ≤ 16368 := by
    rw [← h1]
    cases PpuFifoA.set_in f.cur_attr.toNat 8
    · simp only [Bool.false_eq_true, if_false]
      exact ⟨trivial, by omega⟩
    · have s : (0x2000 : UInt16).toNat = 8192 := rfl
      have v : (a0 + 0x2000).toNat = a0.toNat + 8192 := by
        rw [UInt16.toNat_add, s, Nat.mod_eq_of_lt (by omega)]
      simp only [if_true]
      exact ⟨v.symm, by rw [v]; omega⟩
  rw [h1'.1]
  have b1 := h1'.2
  generalize h2 : (if (PpuFifoA.set_in f.cur_attr.toNat 64) = true then (7 : UInt8) else 0) = fl
  have h2' : (match PpuFifoA.set_in f.cur_attr.toNat 64 with | true => 7 | false => 0) = fl.toNat
      ∧ (fl = 0 ∨ fl = 7) := by
    rw [← h2]
    cases PpuFifoA.set_in f.cur_attr.toNat 64
    · exact ⟨rfl, Or.inl rfl⟩
    · exact ⟨rfl, Or.inr rfl⟩
  rw [h2'.1]
  have x : Nat.xor (Nat.land y.toNat 7) fl.toNat = ((y &&& 7) ^^^ fl).toNat := by
    rw [u8_xor, u8_and]; rfl
  rw [x]
  have r := row_lt y fl h2'.2
  generalize ((y &&& 7) ^^^ fl) = row at r ⊢
  have v : ∀ extra : UInt16, extra.toNat ≤ 1 →
      (a1 + row.toUInt16 * 2 + extra).toNat = a1.toNat + row.toNat * 2 + extra.toNat := by
    intro extra h
    have s2 : (2 : UInt16).toNat = 2 := rfl
    rw [UInt16.toNat_add, UInt16.toNat_add, UInt16.toNat_mul, UInt8.toNat_toUInt16, s2,
      Nat.mod_eq_of_lt (a := row.toNat * 2) (by omega),
      Nat.mod_eq_of_lt (a := a1.toNat + row.toNat * 2) (by omega), Nat.mod_eq_of_lt (by omega)]
  cases high
  · exact v 0 (by decide)
  · exact v 1 (by decide)

theorem data_t1_link (p : Ppu.Ppu) (f : Fifo) (high : Bool) :
    absFifo (Fetch.data_t1 p f high) = PpuFifoA.data_t1 (core p) (absFifo f) high := by
  have w : PpuFifoA.data_t1 (core p) (absFifo f) high = PpuFifoA.data_at
      (PpuFifoA.update_wx_glitch (core p) (absFifo f)) high := rfl
  rw [w, ← update_wx_glitch_link]
  unfold Fetch.data_t1
  dsimp only
  generalize Fetch.update_wx_glitch p f = g
  have e : PpuFifoA.data_at (absFifo g) high =
      { absFifo g with
        last_tileset := PpuFifoA.set_in g.lcdc.toNat 16,
        tile_data_addr := PpuFifoA.tile_addr
          (absFifo { g with last_tileset := (g.lcdc &&& 0x10) != 0 }) high,
        fetcher_state := match high with | true => 5 | false => 3 } := by cases high <;> rfl
  have d : ((g.lcdc &&& 0x10) != 0) = PpuFifoA.set_in g.lcdc.toNat 16 := u8_set g.lcdc 0x10
  have a := tile_addr_link p { g with last_tileset := (g.lcdc &&& 0x10) != 0 } high
    ((g.lcdc &&& 0x10) != 0) rfl
  rw [e, ← a, ← d]
  cases high <;> rfl

theorem tile_sel_glitch_data_link (p : Ppu.Ppu) (f : Fifo) :
    (Fetch.tile_sel_glitch_data p f).1.toNat = PpuFifoA.tile_sel_glitch_data (absFifo f) ∧
    (Fetch.tile_sel_glitch_data p f).2 = PpuFifoA.tile_sel_glitch_use (absFifo f) := by
  have e1 : PpuFifoA.tile_sel_glitch_data (absFifo f) =
      match f.last_tileset with
      | true => f.cur_tile.toNat
      | false => f.data_for_sel_glitch.toNat := rfl
  have e2 : PpuFifoA.tile_sel_glitch_use (absFifo f) =
      match f.last_tileset with
      | true => Nat.beq (Nat.land f.cur_tile.toNat 128) 0
      | false => true := rfl
  have h : Nat.beq (Nat.land f.cur_tile.toNat 128) 0 = ((f.cur_tile &&& 0x80) == 0) :=
    (u8_clear f.cur_tile 0x80).symm
  rw [e1, e2, h]
  unfold Fetch.tile_sel_glitch_data
  cases f.last_tileset <;> exact ⟨rfl, rfl⟩

/-- `glitch_byte` of the specification on the model's state. -/
theorem glitch_byte_link (p : Ppu.Ppu) (f : Fifo) (i : Nat) :
    absFifo (if f.tile_sel_glitch then
        { f with cur_data := f.cur_data.set! i (Fetch.tile_sel_glitch_data p f).1 } else f) =
      PpuFifoA.glitch_byte (absFifo f) i := by
  have e : PpuFifoA.glitch_byte (absFifo f) i =
      match f.tile_sel_glitch with
      | true => { absFifo f with
          cur_data := (PortLink.bytes f.cur_data).set i
            (PpuFifoA.tile_sel_glitch_data (absFifo f)) }
      | false => absFifo f := rfl
  rw [e, ← (tile_sel_glitch_data_link p f).1, ← bytes_set!]
  rcases Bool.eq_false_or_eq_true f.tile_sel_glitch with c | c <;> rw [c] <;>
    simp only [absFifo, c, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false] <;> rfl

theorem sel_data_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (if f.last_tileset && f.tile_sel_glitch then
        { f with data_for_sel_glitch := Fetch.vram_read p f.tile_data_addr } else f) =
      PpuFifoA.sel_data (core p) (absFifo f) := by
  have e : PpuFifoA.sel_data (core p) (absFifo f) =
      match f.last_tileset && f.tile_sel_glitch with
      | true => { absFifo f with
          data_for_sel_glitch := PpuFifoA.vram_read (core p) f.tile_data_addr.toNat }
      | false => absFifo f := rfl
  rw [e, ← vram_read_link]
  rcases Bool.eq_false_or_eq_true (f.last_tileset && f.tile_sel_glitch) with c | c <;>
    rw [c] <;> simp only [absFifo, c, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false] <;> rfl

/-! The steps of `low_t2` and `high_t2` as functions of the state. -/

def glitchM (p : Ppu.Ppu) (f : Fifo) (i : Nat) : Fifo :=
  if f.tile_sel_glitch then
    { f with cur_data := f.cur_data.set! i (Fetch.tile_sel_glitch_data p f).1 } else f

def lowM (p : Ppu.Ppu) (f : Fifo) (used : Bool) : Fifo :=
  if !used then
    { f with cur_data := f.cur_data.set! 0 (Fetch.vram_read p f.tile_data_addr) } else f

def highM (p : Ppu.Ppu) (f : Fifo) (used : Bool) : Fifo :=
  if !used then
    let vv := Fetch.vram_read p f.tile_data_addr
    let f : Fifo := { f with cur_data := f.cur_data.set! 1 vv }
    if f.last_tileset then { f with data_for_sel_glitch := vv } else f
  else f

def selM (p : Ppu.Ppu) (f : Fifo) (a : UInt16) : Fifo :=
  if f.last_tileset && f.tile_sel_glitch then
    { f with data_for_sel_glitch := Fetch.vram_read p a } else f

theorem glitchM_link (p : Ppu.Ppu) (f : Fifo) (i : Nat) :
    absFifo (glitchM p f i) = PpuFifoA.glitch_byte (absFifo f) i := glitch_byte_link p f i

theorem lowM_link (p : Ppu.Ppu) (f : Fifo) (used : Bool) :
    absFifo (lowM p f used) = PpuFifoA.low_byte (core p) (absFifo f) used := by
  have e : PpuFifoA.low_byte (core p) (absFifo f) used =
      match !used with
      | true => { absFifo f with
          cur_data := (PortLink.bytes f.cur_data).set 0
            (PpuFifoA.vram_read (core p) f.tile_data_addr.toNat) }
      | false => absFifo f := rfl
  rw [e, ← vram_read_link, ← bytes_set!]
  unfold lowM
  cases used <;> rfl

theorem highM_link (p : Ppu.Ppu) (f : Fifo) (used : Bool) :
    absFifo (highM p f used) = PpuFifoA.high_byte (core p) (absFifo f) used := by
  have e : PpuFifoA.high_byte (core p) (absFifo f) used =
      match !used with
      | true => (match f.last_tileset with
        | true => { absFifo f with
            cur_data := (PortLink.bytes f.cur_data).set 1
              (PpuFifoA.vram_read (core p) f.tile_data_addr.toNat),
            data_for_sel_glitch := PpuFifoA.vram_read (core p) f.tile_data_addr.toNat }
        | false => { absFifo f with
            cur_data := (PortLink.bytes f.cur_data).set 1
              (PpuFifoA.vram_read (core p) f.tile_data_addr.toNat) })
      | false => absFifo f := rfl
  rw [e, ← vram_read_link, ← bytes_set!]
  unfold highM
  cases used
  · simp only [Bool.not_false, if_true]
    rcases Bool.eq_false_or_eq_true f.last_tileset with l | l <;> rw [l]
    · simp only [if_true]; unfold absFifo; simp only [l]
    · simp only [Bool.false_eq_true, if_false]; unfold absFifo; simp only [l]
  · rfl

theorem selM_link (p : Ppu.Ppu) (f : Fifo) (a : UInt16) (h : f.tile_data_addr = a) :
    absFifo (selM p f a) = PpuFifoA.sel_data (core p) (absFifo f) := by
  subst h; exact sel_data_link p f

theorem glitchM_addr (p : Ppu.Ppu) (f : Fifo) (i : Nat) :
    (glitchM p f i).tile_data_addr = f.tile_data_addr := by
  unfold glitchM; cases f.tile_sel_glitch <;> rfl

theorem lowM_addr (p : Ppu.Ppu) (f : Fifo) (used : Bool) :
    (lowM p f used).tile_data_addr = f.tile_data_addr := by
  unfold lowM; cases used <;> rfl

theorem highM_addr (p : Ppu.Ppu) (f : Fifo) (used : Bool) :
    (highM p f used).tile_data_addr = f.tile_data_addr := by
  unfold highM
  cases used
  · simp only [Bool.not_false, if_true]
    rcases Bool.eq_false_or_eq_true f.last_tileset with l | l <;> rw [l] <;> rfl
  · rfl

/-- What `low_t2` does after it has set the next state. -/
def lowBody (p : Ppu.Ppu) (f : Fifo) : Fifo :=
  if f.cgb_wx_glitch then { f with cur_data := f.cur_data.set! 0 (f.cur_data.get! 1) }
  else
    let used : Bool := f.tile_sel_glitch && (Fetch.tile_sel_glitch_data p f).2
    let g := glitchM p f 0
    selM p (lowM p g used) g.tile_data_addr

theorem low_t2_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Fetch.low_t2 p f) = PpuFifoA.low_t2 (core p) (absFifo f) := by
  have w : PpuFifoA.low_t2 (core p) (absFifo f) =
      (let g := ({ f with fetcher_state := 4 } : Fifo)
       match g.cgb_wx_glitch with
       | true => { absFifo g with
           cur_data := (PortLink.bytes g.cur_data).set 0
             (PpuPalette.at (PortLink.bytes g.cur_data) 1) }
       | false => PpuFifoA.low_read (core p) (absFifo g)) := rfl
  have m : Fetch.low_t2 p f = lowBody p { f with fetcher_state := 4 } := rfl
  rw [w, m]
  generalize ({ f with fetcher_state := 4 } : Fifo) = g
  dsimp only
  rw [at_bytes, ← bytes_set!]
  unfold lowBody
  rcases Bool.eq_false_or_eq_true g.cgb_wx_glitch with c | c
  · rw [if_pos c]
    simp only [c]
    unfold absFifo
    simp only [c]
  rw [if_neg (by rw [c]; exact Bool.false_ne_true)]
  simp only [c]
  have r : PpuFifoA.low_read (core p) (absFifo g) = PpuFifoA.sel_data (core p)
      (PpuFifoA.low_byte (core p) (PpuFifoA.glitch_byte (absFifo g) 0)
        (g.tile_sel_glitch && PpuFifoA.tile_sel_glitch_use (absFifo g))) := rfl
  rw [r, ← (tile_sel_glitch_data_link p g).2, ← glitchM_link p g 0, ← lowM_link]
  exact selM_link p _ _ (lowM_addr p _ _)

/-- What `push` does after it has set the state. -/
def pushBody (p : Ppu.Ppu) (f : Fifo) : Fifo :=
  if f.bg_size > 0 then f
  else
    let glitch : Bool := f.wy_triggered && (f.lcdc &&& 0x20) == 0 && !p.cgb
      && !f.disable_window_pixel_insertion_glitch
    let logical0 := f.position_in_line + 7
    let logical : UInt8 := if logical0 > 167 then 0 else logical0
    if glitch && f.wx == logical then Pixel.insert_blank_bg p f
    else
      let a := f.cur_attr
      let f := Pixel.push_bg_row p f (f.cur_data.get! 0) (f.cur_data.get! 1) (a &&& 7)
        ((a &&& 0x80) != 0) ((a &&& 0x20) != 0)
      { f with fetcher_state := Fetch.GET_TILE_T1 }

theorem push_model (p : Ppu.Ppu) (f : Fifo) :
    Fetch.push p f = pushBody p { f with fetcher_state := Fetch.PUSH } := by
  unfold Fetch.push pushBody
  exact rfl

theorem absFifo_state (x : Fifo) (s : UInt8) :
    absFifo { x with fetcher_state := s } = { absFifo x with fetcher_state := s.toNat } := rfl

theorem pushBody_link (p : Ppu.Ppu) (g : Fifo) :
    absFifo (pushBody p g) = PpuFifoA.push_at (core p) (absFifo g) := by
  have e : PpuFifoA.push_at (core p) (absFifo g) =
      match Nat.blt 0 g.bg_size.toNat with
      | true => absFifo g
      | false => match PpuFifoA.blank_due (core p) (absFifo g) with
        | true => PpuFifoA.insert_blank_bg (absFifo g)
        | false => PpuFifoA.push_row (absFifo g) := rfl
  have h : Nat.blt 0 g.bg_size.toNat = decide (g.bg_size > 0) := by
    rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, gt_iff_lt, UInt8.lt_iff_toNat_lt]; rfl
  rw [e, h]
  unfold pushBody
  by_cases c : g.bg_size > 0
  · rw [if_pos c, decide_eq_true c]
  rw [if_neg c, decide_eq_false c]
  dsimp only
  have due : PpuFifoA.blank_due (core p) (absFifo g) =
      (g.wy_triggered && (g.lcdc &&& 0x20) == 0 && !p.cgb
        && !g.disable_window_pixel_insertion_glitch
        && g.wx == (if g.position_in_line + 7 > 167 then 0 else g.position_in_line + 7)) := by
    have e : PpuFifoA.blank_due (core p) (absFifo g) =
        (let l := (g.position_in_line.toNat + 7) % 256
         g.wy_triggered && Nat.beq (Nat.land g.lcdc.toNat 32) 0 && !p.cgb
          && !g.disable_window_pixel_insertion_glitch
          && Nat.beq g.wx.toNat (match Nat.blt 167 l with | true => 0 | false => l)) := rfl
    have a : Nat.beq (Nat.land g.lcdc.toNat 32) 0 = ((g.lcdc &&& 0x20) == 0) :=
      (u8_clear g.lcdc 0x20).symm
    have l : (g.position_in_line.toNat + 7) % 256 = (g.position_in_line + 7).toNat :=
      (u8_add g.position_in_line 7).symm
    have m : (match Nat.blt 167 (g.position_in_line + 7).toNat with
          | true => 0 | false => (g.position_in_line + 7).toNat) =
        (if g.position_in_line + 7 > 167 then (0 : UInt8) else g.position_in_line + 7).toNat := by
      have b : Nat.blt 167 (g.position_in_line + 7).toNat =
          decide (g.position_in_line + 7 > 167) := by
        rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_iff, gt_iff_lt, UInt8.lt_iff_toNat_lt]; rfl
      rw [b]
      by_cases d : g.position_in_line + 7 > 167
      · rw [if_pos d, decide_eq_true d]; rfl
      · rw [if_neg d, decide_eq_false d]
    rw [e, a]
    dsimp only
    rw [l, m, ← u8_beq]
  rw [due]
  rcases Bool.eq_false_or_eq_true (g.wy_triggered && (g.lcdc &&& 0x20) == 0 && !p.cgb
        && !g.disable_window_pixel_insertion_glitch
        && g.wx == (if g.position_in_line + 7 > 167 then 0 else g.position_in_line + 7))
    with d | d <;> rw [d]
  · exact insert_blank_bg_link p g
  simp only [Bool.false_eq_true, if_false]
  have row : PpuFifoA.push_row (absFifo g) =
      { PpuFifoA.push_bg_row (absFifo g) (PpuPalette.at (PortLink.bytes g.cur_data) 0)
          (PpuPalette.at (PortLink.bytes g.cur_data) 1) (Nat.land g.cur_attr.toNat 7)
          (PpuFifoA.set_in g.cur_attr.toNat 128) (PpuFifoA.set_in g.cur_attr.toNat 32) with
        fetcher_state := 0 } := rfl
  have a : Nat.land g.cur_attr.toNat 7 = (g.cur_attr &&& 7).toNat := (u8_and g.cur_attr 7).symm
  have b : PpuFifoA.set_in g.cur_attr.toNat 128 = ((g.cur_attr &&& 0x80) != 0) :=
    (u8_set g.cur_attr 0x80).symm
  have c' : PpuFifoA.set_in g.cur_attr.toNat 32 = ((g.cur_attr &&& 0x20) != 0) :=
    (u8_set g.cur_attr 0x20).symm
  rw [row, at_bytes, at_bytes, a, b, c', ← push_bg_row_link p g, absFifo_state]
  rfl

theorem push_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Fetch.push p f) = PpuFifoA.push (core p) (absFifo f) := by
  have w : PpuFifoA.push (core p) (absFifo f) =
      PpuFifoA.push_at (core p) { absFifo f with fetcher_state := 6 } := rfl
  have s : absFifo { f with fetcher_state := Fetch.PUSH } =
      { absFifo f with fetcher_state := 6 } := absFifo_state f Fetch.PUSH
  rw [w, ← s, push_model]
  exact pushBody_link p _

theorem next_window_tile_link (f : Fifo) :
    absFifo (if f.wx_triggered then
        { f with window_tile_x := (f.window_tile_x + 1) &&& 0x1F } else f) =
      PpuFifoA.next_window_tile (absFifo f) := by
  have e : PpuFifoA.next_window_tile (absFifo f) =
      match f.wx_triggered with
      | true => { absFifo f with
          window_tile_x := Nat.land ((f.window_tile_x.toNat + 1) % 256) 31 }
      | false => absFifo f := rfl
  have a : Nat.land ((f.window_tile_x.toNat + 1) % 256) 31 =
      ((f.window_tile_x + 1) &&& 0x1F).toNat := by rw [u8_and, u8_add]; rfl
  rw [e, a]
  rcases Bool.eq_false_or_eq_true f.wx_triggered with c | c <;> rw [c] <;>
    simp only [absFifo, c, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false] <;> rfl

def highBody (p : Ppu.Ppu) (f : Fifo) : Fifo :=
  let used : Bool := f.tile_sel_glitch && (Fetch.tile_sel_glitch_data p f).2
  let g := glitchM p f 1
  let h := selM p (highM p g used) g.tile_data_addr
  Fetch.push p (if h.wx_triggered then
    { h with window_tile_x := (h.window_tile_x + 1) &&& 0x1F } else h)

theorem high_t2_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Fetch.high_t2 p f) = PpuFifoA.high_t2 (core p) (absFifo f) := by
  have w : PpuFifoA.high_t2 (core p) (absFifo f) =
      match f.cgb_wx_glitch with
      | true => PpuFifoA.next_window_tile (absFifo { f with
          cur_data := f.cur_data.set! 1 (f.cur_data.get! 0), fetcher_state := 6 })
      | false => PpuFifoA.push (core p) (PpuFifoA.high_read (core p) (absFifo f)) := by
    have e : PpuFifoA.high_t2 (core p) (absFifo f) =
        match f.cgb_wx_glitch with
        | true => PpuFifoA.next_window_tile { absFifo f with
            cur_data := (PortLink.bytes f.cur_data).set 1
              (PpuPalette.at (PortLink.bytes f.cur_data) 0), fetcher_state := 6 }
        | false => PpuFifoA.push (core p) (PpuFifoA.high_read (core p) (absFifo f)) := rfl
    rw [e, at_bytes, ← bytes_set!]
    rfl
  rcases Bool.eq_false_or_eq_true f.cgb_wx_glitch with c | c
  · have m : Fetch.high_t2 p f =
        (let g : Fifo := { f with cur_data := f.cur_data.set! 1 (f.cur_data.get! 0),
                                   fetcher_state := 6 }
         if g.wx_triggered then { g with window_tile_x := (g.window_tile_x + 1) &&& 0x1F }
         else g) := by
      unfold Fetch.high_t2
      rw [if_pos c]
      rfl
    rw [w, m, c]
    exact next_window_tile_link _
  have m : Fetch.high_t2 p f = highBody p f := by
    unfold Fetch.high_t2
    rw [if_neg (by rw [c]; exact Bool.false_ne_true)]
    rfl
  rw [w, m, c]
  dsimp only
  have r : PpuFifoA.high_read (core p) (absFifo f) = PpuFifoA.next_window_tile
      (PpuFifoA.sel_data (core p)
        (PpuFifoA.high_byte (core p) (PpuFifoA.glitch_byte (absFifo f) 1)
          (f.tile_sel_glitch && PpuFifoA.tile_sel_glitch_use (absFifo f)))) := rfl
  rw [r, ← (tile_sel_glitch_data_link p f).2, ← glitchM_link p f 1, ← highM_link,
    ← selM_link p _ _ (highM_addr p _ _), ← next_window_tile_link]
  exact push_link p _

theorem advance_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Fetch.advance p f) = PpuFifoA.advance (core p) (absFifo f) := by
  have e : PpuFifoA.advance (core p) (absFifo f) =
      match Nat.beq f.fetcher_state.toNat 0 with
      | true => PpuFifoA.get_tile_t1 (core p) (absFifo f)
      | false => match Nat.beq f.fetcher_state.toNat 1 with
        | true => PpuFifoA.get_tile_t2 (core p) (absFifo f)
        | false => match Nat.beq f.fetcher_state.toNat 2 with
          | true => PpuFifoA.data_t1 (core p) (absFifo f) false
          | false => match Nat.beq f.fetcher_state.toNat 3 with
            | true => PpuFifoA.low_t2 (core p) (absFifo f)
            | false => match Nat.beq f.fetcher_state.toNat 4 with
              | true => PpuFifoA.data_t1 (core p) (absFifo f) true
              | false => match Nat.beq f.fetcher_state.toNat 5 with
                | true => PpuFifoA.high_t2 (core p) (absFifo f)
                | false => PpuFifoA.push (core p) (absFifo f) := rfl
  rw [e]
  unfold Fetch.advance
  generalize f.fetcher_state.toNat = s
  match s with
  | 0 => exact get_tile_t1_link p f
  | 1 => exact get_tile_t2_link p f
  | 2 => exact data_t1_link p f false
  | 3 => exact low_t2_link p f
  | 4 => exact data_t1_link p f true
  | 5 => exact high_t2_link p f
  | n + 6 => exact push_link p f

theorem object_line_address_link (p : Ppu.Ppu) (f : Fifo) (y tile flags : UInt8) :
    (Fetch.object_line_address p f y tile flags).toNat =
      PpuFifoA.object_line_address (core p) (absFifo f) y.toNat tile.toNat flags.toNat := by
  have e : PpuFifoA.object_line_address (core p) (absFifo f) y.toNat tile.toNat flags.toNat =
      (let t := match PpuFifoA.set_in f.lcdc.toNat 4 with
          | true => Nat.land tile.toNat 254
          | false => tile.toNat
       let row := Nat.land ((f.line.toNat + 256 - y.toNat) % 256)
          (match PpuFifoA.set_in f.lcdc.toNat 4 with | true => 15 | false => 7)
       let row := match PpuFifoA.set_in flags.toNat 64 with
          | true => Nat.xor row
              (match PpuFifoA.set_in f.lcdc.toNat 4 with | true => 15 | false => 7)
          | false => row
       let addr := t * 16 + row * 2
       match p.cgb && !p.cgb_dmg && PpuFifoA.set_in flags.toNat 8 with
       | true => addr + 8192
       | false => addr) := rfl
  have a : ((f.lcdc &&& 0x04) != 0) = PpuFifoA.set_in f.lcdc.toNat 4 := u8_set f.lcdc 0x04
  have b : ((flags &&& 0x40) != 0) = PpuFifoA.set_in flags.toNat 64 := u8_set flags 0x40
  have c : ((flags &&& 0x08) != 0) = PpuFifoA.set_in flags.toNat 8 := u8_set flags 0x08
  have s : (f.line - y).toNat = (f.line.toNat + 256 - y.toNat) % 256 := by
    have := y.toNat_lt
    rw [UInt8.toNat_sub]
    congr 1
    omega
  rw [e, ← a, ← b, ← c, ← s]
  unfold Fetch.object_line_address
  dsimp only
  generalize (f.lcdc &&& 0x04 != 0) = tall
  generalize (flags &&& 0x40 != 0) = yflip
  generalize (p.cgb && !p.cgb_dmg && (flags &&& 0x08) != 0) = bank
  generalize f.line - y = d
  have tk : (if tall = true then tile &&& 0xFE else tile).toNat =
      (match tall with | true => Nat.land tile.toNat 254 | false => tile.toNat) := by
    cases tall
    · rfl
    · exact u8_and tile 0xFE
  rw [← tk]
  clear tk
  have mk : (if tall = true then (15 : UInt8) else 7).toNat =
      (match tall with | true => 15 | false => 7) := by cases tall <;> rfl
  rw [← mk]
  have mb : (if tall = true then (15 : UInt8) else 7).toNat ≤ 15 := by cases tall <;> decide
  clear mk
  generalize (if tall = true then (15 : UInt8) else 7) = mask at mb ⊢
  generalize (if tall = true then tile &&& 0xFE else tile) = t
  have r0 : (d &&& mask).toNat < 16 := by
    rw [UInt8.toNat_and]
    exact Nat.lt_succ_of_le (Nat.le_trans Nat.and_le_right mb)
  have rk : (if yflip = true then (d &&& mask) ^^^ mask else d &&& mask).toNat =
      (match yflip with
       | true => Nat.xor (Nat.land d.toNat mask.toNat) mask.toNat
       | false => Nat.land d.toNat mask.toNat) := by
    cases yflip
    · exact u8_and _ _
    · show ((d &&& mask) ^^^ mask).toNat = _
      rw [u8_xor, u8_and]
  have rb : (if yflip = true then (d &&& mask) ^^^ mask else d &&& mask).toNat < 16 := by
    cases yflip
    · exact r0
    · show ((d &&& mask) ^^^ mask).toNat < 16
      rw [UInt8.toNat_xor]
      exact Nat.xor_lt_two_pow (n := 4) r0 (by omega)
  rw [← rk]
  generalize (if yflip = true then (d &&& mask) ^^^ mask else d &&& mask) = row at rb ⊢
  have := t.toNat_lt
  have v : (t.toUInt16 * 16 + row.toUInt16 * 2).toNat = t.toNat * 16 + row.toNat * 2 := by
    have s16 : (16 : UInt16).toNat = 16 := rfl
    have s2 : (2 : UInt16).toNat = 2 := rfl
    rw [UInt16.toNat_add, UInt16.toNat_mul, UInt16.toNat_mul, UInt8.toNat_toUInt16,
      UInt8.toNat_toUInt16, s16, s2, Nat.mod_eq_of_lt (a := t.toNat * 16) (by omega),
      Nat.mod_eq_of_lt (a := row.toNat * 2) (by omega), Nat.mod_eq_of_lt (by omega)]
  cases bank
  · exact v
  · show (t.toUInt16 * 16 + row.toUInt16 * 2 + 0x2000).toNat = _
    have s : (0x2000 : UInt16).toNat = 8192 := rfl
    rw [UInt16.toNat_add, v, s, Nat.mod_eq_of_lt (by omega)]

/-! ## `queue.rt` -/

theorem u64_add (a b : UInt64) : (a + b).toNat = (a.toNat + b.toNat) % 18446744073709551616 :=
  UInt64.toNat_add a b

theorem satSub_toNat (a b : UInt64) : (satSub a b).toNat = a.toNat - b.toNat := by
  unfold satSub
  by_cases h : a ≥ b
  · rw [if_pos h, UInt64.toNat_sub_of_le a b h]
  · rw [if_neg h]
    have : a.toNat < b.toNat := by
      rw [ge_iff_le, UInt64.le_iff_toNat_le] at h; omega
    show 0 = _
    omega

theorem lcd_on_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Queue.lcd_on p f) = PpuFifoA.lcd_on (absFifo f) := rfl

def lcdEdgeM (p : Ppu.Ppu) (f : Fifo) (v : UInt8) : Fifo :=
  if (v &&& 0x80) != 0 && (f.lcdc &&& 0x80) == 0 then Queue.lcd_on p f
  else if (v &&& 0x80) == 0 && (f.lcdc &&& 0x80) != 0 then
    { f with m3 := false, wy_triggered := false, synced := false }
  else f

def winCancelM (p : Ppu.Ppu) (old v : UInt8) (f : Fifo) : Fifo :=
  if !p.cgb && (v &&& 0x20) == 0 && (old &&& 0x20) != 0 && !f.m3 then
    { f with wx_triggered := false }
  else f

def winStartM (p : Ppu.Ppu) (old v : UInt8) (f : Fifo) : Fifo :=
  if !p.cgb && (v &&& 0x20) != 0 && (old &&& 0x20) == 0 && f.win_pending != 0
      && !f.wx_triggered then
    { f with wx_triggered := true, window_tile_x := 1, window_y := f.window_y + 1 }
  else f

def objAbortM (p : Ppu.Ppu) (old v : UInt8) (f : Fifo) : Fifo :=
  if !p.cgb && (old &&& 0x02) != 0 && (v &&& 0x02) == 0 && f.during_object_fetch then
    { f with object_fetch_aborted := true }
  else f

theorem set_lcdc_model (p : Ppu.Ppu) (f : Fifo) (v : UInt8) :
    Queue.set_lcdc p f v =
      { objAbortM p f.lcdc v (winStartM p f.lcdc v (winCancelM p f.lcdc v (lcdEdgeM p f v))) with
        lcdc := v, wy_check_pending := true } := by
  unfold Queue.set_lcdc objAbortM winStartM winCancelM lcdEdgeM
  exact rfl

theorem lcd_edge_link (p : Ppu.Ppu) (f : Fifo) (v : UInt8) :
    absFifo (lcdEdgeM p f v) = PpuFifoA.lcd_edge (absFifo f) v.toNat := by
  have e : PpuFifoA.lcd_edge (absFifo f) v.toNat =
      match PpuFifoA.set_in v.toNat 128 && Nat.beq (Nat.land f.lcdc.toNat 128) 0 with
      | true => PpuFifoA.lcd_on (absFifo f)
      | false => match Nat.beq (Nat.land v.toNat 128) 0 && PpuFifoA.set_in f.lcdc.toNat 128 with
        | true => { absFifo f with m3 := false, wy_triggered := false, synced := false }
        | false => absFifo f := rfl
  have a : PpuFifoA.set_in v.toNat 128 = ((v &&& 0x80) != 0) := (u8_set v 0x80).symm
  have b : Nat.beq (Nat.land f.lcdc.toNat 128) 0 = ((f.lcdc &&& 0x80) == 0) :=
    (u8_clear f.lcdc 0x80).symm
  have c : Nat.beq (Nat.land v.toNat 128) 0 = ((v &&& 0x80) == 0) := (u8_clear v 0x80).symm
  have d : PpuFifoA.set_in f.lcdc.toNat 128 = ((f.lcdc &&& 0x80) != 0) := (u8_set f.lcdc 0x80).symm
  rw [e, a, b, c, d, ← lcd_on_link p]
  unfold lcdEdgeM
  rcases Bool.eq_false_or_eq_true ((v &&& 0x80) != 0 && (f.lcdc &&& 0x80) == 0) with x | x
  · rw [if_pos x, x]
  rw [if_neg (by rw [x]; exact Bool.false_ne_true), x]
  rcases Bool.eq_false_or_eq_true ((v &&& 0x80) == 0 && (f.lcdc &&& 0x80) != 0) with y | y
  · rw [if_pos y, y]; rfl
  rw [if_neg (by rw [y]; exact Bool.false_ne_true), y]

theorem ite_abs (b : Bool) (x y : Fifo) :
    absFifo (if b = true then x else y) =
      (match b with | true => absFifo x | false => absFifo y) := by
  cases b <;> rfl

theorem win_cancel_link (p : Ppu.Ppu) (old v : UInt8) (f : Fifo) :
    absFifo (winCancelM p old v f) =
      PpuFifoA.win_cancel (core p) old.toNat v.toNat (absFifo f) := by
  have e : PpuFifoA.win_cancel (core p) old.toNat v.toNat (absFifo f) =
      match !p.cgb && Nat.beq (Nat.land v.toNat 32) 0 && PpuFifoA.set_in old.toNat 32 && !f.m3 with
      | true => { absFifo f with wx_triggered := false }
      | false => absFifo f := rfl
  have a : Nat.beq (Nat.land v.toNat 32) 0 = ((v &&& 0x20) == 0) := (u8_clear v 0x20).symm
  have b : PpuFifoA.set_in old.toNat 32 = ((old &&& 0x20) != 0) := (u8_set old 0x20).symm
  rw [e, a, b]
  unfold winCancelM
  rw [ite_abs]
  rfl

theorem win_start_link (p : Ppu.Ppu) (old v : UInt8) (f : Fifo) :
    absFifo (winStartM p old v f) =
      PpuFifoA.win_start (core p) old.toNat v.toNat (absFifo f) := by
  have e : PpuFifoA.win_start (core p) old.toNat v.toNat (absFifo f) =
      match !p.cgb && PpuFifoA.set_in v.toNat 32 && Nat.beq (Nat.land old.toNat 32) 0
          && !Nat.beq f.win_pending.toNat 0 && !f.wx_triggered with
      | true => { absFifo f with wx_triggered := true, window_tile_x := 1,
                                  window_y := (f.window_y.toNat + 1) % 256 }
      | false => absFifo f := rfl
  have a : PpuFifoA.set_in v.toNat 32 = ((v &&& 0x20) != 0) := (u8_set v 0x20).symm
  have b : Nat.beq (Nat.land old.toNat 32) 0 = ((old &&& 0x20) == 0) := (u8_clear old 0x20).symm
  have c : (!Nat.beq f.win_pending.toNat 0) = (f.win_pending != 0) :=
    (u8_bne f.win_pending 0).symm
  have d : (f.window_y.toNat + 1) % 256 = (f.window_y + 1).toNat := (u8_add f.window_y 1).symm
  rw [e, a, b, c, d]
  unfold winStartM
  rw [ite_abs]
  rfl

theorem obj_abort_link (p : Ppu.Ppu) (old v : UInt8) (f : Fifo) :
    absFifo (objAbortM p old v f) =
      PpuFifoA.obj_abort (core p) old.toNat v.toNat (absFifo f) := by
  have e : PpuFifoA.obj_abort (core p) old.toNat v.toNat (absFifo f) =
      match !p.cgb && PpuFifoA.set_in old.toNat 2 && Nat.beq (Nat.land v.toNat 2) 0
          && f.during_object_fetch with
      | true => { absFifo f with object_fetch_aborted := true }
      | false => absFifo f := rfl
  have a : PpuFifoA.set_in old.toNat 2 = ((old &&& 0x02) != 0) := (u8_set old 0x02).symm
  have b : Nat.beq (Nat.land v.toNat 2) 0 = ((v &&& 0x02) == 0) := (u8_clear v 0x02).symm
  rw [e, a, b]
  unfold objAbortM
  rw [ite_abs]
  rfl

theorem set_lcdc_link (p : Ppu.Ppu) (f : Fifo) (v : UInt8) :
    absFifo (Queue.set_lcdc p f v) = PpuFifoA.set_lcdc (core p) (absFifo f) v.toNat := by
  have e : PpuFifoA.set_lcdc (core p) (absFifo f) v.toNat =
      { PpuFifoA.obj_abort (core p) f.lcdc.toNat v.toNat
          (PpuFifoA.win_start (core p) f.lcdc.toNat v.toNat
            (PpuFifoA.win_cancel (core p) f.lcdc.toNat v.toNat
              (PpuFifoA.lcd_edge (absFifo f) v.toNat))) with
        lcdc := v.toNat, wy_check_pending := true } := rfl
  rw [e, set_lcdc_model, ← lcd_edge_link p, ← win_cancel_link, ← win_start_link,
    ← obj_abort_link]
  rfl

theorem dmg1_value_link (f : Fifo) (v : UInt8) :
    (let o0 : UInt8 := (f.lcdc &&& 0xA3) ||| (v &&& 0x5C)
     let o1 : UInt8 :=
       if (v &&& 0x02) == 0 && (f.position_in_line == 0 || f.during_object_fetch) then
         o0 &&& ~~~0x02
       else o0
     let o2 : UInt8 :=
       if (v &&& 0x01) == 0 && f.position_in_line == 0 then o1 &&& ~~~0x01 else o1
     o2 ||| (v &&& 0x01)).toNat = PpuFifoA.dmg1_value (absFifo f) v.toNat := by
  have e : PpuFifoA.dmg1_value (absFifo f) v.toNat =
      (let o0 := Nat.lor (Nat.land f.lcdc.toNat 163) (Nat.land v.toNat 92)
       let o1 := match Nat.beq (Nat.land v.toNat 2) 0
            && (Nat.beq f.position_in_line.toNat 0 || f.during_object_fetch) with
          | true => Nat.land o0 253
          | false => o0
       let o2 := match Nat.beq (Nat.land v.toNat 1) 0 && Nat.beq f.position_in_line.toNat 0 with
          | true => Nat.land o1 254
          | false => o1
       Nat.lor o2 (Nat.land v.toNat 1)) := rfl
  have a : Nat.beq (Nat.land v.toNat 2) 0 = ((v &&& 0x02) == 0) := (u8_clear v 0x02).symm
  have b : Nat.beq (Nat.land v.toNat 1) 0 = ((v &&& 0x01) == 0) := (u8_clear v 0x01).symm
  have c : Nat.beq f.position_in_line.toNat 0 = (f.position_in_line == 0) :=
    (u8_beq f.position_in_line 0).symm
  have x : (f.lcdc &&& 0xA3 ||| v &&& 0x5C).toNat =
      Nat.lor (Nat.land f.lcdc.toNat 163) (Nat.land v.toNat 92) := by
    rw [u8_or, u8_and, u8_and]; rfl
  have m2 : ∀ o : UInt8, (o &&& ~~~0x02).toNat = Nat.land o.toNat 253 := fun o => u8_and o _
  have m1 : ∀ o : UInt8, (o &&& ~~~0x01).toNat = Nat.land o.toNat 254 := fun o => u8_and o _
  have y : (v &&& 0x01).toNat = Nat.land v.toNat 1 := u8_and v 1
  rw [e, a, b, c, ← x, ← y]
  dsimp only
  generalize (f.lcdc &&& 0xA3 ||| v &&& 0x5C) = o0
  cases (v &&& 0x02) == 0 && (f.position_in_line == 0 || f.during_object_fetch) <;>
    cases (v &&& 0x01) == 0 && f.position_in_line == 0 <;>
    simp only [Bool.false_eq_true, if_true, if_false, u8_or, m1, m2]

def dmg1M (f : Fifo) (v : UInt8) : UInt8 :=
  let o0 : UInt8 := (f.lcdc &&& 0xA3) ||| (v &&& 0x5C)
  let o1 : UInt8 :=
    if (v &&& 0x02) == 0 && (f.position_in_line == 0 || f.during_object_fetch) then
      o0 &&& ~~~0x02
    else o0
  let o2 : UInt8 :=
    if (v &&& 0x01) == 0 && f.position_in_line == 0 then o1 &&& ~~~0x01 else o1
  o2 ||| (v &&& 0x01)

def dmg2M (v : UInt8) (f : Fifo) : Fifo :=
  if (f.lcdc_conflict_old &&& 0x20) != 0 && (v &&& 0x20) == 0 && f.window_is_being_fetched then
    { f with disable_window_pixel_insertion_glitch := true }
  else f

def lcdcCgbM (p : Ppu.Ppu) (f : Fifo) (kind v : UInt8) : Fifo :=
  let old := f.lcdc
  if kind == 15 then Queue.set_lcdc p f ((v &&& ~~~0x04) ||| (old &&& 0x04))
  else if kind == 21 then Queue.set_lcdc p f ((old &&& ~~~0x04) ||| (v &&& 0x04))
  else if kind == 16 then { f with tile_sel_glitch := false }
  else if kind == 19 then
    if ((v ^^^ old) &&& 0x10) != 0 then { f with tile_sel_glitch := true } else f
  else if kind == 17 then
    Queue.set_lcdc p { f with tile_sel_glitch := ((v ^^^ old) &&& 0x10) != 0 }
      ((v &&& ~~~0x81) ||| (old &&& 0x81))
  else Queue.set_lcdc p { f with tile_sel_glitch := false } v

theorem apply_lcdc_model (p : Ppu.Ppu) (f : Fifo) (kind v : UInt8) :
    Queue.apply_lcdc_kind p f kind v =
      if kind == 11 then
        Queue.set_lcdc p { f with lcdc_conflict_old := f.lcdc } (dmg1M f v)
      else if kind == 12 then dmg2M v (Queue.set_lcdc p f v)
      else lcdcCgbM p f kind v := by
  unfold Queue.apply_lcdc_kind dmg1M dmg2M lcdcCgbM
  exact rfl

theorem tsg_bit (v old : UInt8) :
    (!Nat.beq (Nat.land (Nat.xor v.toNat old.toNat) 16) 0) = (((v ^^^ old) &&& 0x10) != 0) := by
  have z : (0 : UInt8).toNat = 0 := rfl
  have s : (0x10 : UInt8).toNat = 16 := rfl
  rw [u8_bne, u8_and, u8_xor, z, s]

theorem lcdc_cgb_link (p : Ppu.Ppu) (f : Fifo) (kind v : UInt8) :
    absFifo (lcdcCgbM p f kind v) =
      PpuFifoA.lcdc_cgb (core p) (absFifo f) kind.toNat v.toNat := by
  have e : PpuFifoA.lcdc_cgb (core p) (absFifo f) kind.toNat v.toNat =
      match Nat.beq kind.toNat 15 with
      | true => PpuFifoA.set_lcdc (core p) (absFifo f)
          (Nat.lor (Nat.land v.toNat 251) (Nat.land f.lcdc.toNat 4))
      | false => match Nat.beq kind.toNat 21 with
        | true => PpuFifoA.set_lcdc (core p) (absFifo f)
            (Nat.lor (Nat.land f.lcdc.toNat 251) (Nat.land v.toNat 4))
        | false => match Nat.beq kind.toNat 16 with
          | true => absFifo { f with tile_sel_glitch := false }
          | false => match Nat.beq kind.toNat 19 with
            | true => (match !Nat.beq (Nat.land (Nat.xor v.toNat f.lcdc.toNat) 16) 0 with
              | true => absFifo { f with tile_sel_glitch := true }
              | false => absFifo f)
            | false => match Nat.beq kind.toNat 17 with
              | true => PpuFifoA.set_lcdc (core p)
                  (absFifo { f with tile_sel_glitch := (!Nat.beq (Nat.land (Nat.xor v.toNat f.lcdc.toNat) 16) 0) })
                  (Nat.lor (Nat.land v.toNat 126) (Nat.land f.lcdc.toNat 129))
              | false => PpuFifoA.set_lcdc (core p)
                  (absFifo { f with tile_sel_glitch := false }) v.toNat := rfl
  have k : ∀ n : UInt8, Nat.beq kind.toNat n.toNat = (kind == n) := fun n => (u8_beq kind n).symm
  have k15 : Nat.beq kind.toNat 15 = (kind == 15) := k 15
  have k21 : Nat.beq kind.toNat 21 = (kind == 21) := k 21
  have k16 : Nat.beq kind.toNat 16 = (kind == 16) := k 16
  have k19 : Nat.beq kind.toNat 19 = (kind == 19) := k 19
  have k17 : Nat.beq kind.toNat 17 = (kind == 17) := k 17
  have a : Nat.lor (Nat.land v.toNat 251) (Nat.land f.lcdc.toNat 4) =
      ((v &&& ~~~0x04) ||| (f.lcdc &&& 0x04)).toNat := by rw [u8_or, u8_and, u8_and]; rfl
  have b : Nat.lor (Nat.land f.lcdc.toNat 251) (Nat.land v.toNat 4) =
      ((f.lcdc &&& ~~~0x04) ||| (v &&& 0x04)).toNat := by rw [u8_or, u8_and, u8_and]; rfl
  have c : Nat.lor (Nat.land v.toNat 126) (Nat.land f.lcdc.toNat 129) =
      ((v &&& ~~~0x81) ||| (f.lcdc &&& 0x81)).toNat := by rw [u8_or, u8_and, u8_and]; rfl
  rw [e, k15, k21, k16, k19, k17, a, b, c, tsg_bit,
    ← set_lcdc_link, ← set_lcdc_link, ← set_lcdc_link, ← set_lcdc_link]
  unfold lcdcCgbM
  dsimp only
  rcases Bool.eq_false_or_eq_true (kind == 15) with x | x
  · rw [if_pos x, x]
  rw [if_neg (by rw [x]; exact Bool.false_ne_true), x]
  rcases Bool.eq_false_or_eq_true (kind == 21) with y | y
  · rw [if_pos y, y]
  rw [if_neg (by rw [y]; exact Bool.false_ne_true), y]
  rcases Bool.eq_false_or_eq_true (kind == 16) with z | z
  · rw [if_pos z, z]
  rw [if_neg (by rw [z]; exact Bool.false_ne_true), z]
  rcases Bool.eq_false_or_eq_true (kind == 19) with w | w
  · rw [if_pos w, w]
    dsimp only
    rw [ite_abs]
  rw [if_neg (by rw [w]; exact Bool.false_ne_true), w]
  rcases Bool.eq_false_or_eq_true (kind == 17) with u | u
  · rw [if_pos u, u]
  rw [if_neg (by rw [u]; exact Bool.false_ne_true), u]

theorem dmg2_link (v : UInt8) (f : Fifo) :
    absFifo (dmg2M v f) = PpuFifoA.dmg2_glitch (absFifo f) v.toNat := by
  have e : PpuFifoA.dmg2_glitch (absFifo f) v.toNat =
      match PpuFifoA.set_in f.lcdc_conflict_old.toNat 32 && Nat.beq (Nat.land v.toNat 32) 0
          && f.window_is_being_fetched with
      | true => { absFifo f with disable_window_pixel_insertion_glitch := true }
      | false => absFifo f := rfl
  have a : PpuFifoA.set_in f.lcdc_conflict_old.toNat 32 = ((f.lcdc_conflict_old &&& 0x20) != 0) :=
    (u8_set f.lcdc_conflict_old 0x20).symm
  have b : Nat.beq (Nat.land v.toNat 32) 0 = ((v &&& 0x20) == 0) := (u8_clear v 0x20).symm
  rw [e, a, b]
  unfold dmg2M
  rw [ite_abs]
  rfl

theorem apply_lcdc_kind_link (p : Ppu.Ppu) (f : Fifo) (kind v : UInt8) :
    absFifo (Queue.apply_lcdc_kind p f kind v) =
      PpuFifoA.apply_lcdc_kind (core p) (absFifo f) kind.toNat v.toNat := by
  have e : PpuFifoA.apply_lcdc_kind (core p) (absFifo f) kind.toNat v.toNat =
      match Nat.beq kind.toNat 11 with
      | true => PpuFifoA.set_lcdc (core p)
          (absFifo { f with lcdc_conflict_old := f.lcdc }) (PpuFifoA.dmg1_value (absFifo f) v.toNat)
      | false => match Nat.beq kind.toNat 12 with
        | true => PpuFifoA.dmg2_glitch (PpuFifoA.set_lcdc (core p) (absFifo f) v.toNat) v.toNat
        | false => PpuFifoA.lcdc_cgb (core p) (absFifo f) kind.toNat v.toNat := rfl
  have k11 : Nat.beq kind.toNat 11 = (kind == 11) := (u8_beq kind 11).symm
  have k12 : Nat.beq kind.toNat 12 = (kind == 12) := (u8_beq kind 12).symm
  have d : PpuFifoA.dmg1_value (absFifo f) v.toNat = (dmg1M f v).toNat :=
    (dmg1_value_link f v).symm
  rw [e, k11, k12, d, ← set_lcdc_link, ← set_lcdc_link, ← dmg2_link, ← lcdc_cgb_link,
    apply_lcdc_model]
  rcases Bool.eq_false_or_eq_true (kind == 11) with x | x
  · rw [if_pos x, x]
  rw [if_neg (by rw [x]; exact Bool.false_ne_true), x]
  rcases Bool.eq_false_or_eq_true (kind == 12) with y | y
  · rw [if_pos y, y]
  rw [if_neg (by rw [y]; exact Bool.false_ne_true), y]

theorem apply_link (p : Ppu.Ppu) (f : Fifo) (kind v : UInt8) :
    absFifo (Queue.«apply» p f kind v) =
      PpuFifoA.apply (core p) (absFifo f) kind.toNat v.toNat := by
  have e : PpuFifoA.apply (core p) (absFifo f) kind.toNat v.toNat =
      match Nat.beq kind.toNat 0 with
      | true => PpuFifoA.set_lcdc (core p) (absFifo f) v.toNat
      | false => match Nat.beq kind.toNat 1 with
      | true => absFifo { f with scx := v }
      | false => match Nat.beq kind.toNat 20 with
      | true => { absFifo f with scx := Nat.lor (Nat.land f.scx.toNat 7) (Nat.land v.toNat 248) }
      | false => match Nat.beq kind.toNat 2 with
      | true => absFifo { f with scy := v }
      | false => match Nat.beq kind.toNat 3 with
      | true => absFifo { f with bgp := v }
      | false => match Nat.beq kind.toNat 4 with
      | true => absFifo { f with obp0 := v }
      | false => match Nat.beq kind.toNat 5 with
      | true => absFifo { f with obp1 := v }
      | false => match Nat.beq kind.toNat 6 with
      | true => absFifo { f with wy := v, wy_check_pending := true }
      | false => match Nat.beq kind.toNat 7 with
      | true => PpuFifoA.update_wx_glitch (core p) (absFifo { f with wx := v })
      | false => match Nat.beq kind.toNat 13 with
      | true => absFifo { f with wx := v, wx_just_changed := true }
      | false => match Nat.beq kind.toNat 14 with
      | true => absFifo { f with wx_just_changed := false }
      | false => PpuFifoA.apply_lcdc_kind (core p) (absFifo f) kind.toNat v.toNat := rfl
  have k : ∀ n : UInt8, Nat.beq kind.toNat n.toNat = (kind == n) := fun n => (u8_beq kind n).symm
  have k0 : Nat.beq kind.toNat 0 = (kind == 0) := k 0
  have k1 : Nat.beq kind.toNat 1 = (kind == 1) := k 1
  have k20 : Nat.beq kind.toNat 20 = (kind == 20) := k 20
  have k2 : Nat.beq kind.toNat 2 = (kind == 2) := k 2
  have k3 : Nat.beq kind.toNat 3 = (kind == 3) := k 3
  have k4 : Nat.beq kind.toNat 4 = (kind == 4) := k 4
  have k5 : Nat.beq kind.toNat 5 = (kind == 5) := k 5
  have k6 : Nat.beq kind.toNat 6 = (kind == 6) := k 6
  have k7 : Nat.beq kind.toNat 7 = (kind == 7) := k 7
  have k13 : Nat.beq kind.toNat 13 = (kind == 13) := k 13
  have k14 : Nat.beq kind.toNat 14 = (kind == 14) := k 14
  have s : ({ absFifo f with scx := Nat.lor (Nat.land f.scx.toNat 7) (Nat.land v.toNat 248) } :
      PpuState.PpuFifo) = absFifo { f with scx := (f.scx &&& 7) ||| (v &&& 0xF8) } := by
    have x : Nat.lor (Nat.land f.scx.toNat 7) (Nat.land v.toNat 248) =
        ((f.scx &&& 7) ||| (v &&& 0xF8)).toNat := by rw [u8_or, u8_and, u8_and]; rfl
    rw [x]; rfl
  rw [e, k0, k1, k20, k2, k3, k4, k5, k6, k7, k13, k14, s, ← set_lcdc_link,
    ← update_wx_glitch_link, ← apply_lcdc_kind_link]
  unfold Queue.«apply»
  have step : ∀ (n : UInt8) (x y : Fifo) (z : PpuState.PpuFifo), absFifo y = z →
      absFifo (if (kind == n) = true then x else y) =
        (match kind == n with | true => absFifo x | false => z) := by
    intro n x y z h
    cases kind == n
    · exact h
    · rfl
  exact step 0 _ _ _ (step 1 _ _ _ (step 20 _ _ _ (step 2 _ _ _ (step 3 _ _ _ (step 4 _ _ _
    (step 5 _ _ _ (step 6 _ _ _ (step 7 _ _ _ (step 13 _ _ _ (step 14 _ _ _ rfl))))))))))

theorem pop_shift_link (n : Nat) : ∀ (fuel i : Nat) (f : Fifo),
    absFifo (Queue.pop_shift n fuel i f) = PpuFifoA.pop_shift fuel n i (absFifo f) := by
  intro fuel
  induction fuel with
  | zero => intro i f; rfl
  | succ k ih =>
    intro i f
    have e : PpuFifoA.pop_shift (k + 1) n i (absFifo f) =
        match Nat.blt i n with
        | true => PpuFifoA.pop_shift k n (i + 1) (PpuFifoA.q_move (absFifo f) (i - 1) i)
        | false => absFifo f := rfl
    have mv : PpuFifoA.q_move (absFifo f) (i - 1) i = absFifo
        { f with q_due := f.q_due.set! (i - 1) f.q_due[i]!,
                 q_kind := f.q_kind.set! (i - 1) (f.q_kind.get! i),
                 q_val := f.q_val.set! (i - 1) (f.q_val.get! i) } := by
      have e : PpuFifoA.q_move (absFifo f) (i - 1) i =
          { absFifo f with
            q_due := (f.q_due.toList.map UInt64.toNat).set (i - 1)
              (PpuPalette.at (f.q_due.toList.map UInt64.toNat) i),
            q_kind := (PortLink.bytes f.q_kind).set (i - 1)
              (PpuPalette.at (PortLink.bytes f.q_kind) i),
            q_val := (PortLink.bytes f.q_val).set (i - 1)
              (PpuPalette.at (PortLink.bytes f.q_val) i) } := rfl
      rw [e, at_u64, at_bytes, at_bytes, ← map_set!, ← bytes_set!, ← bytes_set!]
      rfl
    have m : Queue.pop_shift n (k + 1) i f =
        if i < n then Queue.pop_shift n k (i + 1)
          { f with q_due := f.q_due.set! (i - 1) f.q_due[i]!,
                   q_kind := f.q_kind.set! (i - 1) (f.q_kind.get! i),
                   q_val := f.q_val.set! (i - 1) (f.q_val.get! i) }
        else f := rfl
    rw [e, m, mv, ← ih]
    by_cases c : i < n
    · have b : Nat.blt i n = true := by rw [Nat.blt_eq]; exact c
      rw [if_pos c, b]
    · have b : Nat.blt i n = false := by
        apply Bool.eq_false_iff.mpr; rw [ne_eq, Nat.blt_eq]; exact c
      rw [if_neg c, b]

theorem pop_front_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Queue.pop_front p f) = PpuFifoA.pop_front (core p) (absFifo f) := by
  have e : PpuFifoA.pop_front (core p) (absFifo f) =
      match Nat.beq f.q_n.toNat 0 with
      | true => absFifo f
      | false => PpuFifoA.apply (core p)
          { PpuFifoA.pop_shift f.q_n.toNat f.q_n.toNat 1 (absFifo f) with q_n := f.q_n.toNat - 1 }
          (PpuPalette.at (PortLink.bytes f.q_kind) 0)
          (PpuPalette.at (PortLink.bytes f.q_val) 0) := rfl
  rw [e, at_bytes, at_bytes, ← pop_shift_link]
  have lt := f.q_n.toNat_lt
  have m : Queue.pop_front p f =
      if (f.q_n.toNat == 0) = true then f
      else Queue.«apply» p
        { Queue.pop_shift f.q_n.toNat f.q_n.toNat 1 f with q_n := (f.q_n.toNat - 1).toUInt8 }
        (f.q_kind.get! 0) (f.q_val.get! 0) := rfl
  rw [m]
  have q : (f.q_n.toNat - 1).toUInt8.toNat = f.q_n.toNat - 1 := by
    show (f.q_n.toNat - 1) % 256 = _
    exact Nat.mod_eq_of_lt (by omega)
  have s : ∀ x : Fifo, absFifo { x with q_n := (f.q_n.toNat - 1).toUInt8 } =
      { absFifo x with q_n := f.q_n.toNat - 1 } := by
    intro x
    have : absFifo { x with q_n := (f.q_n.toNat - 1).toUInt8 } =
        { absFifo x with q_n := (f.q_n.toNat - 1).toUInt8.toNat } := rfl
    rw [this, q]
  rw [← s]
  have b : (f.q_n.toNat == 0) = Nat.beq f.q_n.toNat 0 := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]
  rw [b]
  cases Nat.beq f.q_n.toNat 0
  · rw [if_neg Bool.false_ne_true]
    exact apply_link _ _ _ _
  · rfl

theorem push_shift_link (due : UInt64) : ∀ (n : Nat) (f : Fifo),
    absFifo (Queue.push_shift due n n f).1 = PpuFifoA.push_shift due.toNat n (absFifo f) ∧
    (Queue.push_shift due n n f).2 = PpuFifoA.push_pos due.toNat n (absFifo f) := by
  intro n
  induction n with
  | zero => intro f; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro f
    have e1 : PpuFifoA.push_shift due.toNat (k + 1) (absFifo f) =
        match Nat.blt due.toNat (PpuPalette.at (absFifo f).q_due k) with
        | true => PpuFifoA.push_shift due.toNat k (PpuFifoA.q_move (absFifo f) (k + 1) k)
        | false => absFifo f := rfl
    have e2 : PpuFifoA.push_pos due.toNat (k + 1) (absFifo f) =
        match Nat.blt due.toNat (PpuPalette.at (absFifo f).q_due k) with
        | true => PpuFifoA.push_pos due.toNat k (PpuFifoA.q_move (absFifo f) (k + 1) k)
        | false => k + 1 := rfl
    have a : PpuPalette.at (absFifo f).q_due k = f.q_due[k]!.toNat := at_u64 f.q_due k
    have mv : PpuFifoA.q_move (absFifo f) (k + 1) k = absFifo
        { f with q_due := f.q_due.set! (k + 1) f.q_due[k]!,
                 q_kind := f.q_kind.set! (k + 1) (f.q_kind.get! k),
                 q_val := f.q_val.set! (k + 1) (f.q_val.get! k) } := by
      have e : PpuFifoA.q_move (absFifo f) (k + 1) k =
          { absFifo f with
            q_due := (f.q_due.toList.map UInt64.toNat).set (k + 1)
              (PpuPalette.at (f.q_due.toList.map UInt64.toNat) k),
            q_kind := (PortLink.bytes f.q_kind).set (k + 1)
              (PpuPalette.at (PortLink.bytes f.q_kind) k),
            q_val := (PortLink.bytes f.q_val).set (k + 1)
              (PpuPalette.at (PortLink.bytes f.q_val) k) } := rfl
      rw [e, at_u64, at_bytes, at_bytes, ← map_set!, ← bytes_set!, ← bytes_set!]
      rfl
    have m : Queue.push_shift due (k + 1) (k + 1) f =
        if (decide (k + 1 > 0) && decide (f.q_due[k]! > due)) = true then
          Queue.push_shift due k k
            { f with q_due := f.q_due.set! (k + 1) f.q_due[k]!,
                     q_kind := f.q_kind.set! (k + 1) (f.q_kind.get! k),
                     q_val := f.q_val.set! (k + 1) (f.q_val.get! k) }
        else (f, k + 1) := rfl
    have b : Nat.blt due.toNat f.q_due[k]!.toNat =
        (decide (k + 1 > 0) && decide (f.q_due[k]! > due)) := by
      rw [decide_eq_true (Nat.succ_pos k), Bool.true_and, Bool.eq_iff_iff, Nat.blt_eq,
        decide_eq_true_iff, gt_iff_lt, UInt64.lt_iff_toNat_lt]
    rw [e1, e2, a, mv, b, m]
    cases decide (k + 1 > 0) && decide (f.q_due[k]! > due)
    · exact ⟨rfl, rfl⟩
    · exact ih _

theorem push_link_q (p : Ppu.Ppu) (f : Fifo) (due : UInt64) (kind v : UInt8) :
    absFifo (Queue.push p f due kind v) =
      PpuFifoA.q_push (core p) p.render (absFifo f) due.toNat kind.toNat v.toNat := by
  have e : PpuFifoA.q_push (core p) p.render (absFifo f) due.toNat kind.toNat v.toNat =
      match !p.render with
      | true => PpuFifoA.apply (core p) (absFifo f) kind.toNat v.toNat
      | false => PpuFifoA.push_sorted (PpuFifoA.push_room (core p) (absFifo f)) due.toNat
          kind.toNat v.toNat := rfl
  have room : PpuFifoA.push_room (core p) (absFifo f) =
      absFifo (if (f.q_n.toNat == Fifo.QUEUE) = true then Queue.pop_front p f else f) := by
    have e : PpuFifoA.push_room (core p) (absFifo f) =
        match Nat.beq f.q_n.toNat 16 with
        | true => PpuFifoA.pop_front (core p) (absFifo f)
        | false => absFifo f := rfl
    have b : (f.q_n.toNat == Fifo.QUEUE) = Nat.beq f.q_n.toNat 16 := by
      rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]; exact Iff.rfl
    rw [e, b, ← pop_front_link, ite_abs]
  have m : Queue.push p f due kind v =
      if (!p.render) = true then Queue.«apply» p f kind v
      else
        let g : Fifo := if (f.q_n.toNat == Fifo.QUEUE) = true then Queue.pop_front p f else f
        let n := g.q_n.toNat
        let r := Queue.push_shift due n n g
        { r.1 with q_due := r.1.q_due.set! r.2 due, q_kind := r.1.q_kind.set! r.2 kind,
                   q_val := r.1.q_val.set! r.2 v, q_n := (n + 1).toUInt8 } := rfl
  rw [e, room, m, ← apply_link]
  cases p.render
  case false => rfl
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  generalize (if (f.q_n.toNat == Fifo.QUEUE) = true then Queue.pop_front p f else f) = g
  have s : PpuFifoA.push_sorted (absFifo g) due.toNat kind.toNat v.toNat =
      PpuFifoA.q_put (PpuFifoA.push_shift due.toNat g.q_n.toNat (absFifo g))
        (PpuFifoA.push_pos due.toNat g.q_n.toNat (absFifo g)) due.toNat kind.toNat v.toNat
        ((g.q_n.toNat + 1) % 256) := rfl
  have l := push_shift_link due g.q_n.toNat g
  rw [s, ← l.1, ← l.2]
  generalize Queue.push_shift due g.q_n.toNat g.q_n.toNat g = r
  have q : (g.q_n.toNat + 1).toUInt8.toNat = (g.q_n.toNat + 1) % 256 := rfl
  have put : PpuFifoA.q_put (absFifo r.1) r.2 due.toNat kind.toNat v.toNat
        ((g.q_n.toNat + 1) % 256) =
      { absFifo r.1 with
        q_due := (r.1.q_due.toList.map UInt64.toNat).set r.2 due.toNat,
        q_kind := (PortLink.bytes r.1.q_kind).set r.2 kind.toNat,
        q_val := (PortLink.bytes r.1.q_val).set r.2 v.toNat,
        q_n := (g.q_n.toNat + 1) % 256 } := rfl
  rw [put, ← map_set!, ← bytes_set!, ← bytes_set!, ← q]
  rfl

theorem palette_link (p : Ppu.Ppu) (f : Fifo) (a : UInt64) (which v : UInt8) :
    absFifo (Queue.palette p f a which v) =
      PpuFifoA.palette (core p) p.render (absFifo f) a.toNat which.toNat v.toNat := by
  have e : PpuFifoA.palette (core p) p.render (absFifo f) a.toNat which.toNat v.toNat =
      match !p.cgb with
      | true => PpuFifoA.q_push (core p) p.render (absFifo f) (a.toNat - 2) which.toNat v.toNat
      | false => match !p.ds with
        | true => PpuFifoA.q_push (core p) p.render (absFifo f) (a.toNat - 1) which.toNat v.toNat
        | false => PpuFifoA.q_push (core p) p.render (absFifo f) a.toNat which.toNat v.toNat :=
    rfl
  have s2 : a.toNat - 2 = (satSub a 2).toNat := (satSub_toNat a 2).symm
  have s1 : a.toNat - 1 = (satSub a 1).toNat := (satSub_toNat a 1).symm
  rw [e, s2, s1, ← push_link_q, ← push_link_q, ← push_link_q]
  unfold Queue.palette
  cases p.cgb
  · rfl
  cases p.ds <;> rfl

theorem cpu_write_link (p : Ppu.Ppu) (f : Fifo) (addr : UInt16) (v : UInt8) :
    absFifo (Queue.cpu_write p f addr v) =
      PpuFifoA.cpu_write (core p) p.render (absFifo f) addr.toNat v.toNat := by
  have push : ∀ (g : Fifo) (due : UInt64) (kind w : UInt8),
      PpuFifoA.q_push (core p) p.render (absFifo g) due.toNat kind.toNat w.toNat =
        absFifo (Queue.push p g due kind w) := fun g due kind w => (push_link_q p g due kind w).symm
  have pal : ∀ (g : Fifo) (a : UInt64) (which w : UInt8),
      PpuFifoA.palette (core p) p.render (absFifo g) a.toNat which.toNat w.toNat =
        absFifo (Queue.palette p g a which w) :=
    fun g a which w => (palette_link p g a which w).symm
  have s2 : p.cc.toNat - 2 = (satSub p.cc 2).toNat := (satSub_toNat p.cc 2).symm
  have s1 : p.cc.toNat - 1 = (satSub p.cc 1).toNat := (satSub_toNat p.cc 1).symm
  have next : (p.cc.toNat + 1) % 18446744073709551616 = (p.cc + 1).toNat := (u64_add p.cc 1).symm
  have lcdc : PpuFifoA.write_lcdc (core p) p.render (absFifo f) v.toNat =
      absFifo (
        if !p.cgb then
          Queue.push p (Queue.push p f (satSub p.cc 2) 11 v) (satSub p.cc 1) 12 v
        else if !p.ds then
          Queue.push p (Queue.push p (Queue.push p (Queue.push p f p.cc 19 v) p.cc 15 v)
            (p.cc + 1) 21 v) (p.cc + 1) 16 0
        else Queue.push p (Queue.push p f (satSub p.cc 2) 17 v) p.cc 18 v) := by
    have e : PpuFifoA.write_lcdc (core p) p.render (absFifo f) v.toNat =
        match !p.cgb with
        | true => PpuFifoA.q_push (core p) p.render
            (PpuFifoA.q_push (core p) p.render (absFifo f) (p.cc.toNat - 2) 11 v.toNat)
            (p.cc.toNat - 1) 12 v.toNat
        | false => match !p.ds with
          | true => PpuFifoA.q_push (core p) p.render
              (PpuFifoA.q_push (core p) p.render
                (PpuFifoA.q_push (core p) p.render
                  (PpuFifoA.q_push (core p) p.render (absFifo f) p.cc.toNat 19 v.toNat)
                  p.cc.toNat 15 v.toNat)
                ((p.cc.toNat + 1) % 18446744073709551616) 21 v.toNat)
              ((p.cc.toNat + 1) % 18446744073709551616) 16 0
          | false => PpuFifoA.q_push (core p) p.render
              (PpuFifoA.q_push (core p) p.render (absFifo f) (p.cc.toNat - 2) 17 v.toNat)
              p.cc.toNat 18 v.toNat := rfl
    rw [e, s2, s1, next]
    cases p.cgb
    · simp only [Bool.not_false, if_true]
      exact (congrArg (fun x => PpuFifoA.q_push (core p) p.render x _ 12 v.toNat)
        (push f _ 11 v)).trans (push _ _ 12 v)
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    cases p.ds
    · simp only [Bool.not_false, if_true]
      have a1 : PpuFifoA.q_push (core p) p.render (absFifo f) p.cc.toNat 19 v.toNat =
          absFifo (Queue.push p f p.cc 19 v) := push f p.cc 19 v
      rw [a1]
      have a2 : ∀ g, PpuFifoA.q_push (core p) p.render (absFifo g) p.cc.toNat 15 v.toNat =
          absFifo (Queue.push p g p.cc 15 v) := fun g => push g p.cc 15 v
      rw [a2]
      have a3 : ∀ g, PpuFifoA.q_push (core p) p.render (absFifo g) (p.cc + 1).toNat 21 v.toNat =
          absFifo (Queue.push p g (p.cc + 1) 21 v) := fun g => push g _ 21 v
      rw [a3]
      exact push _ (p.cc + 1) 16 0
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      have a1 : PpuFifoA.q_push (core p) p.render (absFifo f) (satSub p.cc 2).toNat 17 v.toNat =
          absFifo (Queue.push p f (satSub p.cc 2) 17 v) := push f _ 17 v
      rw [a1]
      exact push _ p.cc 18 v
  have scx : PpuFifoA.write_scx (core p) p.render (absFifo f) v.toNat =
      absFifo (
        let at_ : UInt64 :=
          if !p.cgb then satSub p.cc 1 else if p.ds then satSub p.cc 2 else p.cc
        let g : Fifo := if !p.cgb then Queue.push p f (satSub p.cc 2) 20 v else f
        Queue.push p g at_ 1 v) := by
    have e : PpuFifoA.write_scx (core p) p.render (absFifo f) v.toNat =
        PpuFifoA.q_push (core p) p.render
          (match !p.cgb with
            | true => PpuFifoA.q_push (core p) p.render (absFifo f) (p.cc.toNat - 2) 20 v.toNat
            | false => absFifo f)
          (match !p.cgb with
            | true => p.cc.toNat - 1
            | false => match p.ds with | true => p.cc.toNat - 2 | false => p.cc.toNat)
          1 v.toNat := rfl
    have at_eq : (match !p.cgb with
          | true => p.cc.toNat - 1
          | false => match p.ds with | true => p.cc.toNat - 2 | false => p.cc.toNat) =
        (if (!p.cgb) = true then satSub p.cc 1 else if p.ds = true then satSub p.cc 2
          else p.cc).toNat := by
      rw [s1, s2]
      cases p.cgb <;> cases p.ds <;> rfl
    have g_eq : (match !p.cgb with
          | true => PpuFifoA.q_push (core p) p.render (absFifo f) (p.cc.toNat - 2) 20 v.toNat
          | false => absFifo f) =
        absFifo (if (!p.cgb) = true then Queue.push p f (satSub p.cc 2) 20 v else f) := by
      rw [s2]
      cases p.cgb
      · exact push f _ 20 v
      · rfl
    rw [e, at_eq, g_eq]
    exact push _ _ 1 v
  have wx : PpuFifoA.write_wx (core p) p.render (absFifo f) v.toNat =
      absFifo (
        if !p.cgb then
          Queue.push p (Queue.push p f p.cc 13 v) (p.cc + 1) 14 0
        else if !p.ds then Queue.push p f (p.cc + 1) 7 v
        else Queue.push p f p.cc 7 v) := by
    have e : PpuFifoA.write_wx (core p) p.render (absFifo f) v.toNat =
        match !p.cgb with
        | true => PpuFifoA.q_push (core p) p.render
            (PpuFifoA.q_push (core p) p.render (absFifo f) p.cc.toNat 13 v.toNat)
            ((p.cc.toNat + 1) % 18446744073709551616) 14 0
        | false => match !p.ds with
          | true => PpuFifoA.q_push (core p) p.render (absFifo f)
              ((p.cc.toNat + 1) % 18446744073709551616) 7 v.toNat
          | false => PpuFifoA.q_push (core p) p.render (absFifo f) p.cc.toNat 7 v.toNat := rfl
    rw [e, next]
    cases p.cgb
    · simp only [Bool.not_false, if_true]
      have a1 : PpuFifoA.q_push (core p) p.render (absFifo f) p.cc.toNat 13 v.toNat =
          absFifo (Queue.push p f p.cc 13 v) := push f _ 13 v
      rw [a1]
      exact push _ (p.cc + 1) 14 0
    simp only [Bool.not_true, Bool.false_eq_true, if_false]
    cases p.ds
    · exact push f (p.cc + 1) 7 v
    · exact push f p.cc 7 v
  have e : PpuFifoA.cpu_write (core p) p.render (absFifo f) addr.toNat v.toNat =
      match Nat.beq addr.toNat 65344 with
      | true => PpuFifoA.write_lcdc (core p) p.render (absFifo f) v.toNat
      | false => match Nat.beq addr.toNat 65346 with
      | true => PpuFifoA.q_push (core p) p.render (absFifo f)
          (match !p.cgb || p.ds with | true => p.cc.toNat - 2 | false => p.cc.toNat) 2 v.toNat
      | false => match Nat.beq addr.toNat 65347 with
      | true => PpuFifoA.write_scx (core p) p.render (absFifo f) v.toNat
      | false => match Nat.beq addr.toNat 65351 with
      | true => PpuFifoA.palette (core p) p.render (absFifo f) p.cc.toNat 3 v.toNat
      | false => match Nat.beq addr.toNat 65352 with
      | true => PpuFifoA.palette (core p) p.render (absFifo f) p.cc.toNat 4 v.toNat
      | false => match Nat.beq addr.toNat 65353 with
      | true => PpuFifoA.palette (core p) p.render (absFifo f) p.cc.toNat 5 v.toNat
      | false => match Nat.beq addr.toNat 65354 with
      | true => PpuFifoA.q_push (core p) p.render (absFifo f) p.cc.toNat 6 v.toNat
      | false => match Nat.beq addr.toNat 65355 with
      | true => PpuFifoA.write_wx (core p) p.render (absFifo f) v.toNat
      | false => absFifo f := rfl
  have scy : PpuFifoA.q_push (core p) p.render (absFifo f)
        (match !p.cgb || p.ds with | true => p.cc.toNat - 2 | false => p.cc.toNat) 2 v.toNat =
      absFifo (Queue.push p f (if (!p.cgb || p.ds) = true then satSub p.cc 2 else p.cc) 2 v) := by
    have d : (match !p.cgb || p.ds with | true => p.cc.toNat - 2 | false => p.cc.toNat) =
        (if (!p.cgb || p.ds) = true then satSub p.cc 2 else p.cc).toNat := by
      rw [s2]
      cases !p.cgb || p.ds <;> rfl
    rw [d]
    exact push f _ 2 v
  have k : ∀ n : UInt16, Nat.beq addr.toNat n.toNat = (addr == n) :=
    fun n => (u16_beq addr n).symm
  have k0 : Nat.beq addr.toNat 65344 = (addr == 0xFF40) := k 0xFF40
  have k2 : Nat.beq addr.toNat 65346 = (addr == 0xFF42) := k 0xFF42
  have k3 : Nat.beq addr.toNat 65347 = (addr == 0xFF43) := k 0xFF43
  have k7 : Nat.beq addr.toNat 65351 = (addr == 0xFF47) := k 0xFF47
  have k8 : Nat.beq addr.toNat 65352 = (addr == 0xFF48) := k 0xFF48
  have k9 : Nat.beq addr.toNat 65353 = (addr == 0xFF49) := k 0xFF49
  have ka : Nat.beq addr.toNat 65354 = (addr == 0xFF4A) := k 0xFF4A
  have kb : Nat.beq addr.toNat 65355 = (addr == 0xFF4B) := k 0xFF4B
  have p3 : PpuFifoA.palette (core p) p.render (absFifo f) p.cc.toNat 3 v.toNat =
      absFifo (Queue.palette p f p.cc 3 v) := pal f p.cc 3 v
  have p4 : PpuFifoA.palette (core p) p.render (absFifo f) p.cc.toNat 4 v.toNat =
      absFifo (Queue.palette p f p.cc 4 v) := pal f p.cc 4 v
  have p5 : PpuFifoA.palette (core p) p.render (absFifo f) p.cc.toNat 5 v.toNat =
      absFifo (Queue.palette p f p.cc 5 v) := pal f p.cc 5 v
  have p6 : PpuFifoA.q_push (core p) p.render (absFifo f) p.cc.toNat 6 v.toNat =
      absFifo (Queue.push p f p.cc 6 v) := push f p.cc 6 v
  rw [e, k0, k2, k3, k7, k8, k9, ka, kb, lcdc, scy, scx, p3, p4, p5, p6, wx]
  have step : ∀ (n : UInt16) (x y : Fifo) (z : PpuState.PpuFifo), absFifo y = z →
      absFifo (if (addr == n) = true then x else y) =
        (match addr == n with | true => absFifo x | false => z) := by
    intro n x y z h
    cases addr == n
    · exact h
    · rfl
  unfold Queue.cpu_write
  exact step 0xFF40 _ _ _ (step 0xFF42 _ _ _ (step 0xFF43 _ _ _ (step 0xFF47 _ _ _
    (step 0xFF48 _ _ _ (step 0xFF49 _ _ _ (step 0xFF4A _ _ _ (step 0xFF4B _ _ _ rfl)))))))

theorem apply_due_loop_link (p : Ppu.Ppu) (t : UInt64) : ∀ (fuel : Nat) (f : Fifo),
    absFifo (Queue.apply_due_loop p t fuel f) =
      PpuFifoA.apply_due_loop (core p) t.toNat fuel (absFifo f) := by
  intro fuel
  induction fuel with
  | zero => intro f; rfl
  | succ k ih =>
    intro f
    have e : PpuFifoA.apply_due_loop (core p) t.toNat (k + 1) (absFifo f) =
        match !Nat.beq f.q_n.toNat 0 && Nat.ble (PpuPalette.at (absFifo f).q_due 0) t.toNat with
        | true => PpuFifoA.apply_due_loop (core p) t.toNat k
            (PpuFifoA.pop_front (core p) (absFifo f))
        | false => absFifo f := rfl
    have a : PpuPalette.at (absFifo f).q_due 0 = f.q_due[0]!.toNat := at_u64 f.q_due 0
    have b : (!Nat.beq f.q_n.toNat 0 && Nat.ble f.q_due[0]!.toNat t.toNat) =
        (f.q_n != 0 && decide (f.q_due[0]! ≤ t)) := by
      have x : (!Nat.beq f.q_n.toNat 0) = (f.q_n != 0) := (u8_bne f.q_n 0).symm
      have y : Nat.ble f.q_due[0]!.toNat t.toNat = decide (f.q_due[0]! ≤ t) := by
        rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, UInt64.le_iff_toNat_le]
      rw [x, y]
    have m : Queue.apply_due_loop p t (k + 1) f =
        if (f.q_n != 0 && decide (f.q_due[0]! ≤ t)) = true then
          Queue.apply_due_loop p t k (Queue.pop_front p f)
        else f := rfl
    rw [e, a, b, m, ← pop_front_link, ← ih, ite_abs]

theorem apply_due_link (p : Ppu.Ppu) (f : Fifo) (t : UInt64) :
    absFifo (Queue.apply_due p f t) = PpuFifoA.apply_due (core p) (absFifo f) t.toNat :=
  apply_due_loop_link p t _ f

theorem apply_all_loop_link (p : Ppu.Ppu) : ∀ (fuel : Nat) (f : Fifo),
    absFifo (Queue.apply_all_loop p fuel f) =
      PpuFifoA.apply_all_loop (core p) fuel (absFifo f) := by
  intro fuel
  induction fuel with
  | zero => intro f; rfl
  | succ k ih =>
    intro f
    have e : PpuFifoA.apply_all_loop (core p) (k + 1) (absFifo f) =
        match !Nat.beq f.q_n.toNat 0 with
        | true => PpuFifoA.apply_all_loop (core p) k (PpuFifoA.pop_front (core p) (absFifo f))
        | false => absFifo f := rfl
    have b : (!Nat.beq f.q_n.toNat 0) = (f.q_n != 0) := (u8_bne f.q_n 0).symm
    have m : Queue.apply_all_loop p (k + 1) f =
        if (f.q_n != 0) = true then Queue.apply_all_loop p k (Queue.pop_front p f) else f := rfl
    rw [e, b, m, ← pop_front_link, ← ih, ite_abs]

theorem apply_all_link (p : Ppu.Ppu) (f : Fifo) :
    absFifo (Queue.apply_all p f) = PpuFifoA.apply_all (core p) (absFifo f) :=
  apply_all_loop_link p _ f

end Ratboy.Ppu.LinkFifoA
