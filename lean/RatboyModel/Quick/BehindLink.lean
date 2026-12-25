/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Behind
import RatboyModel.Quick.TimerLink
import RatboyModel.Spec.QuickBehind
import RatboyModel.Gb.FlagsLink
import RatboyModel.Cart.Link
import RatboyModel.Quick.BehindEq
import RatboyModel.Ppu.LinkLcd
import RatboyModel.Ppu.QuietGb
/-! The model of `crates/quick/src/behind.rt` is the specification the Rattle code is proved equal
to (`crates/quick/specs/QuickBehind.antt`). -/

namespace Ratboy.Quick.Behind

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Timer Ratboy.Ppu
open RatboyModel.Spec

-- Not `Nat.and_two_pow_sub_one_eq_mod`, which brings in `Classical.choice`.
private theorem land_one (x : Nat) : Nat.land x 1 = x % 2 := Nat.and_one_is_mod x

private theorem testBit_255 (i : Nat) : Nat.testBit 255 i = decide (i < 8) := by
  by_cases h : i < 8
  · have : ∀ j : Fin 8, Nat.testBit 255 j.val = true := by decide
    rw [this ⟨i, h⟩, decide_eq_true h]
  · rw [decide_eq_false h, Nat.testBit_lt_two_pow]
    have : 2 ^ 8 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
    omega

private theorem land_255 (x : Nat) : Nat.land x 255 = x % 256 := by
  show x &&& 255 = x % 2 ^ 8
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mod_two_pow, testBit_255, Bool.and_comm]

theorem hits_two (p len : Nat) : QuickBehind.hits p len 2 = hits p len 2 := by
  dsimp only [QuickBehind.hits, QuickBehind.first_hit, hits]
  rw [show (2 : Nat) - 1 = 1 from rfl, land_one]
  cases h : Nat.ble (2 - p % 2) len
  · have : len < 2 - p % 2 := by
      have := mt Nat.ble_eq.mpr (by rw [h]; exact Bool.false_ne_true); omega
    simp only [this, if_true]
  · have : ¬ len < 2 - p % 2 := by have := Nat.ble_eq.mp h; omega
    simp only [this, if_false]

theorem hits_256 (p len : Nat) : QuickBehind.hits p len 256 = hits p len 256 := by
  dsimp only [QuickBehind.hits, QuickBehind.first_hit, hits]
  rw [show (256 : Nat) - 1 = 255 from rfl, land_255]
  cases h : Nat.ble (256 - p % 256) len
  · have : len < 256 - p % 256 := by
      have := mt Nat.ble_eq.mpr (by rw [h]; exact Bool.false_ne_true); omega
    simp only [this, if_true]
  · have : ¬ len < 256 - p % 256 := by have := Nat.ble_eq.mp h; omega
    simp only [this, if_false]

section
variable {P A : Type} [QuickPpu P] [QuickApu A]

theorem phase_at_abs (gb : Gb P A) (q : Lag) (t : UInt64) :
    QuickBehind.phase_at gb.tick_phase.toNat q.synced.toNat t.toNat = phase_at gb q t := by
  dsimp only [QuickBehind.phase_at, phase_at]
  rw [land_255, UInt64.toNat_sub]
  have := q.synced.toNat_lt
  have := t.toNat_lt
  omega

theorem dot_tick_abs (now : UInt64) (p : Nat) (k : UInt64) (hk : 1 ≤ k.toNat) :
    QuickBehind.dot_tick now.toNat p k.toNat = (dot_tick now p k).toNat := by
  dsimp only [QuickBehind.dot_tick, dot_tick]
  have h1 : (k - 1).toNat = k.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le]
    · rfl
    · exact UInt64.le_iff_toNat_le.mpr hk
  have h2 : Nat.land p 1 = p % 2 := land_one p
  rw [h2, UInt64.toNat_add, UInt64.toNat_add, UInt64.toNat_mul, h1,
    show (2 : UInt64).toNat = 2 from rfl]
  by_cases h : p % 2 = 0
  · rw [h]
    show (now.toNat + 2 + 2 * (k.toNat - 1)) % 18446744073709551616 = _
    have e : (if (0 == 0) = true then (2 : UInt64) else 1) = 2 := rfl
    rw [e, show (2 : UInt64).toNat = 2 from rfl]
    omega
  · have h' : p % 2 = 1 := by omega
    rw [h']
    show (now.toNat + 1 + 2 * (k.toNat - 1)) % 18446744073709551616 = _
    have e : (if (1 == 0) = true then (2 : UInt64) else 1) = 1 := rfl
    rw [e, show (1 : UInt64).toNat = 1 from rfl]
    omega

/-- `behind::serial`. -/
theorem serial_abs (n : Nat) (gb : Gb P A) (ok : SerialBound gb.serial) :
    QuickBehind.serial_run n (absSerial gb.serial) gb.iflag.toNat =
      { serial := absSerial (serial n gb).serial, iflag := (serial n gb).iflag.toNat } := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih =>
    show (match gb.serial.active with
      | true => QuickBehind.serial_run n (GbIrq.serial_tick (absSerial gb.serial))
          (GbIrq.request gb.iflag.toNat (GbIrq.serial_done (absSerial gb.serial)) 8)
      | false => { serial := absSerial gb.serial, iflag := gb.iflag.toNat }) = _
    cases a : gb.serial.active
    · simp only [serial, a, Bool.not_false, if_true]
    · have k := serial_tick_eq gb.serial (serial_ok_of_bound _ ok)
      have r : GbIrq.request gb.iflag.toNat gb.serial.tick.2 8 =
          (if gb.serial.tick.2 then gb.iflag ||| 0x08 else gb.iflag).toNat := by
        cases gb.serial.tick.2
        · rfl
        · show Nat.lor gb.iflag.toNat 8 = (gb.iflag ||| 0x08).toNat
          rw [UInt8.toNat_or]; rfl
      have e : serial (n + 1) gb = serial n { gb with
          serial := gb.serial.tick.1,
          iflag := if gb.serial.tick.2 then gb.iflag ||| 0x08 else gb.iflag } := by
        simp only [serial, a, Bool.not_true, Bool.false_eq_true, if_false]
      simp only []
      rw [e, ← k.1, ← k.2, r]
      exact ih { gb with
          serial := gb.serial.tick.1,
          iflag := if gb.serial.tick.2 then gb.iflag ||| 0x08 else gb.iflag } (serial_bound_tick _ ok)

/-- `behind::cart_sync`'s loop. -/
theorem cart_ticks_abs (n : Nat) (c : Cart.Cart) :
    QuickBehind.cart_ticks n (Cart.absCart c) = Cart.absCart (iter Cart.Cart.tick n c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show CartBoard.cart_tick (QuickBehind.cart_ticks n (Cart.absCart c)) = _
    rw [ih, iter_succ', Cart.tick_abs]

end
/-! ## The parts that read the PPU, for the PPU of the console (`Unit`) -/

section
variable {A : Type} [QuickApu A]

/-- The PPU core of the specification, for a console with the real PPU. -/
abbrev ppuCore (gb : Gb Ppu.Unit A) : PpuState.PpuCore := PortLink.absCore gb.ppu.ppu.toCore

private theorem earlier_min (a b : Nat) : QuickBehind.earlier a b = min a b := by
  dsimp only [QuickBehind.earlier]
  cases h : Nat.blt b a
  · have : ¬ b < a := by
      intro c; rw [Nat.blt_eq.mpr c] at h; exact Bool.false_ne_true h.symm
    show a = min a b
    omega
  · have : b < a := Nat.blt_eq.mp h
    show b = min a b
    omega

private theorem pick_min (x y : UInt64) : (if x < y then x else y).toNat = min y.toNat x.toNat := by
  by_cases h : x < y
  · have := UInt64.lt_iff_toNat_lt.mp h
    rw [if_pos h]; omega
  · have : ¬ x.toNat < y.toNat := fun c => h (UInt64.lt_iff_toNat_lt.mpr c)
    rw [if_neg h]; omega

theorem take_ev_abs (u : Ppu.Unit) (ev : UInt64) (i : Nat) :
    QuickBehind.take_ev (PortLink.absCore u.ppu.toCore) ev.toNat i = (take_ev u ev i).toNat := by
  show QuickBehind.earlier ev.toNat (PpuIrqs.ev_at (PortLink.absCore u.ppu.toCore) i) =
    (if u.ppu.toCore.evAt i < ev then u.ppu.toCore.evAt i else ev).toNat
  rw [earlier_min, LinkLcd.ev_abs, pick_min]

theorem min_upto_abs (gb : Gb Ppu.Unit A) (n : Nat) :
    QuickBehind.min_upto n (ppuCore gb) = (min_ev gb.ppu n DISABLED).toNat := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show QuickBehind.earlier (QuickBehind.min_upto n (ppuCore gb)) (PpuIrqs.ev_at (ppuCore gb) n) =
      (if gb.ppu.ppu.toCore.evAt n < min_ev gb.ppu n DISABLED then gb.ppu.ppu.toCore.evAt n
        else min_ev gb.ppu n DISABLED).toNat
    rw [earlier_min, ih, LinkLcd.ev_abs, pick_min]

theorem stat_event_abs (u : Ppu.Unit) (start : UInt64) :
    QuickBehind.stat_event (PortLink.absCore u.ppu.toCore) start.toNat =
      (stat_event u start).toNat := by
  have hf : QuickBehind.stat_firing (PortLink.absCore u.ppu.toCore) start.toNat =
      ([EV_ONESHOT_STATIRQ, EV_M1IRQ, EV_LYCIRQ, EV_M2IRQ, EV_M0IRQ, EV_HDMA].foldl
        (take_ev u) start).toNat := by
    dsimp only [QuickBehind.stat_firing, List.foldl]
    rw [take_ev_abs, take_ev_abs, take_ev_abs, take_ev_abs, take_ev_abs, take_ev_abs]
    rfl
  have hp : QuickBehind.stat_predicts (PortLink.absCore u.ppu.toCore) =
      (QuickPpu.ev u EV_M0IRQ != DISABLED || QuickPpu.ev u EV_HDMA != DISABLED) := by
    have k : ∀ x : UInt64, (!Nat.beq x.toNat QuickBehind.disabled) = (x != DISABLED) := by
      intro x
      show (!Nat.beq x.toNat DISABLED.toNat) = !(x == DISABLED)
      congr 1
      rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt64.toNat_inj]
    show (!Nat.beq (PpuIrqs.ev_at (PortLink.absCore u.ppu.toCore) 7) QuickBehind.disabled ||
      !Nat.beq (PpuIrqs.ev_at (PortLink.absCore u.ppu.toCore) 5) QuickBehind.disabled) = _
    rw [LinkLcd.ev_abs, LinkLcd.ev_abs, k, k]
    rfl
  have e : QuickBehind.stat_event (PortLink.absCore u.ppu.toCore) start.toNat =
      (match QuickBehind.stat_predicts (PortLink.absCore u.ppu.toCore) with
        | true => QuickBehind.take_ev (PortLink.absCore u.ppu.toCore)
            (QuickBehind.take_ev (PortLink.absCore u.ppu.toCore)
              (QuickBehind.stat_firing (PortLink.absCore u.ppu.toCore) start.toNat) 4) 1
        | false => QuickBehind.stat_firing (PortLink.absCore u.ppu.toCore) start.toNat) := rfl
  have m : stat_event u start =
      (if (QuickPpu.ev u EV_M0IRQ != DISABLED || QuickPpu.ev u EV_HDMA != DISABLED) = true then
        take_ev u (take_ev u ([EV_ONESHOT_STATIRQ, EV_M1IRQ, EV_LYCIRQ, EV_M2IRQ, EV_M0IRQ,
          EV_HDMA].foldl (take_ev u) start) EV_SPRITEMAP) EV_ONESHOT_UPDATEWY2
      else [EV_ONESHOT_STATIRQ, EV_M1IRQ, EV_LYCIRQ, EV_M2IRQ, EV_M0IRQ, EV_HDMA].foldl
        (take_ev u) start) := rfl
  rw [e, m, hp, hf]
  cases (QuickPpu.ev u EV_M0IRQ != DISABLED || QuickPpu.ev u EV_HDMA != DISABLED)
  · rfl
  · simp only [if_true, take_ev_abs]
    rfl

end

/-! ### `dots_to_event` and `next_event_for` -/

section
variable {A : Type} [QuickApu A]

private theorem beq8 (x y : UInt8) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt8.toNat_inj]
private theorem beq64 (x y : UInt64) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt64.toNat_inj]
private theorem land8 (x y : UInt8) : Nat.land x.toNat y.toNat = (x &&& y).toNat := by
  rw [UInt8.toNat_and]; rfl
private theorem ble64 (x y : UInt64) : Nat.ble x.toNat y.toNat = decide (x ≤ y) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_eq, UInt64.le_iff_toNat_le]
private theorem blt64 (x y : UInt64) : Nat.blt x.toNat y.toNat = decide (x < y) := by
  rw [Bool.eq_iff_iff, Nat.blt_eq, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]

theorem lcd_off_abs (u : Ppu.Unit) :
    QuickBehind.lcd_off (PortLink.absCore u.ppu.toCore) = (u.ppu.lcdc &&& 0x80 == 0) := by
  show Nat.beq (Nat.land u.ppu.lcdc.toNat (0x80 : UInt8).toNat) (0 : UInt8).toNat = _
  rw [land8, beq8]

/-- The clock at which the frame of a switched-off LCD ends, as the model writes it. -/
def off_end_of (u : Ppu.Unit) : UInt64 :=
  u.ppu.cc + (if (if u.ppu.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) ≤ u.ppu.off_cycles then 0
    else (if u.ppu.ds then FRAME_CYCLES * 2 else FRAME_CYCLES) - u.ppu.off_cycles)

theorem off_end_abs (u : Ppu.Unit) :
    QuickBehind.off_end (PortLink.absCore u.ppu.toCore) = (off_end_of u).toNat := by
  have k : ∀ f : UInt64, (u.ppu.cc + (if f ≤ u.ppu.off_cycles then 0 else f - u.ppu.off_cycles)).toNat
      = (u.ppu.cc.toNat + (f.toNat - u.ppu.off_cycles.toNat)) % 18446744073709551616 := by
    intro f
    rw [UInt64.toNat_add]
    by_cases h : f ≤ u.ppu.off_cycles
    · rw [if_pos h]
      have := UInt64.le_iff_toNat_le.mp h
      rw [show f.toNat - u.ppu.off_cycles.toNat = 0 by omega]
      rfl
    · rw [if_neg h, UInt64.toNat_sub_of_le]
      apply UInt64.le_iff_toNat_le.mpr
      have : ¬ f.toNat ≤ u.ppu.off_cycles.toNat := fun c => h (UInt64.le_iff_toNat_le.mpr c)
      omega
  show (u.ppu.cc.toNat + ((match u.ppu.ds with | true => 140448 | false => 70224)
    - u.ppu.off_cycles.toNat)) % 18446744073709551616 = _
  unfold off_end_of
  rw [k]
  cases u.ppu.ds <;> rfl

theorem with_hold_abs (gb : Gb Ppu.Unit A) (best : UInt64) :
    QuickBehind.with_hold gb.ppu_irq_hold.toNat gb.ppu_irq_due.toNat best.toNat =
      (if gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < best) then gb.ppu_irq_due
        else best).toNat := by
  show (match (!Nat.beq gb.ppu_irq_hold.toNat (0 : UInt8).toNat &&
      Nat.blt gb.ppu_irq_due.toNat best.toNat) with
    | true => gb.ppu_irq_due.toNat | false => best.toNat) = _
  rw [beq8, blt64]
  show (match (gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < best)) with
    | true => gb.ppu_irq_due.toNat | false => best.toNat) = _
  cases (gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < best)) <;> rfl

private theorem dot_step_abs (u : Ppu.Unit) :
    QuickBehind.dot_step (PortLink.absCore u.ppu.toCore) =
      (if u.ppu.ds then (2 : UInt64) else 1).toNat := by
  show (match u.ppu.ds with | true => 2 | false => 1) = _
  cases u.ppu.ds <;> rfl

/-- The dots up to the event at `ev`, in `UInt64` as `next_event_for` computes them. -/
theorem dots_until_abs (ev cc : UInt64) (ds : Bool) (he : ev ≠ DISABLED) :
    QuickBehind.dots_until ev.toNat cc.toNat (if ds then (2 : UInt64) else 1).toNat =
      (if ev ≤ cc then 1
        else (ev - cc + (if ds then (2 : UInt64) else 1) - 1) / (if ds then 2 else 1)).toNat := by
  have hm : ev.toNat ≠ 18446744073709551615 := fun c =>
    he (UInt64.toNat_inj.mp (by rw [c]; rfl))
  have := ev.toNat_lt
  dsimp only [QuickBehind.dots_until]
  rw [ble64]
  by_cases h : ev ≤ cc
  · simp only [h, decide_true, if_true]
    rfl
  · simp only [h, decide_false, if_false]
    have hlt : cc.toNat < ev.toNat := by
      have : ¬ ev.toNat ≤ cc.toNat := fun c => h (UInt64.le_iff_toNat_le.mpr c)
      omega
    have hle : cc ≤ ev := UInt64.le_iff_toNat_le.mpr (by omega)
    have hd : (ev - cc).toNat = ev.toNat - cc.toNat := UInt64.toNat_sub_of_le _ _ hle
    cases ds
    · show (ev.toNat - cc.toNat - 1) / 1 + 1 = ((ev - cc + 1 - 1) / 1).toNat
      rw [UInt64.add_sub_cancel, UInt64.div_one, hd]
      omega
    · show (ev.toNat - cc.toNat - 1) / 2 + 1 = ((ev - cc + 2 - 1) / 2).toNat
      have e : ev - cc + 2 - 1 = ev - cc + 1 := by
        rw [show (2 : UInt64) = 1 + 1 from rfl, ← UInt64.add_assoc, UInt64.add_sub_cancel]
      rw [e, UInt64.toNat_div, UInt64.toNat_add, hd]
      show _ = ((ev.toNat - cc.toNat + 1) % 18446744073709551616) / 2
      omega

/-- `behind::dots_to_event`. -/
theorem dots_to_event_abs (gb : Gb Ppu.Unit A) :
    QuickBehind.dots_to_event (ppuCore gb) gb.ppu_irq_hold.toNat gb.ppu_irq_due.toNat =
      dots_to_event gb := by
  let u := gb.ppu
  let best0 : UInt64 := if u.ppu.lcdc &&& 0x80 == 0 then off_end_of u
    else min_ev u NUM_EVENTS DISABLED
  let best : UInt64 := if gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < best0)
    then gb.ppu_irq_due else best0
  have m : dots_to_event gb =
      (if (u.ppu.irq != 0) = true then 1
        else if (best == DISABLED) = true then DISABLED.toNat
        else if best ≤ u.ppu.cc then 1
        else (best - u.ppu.cc + (if u.ppu.ds then 2 else 1) - 1).toNat /
          (if u.ppu.ds then (2 : UInt64) else 1).toNat) := rfl
  have h0 : (match QuickBehind.lcd_off (ppuCore gb) with
      | true => QuickBehind.off_end (ppuCore gb)
      | false => QuickBehind.min_upto 8 (ppuCore gb)) = best0.toNat := by
    rw [lcd_off_abs, off_end_abs, min_upto_abs]
    show (match (u.ppu.lcdc &&& 0x80 == 0) with
        | true => (off_end_of u).toNat
        | false => (min_ev u 8 DISABLED).toNat) =
      (if (u.ppu.lcdc &&& 0x80 == 0) = true then off_end_of u else min_ev u 8 DISABLED).toNat
    generalize off_end_of u = x
    generalize min_ev u 8 DISABLED = y
    cases (u.ppu.lcdc &&& 0x80 == 0) <;> rfl
  show (match !Nat.beq u.ppu.irq.toNat (0 : UInt8).toNat with
    | true => 1
    | false => QuickBehind.event_dots (ppuCore gb)
        (QuickBehind.with_hold gb.ppu_irq_hold.toNat gb.ppu_irq_due.toNat
          (match QuickBehind.lcd_off (ppuCore gb) with
            | true => QuickBehind.off_end (ppuCore gb)
            | false => QuickBehind.min_upto 8 (ppuCore gb)))) = _
  rw [m, h0, with_hold_abs, beq8]
  show (match (u.ppu.irq != 0) with
    | true => 1 | false => QuickBehind.event_dots (ppuCore gb) best.toNat) = _
  cases (u.ppu.irq != 0)
  · simp only [Bool.false_eq_true, if_false]
    show (match Nat.beq best.toNat DISABLED.toNat with
      | true => DISABLED.toNat
      | false => QuickBehind.dots_until best.toNat u.ppu.cc.toNat
          (QuickBehind.dot_step (ppuCore gb))) = _
    rw [beq64]
    cases hb : best == DISABLED
    · have hne : best ≠ DISABLED := fun c => by
        rw [c] at hb; exact Bool.false_ne_true (hb.symm.trans (beq_iff_eq.mpr rfl))
      simp only [Bool.false_eq_true, if_false]
      rw [dot_step_abs, dots_until_abs _ _ _ hne]
      by_cases h : best ≤ u.ppu.cc
      · simp only [h, if_true]
        rfl
      · simp only [h, if_false]
        rw [UInt64.toNat_div]
    · rfl
  · rfl

end

section
variable {A : Type} [QuickApu A]

private theorem earlier_abs (a b : UInt64) : (earlier a b).toNat = min a.toNat b.toNat := by
  show (if a < b then a else b).toNat = _
  rw [pick_min]; omega

/-- The PPU's event in `next_event_for`. -/
theorem ppu_event_abs (gb : Gb Ppu.Unit A) (ie : UInt8) :
    QuickBehind.ppu_event (ppuCore gb) gb.ppu_irq_hold.toNat gb.ppu_irq_due.toNat ie.toNat =
      (next_ppu_ev gb ie).toNat := by
  let u := gb.ppu
  let ev0 : UInt64 := if u.ppu.lcdc &&& 0x80 == 0 then off_end_of u
    else if ie &&& 0x02 != 0 then stat_event u (u.ppu.evAt EV_M1IRQ) else u.ppu.evAt EV_M1IRQ
  have m : next_ppu_ev gb ie =
      (if gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due < ev0) then gb.ppu_irq_due else ev0) := rfl
  have h0 : (match QuickBehind.lcd_off (ppuCore gb) with
      | true => QuickBehind.off_end (ppuCore gb)
      | false => (match !Nat.beq (Nat.land ie.toNat (2 : UInt8).toNat) (0 : UInt8).toNat with
          | true => QuickBehind.stat_event (ppuCore gb) (PpuIrqs.ev_at (ppuCore gb) 2)
          | false => PpuIrqs.ev_at (ppuCore gb) 2)) = ev0.toNat := by
    have e : PpuIrqs.ev_at (ppuCore gb) 2 = (u.ppu.evAt EV_M1IRQ).toNat := LinkLcd.ev_abs _ _
    rw [lcd_off_abs, off_end_abs, e, stat_event_abs, land8, beq8]
    show (match (u.ppu.lcdc &&& 0x80 == 0) with
        | true => (off_end_of u).toNat
        | false => (match (ie &&& 0x02 != 0) with
            | true => (stat_event u (u.ppu.evAt EV_M1IRQ)).toNat
            | false => (u.ppu.evAt EV_M1IRQ).toNat)) =
      (if (u.ppu.lcdc &&& 0x80 == 0) = true then off_end_of u
        else if (ie &&& 0x02 != 0) = true then stat_event u (u.ppu.evAt EV_M1IRQ)
        else u.ppu.evAt EV_M1IRQ).toNat
    generalize off_end_of u = x
    generalize stat_event u (u.ppu.evAt EV_M1IRQ) = y
    generalize u.ppu.evAt EV_M1IRQ = z
    cases (u.ppu.lcdc &&& 0x80 == 0) <;> cases (ie &&& 0x02 != 0) <;> rfl
  show QuickBehind.with_hold gb.ppu_irq_hold.toNat gb.ppu_irq_due.toNat
    (match QuickBehind.lcd_off (ppuCore gb) with
      | true => QuickBehind.off_end (ppuCore gb)
      | false => (match !Nat.beq (Nat.land ie.toNat (2 : UInt8).toNat) (0 : UInt8).toNat with
          | true => QuickBehind.stat_event (ppuCore gb) (PpuIrqs.ev_at (ppuCore gb) 2)
          | false => PpuIrqs.ev_at (ppuCore gb) 2)) = _
  rw [h0, with_hold_abs, m]

/-- The PPU's tick in `next_event_for`. -/
theorem next_ppu_abs (gb : Gb Ppu.Unit A) (ie : UInt8) (now : UInt64) :
    QuickBehind.next_ppu (ppuCore gb) (next_ppu_ev gb ie).toNat now.toNat gb.tick_phase.toNat =
      (match next_ppu_dot gb ie with
        | some k => dot_tick now gb.tick_phase.toNat k
        | none => DISABLED).toNat := by
  let u := gb.ppu
  have m : next_ppu_dot gb ie =
      (if (u.ppu.irq != 0) = true then some 1
        else if (next_ppu_ev gb ie != DISABLED) = true then
          some (if next_ppu_ev gb ie ≤ u.ppu.cc then 1
            else (next_ppu_ev gb ie - u.ppu.cc + (if u.ppu.ds then 2 else 1) - 1) /
              (if u.ppu.ds then 2 else 1))
        else none) := rfl
  show (match !Nat.beq u.ppu.irq.toNat (0 : UInt8).toNat with
    | true => QuickBehind.dot_tick now.toNat gb.tick_phase.toNat (1 : UInt64).toNat
    | false => (match Nat.beq (next_ppu_ev gb ie).toNat DISABLED.toNat with
        | true => DISABLED.toNat
        | false => QuickBehind.dot_tick now.toNat gb.tick_phase.toNat
            (QuickBehind.dots_until (next_ppu_ev gb ie).toNat u.ppu.cc.toNat
              (QuickBehind.dot_step (ppuCore gb))))) = _
  rw [m, beq8, beq64]
  show (match (u.ppu.irq != 0) with
    | true => QuickBehind.dot_tick now.toNat gb.tick_phase.toNat (1 : UInt64).toNat
    | false => (match (next_ppu_ev gb ie == DISABLED) with
        | true => DISABLED.toNat
        | false => QuickBehind.dot_tick now.toNat gb.tick_phase.toNat
            (QuickBehind.dots_until (next_ppu_ev gb ie).toNat u.ppu.cc.toNat
              (QuickBehind.dot_step (ppuCore gb))))) = _
  cases (u.ppu.irq != 0)
  · simp only [Bool.false_eq_true, if_false]
    cases hb : next_ppu_ev gb ie == DISABLED
    · have hne : next_ppu_ev gb ie ≠ DISABLED := fun c => by
        rw [c] at hb; exact Bool.false_ne_true (hb.symm.trans (beq_iff_eq.mpr rfl))
      have hb' : (next_ppu_ev gb ie != DISABLED) = true := by simp only [bne, hb, Bool.not_false]
      simp only [hb', if_true]
      rw [dot_step_abs, dots_until_abs _ _ _ hne, dot_tick_abs]
      have hm : (next_ppu_ev gb ie).toNat ≠ 18446744073709551615 := fun c =>
        hne (UInt64.toNat_inj.mp (by rw [c]; rfl))
      have := (next_ppu_ev gb ie).toNat_lt
      rw [← dots_until_abs _ _ _ hne]
      dsimp only [QuickBehind.dots_until]
      cases Nat.ble (next_ppu_ev gb ie).toNat u.ppu.cc.toNat
      · exact Nat.le_add_left 1 _
      · exact Nat.le_refl 1
    · have hb' : (next_ppu_ev gb ie != DISABLED) = false := by simp only [bne, hb, Bool.not_true]
      simp only [hb', Bool.false_eq_true, if_false]
  · simp only [if_true]
    exact dot_tick_abs _ _ _ (by decide)

/-- The timer's part: `with_timer` and `with_reload` are the minimum with `next_timer`. -/
theorem next_timer_abs (gb : Gb Ppu.Unit A) (ie : UInt8) (now p : UInt64) :
    QuickBehind.with_reload (absTimer gb.timer) now.toNat
      (QuickBehind.with_timer (absTimer gb.timer) ie.toNat now.toNat
        (QuickBehind.ticks_per_t gb.double_speed) p.toNat) =
      min p.toNat (next_timer gb now ie).toNat := by
  let tpt : UInt64 := if gb.double_speed then 1 else 2
  let t : UInt64 :=
    if ie &&& 0x04 != 0 && gb.timer.tac &&& 4 != 0 then
      match Quick.Timer.until_overflow gb.timer with
      | some n => now + UInt64.ofNat n * tpt
      | none => now + 1
    else DISABLED
  have m : next_timer gb now ie =
      (if gb.timer.reload != .Idle then earlier (now + 1) t else t) := rfl
  have htpt : QuickBehind.ticks_per_t gb.double_speed = tpt.toNat := by
    show (match gb.double_speed with | true => 1 | false => 2) =
      (if gb.double_speed then (1 : UInt64) else 2).toNat
    cases gb.double_speed <;> rfl
  have h1 : ∀ n : UInt64, QuickBehind.tick_after now.toNat n.toNat = (now + n).toNat := by
    intro n; rw [UInt64.toNat_add]; rfl
  have hw : QuickBehind.with_timer (absTimer gb.timer) ie.toNat now.toNat
      (QuickBehind.ticks_per_t gb.double_speed) p.toNat = min p.toNat t.toNat := by
    have c : ((!Nat.beq (Nat.land ie.toNat (4 : UInt8).toNat) (0 : UInt8).toNat) &&
        (!Nat.beq (Nat.land (absTimer gb.timer).tac (4 : UInt8).toNat) (0 : UInt8).toNat)) =
        (ie &&& 0x04 != 0 && gb.timer.tac &&& 4 != 0) := by
      show (_ && !Nat.beq (Nat.land gb.timer.tac.toNat (4 : UInt8).toNat) _) = _
      rw [land8, beq8, land8, beq8]
      rfl
    have o : QuickBehind.overflow_tick (QuickTimer.until_overflow (absTimer gb.timer)) now.toNat
        tpt.toNat = (match Quick.Timer.until_overflow gb.timer with
          | some n => now + UInt64.ofNat n * tpt
          | none => now + 1).toNat := by
      rw [Quick.Timer.until_overflow_abs]
      cases Quick.Timer.until_overflow gb.timer with
      | none => exact h1 1
      | some n =>
        show QuickBehind.tick_after now.toNat ((n * tpt.toNat) % 18446744073709551616) = _
        have e : (n * tpt.toNat) % 18446744073709551616 = (UInt64.ofNat n * tpt).toNat := by
          rw [UInt64.toNat_mul, UInt64.toNat_ofNat', Nat.mod_mul_mod]
        rw [e, h1]
    show (match ((!Nat.beq (Nat.land ie.toNat (4 : UInt8).toNat) (0 : UInt8).toNat) &&
        (!Nat.beq (Nat.land (absTimer gb.timer).tac (4 : UInt8).toNat) (0 : UInt8).toNat)) with
      | true => QuickBehind.earlier p.toNat (QuickBehind.overflow_tick
          (QuickTimer.until_overflow (absTimer gb.timer)) now.toNat
          (QuickBehind.ticks_per_t gb.double_speed))
      | false => p.toNat) = _
    rw [c, htpt, o, earlier_min]
    show _ = min p.toNat (if (ie &&& 0x04 != 0 && gb.timer.tac &&& 4 != 0) = true then
      (match Quick.Timer.until_overflow gb.timer with
        | some n => now + UInt64.ofNat n * tpt
        | none => now + 1) else DISABLED).toNat
    generalize (match Quick.Timer.until_overflow gb.timer with
      | some n => now + UInt64.ofNat n * tpt
      | none => now + 1) = v
    cases (ie &&& 0x04 != 0 && gb.timer.tac &&& 4 != 0)
    · have : p.toNat < 18446744073709551616 := p.toNat_lt
      show p.toNat = min p.toNat 18446744073709551615
      omega
    · rfl
  have r : (GbTimer.overflowed (absTimer gb.timer).reload ||
      GbTimer.reloaded (absTimer gb.timer).reload) = (gb.timer.reload != .Idle) := by
    show (GbTimer.overflowed (absReload gb.timer.reload) ||
      GbTimer.reloaded (absReload gb.timer.reload)) = _
    cases gb.timer.reload <;> rfl
  rw [hw, m]
  show (match (GbTimer.overflowed (absTimer gb.timer).reload ||
      GbTimer.reloaded (absTimer gb.timer).reload) with
    | true => QuickBehind.earlier (min p.toNat t.toNat) (QuickBehind.tick_after now.toNat 1)
    | false => min p.toNat t.toNat) = _
  rw [r, earlier_min, show QuickBehind.tick_after now.toNat 1 = (now + 1).toNat from h1 1]
  cases (gb.timer.reload != .Idle)
  · rfl
  · show min (min p.toNat t.toNat) (now + 1).toNat = min p.toNat (earlier (now + 1) t).toNat
    rw [earlier_abs]; omega

/-- `behind::next_event_for`. `s` is the serial port as the specification sees it (`absSerial`);
only its `active` and `left` are read. -/
theorem next_event_for_abs (gb : Gb Ppu.Unit A) (q : Lag) (ie : UInt8)
    (s : GbConsole.GbSerialCore) (ha : s.active = gb.serial.active)
    (hl : s.left = gb.serial.left.toNat) :
    QuickBehind.next_event_for
      { ppu := ppuCore gb, hold := gb.ppu_irq_hold.toNat, due := gb.ppu_irq_due.toNat,
        timer := absTimer gb.timer, serial := s, double_speed := gb.double_speed,
        synced := q.synced.toNat, phase := gb.tick_phase.toNat } ie.toNat =
      (next_event_for gb q ie).toNat := by
  let tpt : UInt64 := if gb.double_speed then 1 else 2
  let ppu : UInt64 := match next_ppu_dot gb ie with
    | some k => dot_tick q.synced gb.tick_phase.toNat k
    | none => DISABLED
  have m : next_event_for gb q ie =
      earlier (earlier ppu (next_timer gb q.synced ie)) (next_serial gb q.synced ie) := rfl
  show QuickBehind.with_serial s ie.toNat q.synced.toNat
      (QuickBehind.ticks_per_t gb.double_speed)
      (QuickBehind.with_reload (absTimer gb.timer) q.synced.toNat
        (QuickBehind.with_timer (absTimer gb.timer) ie.toNat q.synced.toNat
          (QuickBehind.ticks_per_t gb.double_speed)
          (QuickBehind.next_ppu (ppuCore gb)
            (QuickBehind.ppu_event (ppuCore gb) gb.ppu_irq_hold.toNat gb.ppu_irq_due.toNat
              ie.toNat) q.synced.toNat gb.tick_phase.toNat))) = _
  rw [ppu_event_abs, next_ppu_abs,
    show (match next_ppu_dot gb ie with
      | some k => dot_tick q.synced gb.tick_phase.toNat k
      | none => DISABLED) = ppu from rfl,
    next_timer_abs, m, earlier_abs, earlier_abs]
  have htpt : QuickBehind.ticks_per_t gb.double_speed = tpt.toNat := by
    show (match gb.double_speed with | true => 1 | false => 2) =
      (if gb.double_speed then (1 : UInt64) else 2).toNat
    cases gb.double_speed <;> rfl
  have mul : (gb.serial.left.toNat * tpt.toNat) % 18446744073709551616 =
      gb.serial.left.toNat * tpt.toNat := by
    have := gb.serial.left.toNat_lt
    apply Nat.mod_eq_of_lt
    have : tpt.toNat ≤ 2 := by
      show (if gb.double_speed then (1 : UInt64) else 2).toNat ≤ 2
      cases gb.double_speed <;> decide
    have := Nat.mul_le_mul_left gb.serial.left.toNat this
    omega
  have v : QuickBehind.tick_after q.synced.toNat (gb.serial.left.toNat * tpt.toNat) =
      (q.synced + gb.serial.left.toUInt64 * tpt).toNat := by
    show (q.synced.toNat + gb.serial.left.toNat * tpt.toNat) % 18446744073709551616 = _
    rw [UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64]
    show _ = (_ + (_ % 18446744073709551616)) % 18446744073709551616
    rw [mul]
  have c : ((!Nat.beq (Nat.land ie.toNat (8 : UInt8).toNat) (0 : UInt8).toNat) && s.active) =
      (ie &&& 0x08 != 0 && gb.serial.active) := by
    rw [land8, beq8, ha]
    rfl
  have m2 : next_serial gb q.synced ie =
      (if (ie &&& 0x08 != 0 && gb.serial.active) = true then
        q.synced + gb.serial.left.toUInt64 * tpt else DISABLED) := rfl
  show (match ((!Nat.beq (Nat.land ie.toNat (8 : UInt8).toNat) (0 : UInt8).toNat) && s.active) with
    | true => QuickBehind.earlier (min ppu.toNat (next_timer gb q.synced ie).toNat)
        (QuickBehind.tick_after q.synced.toNat
          (s.left * QuickBehind.ticks_per_t gb.double_speed))
    | false => min ppu.toNat (next_timer gb q.synced ie).toNat) = _
  rw [c, hl, htpt, v, earlier_min, m2]
  generalize q.synced + gb.serial.left.toUInt64 * tpt = w
  have hx : min ppu.toNat (next_timer gb q.synced ie).toNat ≤ 18446744073709551615 := by
    have : ppu.toNat < 18446744073709551616 := ppu.toNat_lt
    omega
  revert hx
  generalize min ppu.toNat (next_timer gb q.synced ie).toNat = x
  intro hx
  cases (ie &&& 0x08 != 0 && gb.serial.active)
  · show x = min x 18446744073709551615
    omega
  · rfl

end

section
variable {P A : Type} [QuickPpu P] [QuickApu A]

/-- `behind::cart_sync`: the cartridge it leaves is the specification's. -/
theorem cart_sync_abs (gb : Gb P A) (q : Lag) :
    Cart.absCart (cart_sync q gb).2.cart =
      QuickBehind.cart_ticks
        (QuickBehind.cart_periods gb.tick_phase.toNat q.synced.toNat q.cart_at.toNat
          gb.counters.ticks.toNat)
        (Cart.absCart gb.cart) ∧
      (cart_sync q gb).1 = { q with cart_at := gb.counters.ticks } := by
  have hn : Nat.beq gb.counters.ticks.toNat q.cart_at.toNat = (gb.counters.ticks == q.cart_at) := by
    rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt64.toNat_inj]
  unfold cart_sync
  dsimp only [QuickBehind.cart_periods]
  rw [hn]
  cases h : gb.counters.ticks == q.cart_at
  · simp only [Bool.false_eq_true, if_false]
    refine ⟨?_, trivial⟩
    have len : (gb.counters.ticks.toNat + 18446744073709551616 - q.cart_at.toNat) %
        18446744073709551616 = (gb.counters.ticks - q.cart_at).toNat := by
      have := q.cart_at.toNat_lt
      have := gb.counters.ticks.toNat_lt
      rw [UInt64.toNat_sub]; omega
    rw [len, phase_at_abs, hits_256, cart_ticks_abs]
  · simp only [if_true]
    refine ⟨rfl, ?_⟩
    have e : gb.counters.ticks = q.cart_at := beq_iff_eq.mp h
    rw [e]

end

end Ratboy.Quick.Behind
