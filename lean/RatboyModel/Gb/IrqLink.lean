/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Irq
import RatboyModel.Timer.Link
import RatboyModel.Spec.GbIrq
/-! The IE/IF model is the specification. `crates/gb` proves `apply_edges`, `write_if`, `ack_irq`
and the CPU's view of IE & IF against `crates/gb/specs/GbIrq.antt` (exported to
`RatboyModel.Spec.GbIrq`); here the model's functions are proved equal to the same.
The model has only the timer's part of the latches, as the specification does. -/

namespace Ratboy.Gb

open RatboyModel
open RatboyModel.Prelude
open RatboyModel.Spec
open Ratboy.Timer (absTimer)

private theorem and8 (x y : UInt8) : (x &&& y).toNat = Nat.land x.toNat y.toNat := by
  rw [UInt8.toNat_and]; rfl
private theorem or8 (x y : UInt8) : (x ||| y).toNat = Nat.lor x.toNat y.toNat := by
  rw [UInt8.toNat_or]; rfl

private theorem not8_all : ∀ n < 256, (~~~(UInt8.ofNat n)).toNat = 255 - n := by
  set_option maxRecDepth 4000 in decide

private theorem not8 (x : UInt8) : (~~~x).toNat = 255 - x.toNat := by
  have h := not8_all x.toNat x.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

theorem request_abs (s : Irqs) (irq : Bool) (bit : UInt8) :
    (s.request irq bit).iflag.toNat = GbIrq.request s.iflag.toNat irq bit.toNat ∧
    (s.request irq bit).ie = s.ie ∧ (s.request irq bit).timer = s.timer := by
  cases irq
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨or8 _ _, rfl, rfl⟩

/-- `clock.rt` `apply_edges`. -/
theorem apply_edges_abs (s : Irqs) (e : Ratboy.Timer.Edges) :
    (s.apply_edges e).iflag.toNat = GbIrq.request s.iflag.toNat e.irq 4 ∧
    (s.apply_edges e).ie = s.ie ∧ (s.apply_edges e).timer = s.timer :=
  request_abs s e.irq 0x04

/-- What the CPU is shown (`clock.rt` `shown`). -/
theorem pending_abs (s : Irqs) : s.pending.toNat = GbIrq.pending s.ie.toNat s.iflag.toNat := by
  show (s.ie &&& s.iflag &&& 0x1F).toNat = Nat.land (Nat.land s.ie.toNat s.iflag.toNat) 31
  rw [and8, and8]; rfl

theorem read_if_abs (s : Irqs) : s.read_if.toNat = GbIrq.read_if s.iflag.toNat := by
  show (0xE0 ||| s.iflag).toNat = Nat.lor 224 s.iflag.toNat
  rw [or8]; rfl

/-- The timer side of the latches: the model's condition is the specification's `due`. -/
theorem due_abs (t : Ratboy.Timer.Timer) (lim : Nat) :
    (t.reload == .Overflowed && !t.irq_sent && decide (t.reload_t.toNat ≤ lim)) =
      GbIrq.due (absTimer t) lim := by
  have le : decide (t.reload_t.toNat ≤ lim) = Nat.ble t.reload_t.toNat lim := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]
  rw [le]
  obtain ⟨c, tima, tma, tac, r, rt, sent⟩ := t
  cases r <;> rfl

private theorem mark_abs (t : Ratboy.Timer.Timer) (lim : Nat) :
    absTimer (if (t.reload == .Overflowed && !t.irq_sent && decide (t.reload_t.toNat ≤ lim)) = true
        then { t with irq_sent := true } else t) = GbIrq.mark_due (absTimer t) lim := by
  rw [due_abs]
  unfold GbIrq.mark_due
  dsimp only
  cases GbIrq.due (absTimer t) lim <;> rfl

/-- `bus.rt` `write_if`: the timer, IF and IE. -/
theorem write_if_abs (s : Irqs) (v : UInt8) (double_speed : Bool) :
    absTimer (s.write_if v double_speed).timer =
      GbIrq.write_if_timer (absTimer s.timer) double_speed ∧
    (s.write_if v double_speed).iflag.toNat = GbIrq.write_if_value v.toNat ∧
    (s.write_if v double_speed).ie = s.ie := by
  refine ⟨?_, ?_, rfl⟩
  · have l : (if double_speed = true then 2 else 1) + 1 = GbIrq.write_if_lim double_speed := by
      cases double_speed <;> rfl
    show absTimer (if (s.timer.reload == .Overflowed && !s.timer.irq_sent &&
        decide (s.timer.reload_t.toNat ≤ (if double_speed = true then 2 else 1) + 1)) = true
        then { s.timer with irq_sent := true } else s.timer) = _
    rw [mark_abs, l]; rfl
  · show (v &&& 0x1F).toNat = Nat.land v.toNat 31
    rw [and8]; rfl

/-- `clock.rt` `ack_timer` followed by `clear_if`: the model's `ack_irq`. -/
theorem ack_irq_abs (s : Irqs) (cgb : Bool) (mask : UInt8) :
    absTimer (s.ack_irq cgb mask).timer = GbIrq.ack_timer (absTimer s.timer) cgb ∧
    (s.ack_irq cgb mask).iflag.toNat =
      GbIrq.clear (GbIrq.ack_latched s.iflag.toNat (absTimer s.timer) cgb) mask.toNat ∧
    (s.ack_irq cgb mask).ie = s.ie := by
  have l : (if cgb = true then 4 else 3) = GbIrq.ack_lim cgb := by cases cgb <;> rfl
  have d := due_abs s.timer (GbIrq.ack_lim cgb)
  unfold Irqs.ack_irq
  dsimp only
  rw [l]
  refine ⟨?_, ?_, ?_⟩
  · have m := mark_abs s.timer (GbIrq.ack_lim cgb)
    show _ = GbIrq.mark_due (absTimer s.timer) (GbIrq.ack_lim cgb)
    rw [← m]
    cases s.timer.reload == .Overflowed && !s.timer.irq_sent &&
      decide (s.timer.reload_t.toNat ≤ GbIrq.ack_lim cgb) <;> rfl
  · unfold GbIrq.clear GbIrq.ack_latched
    dsimp only
    rw [← d]
    cases s.timer.reload == .Overflowed && !s.timer.irq_sent &&
        decide (s.timer.reload_t.toNat ≤ GbIrq.ack_lim cgb) with
    | false =>
      show (s.iflag &&& ~~~mask).toNat = Nat.land s.iflag.toNat (255 - mask.toNat)
      rw [and8, not8]
    | true =>
      show ((s.iflag ||| 0x04) &&& ~~~mask).toNat =
        Nat.land (Nat.lor s.iflag.toNat 4) (255 - mask.toNat)
      rw [and8, or8, not8]; rfl
  · cases s.timer.reload == .Overflowed && !s.timer.irq_sent &&
      decide (s.timer.reload_t.toNat ≤ GbIrq.ack_lim cgb) <;> rfl

end Ratboy.Gb
