/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkAbs
import RatboyModel.Gb.FlagsLink
/-! `Gb::cycle` = `Machine.cycle`: the model's functions of `clock.rt` and `lib.rt` are the exported
specifications of `crates/gb/specs/GbClock.antt`, through `absG` and the model's operations as
dictionaries (`portOf`, `coreOf`, `apuOf`), for every PPU and APU. With the Rattle contracts
(`ensures machine` in `clock.rt`, `lib.rt`), which state the same specifications with the chips'
own specifications as dictionaries, the emulator's `Gb::cycle` and `Machine.cycle` are one
function, up to the chips' links. -/

namespace Ratboy.Machine.Link

open Ratboy.Gb RatboyModel.Spec

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- Splits the `if`s of a record-building function and rewrites the same `if`s in the goal's
other side with the branch taken; closes each branch by `rfl`. -/
local macro "frame_split" : tactic =>
  `(tactic| (repeat' (split <;> rename_i h <;>
      (try simp only [if_pos h]) <;> (try simp only [if_neg h]))) <;> rfl)

/-- What `take_ppu_irqs` changes. -/
private theorem take_ppu_irqs_shape (gb : Gb P A) :
    Clock.take_ppu_irqs gb =
      { gb with ppu := (DmaPpu.irq_lines gb.ppu).1,
                iflag := (Clock.take_ppu_irqs gb).iflag,
                ppu_irq_hold := (Clock.take_ppu_irqs gb).ppu_irq_hold,
                ppu_irq_due := (Clock.take_ppu_irqs gb).ppu_irq_due,
                irq_time := (Clock.take_ppu_irqs gb).irq_time } := by
  unfold Clock.take_ppu_irqs
  dsimp only
  frame_split

theorem take_ppu_irqs_link (gb : Gb P A) :
    absG (Clock.take_ppu_irqs gb) = GbClock.take_ppu_irqs (portOf P) (absG gb) := by
  have hb : Nat.land (DmaPpu.irq_lines gb.ppu).2.toNat 3 =
      ((DmaPpu.irq_lines gb.ppu).2 &&& 0x03).toNat := by
    rw [UInt8.toNat_and]; rfl
  have e : GbIrq.ppu_irqs (GbIrq.flags_of gb.iflag.toNat gb.ppu_irq_hold.toNat gb.ppu_irq_due.toNat
        gb.irq_time.toNat) (DmaPpu.irq_cc gb.ppu).toNat (Nat.land (DmaPpu.irq_lines gb.ppu).2.toNat 3)
        (DmaPpu.cc (DmaPpu.irq_lines gb.ppu).1).toNat = absFlags (Clock.take_ppu_irqs gb) := by
    rw [(take_ppu_irqs_abs gb).1, hb]; rfl
  rw [take_ppu_irqs_shape gb]
  unfold GbClock.take_ppu_irqs GbClock.ppu_irqs_now GbClock.apply_ppu_irqs
  simp only [portOf]
  show _ = GbClock.with_flags _ (GbIrq.ppu_irqs (GbIrq.flags_of gb.iflag.toNat gb.ppu_irq_hold.toNat
    gb.ppu_irq_due.toNat gb.irq_time.toNat) (DmaPpu.irq_cc gb.ppu).toNat
    (Nat.land (DmaPpu.irq_lines gb.ppu).2.toNat 3) (DmaPpu.cc (DmaPpu.irq_lines gb.ppu).1).toNat)
  rw [e]
  rfl


theorem counter_t_link (gb : Gb P A) (ok : SerialOk gb.serial) :
    absG (Clock.counter_t gb) = GbClock.counter_t (absG gb) := by
  have k := counter_t_abs gb ok
  have shape : Clock.counter_t gb =
      { gb with timer := (Clock.counter_t gb).timer, serial := (Clock.counter_t gb).serial,
                iflag := (Clock.counter_t gb).iflag } := by
    unfold Clock.counter_t Clock.apply_edges
    frame_split
  rw [shape]
  unfold GbClock.counter_t
  show _ = { absG gb with timer := GbIrq.counter_timer (Timer.absTimer gb.timer) gb.stop_mode,
                           serial := GbIrq.counter_serial (absSerial gb.serial) gb.stop_mode,
                           iflag := GbIrq.counter_if gb.iflag.toNat (Timer.absTimer gb.timer) (absSerial gb.serial) gb.stop_mode }
  rw [← k.1, ← k.2.1, ← k.2.2.1]
  rfl

#print axioms take_ppu_irqs_link
#print axioms counter_t_link

end Ratboy.Machine.Link
