/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.IrqLink
import RatboyModel.Gb.ConsoleLink
import RatboyModel.Gb.ClockTick
import RatboyModel.Gb.Clock
import RatboyModel.Gb.Bus
/-! IF across the whole console model: the serial port's and the PPU's requests, the counter's
part of a T-cycle and the address decode of the timer and interrupt registers, proved equal to
`crates/gb/specs/GbIrq.antt`, which `crates/gb` proves of `serial.rt` `tick`, `clock.rt`
`latch_serial`, `ack_timer`, `apply_ppu_irqs`, `release_held`, `counter_t` and `bus.rt`
`write_if`, `write_irq_register`, `read_irq_register`.

What the PPU answers (`irq_cc`, `irq_lines`, `cc`) is an input of the specification. -/

namespace Ratboy.Gb

open RatboyModel
open RatboyModel.Prelude
open RatboyModel.Spec
open Ratboy.Timer (absTimer absEdges)

/-! ## The serial port -/

/-- A running transfer has T-cycles left, and not absurdly many (`serial_tick_eq` asks this; the
Rust subtraction aborts at 0). `serial_ok_*` below: every operation of the port keeps it. -/
def SerialOk (s : Serial) : Prop := s.active = true → 0 < s.left.toNat ∧ s.left.toNat < 2147483648

theorem serial_ok_idle : SerialOk Serial.idle := fun h => absurd h Bool.false_ne_true

/-- A latch sets `left` to 1. -/
theorem serial_ok_one (s : Serial) : SerialOk { s with left := 1 } := fun _ => by
  show 0 < (1 : UInt32).toNat ∧ (1 : UInt32).toNat < 2147483648
  decide

/-! ### Every transfer is in bounds

`SerialOk` is not kept by a DIV write at its upper end, so the invariant of the machine is the
tighter `SerialBound`: the longest transfer is 4096 T-cycles. It holds at power-on
(`serial_bound_idle`), is kept by every change of the port (`tick`, the SC write, the DIV write's
realignment, the latch) and gives `SerialOk`. -/

def SerialBound (s : Serial) : Prop := s.active = true → 0 < s.left.toNat ∧ s.left.toNat ≤ 4096

theorem serial_ok_of_bound (s : Serial) (h : SerialBound s) : SerialOk s := fun a =>
  ⟨(h a).1, by have := (h a).2; omega⟩

theorem serial_bound_idle : SerialBound Serial.idle := fun h => absurd h Bool.false_ne_true

theorem serial_bound_one (s : Serial) : SerialBound { s with left := 1 } := fun _ => by
  show 0 < (1 : UInt32).toNat ∧ (1 : UInt32).toNat ≤ 4096
  decide

private theorem shift_keeps (target : UInt8) : ∀ (fuel : Nat) (s : Serial),
    (Serial.shift_to target fuel s).left = s.left ∧
    (Serial.shift_to target fuel s).active = s.active := by
  intro fuel
  induction fuel with
  | zero => intro s; exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro s
    unfold Serial.shift_to
    by_cases h : s.cnt > target
    · simp only [h, ↓reduceIte]; exact ih _
    · simp only [h, ↓reduceIte]; exact ⟨trivial, trivial⟩

attribute [local irreducible] Serial.shift_to in
theorem serial_bound_tick (s : Serial) (h : SerialBound s) : SerialBound s.tick.1 := by
  have both : s.active = false ∨ s.active = true := by cases s.active <;> simp
  rcases both with a | a
  · have e : s.tick.1 = s := by
      unfold Serial.tick
      rw [if_pos (by rw [a]; rfl)]
    rw [e]; exact h
  · have b := h a
    have dec : (s.left - 1).toNat = s.left.toNat - 1 := by
      have := s.left.toNat_lt
      simp only [UInt32.toNat_sub, UInt32.toNat_one]; omega
    have k := shift_keeps (({ s with left := s.left - 1 } : Serial).cnt_for (s.left - 1)) 256
      { s with left := s.left - 1 }
    generalize e2 : Serial.shift_to (({ s with left := s.left - 1 } : Serial).cnt_for (s.left - 1))
      256 { s with left := s.left - 1 } = s2 at k
    have e : s.tick.1 = if (s2.left == 0) = true
        then { s2 with active := false, sc := s2.sc &&& 0x7F } else s2 := by
      unfold Serial.tick
      rw [if_neg (by rw [a]; decide)]
      dsimp only
      rw [e2]
      cases s2.left == 0 <;> rfl
    rw [e]
    cases z : s2.left == 0 with
    | true => exact fun x => absurd x Bool.false_ne_true
    | false =>
      intro _
      have l : s2.left.toNat = s.left.toNat - 1 := by rw [k.1]; exact dec
      have nz : s2.left.toNat ≠ 0 := by
        intro n
        have : s2.left = 0 := UInt32.toNat_inj.mp n
        rw [this] at z; exact absurd z (by decide)
      show 0 < s2.left.toNat ∧ s2.left.toNat ≤ 4096
      exact ⟨by omega, by omega⟩

theorem serial_bound_write_sc (s : Serial) (v : UInt8) (cgb : Bool) (counter : UInt16) :
    SerialBound (s.write_sc v cgb counter).1 := by
  unfold Serial.write_sc
  dsimp only
  cases v &&& 0x81 != 0x81 with
  | true => exact fun x => absurd x Bool.false_ne_true
  | false =>
    intro _
    have c := counter.toNat_lt
    have u : counter.toUInt32.toNat = counter.toNat := by simp
    cases cgb && v &&& 0x02 != 0
    · show 0 < (8 * 512 - counter.toUInt32 % 0x100 : UInt32).toNat ∧
        (8 * 512 - counter.toUInt32 % 0x100 : UInt32).toNat ≤ 4096
      have m : (counter.toUInt32 % 0x100).toNat = counter.toNat % 256 := by
        rw [UInt32.toNat_mod, u]; rfl
      have : (8 * 512 - counter.toUInt32 % 0x100 : UInt32).toNat = 4096 - counter.toNat % 256 := by
        rw [UInt32.toNat_sub, m, show (8 * 512 : UInt32).toNat = 4096 from rfl]; omega
      exact ⟨by omega, by omega⟩
    · show 0 < (8 * 16 - counter.toUInt32 % 8 : UInt32).toNat ∧
        (8 * 16 - counter.toUInt32 % 8 : UInt32).toNat ≤ 4096
      have m : (counter.toUInt32 % 8).toNat = counter.toNat % 8 := by
        rw [UInt32.toNat_mod, u]; rfl
      have : (8 * 16 - counter.toUInt32 % 8 : UInt32).toNat = 128 - counter.toNat % 8 := by
        rw [UInt32.toNat_sub, m, show (8 * 16 : UInt32).toNat = 128 from rfl]; omega
      exact ⟨by omega, by omega⟩

theorem serial_bound_div_reset (s : Serial) (h : SerialBound s) : SerialBound s.div_reset := by
  have e := div_reset_eq s
  intro a
  have act : s.active = true := by
    have : (GbConsole.div_reset (absSerial s)).active = s.active := by
      unfold GbConsole.div_reset
      dsimp only
      cases (Bool.not (absSerial s).active || Nat.beq (absSerial s).left 0) <;> rfl
    have x : (absSerial s.div_reset).active = true := a
    rw [e, this] at x
    exact x
  have b := h act
  have l : s.div_reset.left.toNat = (GbConsole.div_reset (absSerial s)).left :=
    congrArg GbConsole.GbSerialCore.left e
  rw [l]
  unfold GbConsole.div_reset
  dsimp only
  have nz : (Bool.not (absSerial s).active || Nat.beq (absSerial s).left 0) = false := by
    have z : Nat.beq s.left.toNat 0 = false := by
      cases w : Nat.beq s.left.toNat 0 with
      | false => rfl
      | true => have := Nat.eq_of_beq_eq_true w; omega
    show (Bool.not s.active || Nat.beq s.left.toNat 0) = false
    rw [act, z]; rfl
  rw [nz]
  show 0 < GbConsole.at_least_one (GbConsole.realigned (absSerial s)) ∧
    GbConsole.at_least_one (GbConsole.realigned (absSerial s)) ≤ 4096
  have al : GbConsole.align (absSerial s) = 8 ∨ GbConsole.align (absSerial s) = 256 := by
    unfold GbConsole.align
    dsimp only
    cases (absSerial s).fast <;> simp
  have r : GbConsole.realigned (absSerial s) ≤ 4096 := by
    have left : (absSerial s).left = s.left.toNat := rfl
    unfold GbConsole.realigned
    dsimp only
    unfold GbConsole.off_phase
    dsimp only
    rw [left]
    rcases al with al | al <;> rw [al] <;>
    · split <;> omega
  unfold GbConsole.at_least_one
  cases w : Nat.beq (GbConsole.realigned (absSerial s)) 0 with
  | true => simp only [w]; exact ⟨by omega, by omega⟩
  | false =>
    have : GbConsole.realigned (absSerial s) ≠ 0 := by
      intro n
      rw [n] at w; exact absurd w (by decide)
    simp only [w]; exact ⟨by omega, by omega⟩

/-- A transfer due within `lim` T-cycles ends now: the state, and IF. -/
private theorem latch_abs (s : Serial) (iflag : UInt8) (lim : UInt32) :
    let due := s.active && decide (s.left ≤ lim)
    let t := ({ s with left := 1 } : Serial).tick
    absSerial (if due = true then t.1 else s) = GbIrq.latch_serial (absSerial s) lim.toNat ∧
    (if due = true then (if t.2 = true then iflag ||| 0x08 else iflag) else iflag).toNat =
      GbIrq.latch_serial_if iflag.toNat (absSerial s) lim.toNat := by
  intro due t
  have d : due = GbIrq.serial_due (absSerial s) lim.toNat := by
    have le : decide (s.left ≤ lim) = Nat.ble s.left.toNat lim.toNat := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq, UInt32.le_iff_toNat_le]
    show (s.active && decide (s.left ≤ lim)) = (s.active && Nat.ble s.left.toNat lim.toNat)
    rw [le]
  have k := serial_tick_eq { s with left := 1 } (serial_ok_one s)
  have e : absSerial { s with left := 1 } = { absSerial s with left := 1 } := rfl
  rw [e] at k
  unfold GbIrq.latch_serial GbIrq.latch_serial_if GbIrq.request
  dsimp only
  rw [← d]
  cases h : due with
  | false => exact ⟨rfl, rfl⟩
  | true =>
    have act : s.active = true := by
      have : (s.active && decide (s.left ≤ lim)) = true := h
      exact (Bool.and_eq_true _ _ ▸ this).1
    have done : GbIrq.serial_done { absSerial s with left := 1 } = true := by
      show (s.active && Nat.beq (1 - 1) 0) = true
      rw [act]; rfl
    have t2 : t.2 = true := k.2.trans done
    refine ⟨k.1, ?_⟩
    simp only [↓reduceIte, t2, done, Bool.true_and]
    show (iflag ||| 0x08).toNat = Nat.lor iflag.toNat 8
    rw [UInt8.toNat_or]; rfl

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- `clock.rt` `latch_serial` as the acknowledge calls it. -/
theorem ack_serial_abs (gb : Gb P A) (cgb : UInt32) :
    absSerial (Clock.ack_serial gb cgb).serial =
      GbIrq.latch_serial (absSerial gb.serial) (3 + cgb).toNat ∧
    (Clock.ack_serial gb cgb).iflag.toNat =
      GbIrq.latch_serial_if gb.iflag.toNat (absSerial gb.serial) (3 + cgb).toNat ∧
    (Clock.ack_serial gb cgb).timer = gb.timer ∧ (Clock.ack_serial gb cgb).ie = gb.ie := by
  have k := latch_abs gb.serial gb.iflag (3 + cgb)
  unfold Clock.ack_serial
  cases h : (gb.serial.active && decide (gb.serial.left ≤ 3 + cgb)) with
  | false =>
    simp only [h, Bool.false_eq_true, ↓reduceIte] at k ⊢
    exact ⟨k.1, k.2, trivial, trivial⟩
  | true =>
    simp only [h, ↓reduceIte] at k ⊢
    exact ⟨k.1, k.2, trivial, trivial⟩

/-- The serial part of `write_if`. -/
theorem write_if_serial_abs (gb : Gb P A) (ahead : UInt32) :
    absSerial (write_if_serial gb ahead).serial =
      GbIrq.latch_serial (absSerial gb.serial) ahead.toNat ∧
    (write_if_serial gb ahead).iflag.toNat =
      GbIrq.latch_serial_if gb.iflag.toNat (absSerial gb.serial) ahead.toNat ∧
    (write_if_serial gb ahead).timer = gb.timer ∧ (write_if_serial gb ahead).ie = gb.ie := by
  have k := latch_abs gb.serial gb.iflag ahead
  unfold write_if_serial
  cases h : (gb.serial.active && decide (gb.serial.left ≤ ahead)) with
  | false =>
    simp only [h, Bool.false_eq_true, ↓reduceIte] at k ⊢
    exact ⟨k.1, k.2, trivial, trivial⟩
  | true =>
    simp only [h, ↓reduceIte] at k ⊢
    exact ⟨k.1, k.2, trivial, trivial⟩

/-! ## The PPU's requests -/

def absFlags (gb : Gb P A) : GbIrq.GbFlagsCore :=
  { iflag := gb.iflag.toNat, hold := gb.ppu_irq_hold.toNat, hold_due := gb.ppu_irq_due.toNat,
    irq_time := gb.irq_time.toNat }

private theorem beq0_8 (x : UInt8) : (x != 0) = !Nat.beq x.toNat 0 := by
  cases h : Nat.beq x.toNat 0 with
  | true =>
    have : x = 0 := UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true h)
    rw [this]; rfl
  | false =>
    cases h2 : x == 0 with
    | false => show (!(x == 0)) = true; rw [h2]; rfl
    | true => rw [eq_of_beq h2] at h; exact absurd h (by decide)

private theorem bne64 (x y : UInt64) : (x != y) = !Nat.beq x.toNat y.toNat := by
  cases h : Nat.beq x.toNat y.toNat with
  | true =>
    have : x = y := UInt64.toNat_inj.mp (Nat.eq_of_beq_eq_true h)
    rw [this]; simp
  | false =>
    cases h2 : x == y with
    | false => show (!(x == y)) = true; rw [h2]; rfl
    | true =>
      rw [eq_of_beq h2] at h
      have : Nat.beq y.toNat y.toNat = true := Nat.beq_eq ▸ rfl
      rw [this] at h; exact absurd h (by decide)

private theorem timed_eq (due : UInt64) :
    (due != 0 && due != 0xFFFFFFFFFFFFFFFF) = GbIrq.timed due.toNat := by
  unfold GbIrq.timed
  rw [bne64, bne64]; rfl

private theorem gt64 (a b : UInt64) : decide (a > b) = Nat.blt b.toNat a.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.blt_eq]
  exact UInt64.lt_iff_toNat_lt

private theorem ge64 (a b : UInt64) : decide (a ≥ b) = Nat.ble b.toNat a.toNat := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]
  exact UInt64.le_iff_toNat_le

/-- `clock.rt` `take_ppu_irqs` (`apply_ppu_irqs` on what the PPU answers). -/
theorem take_ppu_irqs_abs (gb : Gb P A) :
    let due := DmaPpu.irq_cc gb.ppu
    let r := DmaPpu.irq_lines gb.ppu
    absFlags (Clock.take_ppu_irqs gb) =
      GbIrq.ppu_irqs (absFlags gb) due.toNat (r.2 &&& 0x03).toNat (DmaPpu.cc r.1).toNat ∧
    (Clock.take_ppu_irqs gb).timer = gb.timer ∧ (Clock.take_ppu_irqs gb).serial = gb.serial ∧
    (Clock.take_ppu_irqs gb).ie = gb.ie := by
  intro due r
  let now := DmaPpu.cc r.1
  let bits := r.2 &&& 0x03
  let g0 : Gb P A := { gb with ppu := r.1 }
  let asked : Gb P A :=
    if (bits != 0) = true then
      (if (due != 0 && due != 0xFFFFFFFFFFFFFFFF && decide (due > now)) = true then
        { g0 with ppu_irq_hold := g0.ppu_irq_hold ||| bits, ppu_irq_due := due }
      else
        { g0 with
          iflag := g0.iflag ||| bits
          irq_time := if (due != 0 && due != 0xFFFFFFFFFFFFFFFF) = true then due else now })
    else g0
  have cc : DmaPpu.cc asked.ppu = now := by
    dsimp only [asked]; split
    · split <;> rfl
    · rfl
  have shape : Clock.take_ppu_irqs gb =
      if (asked.ppu_irq_hold != 0 && decide (now ≥ asked.ppu_irq_due)) = true then
        { asked with
          iflag := asked.iflag ||| asked.ppu_irq_hold
          ppu_irq_hold := 0
          irq_time := asked.ppu_irq_due }
      else asked := by
    rw [← cc]; rfl
  have kept : asked.timer = gb.timer ∧ asked.serial = gb.serial ∧ asked.ie = gb.ie := by
    dsimp only [asked]; split
    · split <;> exact ⟨rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl⟩
  have o8 : ∀ x y : UInt8, (x ||| y).toNat = Nat.lor x.toNat y.toNat := by
    intro x y; rw [UInt8.toNat_or]; rfl
  have a : absFlags asked = GbIrq.asked (absFlags gb) due.toNat bits.toNat now.toNat := by
    unfold GbIrq.asked
    dsimp only [asked]
    rw [beq0_8, timed_eq, gt64]
    show _ = (match Bool.not (Nat.beq bits.toNat 0) with
      | true => match GbIrq.timed due.toNat && Nat.blt now.toNat due.toNat with
        | true => { absFlags gb with
            hold := Nat.lor gb.ppu_irq_hold.toNat bits.toNat, hold_due := due.toNat }
        | false => { absFlags gb with
            iflag := Nat.lor gb.iflag.toNat bits.toNat,
            irq_time := match GbIrq.timed due.toNat with | true => due.toNat | false => now.toNat }
      | false => absFlags gb)
    cases Nat.beq bits.toNat 0 with
    | true => rfl
    | false =>
      cases h : GbIrq.timed due.toNat && Nat.blt now.toNat due.toNat with
      | true =>
        show absFlags (P := P) (A := A)
            { g0 with ppu_irq_hold := g0.ppu_irq_hold ||| bits, ppu_irq_due := due } = _
        show ({ absFlags gb with
            hold := (gb.ppu_irq_hold ||| bits).toNat, hold_due := due.toNat } : GbIrq.GbFlagsCore) = _
        rw [o8]
        rfl
      | false =>
        show ({ absFlags gb with
            iflag := (gb.iflag ||| bits).toNat,
            irq_time := (if GbIrq.timed due.toNat = true then due else now).toNat } :
          GbIrq.GbFlagsCore) = _
        rw [o8]
        cases GbIrq.timed due.toNat <;> rfl
  have m : absFlags (Clock.take_ppu_irqs gb) = GbIrq.matured (absFlags asked) now.toNat := by
    rw [shape]
    unfold GbIrq.matured
    dsimp only
    rw [beq0_8, ge64]
    show _ = (match Bool.not (Nat.beq asked.ppu_irq_hold.toNat 0) &&
        Nat.ble asked.ppu_irq_due.toNat now.toNat with
      | true => { absFlags asked with
          iflag := Nat.lor asked.iflag.toNat asked.ppu_irq_hold.toNat, hold := 0,
          irq_time := asked.ppu_irq_due.toNat }
      | false => absFlags asked)
    cases !Nat.beq asked.ppu_irq_hold.toNat 0 && Nat.ble asked.ppu_irq_due.toNat now.toNat with
    | false => rfl
    | true =>
      show ({ absFlags asked with
          iflag := (asked.iflag ||| asked.ppu_irq_hold).toNat, hold := 0,
          irq_time := asked.ppu_irq_due.toNat } : GbIrq.GbFlagsCore) = _
      rw [o8]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [m, a]; rfl
  · rw [shape]; split <;> exact kept.1
  · rw [shape]; split <;> exact kept.2.1
  · rw [shape]; split <;> exact kept.2.2

/-- **The acknowledge**, the whole of `ack_irq`: the serial and timer latches, the PPU's
requests after it is synced two T-cycles ahead, the held ones, and the cleared bit. -/
theorem ack_irq_full_abs (gb : Gb P A) (mask : UInt8) :
    let cgb : UInt32 := if gb.config.is_cgb then 1 else 0
    let g1 := Clock.ack_timer (Clock.ack_serial gb cgb) cgb
    let synced : Gb P A := { g1 with ppu := PpuPort.sync_ahead g1.ppu 2 }
    let g2 := Clock.take_ppu_irqs synced
    (Clock.ack_irq gb mask).iflag.toNat =
      GbIrq.clear (GbIrq.released g2.iflag.toNat g2.ppu_irq_hold.toNat) mask.toNat ∧
    (Clock.ack_irq gb mask).ppu_irq_hold = 0 ∧
    (Clock.ack_irq gb mask).timer = g1.timer ∧ (Clock.ack_irq gb mask).serial = g1.serial ∧
    (Clock.ack_irq gb mask).ie = g1.ie := by
  intro cgb g1 synced g2
  have t := take_ppu_irqs_abs synced
  have nm : (~~~mask).toNat = 255 - mask.toNat := by
    have all : ∀ n < 256, (~~~(UInt8.ofNat n)).toNat = 255 - n := by
      set_option maxRecDepth 4000 in decide
    have h := all mask.toNat mask.toNat_lt
    rwa [UInt8.ofNat_toNat] at h
  let g3 : Gb P A :=
    if (g2.ppu_irq_hold != 0) = true then
      { g2 with iflag := g2.iflag ||| g2.ppu_irq_hold, ppu_irq_hold := 0 }
    else g2
  have shape : Clock.ack_irq gb mask = { g3 with iflag := g3.iflag &&& ~~~mask } := rfl
  have rel : g3.iflag.toNat = GbIrq.released g2.iflag.toNat g2.ppu_irq_hold.toNat ∧
      g3.ppu_irq_hold = 0 ∧ g3.timer = g2.timer ∧ g3.serial = g2.serial ∧ g3.ie = g2.ie := by
    dsimp only [g3]
    unfold GbIrq.released
    dsimp only
    rw [beq0_8]
    show _ ∧ _
    cases h : Nat.beq g2.ppu_irq_hold.toNat 0 with
    | true =>
      have z : g2.ppu_irq_hold = 0 := UInt8.toNat_inj.mp (Nat.eq_of_beq_eq_true h)
      exact ⟨rfl, z, rfl, rfl, rfl⟩
    | false =>
      refine ⟨?_, rfl, rfl, rfl, rfl⟩
      show (g2.iflag ||| g2.ppu_irq_hold).toNat = Nat.lor g2.iflag.toNat g2.ppu_irq_hold.toNat
      rw [UInt8.toNat_or]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [shape]
    show (g3.iflag &&& ~~~mask).toNat = _
    unfold GbIrq.clear
    dsimp only
    rw [← rel.1, UInt8.toNat_and, nm]; rfl
  · rw [shape]; exact rel.2.1
  · rw [shape]; exact rel.2.2.1.trans t.2.1
  · rw [shape]; exact rel.2.2.2.1.trans t.2.2.1
  · rw [shape]; exact rel.2.2.2.2.trans t.2.2.2

/-! ## The counter's part of a T-cycle -/

/-- `clock.rt` `counter_t`. -/
theorem counter_t_abs (gb : Gb P A) (ok : SerialOk gb.serial) :
    absTimer (Clock.counter_t gb).timer =
      GbIrq.counter_timer (absTimer gb.timer) gb.stop_mode ∧
    absSerial (Clock.counter_t gb).serial =
      GbIrq.counter_serial (absSerial gb.serial) gb.stop_mode ∧
    (Clock.counter_t gb).iflag.toNat =
      GbIrq.counter_if gb.iflag.toNat (absTimer gb.timer) (absSerial gb.serial) gb.stop_mode ∧
    (Clock.counter_t gb).ie = gb.ie := by
  have tk := Ratboy.Timer.tick_abs gb.timer (Ratboy.Timer.apu_bit gb.double_speed) 0
  have sk := serial_tick_eq gb.serial ok
  have irq : (gb.timer.tick (Ratboy.Timer.apu_bit gb.double_speed) 0).2.irq =
      GbTimer.reload_irq (absTimer gb.timer) :=
    congrArg GbTimer.EdgesCore.irq tk.2
  have o8 : ∀ x y : UInt8, (x ||| y).toNat = Nat.lor x.toNat y.toNat := by
    intro x y; rw [UInt8.toNat_or]; rfl
  -- the flag is not substituted: the state records below hold it too
  have both : gb.stop_mode = false ∨ gb.stop_mode = true := by
    cases gb.stop_mode <;> simp
  rcases both with hs | hs
  case inr =>
    have e : Clock.counter_t gb = gb := by
      unfold Clock.counter_t
      rw [if_pos hs]
    have a : GbIrq.counter_timer (absTimer gb.timer) gb.stop_mode = absTimer gb.timer := by
      rw [hs]; rfl
    have b : GbIrq.counter_serial (absSerial gb.serial) gb.stop_mode = absSerial gb.serial := by
      rw [hs]; rfl
    have c : GbIrq.counter_if gb.iflag.toNat (absTimer gb.timer) (absSerial gb.serial)
        gb.stop_mode = gb.iflag.toNat := by
      rw [hs]; rfl
    rw [a, b, c, e]
    exact ⟨rfl, rfl, rfl, rfl⟩
  case inl =>
    let t := gb.timer.tick (Ratboy.Timer.apu_bit gb.double_speed) 0
    let g1 : Gb P A := Clock.apply_edges { gb with timer := t.1 } t.2
    have g1f : g1.iflag.toNat =
        GbIrq.request gb.iflag.toNat (GbTimer.reload_irq (absTimer gb.timer)) 4 ∧
        g1.timer = t.1 ∧ g1.serial = gb.serial ∧ g1.ie = gb.ie := by
      rw [← irq]
      dsimp only [g1, t]
      unfold Clock.apply_edges GbIrq.request
      dsimp only
      cases (gb.timer.tick (Ratboy.Timer.apu_bit gb.double_speed) 0).2.irq with
      | false => exact ⟨rfl, rfl, rfl, rfl⟩
      | true =>
        refine ⟨?_, rfl, rfl, rfl⟩
        show (gb.iflag ||| 0x04).toNat = Nat.lor gb.iflag.toNat 4
        rw [o8]; rfl
    have s1 : g1.serial.tick = gb.serial.tick := by rw [g1f.2.2.1]
    have key : ∀ (b : Bool),
        absTimer (if b = true then
            ({ g1 with serial := g1.serial.tick.1, iflag := g1.iflag ||| 0x08 } : Gb P A)
          else { g1 with serial := g1.serial.tick.1 }).timer = GbTimer.tick (absTimer gb.timer) ∧
        absSerial (if b = true then
            ({ g1 with serial := g1.serial.tick.1, iflag := g1.iflag ||| 0x08 } : Gb P A)
          else { g1 with serial := g1.serial.tick.1 }).serial =
            GbIrq.serial_tick (absSerial gb.serial) ∧
        (if b = true then
            ({ g1 with serial := g1.serial.tick.1, iflag := g1.iflag ||| 0x08 } : Gb P A)
          else { g1 with serial := g1.serial.tick.1 }).iflag.toNat =
            GbIrq.request g1.iflag.toNat b 8 ∧
        (if b = true then
            ({ g1 with serial := g1.serial.tick.1, iflag := g1.iflag ||| 0x08 } : Gb P A)
          else { g1 with serial := g1.serial.tick.1 }).ie = gb.ie := by
      intro b
      have ts : absTimer g1.timer = GbTimer.tick (absTimer gb.timer) := by rw [g1f.2.1]; exact tk.1
      have ss : absSerial g1.serial.tick.1 = GbIrq.serial_tick (absSerial gb.serial) := by
        rw [s1]; exact sk.1
      cases b with
      | false => exact ⟨ts, ss, rfl, g1f.2.2.2⟩
      | true =>
        refine ⟨ts, ss, ?_, g1f.2.2.2⟩
        show (g1.iflag ||| 0x08).toNat = Nat.lor g1.iflag.toNat 8
        rw [o8]; rfl
    have k := key g1.serial.tick.2
    have done : g1.serial.tick.2 = GbIrq.serial_done (absSerial gb.serial) := by
      rw [s1]; exact sk.2
    rw [g1f.1, done] at k
    have fin : ∀ x : Gb P A, x = (if g1.serial.tick.2 = true then
          ({ g1 with serial := g1.serial.tick.1, iflag := g1.iflag ||| 0x08 } : Gb P A)
        else { g1 with serial := g1.serial.tick.1 }) →
        absTimer x.timer = GbTimer.tick (absTimer gb.timer) ∧
        absSerial x.serial = GbIrq.serial_tick (absSerial gb.serial) ∧
        x.iflag.toNat = GbIrq.request
          (GbIrq.request gb.iflag.toNat (GbTimer.reload_irq (absTimer gb.timer)) 4)
          (GbIrq.serial_done (absSerial gb.serial)) 8 ∧
        x.ie = gb.ie := by
      intro x hx
      rw [hx, done]
      exact k
    have a : GbIrq.counter_timer (absTimer gb.timer) gb.stop_mode =
        GbTimer.tick (absTimer gb.timer) := by rw [hs]; rfl
    have b : GbIrq.counter_serial (absSerial gb.serial) gb.stop_mode =
        GbIrq.serial_tick (absSerial gb.serial) := by rw [hs]; rfl
    have c : GbIrq.counter_if gb.iflag.toNat (absTimer gb.timer) (absSerial gb.serial)
          gb.stop_mode = GbIrq.request
        (GbIrq.request gb.iflag.toNat (GbTimer.reload_irq (absTimer gb.timer)) 4)
        (GbIrq.serial_done (absSerial gb.serial)) 8 := by rw [hs]; rfl
    rw [a, b, c]
    refine fin _ ?_
    unfold Clock.counter_t
    rw [if_neg (by rw [hs]; exact Bool.false_ne_true)]

/-- A T-cycle is the counter's part and then the ticks of absolute time. -/
theorem t_cycle_counter (gb : Gb P A) :
    Clock.t_cycle gb = Clock.ticks_n (Clock.ticks_per_t (Clock.counter_t gb)) (Clock.counter_t gb) :=
  rfl

theorem serial_bound_counter_t (gb : Gb P A) (h : SerialBound gb.serial) :
    SerialBound (Clock.counter_t gb).serial := by
  have k := counter_t_abs gb (serial_ok_of_bound _ h)
  have both : gb.stop_mode = false ∨ gb.stop_mode = true := by cases gb.stop_mode <;> simp
  rcases both with hs | hs
  · have e : (Clock.counter_t gb).serial = gb.serial.tick.1 := by
      unfold Clock.counter_t
      rw [if_neg (by rw [hs]; exact Bool.false_ne_true)]
      dsimp only
      have s : (Clock.apply_edges
          { gb with timer := (gb.timer.tick (Ratboy.Timer.apu_bit gb.double_speed) 0).1 }
          (gb.timer.tick (Ratboy.Timer.apu_bit gb.double_speed) 0).2).serial = gb.serial := by
        unfold Clock.apply_edges
        split <;> rfl
      rw [s]
      split <;> rfl
    rw [e]; exact serial_bound_tick _ h
  · have e : Clock.counter_t gb = gb := by
      unfold Clock.counter_t
      rw [if_pos hs]
    rw [e]; exact h

/-! ## The address decode

The console's `write_io_low` and `read_high` (`Gb/Bus.lean`), and `Irqs` of `Gb/Irq.lean`. -/

private theorem request_if (iflag : UInt8) (b : Bool) :
    (if b = true then iflag ||| 0x04 else iflag).toNat = GbIrq.request iflag.toNat b 4 := by
  cases b
  · rfl
  · show (iflag ||| 0x04).toNat = Nat.lor iflag.toNat 4
    rw [UInt8.toNat_or]; rfl

/-- $FF04-$FF07: the timer registers. -/
theorem write_timer_regs_abs (h : BusHooks P A) (gb : Gb P A) (v : UInt8) (out : Output) :
    ∀ addr : UInt16, addr = 0xFF04 ∨ addr = 0xFF05 ∨ addr = 0xFF06 ∨ addr = 0xFF07 →
      let r := (write_io_low h gb addr v out).1
      absTimer r.timer =
        GbIrq.written_timer (absTimer gb.timer) gb.double_speed gb.config.is_agb addr.toNat v.toNat ∧
      absSerial r.serial =
        GbIrq.written_serial (absSerial gb.serial) gb.double_speed addr.toNat ∧
      r.iflag.toNat =
        GbIrq.written_if gb.iflag.toNat (absTimer gb.timer) addr.toNat v.toNat ∧
      r.ie = gb.ie := by
  intro addr ha
  rcases ha with rfl | rfl | rfl | rfl
  · have w := Ratboy.Timer.write_div_abs gb.timer (Ratboy.Timer.apu_bit gb.double_speed) 0
    have irq : (gb.timer.write_div (Ratboy.Timer.apu_bit gb.double_speed) 0).2.irq =
        (GbTimer.enabled (absTimer gb.timer) && (GbTimer.owed (absTimer gb.timer) ||
          (GbTimer.selected (absTimer gb.timer) (absTimer gb.timer).tac &&
            GbTimer.glitch_irq (GbTimer.div_marked (absTimer gb.timer))))) :=
      congrArg GbTimer.EdgesCore.irq w.2
    refine ⟨w.1, div_reset_eq gb.serial, ?_, rfl⟩
    show (if (gb.timer.write_div (Ratboy.Timer.apu_bit gb.double_speed) 0).2.irq = true
        then gb.iflag ||| 0x04 else gb.iflag).toNat = _
    rw [request_if, irq]; rfl
  · exact ⟨Ratboy.Timer.write_tima_abs gb.timer v, rfl, rfl, rfl⟩
  · exact ⟨Ratboy.Timer.write_tma_abs gb.timer v, rfl, rfl, rfl⟩
  · have w := Ratboy.Timer.write_tac_abs gb.timer v gb.config.is_agb
    refine ⟨w.1, rfl, ?_, rfl⟩
    show (if (gb.timer.write_tac v gb.config.is_agb).2 = true then gb.iflag ||| 0x04 else gb.iflag).toNat = _
    rw [request_if, w.2]; rfl

/-- $FF0F, the whole of `write_if`, whatever the PPU asks, as long as taking its requests leaves
the timer, the serial port and IE alone (`take_ppu_irqs_abs`). -/
theorem write_if_full_abs (h : BusHooks P A) (gb : Gb P A) (v : UInt8)
    (keeps : ∀ g : Gb P A, (h.take_ppu_irqs g).timer = g.timer ∧
      (h.take_ppu_irqs g).serial = g.serial ∧ (h.take_ppu_irqs g).ie = g.ie) :
    let r := write_if h gb v
    absTimer r.timer = GbIrq.write_if_timer (absTimer gb.timer) gb.double_speed ∧
    absSerial r.serial =
      GbIrq.latch_serial (absSerial gb.serial) (GbIrq.write_if_ahead gb.double_speed) ∧
    r.iflag.toNat = GbIrq.write_if_value v.toNat ∧ r.ppu_irq_hold = 0 ∧ r.ie = gb.ie := by
  intro r
  let ahead : UInt32 := if gb.double_speed then 2 else 1
  have an : ahead.toNat = GbIrq.write_if_ahead gb.double_speed := by
    dsimp only [ahead]; cases gb.double_speed <;> rfl
  have s := write_if_serial_abs gb ahead
  let g1 := write_if_timer (write_if_serial gb ahead) ahead
  have g1t : absTimer g1.timer = GbIrq.write_if_timer (absTimer gb.timer) gb.double_speed ∧
      g1.serial = (write_if_serial gb ahead).serial ∧ g1.ie = gb.ie := by
    have lim : (ahead + 1).toNat = GbIrq.write_if_lim gb.double_speed := by
      dsimp only [ahead]; cases gb.double_speed <;> rfl
    have le : ∀ x : UInt8, decide (x.toUInt32 ≤ ahead + 1) =
        decide (x.toNat ≤ GbIrq.write_if_lim gb.double_speed) := by
      intro x
      rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, UInt32.le_iff_toNat_le, lim,
        UInt8.toNat_toUInt32]
    have m := Ratboy.Gb.due_abs gb.timer (GbIrq.write_if_lim gb.double_speed)
    dsimp only [g1]
    unfold write_if_timer GbIrq.write_if_timer GbIrq.mark_due
    dsimp only
    rw [s.2.2.1, le, m]
    cases GbIrq.due (absTimer gb.timer) (GbIrq.write_if_lim gb.double_speed) with
    | false => exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte, s.2.2.1], rfl, s.2.2.2⟩
    | true => exact ⟨rfl, rfl, s.2.2.2⟩
  have k := keeps { g1 with ppu := PpuPort.sync_ahead g1.ppu ahead.toUInt8 }
  refine ⟨?_, ?_, ?_, rfl, ?_⟩
  · show absTimer (h.take_ppu_irqs _).timer = _
    rw [k.1]; exact g1t.1
  · show absSerial (h.take_ppu_irqs _).serial = _
    rw [k.2.1, ← an]
    exact (congrArg absSerial g1t.2.1).trans s.1
  · show (v &&& 0x1F).toNat = Nat.land v.toNat 31
    rw [UInt8.toNat_and]; rfl
  · show (h.take_ppu_irqs _).ie = _
    rw [k.2.2]; exact g1t.2.2

/-- The registers as the console reads them. -/
theorem read_high_abs (gb : Gb P A) :
    ∀ addr : UInt16, addr = 0xFF04 ∨ addr = 0xFF05 ∨ addr = 0xFF06 ∨ addr = 0xFF07 ∨
        addr = 0xFF0F ∨ addr = 0xFFFF →
      (read_high gb addr).toNat =
        GbIrq.register_read (absTimer gb.timer) gb.iflag.toNat gb.ie.toNat addr.toNat := by
  intro addr ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ratboy.Timer.div_abs gb.timer
  · rfl
  · rfl
  · exact Ratboy.Timer.read_tac_abs gb.timer
  · show (0xE0 ||| gb.iflag).toNat = Nat.lor 224 gb.iflag.toNat
    rw [UInt8.toNat_or]; rfl
  · rfl

/-- `Irqs.write` of `Gb/Irq.lean` (normal speed, no serial port). -/
theorem irqs_write_abs (s : Irqs) (v : UInt8) (agb : Bool) :
    ∀ addr : UInt16, addr = 0xFF04 ∨ addr = 0xFF05 ∨ addr = 0xFF06 ∨ addr = 0xFF07 ∨
        addr = 0xFF0F ∨ addr = 0xFFFF →
      absTimer (s.write addr v agb).timer =
        GbIrq.written_timer (absTimer s.timer) false agb addr.toNat v.toNat ∧
      (s.write addr v agb).iflag.toNat =
        (if addr = 0xFF0F then GbIrq.write_if_value v.toNat
          else GbIrq.written_if s.iflag.toNat (absTimer s.timer) addr.toNat v.toNat) ∧
      (s.write addr v agb).ie.toNat = GbIrq.written_ie s.ie.toNat addr.toNat v.toNat := by
  have req : ∀ (x : Irqs) (b : Bool),
      (x.request b 0x04).iflag.toNat = GbIrq.request x.iflag.toNat b 4 ∧
      (x.request b 0x04).ie = x.ie ∧ (x.request b 0x04).timer = x.timer :=
    fun x b => request_abs x b 0x04
  intro addr ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · have w := Ratboy.Timer.write_div_abs s.timer (Ratboy.Timer.apu_bit false) 0
    have irq : (s.timer.write_div (Ratboy.Timer.apu_bit false) 0).2.irq =
        (GbTimer.enabled (absTimer s.timer) && (GbTimer.owed (absTimer s.timer) ||
          (GbTimer.selected (absTimer s.timer) (absTimer s.timer).tac &&
            GbTimer.glitch_irq (GbTimer.div_marked (absTimer s.timer))))) :=
      congrArg GbTimer.EdgesCore.irq w.2
    have r := req { s with timer := (s.timer.write_div (Ratboy.Timer.apu_bit false) 0).1 }
      (s.timer.write_div (Ratboy.Timer.apu_bit false) 0).2.irq
    refine ⟨(congrArg absTimer r.2.2).trans w.1, ?_, congrArg UInt8.toNat r.2.1⟩
    refine r.1.trans ?_
    rw [irq]; rfl
  · exact ⟨Ratboy.Timer.write_tima_abs s.timer v, rfl, rfl⟩
  · exact ⟨Ratboy.Timer.write_tma_abs s.timer v, rfl, rfl⟩
  · have w := Ratboy.Timer.write_tac_abs s.timer v agb
    have r := req { s with timer := (s.timer.write_tac v agb).1 } (s.timer.write_tac v agb).2
    refine ⟨(congrArg absTimer r.2.2).trans w.1, ?_, congrArg UInt8.toNat r.2.1⟩
    refine r.1.trans ?_
    rw [w.2]; rfl
  · have w := write_if_abs s v false
    exact ⟨w.1, w.2.1, congrArg UInt8.toNat w.2.2⟩
  · exact ⟨rfl, rfl, rfl⟩

/-- `Irqs.read`. -/
theorem irqs_read_abs (s : Irqs) :
    ∀ addr : UInt16, addr = 0xFF04 ∨ addr = 0xFF05 ∨ addr = 0xFF06 ∨ addr = 0xFF07 ∨
        addr = 0xFF0F ∨ addr = 0xFFFF →
      (s.read addr).map UInt8.toNat =
        some (GbIrq.register_read (absTimer s.timer) s.iflag.toNat s.ie.toNat addr.toNat) := by
  intro addr ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
  · exact congrArg some (Ratboy.Timer.div_abs s.timer)
  · rfl
  · rfl
  · exact congrArg some (Ratboy.Timer.read_tac_abs s.timer)
  · exact congrArg some (read_if_abs s)
  · rfl

/-- `Irqs.t_cycle`: the counter's part with no serial port. -/
theorem irqs_t_cycle_abs (s : Irqs) :
    absTimer s.t_cycle.timer = GbIrq.counter_timer (absTimer s.timer) false ∧
    s.t_cycle.iflag.toNat =
      GbIrq.request s.iflag.toNat (GbTimer.reload_irq (absTimer s.timer)) 4 ∧
    s.t_cycle.ie = s.ie := by
  have tk := Ratboy.Timer.tick_abs s.timer (Ratboy.Timer.apu_bit false) 0
  have irq : (s.timer.tick (Ratboy.Timer.apu_bit false) 0).2.irq =
      GbTimer.reload_irq (absTimer s.timer) :=
    congrArg GbTimer.EdgesCore.irq tk.2
  have r := apply_edges_abs
    { s with timer := (s.timer.tick (Ratboy.Timer.apu_bit false) 0).1 }
    (s.timer.tick (Ratboy.Timer.apu_bit false) 0).2
  refine ⟨(congrArg absTimer r.2.2).trans tk.1, r.1.trans ?_, r.2.1⟩
  rw [irq]

end Ratboy.Gb
