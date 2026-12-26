/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.LinkGbStep
import RatboyModel.Ppu.GoodLink
/-! lib.rt's stop tests (`Quick/Lib.lean` `at_stop_pc`, `should_stop`) are the specification
`crates/quick/specs/QuickStep.antt` over the whole console's record, for the real display and sound
units (`Machine.Link.Real.absGS`).

The one chip that is read is the display unit, and only when a stop asks for an opcode
(`stop.opcode <= 0xFF`) with the PC in memory it owns: there `Ppu.peek` must be the
specification's read, which needs `LinkLcdOk.LcdOk`. -/

namespace Ratboy.Quick.LinkStop

open Ratboy.Gb Ratboy.Machine.Link Ratboy.Quick.Lib Ratboy.Quick.LinkLib
open Ratboy.Quick.Behind (ROOM)
open Ratboy.Machine.Link.Real (toPpu portS coreS absGS)
open Ratboy.Apu (absApu)
open Ratboy.Quick.LinkStep (U)
open Ratboy.Quick.LinkGbStep (absStop)
open RatboyModel.Spec

local notation "oA" => apuRustOps

/-- `Gb::peek`'s specification over `absGS` is the model's `peek_plain`, where the display unit's
registers are in range if the address is one of its own. -/
theorem peek_plain_gs (gb : U) (a : UInt16)
    (h : ppu_owned a = true → Ratboy.Ppu.LinkLcdOk.LcdOk gb.ppu.ppu.toCore) :
    GbBusMachine.peek_plain coreS oA (absGS gb) a.toNat = (peek_plain gb a).toNat := by
  have e : GbBusMachine.peek_plain coreS oA (absGS gb) a.toNat =
      (match GbBusMachine.hidden (absGS gb) a.toNat with
        | true => 255
        | false => match GbConsole.ppu_owned a.toNat with
          | true => coreS.peek (absGS gb).ppu a.toNat
          | false => GbBusMachine.read_other oA (absGS gb) a.toNat) := rfl
  have m : absGS gb = Ratboy.Machine.Link.Nat.mapC toPpu absApu (absG gb) := rfl
  have hid : GbBusMachine.hidden (absGS gb) a.toNat = compat_hidden gb a := by
    rw [m, Ratboy.Machine.Link.Nat.GbBusMachine_hidden, hidden_link]
  have oth : GbBusMachine.read_other oA (absGS gb) a.toNat = (read_other gb a).toNat := by
    rw [m, Ratboy.Machine.Link.Nat.GbBusMachine_read_other,
      read_other_link]
  rw [e, hid, ← ppu_owned_eq, oth]
  unfold peek_plain
  cases compat_hidden gb a
  · simp only [Bool.false_eq_true, if_false]
    cases o : ppu_owned a
    · simp only [Bool.false_eq_true, if_false]
    · simp only [if_true]
      have k := Ratboy.Ppu.LinkLcdOk.peek_ok gb.ppu.ppu a (h o)
      have lt : a.toNat % 65536 = a.toNat := Nat.mod_eq_of_lt a.toNat_lt
      show (PpuPortLcd.read (Ratboy.Ppu.PortLink.absCore gb.ppu.ppu.toCore) (a.toNat % 65536)).2 =
        (Ratboy.Ppu.Ppu.peek gb.ppu.ppu a).toNat
      rw [lt]; exact k.symm
  · rfl

theorem at_boundary_gs (gb : U) :
    QuickStep.at_boundary (absGS gb) =
      (gb.powered && Ratboy.Cpu.at_fetch gb.cpu && gb.stall == 0 && !gb.hdma.copying) := by
  have s : Nat.beq gb.stall.toNat 0 = (gb.stall == 0) := by
    rw [Bool.eq_iff_iff]
    simp only [Nat.beq_eq, beq_iff_eq, ← UInt32.toNat_inj, UInt32.reduceToNat]
  rw [Ratboy.Cpu.at_fetch_link, ← s]
  rfl

private theorem beq_pc (x : UInt16) (y : UInt32) : (x.toUInt32 == y) = Nat.beq x.toNat y.toNat := by
  rw [Bool.eq_iff_iff]
  simp only [Nat.beq_eq, beq_iff_eq]
  constructor
  · intro e; rw [← e]; exact (UInt16.toNat_toUInt32 x).symm
  · intro e; exact UInt32.toNat_inj.mp (by rw [UInt16.toNat_toUInt32]; exact e)

private theorem beq_op (x : UInt8) (y : UInt32) : (x.toUInt32 == y) = Nat.beq x.toNat y.toNat := by
  rw [Bool.eq_iff_iff]
  simp only [Nat.beq_eq, beq_iff_eq]
  constructor
  · intro e; rw [← e]; exact (UInt8.toNat_toUInt32 x).symm
  · intro e; exact UInt32.toNat_inj.mp (by rw [UInt8.toNat_toUInt32]; exact e)

private theorem ble_le32 (y : UInt32) (n : Nat) (m : UInt32) (hm : m.toNat = n) :
    Nat.ble y.toNat n = decide (y ≤ m) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, UInt32.le_iff_toNat_le, hm]

private theorem ble_le64 (x y : UInt64) : Nat.ble x.toNat y.toNat = decide (y ≥ x) := by
  rw [Bool.eq_iff_iff, Nat.ble_eq, decide_eq_true_iff, ge_iff_le, UInt64.le_iff_toNat_le]

/-- **lib.rt `at_stop_pc`.** The display unit's registers need only be in range when the stop asks
for an opcode and the PC is in the display unit's memory. -/
theorem at_stop_pc_gs (gb : U) (stop : Lib.Stop)
    (h : stop.opcode ≤ 0xFF → ppu_owned gb.cpu.pc = true →
      Ratboy.Ppu.LinkLcdOk.LcdOk gb.ppu.ppu.toCore) :
    QuickStep.at_stop_pc coreS oA (absGS gb) (absStop stop).pc (absStop stop).opcode
      = Lib.at_stop_pc gb stop := by
  have e : QuickStep.at_stop_pc coreS oA (absGS gb) (absStop stop).pc (absStop stop).opcode =
      (match !(QuickStep.at_boundary (absGS gb)) with
        | true => false
        | false => Nat.beq gb.cpu.pc.toNat stop.pc.toNat || (Nat.ble stop.opcode.toNat 255 &&
            Nat.beq (GbBusMachine.peek_plain coreS oA (absGS gb) gb.cpu.pc.toNat)
              stop.opcode.toNat)) := rfl
  rw [e, at_boundary_gs]
  unfold Lib.at_stop_pc
  cases (gb.powered && Ratboy.Cpu.at_fetch gb.cpu && gb.stall == 0 && !gb.hdma.copying)
  · rfl
  · simp only [Bool.not_true, Bool.false_eq_true, if_false]
    rw [ble_le32 stop.opcode 255 0xFF rfl, beq_pc]
    cases o : decide (stop.opcode ≤ 0xFF)
    · rfl
    · rw [peek_plain_gs gb gb.cpu.pc (h (of_decide_eq_true o)), beq_op]

/-- **lib.rt `should_stop`.** -/
theorem should_stop_gs (gb : U) (out : Gb.Output) (stop : Lib.Stop) (f0 : UInt64) (s0 : Nat)
    (h : stop.opcode ≤ 0xFF → ppu_owned gb.cpu.pc = true →
      Ratboy.Ppu.LinkLcdOk.LcdOk gb.ppu.ppu.toCore) :
    QuickStep.should_stop coreS oA (absGS gb) out.serial.length (absStop stop) f0.toNat s0
      = Lib.should_stop gb out stop f0 s0 := by
  have e : QuickStep.should_stop coreS oA (absGS gb) out.serial.length (absStop stop) f0.toNat s0 =
      (match (Nat.ble stop.ticks.toNat gb.counters.ticks.toNat
          || Nat.ble stop.cycles.toNat gb.counters.cycles.toNat) with
        | true => true
        | false => match (stop.on_frame && !(Nat.beq gb.counters.frames.toNat f0.toNat)) with
          | true => true
          | false => match (stop.on_serial && !(Nat.beq out.serial.length s0)) with
            | true => true
            | false => match (Nat.ble stop.pc.toNat 65535 || Nat.ble stop.opcode.toNat 255) with
              | true => QuickStep.at_stop_pc coreS oA (absGS gb) (absStop stop).pc
                  (absStop stop).opcode
              | false => false) := rfl
  have fr : (!(Nat.beq gb.counters.frames.toNat f0.toNat)) = (gb.counters.frames != f0) := by
    show _ = !(gb.counters.frames == f0)
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Nat.beq_eq, beq_iff_eq, UInt64.toNat_inj]
  have se : (!(Nat.beq out.serial.length s0)) = (out.serial.length != s0) := by
    show _ = !(out.serial.length == s0)
    congr 1
    rw [Bool.eq_iff_iff]
    simp only [Nat.beq_eq, beq_iff_eq]
  rw [e, at_stop_pc_gs gb stop h, fr, se, ble_le64, ble_le64,
    ble_le32 stop.pc 65535 0xFFFF rfl, ble_le32 stop.opcode 255 0xFF rfl]
  unfold Lib.should_stop
  cases (decide (gb.counters.ticks ≥ stop.ticks) || decide (gb.counters.cycles ≥ stop.cycles))
  · simp only [Bool.false_eq_true, if_false]
    cases (stop.on_frame && gb.counters.frames != f0)
    · simp only [Bool.false_eq_true, if_false]
      cases (stop.on_serial && out.serial.length != s0)
      · simp only [Bool.false_eq_true, if_false]
        cases (decide (stop.pc ≤ 0xFFFF) || decide (stop.opcode ≤ 0xFF)) <;> rfl
      · rfl
    · rfl
  · rfl

/-! ## With the PC where `block::run` may be: no display or sound unit is read -/

/-- The three ranges of `plain_pc` are not the display unit's. -/
theorem plain_not_owned (pc : UInt16) (h : plain_pc pc = true) : ppu_owned pc = false := by
  cases o : ppu_owned pc
  · rfl
  · exfalso
    unfold plain_pc at h
    unfold ppu_owned is_ppu_register at o
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq,
      ge_iff_le, UInt16.le_iff_toNat_le, UInt16.lt_iff_toNat_lt, ← UInt16.toNat_inj,
      UInt16.reduceToNat] at h o
    rcases h with (h | ⟨h1, h2⟩) | h <;>
      rcases o with (⟨o1, o2⟩ | ⟨o1, o2⟩) | ((⟨⟨o1, o2⟩, -⟩ | o1) | ⟨o1, o2⟩) <;> omega

theorem at_stop_pc_gs_plain (gb : U) (stop : Lib.Stop) (h : plain_pc gb.cpu.pc = true) :
    QuickStep.at_stop_pc coreS oA (absGS gb) (absStop stop).pc (absStop stop).opcode
      = Lib.at_stop_pc gb stop :=
  at_stop_pc_gs gb stop (fun _ o => by rw [plain_not_owned _ h] at o; cases o)

theorem should_stop_gs_plain (gb : U) (out : Gb.Output) (stop : Lib.Stop) (f0 : UInt64) (s0 : Nat)
    (h : plain_pc gb.cpu.pc = true) :
    QuickStep.should_stop coreS oA (absGS gb) out.serial.length (absStop stop) f0.toNat s0
      = Lib.should_stop gb out stop f0 s0 :=
  should_stop_gs gb out stop f0 s0 (fun _ o => by rw [plain_not_owned _ h] at o; cases o)

/-! ## A stop without an opcode: no peek -/

theorem at_stop_pc_gs_no_opcode (gb : U) (stop : Lib.Stop) (h : 0xFF < stop.opcode) :
    QuickStep.at_stop_pc coreS oA (absGS gb) (absStop stop).pc (absStop stop).opcode
      = Lib.at_stop_pc gb stop :=
  at_stop_pc_gs gb stop (fun o => absurd o (UInt32.not_le.mpr h))

theorem should_stop_gs_no_opcode (gb : U) (out : Gb.Output) (stop : Lib.Stop) (f0 : UInt64)
    (s0 : Nat) (h : 0xFF < stop.opcode) :
    QuickStep.should_stop coreS oA (absGS gb) out.serial.length (absStop stop) f0.toNat s0
      = Lib.should_stop gb out stop f0 s0 :=
  should_stop_gs gb out stop f0 s0 (fun o => absurd o (UInt32.not_le.mpr h))

/-! ## Any PC, from the display unit's invariant -/

theorem at_stop_pc_gs_good (gb : U) (stop : Lib.Stop) (g : Ratboy.Ppu.GoodPpu.Good gb.ppu)
    (room : gb.ppu.ppu.cc.toNat < ROOM) :
    QuickStep.at_stop_pc coreS oA (absGS gb) (absStop stop).pc (absStop stop).opcode
      = Lib.at_stop_pc gb stop :=
  at_stop_pc_gs gb stop (fun _ _ => Ratboy.Ppu.GoodPpu.good_lcdOk gb.ppu g room)

theorem should_stop_gs_good (gb : U) (out : Gb.Output) (stop : Lib.Stop) (f0 : UInt64) (s0 : Nat)
    (g : Ratboy.Ppu.GoodPpu.Good gb.ppu) (room : gb.ppu.ppu.cc.toNat < ROOM) :
    QuickStep.should_stop coreS oA (absGS gb) out.serial.length (absStop stop) f0.toNat s0
      = Lib.should_stop gb out stop f0 s0 :=
  should_stop_gs gb out stop f0 s0 (fun _ _ => Ratboy.Ppu.GoodPpu.good_lcdOk gb.ppu g room)

end Ratboy.Quick.LinkStop
