import RatboyModel.Gb.ConsoleLink
import RatboyModel.Ppu.Port
import RatboyModel.Ppu.Link

/-!
`$FF50` on the console with the real PPU: what `crates/gb/src/bus.rt` `write_ff50` claims of the
PPU (`ensures picture`), through `PortLink.set_compat_link`.
SPDX-License-Identifier: GPL-2.0-only.
-/

namespace Ratboy.Gb

open RatboyModel
open RatboyModel.Spec

theorem write_ff50_picture {A : Type} (gb : Gb Ratboy.Ppu.Unit A) (v : UInt8)
    (acts : GbConsole.ff50_acts gb.boot_mapped v.toNat = true) :
    Ratboy.Ppu.PortLink.absCore (write_ff50 gb v).ppu.ppu.toCore =
      RatboyModel.Spec.PpuPort.set_compat (Ratboy.Ppu.PortLink.absCore gb.ppu.ppu.toCore)
        (GbConsole.ff50_compat gb.config.is_cgb gb.key0.toNat) := by
  have key : (gb.key0 &&& 0x04 != 0) = !Nat.beq (Nat.land gb.key0.toNat 4) 0 := by
    have h : (gb.key0 &&& 0x04 == 0) = Nat.beq (Nat.land gb.key0.toNat 4) 0 := by
      rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, ← UInt8.toNat_inj, UInt8.toNat_and]; rfl
    show (!(gb.key0 &&& 0x04 == 0)) = _
    rw [h]
  have bit : (v &&& 1 == 0) = Nat.beq (Nat.land v.toNat 1) 0 := by
    rw [Bool.eq_iff_iff, beq_iff_eq, Nat.beq_eq, ← UInt8.toNat_inj, UInt8.toNat_and]; rfl
  unfold GbConsole.ff50_acts at acts
  have mapped : gb.boot_mapped = true := by
    revert acts; cases gb.boot_mapped <;> simp
  have low : Nat.beq (Nat.land v.toNat 1) 0 = false := by
    revert acts; rw [mapped]; cases h : Nat.beq (Nat.land v.toNat 1) 0 <;> simp [h]
  have r : (write_ff50 gb v).ppu =
      gb.ppu.map (Ratboy.Ppu.Ppu.set_compat · (gb.config.is_cgb && gb.key0 &&& 0x04 != 0)) := by
    unfold write_ff50
    rw [bit, mapped, low]
    rfl
  rw [r, key]
  exact Ratboy.Ppu.PortLink.set_compat_link gb.ppu.ppu _

end Ratboy.Gb
