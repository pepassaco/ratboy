/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Spec.PpuLoad
import RatboyModel.Spec.ApuLoad
import RatboyModel.Ppu.GoodLy
import RatboyModel.Ppu.AbsCore
import RatboyModel.Apu.LinkWrite
import RatboyModel.Apu.Invariant
/-! The small pieces of the loader's reachable-state check (crates/ppu/specs/PpuLoad.antt,
crates/apu/specs/ApuLoad.antt) on the model: the sound unit's `wf_ok` is `Apu.WF`, the display
unit's `ly_near k` is `GoodLy.G k`. -/

namespace Ratboy.Load
open RatboyModel.Spec Ratboy.Ppu Ratboy.Ppu.PortLink

theorem beq0 (x : UInt8) : Nat.beq x.toNat 0 = (x == 0) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq]
  exact ⟨fun h => UInt8.toNat_inj.mp h, fun h => by rw [h]; rfl⟩

/-- The LCD bit as the specification reads it. -/
theorem lcd_on_abs (p : Core) :
    PpuPort.ppu_lcd_on (absCore p) = !((p.lcdc &&& 0x80) == 0) := by
  show (!(Nat.beq (Nat.land p.lcdc.toNat 128) 0)) = _
  have : Nat.land p.lcdc.toNat 128 = (p.lcdc &&& 0x80).toNat := by rw [UInt8.toNat_and]; rfl
  rw [this, beq0]

/-- `ly_near k` is `GoodLy.G k`. -/
theorem ly_near_iff (u : Ppu.Unit) (k : Nat) :
    PpuLoad.ly_near (absCore u.ppu.toCore) k = true ↔ GoodLy.G k u := by
  unfold GoodLy.G
  show (!((absCore u.ppu.toCore).ds && PpuPort.ppu_lcd_on (absCore u.ppu.toCore)) ||
      Nat.ble (absCore u.ppu.toCore).ly_time ((absCore u.ppu.toCore).cc + 912 + k)) = true ↔ _
  rw [lcd_on_abs]
  show ((!(u.ppu.ds && !((u.ppu.lcdc &&& 0x80) == 0))) ||
      Nat.ble u.ppu.ly_time.toNat (u.ppu.cc.toNat + 912 + k)) = true ↔ _
  cases hd : u.ppu.ds <;> cases hl : ((u.ppu.lcdc &&& 0x80) == 0) <;>
    simp [Nat.ble_eq]

/-- The sound unit's check is `Apu.WF`. -/
theorem wf_ok_iff (a : Ratboy.Apu.Apu) : ApuLoad.wf_ok (Ratboy.Apu.absApu a) = true ↔ a.WF := by
  cases a with
  | Gambatte g =>
    show (Nat.blt 0 g.ch1.period.toNat && Nat.blt 0 g.ch2.period.toNat) = true ↔
      0 < g.ch1.period.toNat ∧ 0 < g.ch2.period.toNat
    simp [Nat.blt_eq]

end Ratboy.Load

#print axioms Ratboy.Load.ly_near_iff
#print axioms Ratboy.Load.wf_ok_iff
