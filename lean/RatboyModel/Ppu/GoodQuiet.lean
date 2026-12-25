/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodBulk
import RatboyModel.Ppu.GoodOps
import RatboyModel.Ppu.QuickDma
import RatboyModel.Quick.CaseObs
/-! `quick`'s quiet-window laws for the display unit's invariant `Good`: `Good` with clock room is
`QuietGood`, hence `QuietPpu` and `QuietHold`; a VRAM store leaves what the VRAM laws name alone. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Quick Ratboy.Quick.Behind Ratboy.Quick.Lib

variable {A : Type} [QuickApu A]

/-- `Good` and the clock room give `QuietGood`. -/
theorem good_quietGood (gb : Gb Unit A) (g : Good gb.ppu) (room : gb.ppu.ppu.cc.toNat < ROOM) :
    QuietGood gb :=
  quietGood_of_near gb (g.2 room).m1
    (Nat.lt_of_lt_of_le room (show 2 ^ 60 ≤ 2 ^ 63 from Nat.pow_le_pow_right (by decide) (by decide)))

/-- Before the next event no dot sets an enabled IF bit or ends a frame. -/
theorem quiet_ppu_good : QuietPpu (P := Unit) (A := A) (fun gb => Good gb.ppu) :=
  fun gb ie d g room hk =>
    have r : gb.ppu.ppu.cc.toNat + 2 * d < ROOM := room
    Ratboy.Ppu.quiet_ppu gb ie d (good_quietGood gb g (by omega)).m1 room hk

/-- Nor does any of those dots put an enabled interrupt on hold. -/
theorem quiet_hold : QuietHold (P := Unit) (A := A) (fun gb => Good gb.ppu) :=
  fun gb ie d g room hk => by
    have r : gb.ppu.ppu.cc.toNat + 2 * d < ROOM := room
    rw [Ratboy.Ppu.quiet_hold gb ie d (good_quietGood gb g (by omega)) hk]

omit [QuickApu A] in
/-- What a VRAM store leaves alone. -/
theorem vram_laws : Stop.VramLaws (P := Unit) (A := A) (fun gb => Good gb.ppu) where
  vv _ _ _ := rfl
  good gb b g := good_set_vram gb.ppu b g
  dot _ _ _ := rfl
  cc _ _ := rfl
  halted _ _ _ := rfl
  write p i v b := by
    show Unit.map (Unit.map p _) _ = Unit.map (Unit.map p _) _
    unfold Unit.map Ppu.dma_write
    dsimp only
    split <;> rfl
  en _ _ := rfl

/-! ## Further field facts of a VRAM store -/

omit [QuickApu A] in
theorem vidle (g : Gb Unit A) (b : ByteArray) (h : Ratboy.Ppu.Idle g) : Ratboy.Ppu.Idle (Stop.vr g b) := h

omit [QuickApu A] in
theorem vown (g : Gb Unit A) (b : ByteArray) (h : Ratboy.Ppu.Owned g) : Ratboy.Ppu.Owned (Stop.vr g b) := h

theorem vrq (p : Unit) (b : ByteArray) :
    LibPpu.hdma_request (PpuPort.set_vram p b) = LibPpu.hdma_request p := rfl

theorem vs (p : Unit) : PpuPort.set_vram p (PpuPort.vram p) = p := rfl

end Ratboy.Ppu.GoodPpu

namespace Ratboy.Ppu

/-- **`Quiets`** for the display unit's invariant. -/
theorem quiets {A : Type} [Quick.Behind.QuickApu A] :
    Quick.CaseObs.Quiets (P := Unit) (A := A) (fun gb => GoodPpu.Good gb.ppu) where
  ppu := GoodPpu.quiet_ppu_good
  hold := GoodPpu.quiet_hold
  vram := GoodPpu.vram_laws

end Ratboy.Ppu
