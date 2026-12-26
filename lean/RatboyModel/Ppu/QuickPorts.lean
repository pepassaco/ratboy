/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Ppu.QuickAssembly
import RatboyModel.Ppu.FifoSplit
import RatboyModel.Quick.CaseBlockW
import RatboyModel.Quick.CaseStallDma
/-! # quick's port laws for the concrete PPU

`PutLaws` (quick's direct VRAM store) and `StallLaws` (the reset stall counter) for `Ppu.Unit`. -/

namespace Ratboy.Ppu

open Ratboy.Gb Ratboy.Quick Ratboy.Quick.Lib

/-- **`PutLaws`** for the concrete PPU: a VRAM store changes only VRAM, and `vram_index` reads
only the bank and the size of VRAM. -/
theorem put_laws : CaseBlockW.PutLaws Unit where
  view _ _ _ := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  index_put p i v a := by
    show Lcd.vram_index { p.ppu.toCore with vram := p.ppu.vram.set! i v } a = Lcd.vram_index p.ppu.toCore a
    unfold Lcd.vram_index
    rw [Ratboy.Mem.size_set!]
  index_off p a lo hi := by
    show Lcd.vram_index p.ppu.toCore a = Lcd.vram_index p.ppu.toCore 0x8000 + (a &&& 0x1FFF).toNat
    unfold Lcd.vram_index
    have : ((0x8000 : UInt16) &&& 0x1FFF).toNat = 0 := rfl
    rw [this, Nat.add_zero]

/-- **`StallLaws`** for any `Good` and `Idle` that read only the PPU. -/
theorem stall_laws {A : Type} [Behind.QuickApu A] (G I : Unit → Prop) :
    CaseStallDma.StallLaws (P := Unit) (A := A) (fun gb => G gb.ppu) (fun gb => I gb.ppu) where
  good_stall _ _ h := h
  idle_stall _ _ h := h

end Ratboy.Ppu
