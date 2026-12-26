/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachObs
/-! The PPU's OAM-DMA flag is on only while a transfer is under way (`DmaOk`): the walk of
`ReachObs`, for this invariant. -/

namespace Ratboy.Machine.Reach.DmaFlag

open Ratboy.Gb Ratboy.Machine.Link
open Ratboy.Machine.Reach.Walk (Walk cycle_keeps)

/-- `flag` is the PPU's OAM-DMA flag: only `set_oam_dma` writes it. -/
structure FlagLaws {P : Type} [MachinePpu P] (obs : P → Bool) : Prop extends BaseLaws obs where
  set_oam_dma : ∀ (p : P) b, obs (DmaPpu.set_oam_dma p b) = b

variable {P A : Type} [MachinePpu P] [MachineApu A] {obs : P → Bool}

/-- With the flag on, a transfer is under way. -/
def DmaOk (obs : P → Bool) (g : Gb P A) : Prop := obs g.ppu = true → g.dma.running = true

/-! ## `DmaOk` -/

private theorem flag_off {g' : Gb P A} (e : obs g'.ppu = false) : DmaOk obs g' :=
  fun h => by rw [e] at h; cases h

private instance : Walk obs (FlagLaws obs) (DmaOk (P := P) (A := A) obs) where
  base L := L.toBaseLaws
  flag _ _ e r k h := (congrArg (·.1) r).trans (k (e.symm.trans h))
  start _ _ _ _ := rfl
  finish g L _ := by
    refine flag_off ?_
    unfold Dma.finish_dma
    dsimp only
    split <;> exact L.set_oam_dma _ _
  advance g _ r _ := fun _ => by
    unfold Dma.advance
    dsimp only
    split <;> first | exact r | rfl

theorem cycle_dmaok (L : FlagLaws obs) (g : Gb P A) (i : Input) (out : Gb.Output)
    (up : ∀ h : Gb P A, DmaOk obs (power_up h)) (ok : DmaOk obs g) :
    DmaOk obs (Gb.cycle Clock.m_cycle g i out).1 :=
  cycle_keeps L g i out up ok

#print axioms cycle_dmaok

end Ratboy.Machine.Reach.DmaFlag
