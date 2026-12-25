/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachFlag
import RatboyModel.Machine.ReachIdle
import RatboyModel.Machine.ReachPend
/-! The machine facts of every console reachable from power-on by `Gb::cycle`, for the concrete
PPU: `Sane`. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Ppu Ratboy.Machine.Link

variable {A : Type} [MachineApu A]

/-- The CPU and DMA facts (`Inv`, with `step`: the interrupt step and HALT check), none about the picture (a headless run, `render = false`, is as reachable as a drawing one), the PPU's halt flag (`FlagOk`), a running serial transfer has time left, and the PPU's clock is
within twice the tick count plus the boot's dots. -/
structure Sane (g : Gb Ppu.Unit A) : Prop where
  inv : Inv g
  flag : FlagOk g
  idle : g.dma.running = false → g.ppu.ppu.oam_dma = false
  /-- A transfer with the PPU's OAM-DMA flag still off has not started. -/
  pending : g.dma.running = true → g.ppu.ppu.oam_dma = false → g.dma.start_pos ≠ 0 ∨ g.dma.pos ≥ 0xFE
  serial : SerialBound g.serial
  clock : ClockOk g

private theorem dma_post_boot (g : Gb Ppu.Unit A) : (post_boot g).dma = g.dma := by
  have s : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_start x b c).dma = x.dma :=
    fun x b c => by unfold boot_start; dsimp only; repeat' split
                    all_goals rfl
  have cl : ∀ x : Gb Ppu.Unit A, (boot_clear x).dma = x.dma := fun x => by
    unfold boot_clear; rfl
  have m : ∀ (x : Gb Ppu.Unit A) (b : Bool) (t : UInt8), (boot_memory x b t).dma = x.dma :=
    fun x b t => by unfold boot_memory; rfl
  have p : ∀ (x : Gb Ppu.Unit A) (c : BootChoice) (d : Bool), (boot_ppu x c d).dma = x.dma :=
    fun x c d => by unfold boot_ppu; dsimp only; repeat' split
                    all_goals rfl
  have f : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_finish x b c).dma = x.dma :=
    fun x b c => by unfold boot_finish; dsimp only; repeat' split
                    all_goals rfl
  unfold post_boot
  dsimp only
  rw [f, p, m]
  split
  · rw [cl, s]
  · rw [s]

private theorem dma_apply_io (g : Gb Ppu.Unit A) (init : InitData) :
    (apply_io g init).dma.running = g.dma.running := by
  have io : ∀ h : Gb Ppu.Unit A, (apply_io_ppu h init).dma.running = h.dma.running := fun h => by
    unfold apply_io_ppu; rfl
  unfold apply_io
  exact io _

private theorem fresh_dma_off (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) :
    (fresh cart boot init config counters : Gb Ppu.Unit A).dma.running = false := by
  have k : ∀ (g : Gb Ppu.Unit A) (has : Bool), g.dma.running = false →
      (if !has then post_boot (apply_io g init) else apply_io g init).dma.running = false := by
    intro g has h
    cases has
    · exact (congrArg (·.running) (dma_post_boot _)).trans ((dma_apply_io _ _).trans h)
    · exact (dma_apply_io _ _).trans h
  unfold fresh
  dsimp only
  refine k _ _ ?_
  rfl

theorem power_on_sane (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    Sane (Gb.power_on cart boot init config : Gb Ppu.Unit A) :=
  { inv := power_on_inv cart boot init config
    flag := power_on_flag cart boot init config
    idle := power_on_idle cart boot init config
    pending := fun r => by
      have z : (Gb.power_on cart boot init config : Gb Ppu.Unit A).dma.running = false :=
        fresh_dma_off _ _ _ _ _
      exact absurd (z.symm.trans r) (by simp)
    serial := power_on_bounded cart boot init config
    clock := Nat.le_trans (power_on_cc cart boot init config) (Nat.le_add_left _ _) }

/-- **`Gb::cycle` keeps `Sane`** below the tick bound, whatever the output so far. -/
theorem cycle_sane (i : Input) (g : Gb Ppu.Unit A) (out : Gb.Output)
    (room : g.counters.ticks.toNat < 2 ^ 62) (s : Sane g) :
    Sane (Gb.cycle Clock.m_cycle g i out).1 :=
  { inv := cycle_inv_out g i out s.inv
    flag := cycle_flag i g out s.flag
    idle := cycle_idle i g out s.idle
    pending := Pend.cycle_pendok unit_oam g i out (fun h r => by
        have z : (power_up h).dma.running = false := by
          unfold power_up
          exact fresh_dma_off _ _ _ _ _
        exact absurd (z.symm.trans r) (by simp)) s.pending
    serial := cycle_bounded_out g i out s.serial
    clock := cycle_clock unit_cc (fun h => power_up_cc h) g i out room s.clock }

#print axioms power_on_sane
#print axioms cycle_sane

end Ratboy.Machine.Reach
