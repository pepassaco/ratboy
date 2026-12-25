/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.RenderFree
import RatboyModel.Machine.ReachLink
/-! # The whole-machine link, headless

`run_link_from_power_on` (`Machine/ReachLink.lean`) is stated for `Machine.power_on`, which draws.
With `headless_run_same` (`Machine/RenderFree.lean`) it holds for the headless console too, for
everything of the specification's state but the display unit's render switch and pixel pipeline:
the specification's display state with only its timing core (`PpuState.core`). -/

namespace Ratboy.Machine.RenderFree

open RatboyModel.Spec RatboyModel.Spec.GbMachine
open Ratboy.Gb Ratboy.Machine Ratboy.Machine.Link Ratboy.Machine.Link.Real Ratboy.Machine.ReachRun
open Ratboy.Quick.Behind (ROOM)

/-- The specification's state of the console with of the display unit only its timing core. -/
abbrev coreView (s : GS) : GbCore PpuState.PpuCore ApuState.ApuCore :=
  Ratboy.Machine.Link.Nat.mapC PpuState.PpuState.core id s

theorem absGS_core (g : Gb Ppu.Unit Ratboy.Apu.Apu) :
    coreView (absGS g) =
      Ratboy.Machine.Link.Nat.mapC Ratboy.Ppu.PortLink.absCore id
        (Ratboy.Machine.Link.Nat.mapC id Ratboy.Apu.absApu (Ratboy.Machine.Link.absG (forget g))) :=
  rfl

/-- The abstraction to the specification, without the display unit's render switch and pipeline,
does not see the picture. -/
theorem absGS_core_same {g h : Gb Ppu.Unit Ratboy.Apu.Apu} (e : SamePic g h) :
    coreView (absGS g) = coreView (absGS h) := by
  have e' : forget g = forget h := e
  rw [absGS_core, absGS_core, e']

/-- **From power-on, the headless console is the specification's run** (with rendering off, or
any setting `r`), on everything but the display unit's render switch and pixel pipeline, for every
input sequence the display clock has room for; its outputs are those of the drawing console. -/
theorem run_link_headless (r : Bool) (cart : Cart.Cart) (boot : ByteArray) (init : InitData)
    (config : PowerOn) (inputs : List Input) (room : Reach.BOOT + 16 * inputs.length + 40 < ROOM) :
    coreView (absGS (Machine.run (headless r cart boot init config) inputs)) =
      coreView (inputs.foldl (fun (m : Gb Ppu.Unit Ratboy.Apu.Apu × GS) i =>
        ((Machine.cycle m.1 i).1,
          GbCycle.cycle portS Ratboy.Machine.Link.Real.coreS apuRustOps (upS (pressed m.1 i)) m.2
            i.buttons.toNat i.power))
        ((Gb.power_on cart boot init config : Gb Ppu.Unit Ratboy.Apu.Apu),
          absGS (Gb.power_on cart boot init config))).2 ∧
    Machine.outputs (headless (A := Ratboy.Apu.Apu) r cart boot init config) inputs =
      Machine.outputs (Machine.power_on cart boot init config : Gb Ppu.Unit Ratboy.Apu.Apu) inputs := by
  obtain ⟨h1, h2⟩ := headless_run_same (A := Ratboy.Apu.Apu) r cart boot init config inputs
  refine ⟨(absGS_core_same h1).trans ?_, h2⟩
  exact congrArg coreView (run_link_from_power_on cart boot init config inputs room)

end Ratboy.Machine.RenderFree

#print axioms Ratboy.Machine.RenderFree.run_link_headless
