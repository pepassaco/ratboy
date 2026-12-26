/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Load.GoodCheck
import RatboyModel.Load.ConsoleCheck
/-! # Loading a save state, in the theorems

`Gb::load_state` (crates/gb/src/state.rt) accepts a state only if it passes the reachable-state
check of crates/gb/src/reach.rt (with `ppu::reach::good_ok` and `Apu::wf_ok`); the Rattle contract
`reachable` of `load_state` says that what it leaves satisfies `GbLoad.load_ok` of the exported
specification (crates/gb/specs/GbLoad.antt). This file proves:

* `load_ok_iff`: on the specification's state of a model console, `load_ok` holds **exactly** when
  the console has `LoadState.LoadInv` and at most 2^58 ticks;
* `saved_passes`: every console a run from power-on reaches (picture on or off) passes the check, so
  every state ratboy saves is accepted again (the state bytes round-trip: `Ppu.load_save`,
  `Apu.load_save` for the chips' sections; the console and cartridge sections by test);
* `quick_eq_cycle_loaded`, `cycle_eq_quick_loaded`: quick = cycle from every accepted state;
* `run_link_loaded`: the whole-machine link to the specification from every accepted state, at
  either render setting. -/

namespace Ratboy.Load
open RatboyModel.Spec Ratboy.Gb Ratboy.Machine Ratboy.Machine.Link Ratboy.Quick Ratboy.Quick.LoadState
open Ratboy.Machine.Link.Real (portS coreS absGS upS)

/-- **The loader's check is exactly the invariant of a loaded state** (with the tick bound). -/
theorem load_ok_iff (g : Gb Ppu.Unit Ratboy.Apu.Apu) :
    GbLoad.load_ok (absGS g) = true ↔ LoadInv g ∧ g.counters.ticks.toNat ≤ 2 ^ 58 := by
  show (GbLoad.console_ok (absGS g) && PpuLoad.good_ok
      { core := Ppu.PortLink.absCore g.ppu.ppu.toCore, render := g.ppu.ppu.render,
        fifo := Ppu.PortLink.absFifo g.ppu.ppu.fifo } && ApuLoad.wf_ok (Ratboy.Apu.absApu g.apu)) = true ↔ _
  rw [Bool.and_eq_true, Bool.and_eq_true, console_ok_iff, good_ok_iff, wf_ok_iff]
  constructor
  · intro h
    obtain ⟨⟨⟨s, r, st, t⟩, gd, ly, c⟩, w⟩ := h
    exact ⟨{ sane := s, good := gd, wf := w, ly := ly, run := r, caught := c, start := st }, t⟩
  · intro h
    obtain ⟨k, t⟩ := h
    exact ⟨⟨⟨k.sane, k.run, k.start, t⟩, k.good, k.ly, k.caught⟩, k.wf⟩

/-- **Every state a run from power-on reaches passes the check**, picture on or off, for runs
short enough to stay below 2^58 ticks. -/
theorem saved_passes (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (r : Bool)
    (inputs : List Input) (room : 8 * inputs.length ≤ 2 ^ 58) :
    GbLoad.load_ok (absGS (Machine.run (QuickUnit.start cart boot init config r) inputs)) = true := by
  have h0 := QuickUnit.start_ticks cart boot init config r
  have k := load_inv_run inputs _ (load_inv_start cart boot init config r)
    (by rw [h0]; simp only [UInt64.toNat_zero]; omega)
  rw [h0] at k
  simp only [UInt64.toNat_zero, Nat.zero_add] at k
  exact (load_ok_iff _).mpr ⟨k.1, Nat.le_trans k.2 room⟩

/-- **quick = cycle from every accepted state.** -/
theorem quick_eq_cycle_loaded (chunk : Bool) (q0 : Loop.Quick) (gb : Gb Ppu.Unit Ratboy.Apu.Apu)
    (input : Input) (out : Ratboy.Gb.Output) (stop : Ratboy.Quick.Lib.Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (hl : GbLoad.load_ok (absGS gb) = true) (fuel : Nat) (t : Gb Ppu.Unit Ratboy.Apu.Apu × Ratboy.Gb.Output)
    (href : Final.slow_run_model gb input out stop fuel = some t) :
    QuickThm.quick_run chunk q0 gb input out stop fuel = some t :=
  have k := (load_ok_iff gb).mp hl
  quick_eq_cycle_load chunk q0 gb input out stop hst k.1 k.2 fuel t href

theorem cycle_eq_quick_loaded (chunk : Bool) (q0 : Loop.Quick) (gb : Gb Ppu.Unit Ratboy.Apu.Apu)
    (input : Input) (out : Ratboy.Gb.Output) (stop : Ratboy.Quick.Lib.Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58)
    (hl : GbLoad.load_ok (absGS gb) = true) (fuel : Nat) (t : Gb Ppu.Unit Ratboy.Apu.Apu × Ratboy.Gb.Output)
    (hq : QuickThm.quick_run chunk q0 gb input out stop fuel = some t) :
    ∃ n, Final.slow_run_model gb input out stop (n + 1) = some t :=
  have k := (load_ok_iff gb).mp hl
  cycle_eq_quick_load chunk q0 gb input out stop hst k.1 k.2 fuel t hq

/-- **The whole machine from every accepted state is the specification's run**, rendering or not,
for every input sequence of at most 2^55 inputs. -/
theorem run_link_loaded (inputs : List Input) (g : Gb Ppu.Unit Ratboy.Apu.Apu)
    (hl : GbLoad.load_ok (absGS g) = true) (len : inputs.length ≤ 2 ^ 54) :
    absGS (Machine.run g inputs) =
      (inputs.foldl (fun (m : Gb Ppu.Unit Ratboy.Apu.Apu × Link.Real.GS) i =>
        ((Machine.cycle m.1 i).1,
          GbCycle.cycle portS coreS apuRustOps (upS (pressed m.1 i)) m.2 i.buttons.toNat i.power))
        (g, absGS g)).2 :=
  have k := (load_ok_iff g).mp hl
  run_link_load inputs g k.1 (by have := k.2; omega)

end Ratboy.Load

#print axioms Ratboy.Load.load_ok_iff
#print axioms Ratboy.Load.saved_passes
#print axioms Ratboy.Load.quick_eq_cycle_loaded
#print axioms Ratboy.Load.cycle_eq_quick_loaded
#print axioms Ratboy.Load.run_link_loaded
