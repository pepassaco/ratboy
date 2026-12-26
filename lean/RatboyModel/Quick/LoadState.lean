/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.LinkRunUnit
/-! # Loaded save states

`Gb::load_state` (crates/gb/src/state.rt) refuses a state that fails the reachable-state check of
crates/gb/src/reach.rt. This file states what that check means for the model and what follows:

* `LoadInv`: `QuickUnit.SaneU` without its input-dependent part (`FinOk`), which is replaced by
  `Reach.Start` of a powered console (at a fetch boundary, or as power came up);
* `LoadInv` holds at power-on (picture on or off) and is kept by every `Gb::cycle` below the tick
  bound, so every console a run reaches has it (`load_inv_start`, `load_inv_cycle`, `load_inv_run`);
* from a `LoadInv` state with at most 2^58 ticks: **quick = cycle** (`quick_eq_cycle_load`,
  `cycle_eq_quick_load`) and **the whole-machine link** to the specification, at either render
  setting (`run_link_load`).

`Quick/LoadCheck.lean` proves that the check the loader applies, on the specification's state, is
exactly `LoadInv` with the tick bound. -/

namespace Ratboy.Quick.LoadState

open Ratboy.Gb Ratboy.Machine Ratboy.Machine.Link Ratboy.Machine.ReachRun Ratboy.Quick.Loop
open Ratboy.Machine.Link.Real (portS coreS absGS upS)
open RatboyModel.Spec
open Ratboy.Quick.QuickUnit (A SaneU apu_closed)

/-- **The invariant of a loaded state**: the reachable-state facts of `SaneU`, and a powered
console at a fetch boundary or as power came up (`SaneU`'s `FinOk` asks this of the next input). -/
structure LoadInv (g : Gb Ppu.Unit A) : Prop where
  sane : Reach.Sane g
  good : Ratboy.Ppu.GoodPpu.Good g.ppu
  wf : g.apu.WF
  ly : Ratboy.Ppu.GoodLy.G 4 g.ppu
  run : RunInv g
  caught : Ratboy.Ppu.Caught g.ppu
  start : g.powered = true → Reach.Start g

/-- The power latch follows the input line, whatever the output so far. -/
theorem cycle_powered_out (x : Gb Ppu.Unit A) (i : Input) (out : Gb.Output) :
    (Ratboy.Gb.cycle Clock.m_cycle x i out).1.powered = i.power := by
  have hs := settle_powered { x with joypad := { x.joypad with buttons := i.buttons } } i.power
  simp only [Ratboy.Gb.cycle]
  generalize settle { x with joypad := { x.joypad with buttons := i.buttons } } i.power = r at hs
  obtain ⟨g, run⟩ := r
  dsimp only at hs ⊢
  split
  · rw [m_cycle_powered]; exact hs
  · rw [(off_cycle_keeps g).powered]; exact hs

/-- **`Gb::cycle` keeps `LoadInv`** below the tick bound, with any input and output. -/
theorem load_inv_cycle (g : Gb Ppu.Unit A) (i : Input) (out : Gb.Output) (h : LoadInv g)
    (room : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18) :
    LoadInv (Ratboy.Gb.cycle Clock.m_cycle g i out).1 :=
  have c := cycle_keeps g i out h.sane h.run h.good h.ly room
  { sane := Reach.cycle_sane i g out (by omega) h.sane, good := c.2.1,
    wf := Reach.cycle_apu apu_closed g i out h.sane.serial h.wf, ly := c.2.2.1, run := c.2.2.2,
    caught := Reach.cycle_caught g i out h.sane h.caught c.1 room,
    start := fun hp => by
      cases hi : i.power
      · rw [cycle_powered_out, hi] at hp; cases hp
      · exact .inl (Reach.fin_cycle_start_out g i out h.start hi).2 }

/-- **The first cycle from a `LoadInv` state ends in `SaneU`** for its input (as `sane_first`). -/
theorem sane_first_load (g : Gb Ppu.Unit A) (input : Input) (out : Gb.Output) (h : LoadInv g)
    (room : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18) :
    SaneU input (whole input g out).1 :=
  have k := load_inv_cycle g input out h room
  { sane := k.sane, fin := fun hi => Reach.fin_cycle_start_out g input out h.start hi, good := k.good,
    wf := k.wf, ly := k.ly, run := k.run, caught := k.caught }

/-- **`LoadInv` at power-on**, picture on (`r = true`) or off. -/
theorem load_inv_start (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) (r : Bool) :
    LoadInv (QuickUnit.start cart boot init config r) :=
  { sane := QuickUnit.sane_start cart boot init config r,
    good := QuickUnit.good_start cart boot init config r,
    wf := Reach.power_on_apu apu_closed cart boot init config,
    ly := QuickUnit.ly_start cart boot init config r,
    run := QuickUnit.run_start cart boot init config r,
    caught := Ratboy.Ppu.GoodPpu.caught_start cart boot init config r,
    start := fun _ => QuickUnit.start_start cart boot init config r }

theorem machine_cycle_eq (g : Gb Ppu.Unit A) (i : Input) :
    (Machine.cycle g i).1 = (Ratboy.Gb.cycle Clock.m_cycle g i {}).1 := rfl

/-- **Every console a run from power-on reaches has `LoadInv`** (below the tick bound): so every
state ratboy saves passes the loader's check (`LoadCheck.load_ok_iff`). -/
theorem load_inv_run (inputs : List Input) (g : Gb Ppu.Unit A) (h : LoadInv g)
    (room : g.counters.ticks.toNat + 8 * inputs.length < 2 ^ 59 - 2 ^ 18) :
    LoadInv (Machine.run g inputs) ∧
      (Machine.run g inputs).counters.ticks.toNat ≤ g.counters.ticks.toNat + 8 * inputs.length := by
  induction inputs generalizing g with
  | nil => exact ⟨h, Nat.le_refl _⟩
  | cons i is ih =>
    simp only [List.length_cons] at room
    have r0 : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 := by omega
    have t := Reach.step_ticks i g {} (Nat.lt_trans r0 (by decide))
    obtain ⟨k1, k2⟩ := ih (Machine.cycle g i).1 (load_inv_cycle g i {} h (by omega))
      (by rw [machine_cycle_eq]; omega)
    refine ⟨k1, ?_⟩
    rw [machine_cycle_eq] at k2
    simp only [List.length_cons]
    exact Nat.le_trans k2 (by omega)

/-- **quick = cycle from a loaded state**: from any `LoadInv` state with at most 2^58 ticks,
`quick::run` returns what `slow_run` returns. -/
theorem quick_eq_cycle_load (chunk : Bool) (q0 : Quick) (gb : Gb Ppu.Unit A) (input : Input)
    (out : Ratboy.Gb.Output) (stop : Ratboy.Quick.Lib.Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (hs : LoadInv gb)
    (ht : gb.counters.ticks.toNat ≤ 2 ^ 58) (fuel : Nat) (t : Gb Ppu.Unit A × Ratboy.Gb.Output)
    (href : Final.slow_run_model gb input out stop fuel = some t) :
    QuickThm.quick_run chunk q0 gb input out stop fuel = some t :=
  QuickThm.quick_eq_cycle_x chunk (QuickUnit.hyps chunk input stop hst) q0 gb out fuel
    (sane_first_load gb input out hs (by omega))
    (by have := Reach.step_ticks input gb out (by omega)
        show (Ratboy.Gb.cycle Clock.m_cycle gb input out).1.counters.ticks.toNat < _
        omega) t href

/-- **Conversely, from a loaded state**: whatever `quick::run` returns is `slow_run`'s result. -/
theorem cycle_eq_quick_load (chunk : Bool) (q0 : Quick) (gb : Gb Ppu.Unit A) (input : Input)
    (out : Ratboy.Gb.Output) (stop : Ratboy.Quick.Lib.Stop) (hst : stop.ticks.toNat ≤ 2 ^ 58) (hs : LoadInv gb)
    (ht : gb.counters.ticks.toNat ≤ 2 ^ 58) (fuel : Nat) (t : Gb Ppu.Unit A × Ratboy.Gb.Output)
    (hq : QuickThm.quick_run chunk q0 gb input out stop fuel = some t) :
    ∃ n, Final.slow_run_model gb input out stop (n + 1) = some t :=
  QuickThm.slow_of_quick_x chunk (QuickUnit.hyps chunk input stop hst) q0 gb out fuel
    (sane_first_load gb input out hs (by omega))
    (by have := Reach.step_ticks input gb out (by omega)
        show (Ratboy.Gb.cycle Clock.m_cycle gb input out).1.counters.ticks.toNat < _
        omega) t hq

/-- **The whole machine from a loaded state is the specification's run**: from any `LoadInv`
state, rendering or not, `Machine.run` with the real display and sound units is the run of the
exported specification on the chips' own specifications, over every input sequence the tick bound
has room for. -/
theorem run_link_load (inputs : List Input) (g : Gb Ppu.Unit A) (h : LoadInv g)
    (room : g.counters.ticks.toNat + 8 * inputs.length < 2 ^ 59 - 2 ^ 18) :
    absGS (Machine.run g inputs) =
      (inputs.foldl (fun (m : Gb Ppu.Unit A × Link.Real.GS) i =>
        ((Machine.cycle m.1 i).1,
          GbCycle.cycle portS coreS apuRustOps (upS (pressed m.1 i)) m.2 i.buttons.toNat i.power))
        (g, absGS g)).2 := by
  induction inputs generalizing g with
  | nil => rfl
  | cons i is ih =>
    simp only [List.length_cons] at room
    have r0 : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 := by omega
    have r1 : g.counters.ticks.toNat + 8 + 8 * is.length < 2 ^ 59 - 2 ^ 18 := by omega
    have t := Reach.step_ticks i g {} (Nat.lt_trans r0 (by decide))
    obtain ⟨hi, hc, hser, hu, hrd⟩ := LinkRunUnit.cycle_hyps i g h.sane h.run h.good h.ly r0
    have cl := Ratboy.Machine.Link.Any.cycle_link_any Ratboy.Machine.Link.Real.laws g i _ _ hi hc hser hu hrd
    show absGS (Machine.run (Machine.cycle g i).1 is) = _
    rw [List.foldl_cons]
    dsimp only
    rw [← cl.1]
    exact ih _ (load_inv_cycle g i {} h r0) (by
      rw [machine_cycle_eq]
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_right t _) r1)

end Ratboy.Quick.LoadState

#print axioms Ratboy.Quick.LoadState.load_inv_run
#print axioms Ratboy.Quick.LoadState.quick_eq_cycle_load
#print axioms Ratboy.Quick.LoadState.cycle_eq_quick_load
#print axioms Ratboy.Quick.LoadState.run_link_load
