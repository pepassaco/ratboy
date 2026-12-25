/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachCycle
import RatboyModel.Ppu.GoodPower
import RatboyModel.Machine.ReachPowerUp
import RatboyModel.Machine.LinkLaws
import RatboyModel.Ppu.GoodWrite
import RatboyModel.Ppu.GoodFlip
/-! **The whole machine with the real display and sound units is the specification over every input
sequence** (`run_link_real`), from any state with the run invariant (`Run`), in particular from
power-on (`run_power_on`). -/

namespace Ratboy.Machine.Link.Real
open RatboyModel.Spec RatboyModel.Spec.GbMachine
open Ratboy.Gb Ratboy.Machine Ratboy.Machine.ReachRun
open Ratboy.Quick.Behind (ROOM)

/-- What a run keeps, at display clock `c`. -/
structure Run (c : Nat) (g : Gb Ppu.Unit Ratboy.Apu.Apu) : Prop where
  inv : Reach.Inv g
  ser : SerialBound g.serial
  run : RunInv g
  ppu : @Inv g4 c g.ppu

variable (L : Laws) (W : Ratboy.Ppu.GoodPpu.WriteLaw)

include W in
/-- The display invariant where power comes back. -/
theorem power_up_inv4 (g : Gb Ppu.Unit Ratboy.Apu.Apu) :
    @Inv g4 (power_up g).ppu.ppu.cc.toNat (power_up g).ppu := by
  refine ⟨Ratboy.Ppu.GoodPpu.good_power_up W g, fun hd _ => absurd ((ds_power_up g).symm.trans hd) (by decide),
    ?_, rfl⟩
  unfold power_up
  exact Reach.fresh_render _ _ _ _ _

theorem run_inv_power_up (g : Gb Ppu.Unit Ratboy.Apu.Apu) : RunInv (power_up g) :=
  { stp := (both_of_phase (young_power_up g).1).1, cpy := (both_of_phase (young_power_up g).1).2,
    yng := fun _ => young_power_up g, hst := fun x => absurd ((young_power_up g).1.symm.trans x.1) (by decide) }

include L W in
/-- **One input.** -/
theorem run_step (g : Gb Ppu.Unit Ratboy.Apu.Apu) (i : Input) (c : Nat) (r : Run c g)
    (room : max c Reach.BOOT + 40 < ROOM) :
    absGS (Machine.cycle g i).1 =
        GbCycle.cycle portS coreS apuRustOps (upS (pressed g i)) (absGS g) i.buttons.toNat i.power ∧
      ∃ c', c' ≤ max c Reach.BOOT + 16 ∧ Run c' (Machine.cycle g i).1 := by
  have hc0 : (power_up (pressed g i)).ppu.ppu.cc.toNat ≤ Reach.BOOT := Reach.power_up_cc _
  have up : g.powered = false → i.power = true →
      @Inv g4 (power_up (pressed g i)).ppu.ppu.cc.toNat (power_up (pressed g i)).ppu ∧
        (power_up (pressed g i)).ppu.ppu.cc.toNat + 24 < ROOM :=
    fun _ _ => ⟨power_up_inv4 W _, by omega⟩
  have iy : Reach.Inv (pressed g i) :=
    { halted := r.inv.halted, ack := r.inv.ack, rom := r.inv.rom, step := r.inv.step, fetch := r.inv.fetch }
  have hy : RunInv (pressed g i) :=
    { stp := r.run.stp, cpy := r.run.cpy, yng := r.run.yng, hst := r.run.hst }
  have rd : i.power = true → Ready (settle (pressed g i) i.power).1 := fun hq => by
    unfold settle
    cases hp : (pressed g i).powered
    · simp only [hq, Bool.false_eq_true, if_false, Bool.not_true, if_true]
      exact ready_of' _ (Reach.power_up_inv _) (power_up_bounded _) (run_inv_power_up _)
    · simp only [hq, if_true]
      exact ready_of' _ iy r.ser hy
  obtain ⟨k1, _, c', l', iv⟩ := cycle_link_real L g i c _ r.ppu (by omega) r.ser up rd
  refine ⟨k1, c', by omega, ?_⟩
  exact { inv := Reach.cycle_inv g i r.inv, ser := cycle_bounded g i r.ser,
          run := run_inv_cycle L young_power_up g i c _ r.inv r.ser r.run r.ppu (by omega) up, ppu := iv }

include L W in
/-- **`Machine.run` with the real display and sound units is the specification's run**, from any
state with the run invariant, over any inputs the display clock has room for. -/
theorem run_link_real (inputs : List Input) (g : Gb Ppu.Unit Ratboy.Apu.Apu) (c : Nat) (r : Run c g)
    (room : max c Reach.BOOT + 16 * inputs.length + 40 < ROOM) :
    absGS (Machine.run g inputs) =
      (inputs.foldl (fun (m : Gb Ppu.Unit Ratboy.Apu.Apu × GS) i =>
        ((Machine.cycle m.1 i).1,
          GbCycle.cycle portS coreS apuRustOps (upS (pressed m.1 i)) m.2 i.buttons.toNat i.power))
        (g, absGS g)).2 := by
  induction inputs generalizing g c with
  | nil => rfl
  | cons i is ih =>
    simp only [List.length_cons] at room
    obtain ⟨e, c', l', r'⟩ := run_step L W g i c r (by omega)
    show absGS (Machine.run (Machine.cycle g i).1 is) = _
    rw [List.foldl_cons]
    dsimp only
    rw [← e]
    exact ih _ c' r' (by omega)

include W in
/-- **The run invariant at power-on.** -/
theorem run_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    Run (Gb.power_on cart boot init config : Gb Ppu.Unit Ratboy.Apu.Apu).ppu.ppu.cc.toNat
      (Gb.power_on cart boot init config) :=
  { inv := Reach.power_on_inv cart boot init config
    ser := power_on_bounded cart boot init config
    run := { stp := (both_of_phase (young_power_on cart boot init config).1).1,
             cpy := (both_of_phase (young_power_on cart boot init config).1).2,
             yng := fun _ => young_power_on cart boot init config,
             hst := fun x => absurd ((young_power_on cart boot init config).1.symm.trans x.1) (by decide) }
    ppu := ⟨Ratboy.Ppu.GoodPpu.good_power_on W cart boot init config,
      fun hd _ => absurd ((ds_power_on cart boot init config).symm.trans hd) (by decide), Reach.power_on_render cart boot init config, rfl⟩ }

include L W in
/-- **From power-on, `Machine.run` with the real display and sound units is the specification's
run** for every input sequence of fewer than about 2^56 M-cycles. -/
theorem run_link_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (inputs : List Input) (room : Reach.BOOT + 16 * inputs.length + 40 < ROOM) :
    absGS (Machine.run (Gb.power_on cart boot init config) inputs) =
      (inputs.foldl (fun (m : Gb Ppu.Unit Ratboy.Apu.Apu × GS) i =>
        ((Machine.cycle m.1 i).1,
          GbCycle.cycle portS coreS apuRustOps (upS (pressed m.1 i)) m.2 i.buttons.toNat i.power))
        ((Gb.power_on cart boot init config : Gb Ppu.Unit Ratboy.Apu.Apu),
          absGS (Gb.power_on cart boot init config))).2 := by
  have hc : (Gb.power_on cart boot init config : Gb Ppu.Unit Ratboy.Apu.Apu).ppu.ppu.cc.toNat ≤ Reach.BOOT :=
    Nat.le_trans (Reach.power_on_cc cart boot init config) (Nat.le_refl _)
  exact run_link_real L W inputs _ _ (run_power_on W cart boot init config) (by omega)

#print axioms run_step
#print axioms run_link_real
#print axioms run_link_power_on

/-! ## The display unit's laws, discharged -/

-- `laws : Laws` is `Machine/LinkLaws.lean`'s.

/-- **`WriteLaw` holds** (a CPU write at single speed to a unit whose event cache is stale). -/
theorem write_law : Ratboy.Ppu.GoodPpu.WriteLaw := fun u a v g room hd => by
  have e : (Ratboy.Ppu.GoodPpu.refreshP u.ppu).ds = u.ppu.ds := by
    rw [Ratboy.Ppu.GoodPpu.refreshP_eq]
  exact Ratboy.Ppu.GoodPpu.good_write_nr u a v g room (fun h => absurd (hd.symm.trans h) (by decide))
    (fun h _ => absurd (hd.symm.trans (e.symm.trans h)) (by decide))

/-- **From power-on, `Machine.run` with the real display and sound units is the specification's
run**, for every input sequence the display clock has room for (fewer than about 2^56 M-cycles). -/
theorem run_link_from_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData)
    (config : PowerOn) (inputs : List Input) (room : Reach.BOOT + 16 * inputs.length + 40 < ROOM) :
    absGS (Machine.run (Gb.power_on cart boot init config) inputs) =
      (inputs.foldl (fun (m : Gb Ppu.Unit Ratboy.Apu.Apu × GS) i =>
        ((Machine.cycle m.1 i).1,
          GbCycle.cycle portS coreS apuRustOps (upS (pressed m.1 i)) m.2 i.buttons.toNat i.power))
        ((Gb.power_on cart boot init config : Gb Ppu.Unit Ratboy.Apu.Apu),
          absGS (Gb.power_on cart boot init config))).2 :=
  run_link_power_on laws write_law cart boot init config inputs room

#print axioms write_law
#print axioms run_link_from_power_on

end Ratboy.Machine.Link.Real
