/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachLink
import RatboyModel.Machine.LinkVideo
/-! **The picture of a whole run.** `Machine.run` with the display and sound units draws, into
`Ppu.Unit.video` (the console's `Output::video`), the picture `GbCycle.cycle_picture` gives
(`crates/gb/specs/GbCycle.antt`, with the picture operations `picS` of `GbMachineAbs.antt` and the
picture asked for, `want_video = true`), cycle by cycle along the specification's run
(`run_video_from_power_on`).

The model has no `want_video`: `Machine.cycle` is the console that asks for the picture. A console
started headless (`RenderFree.headless`) is related to the drawing one by `RenderFree.run_same` on
everything but the picture (`run_link_headless`); there the host does not ask for the picture
(`Output.want_video = false`), and what `crates/gb` leaves in `Output::video` is
`cycle_picture … false`, the Rattle clause of `Gb::cycle` (no fill at frame boundaries, and the
dots draw nothing while rendering is off). -/

namespace Ratboy.Machine.Link.Video

open RatboyModel.Spec RatboyModel.Spec.GbMachine
open Ratboy.Gb Ratboy.Machine Ratboy.Machine.ReachRun Ratboy.Ppu.PortLink
open Ratboy.Machine.Link.Real (Run Laws Ready Inv g4 absGS upS portS coreS power_up_inv4
  run_inv_power_up run_step run_power_on laws write_law ready_of' GS)
open Ratboy.Machine.Link (absGA pressed)
open Ratboy.Quick.Behind (ROOM)

variable (L : Laws) (W : Ratboy.Ppu.GoodPpu.WriteLaw)

include L W in
/-- **One input, the picture included**, from any state with the run invariant. -/
theorem run_step_video (g : Gb Ppu.Unit Ratboy.Apu.Apu) (i : Input) (c : Nat) (r : Run c g)
    (room : max c Reach.BOOT + 40 < ROOM) :
    absVideo (Machine.cycle g i).1.ppu.video =
      GbCycle.cycle_picture portS coreS apuRustOps picS (upS (pressed g i)) (absGS g)
        i.buttons.toNat i.power true (absVideo g.ppu.video) := by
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
  have k := cycle_link_video L g i c _ r.ppu (by omega) r.ser up rd
  have e : MV (absGA g) = lift (absGS g) (absVideo g.ppu.video) := rfl
  rw [e, pair_cycle_video] at k
  exact congrArg (fun x : GV => x.ppu.2) k

include L W in
/-- **The picture of a run**, from any state with the run invariant: the specification's run
carries the state (`GbCycle.cycle`, as in `run_link_real`) and `cycle_picture` the picture. -/
theorem run_video (inputs : List Input) (g : Gb Ppu.Unit Ratboy.Apu.Apu) (c : Nat) (r : Run c g)
    (room : max c Reach.BOOT + 16 * inputs.length + 40 < ROOM) :
    absVideo (Machine.run g inputs).ppu.video =
      (inputs.foldl (fun (m : Gb Ppu.Unit Ratboy.Apu.Apu × GS × PpuVideo.PpuVideo) i =>
        ((Machine.cycle m.1 i).1,
          GbCycle.cycle portS coreS apuRustOps (upS (pressed m.1 i)) m.2.1 i.buttons.toNat i.power,
          GbCycle.cycle_picture portS coreS apuRustOps picS (upS (pressed m.1 i)) m.2.1
            i.buttons.toNat i.power true m.2.2))
        (g, absGS g, absVideo g.ppu.video)).2.2 := by
  induction inputs generalizing g c with
  | nil => rfl
  | cons i is ih =>
    simp only [List.length_cons] at room
    obtain ⟨e, c', l', r'⟩ := run_step L W g i c r (by omega)
    have pv := run_step_video L W g i c r (by omega)
    show absVideo (Machine.run (Machine.cycle g i).1 is).ppu.video = _
    rw [List.foldl_cons]
    dsimp only
    rw [← e, ← pv]
    exact ih _ c' r' (by omega)

/-- **From power-on, the picture `Machine.run` draws is the specification's**, for every
cartridge, boot ROM, power-on data, configuration and input sequence (power cycles included)
the display clock has room for. -/
theorem run_video_from_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData)
    (config : PowerOn) (inputs : List Input) (room : Reach.BOOT + 16 * inputs.length + 40 < ROOM) :
    absVideo (Machine.run (Gb.power_on cart boot init config : Gb Ppu.Unit Ratboy.Apu.Apu) inputs).ppu.video =
      (inputs.foldl (fun (m : Gb Ppu.Unit Ratboy.Apu.Apu × GS × PpuVideo.PpuVideo) i =>
        ((Machine.cycle m.1 i).1,
          GbCycle.cycle portS coreS apuRustOps (upS (pressed m.1 i)) m.2.1 i.buttons.toNat i.power,
          GbCycle.cycle_picture portS coreS apuRustOps picS (upS (pressed m.1 i)) m.2.1
            i.buttons.toNat i.power true m.2.2))
        ((Gb.power_on cart boot init config : Gb Ppu.Unit Ratboy.Apu.Apu),
          absGS (Gb.power_on cart boot init config),
          absVideo (Gb.power_on cart boot init config : Gb Ppu.Unit Ratboy.Apu.Apu).ppu.video)).2.2 := by
  have hc : (Gb.power_on cart boot init config : Gb Ppu.Unit Ratboy.Apu.Apu).ppu.ppu.cc.toNat ≤ Reach.BOOT :=
    Nat.le_trans (Reach.power_on_cc cart boot init config) (Nat.le_refl _)
  exact run_video laws write_law inputs _ _ (run_power_on write_law cart boot init config) (by omega)

#print axioms run_step_video
#print axioms run_video
#print axioms run_video_from_power_on

/-! ## The picture of the parts of an M-cycle (for the quick engine's links) -/

open Ratboy.Machine.Link.Real (Grade Resumes PA CA oA GM body_after_real) in
omit L W in
/-- The HDMA/GDMA service M-cycle's picture, on the model's states (`at_m_cycle_hdma`'s
hypotheses). -/
theorem m_cycle_hdma_picture_eq (L : Laws) [γ : Grade] (h4 : γ.j ≤ 4) (c : Nat) (g : GM)
    (h : Inv c g.ppu) (hi : c + 16 + 8 < ROOM) (two : 2 ≤ c) (x : Resumes c g) :
    absVideo (GbCycle.m_cycle_hdma PA CA oA g).ppu.video =
      GbCycle.m_cycle_hdma_picture portS coreS oA picS (Real.M g) true (absVideo g.ppu.video) := by
  have k := (at_m_cycle_hdma L h4 c g h hi two x).1
  have e : MV g = lift (Real.M g) (absVideo g.ppu.video) := rfl
  rw [e, pair_m_cycle_hdma] at k
  exact (congrArg (fun x : GV => x.ppu.2) k).symm

open Ratboy.Machine.Link.Real (PA CA oA) in
omit L W in
/-- The M-cycle's picture from a model state with `Ready` (`at_m_cycle`'s hypotheses). -/
theorem m_cycle_picture_eq (L : Laws) (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu)
    (h : @Inv g4 c zm.ppu) (hi : c + 16 + 8 < ROOM) (rd : Ready zm) :
    absVideo (GbCycle.m_cycle PA CA oA (absGA zm)).ppu.video =
      GbCycle.m_cycle_picture portS coreS oA picS (absGS zm) true (absVideo zm.ppu.video) := by
  have k := (at_m_cycle L c zm h hi rd).1
  have e : MV (absGA zm) = lift (absGS zm) (absVideo zm.ppu.video) := rfl
  rw [e, pair_m_cycle] at k
  exact (congrArg (fun x : GV => x.ppu.2) k).symm

open Ratboy.Machine.Link.Real (PA CA oA body_after_real) in
omit L W in
/-- The picture of the cycle's body (`m_cycle_body`: the CPU's access, its bus write to `IF` and
the interrupt acknowledge catch the display unit up), from a model state with `Ready`. -/
theorem body_picture_eq (L : Laws) (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu)
    (h : @Inv g4 c zm.ppu) (hi : c + 8 < ROOM) (rd : Ready zm) :
    absVideo (Clock.m_cycle_body zm {}).1.ppu.video =
      GbCycle.body_picture portS coreS oA picS (absGS zm) (absVideo zm.ppu.video) := by
  obtain ⟨γ', _, k, _⟩ := at_body L c zm h hi rd
  have e : MV (absGA zm) = lift (absGS zm) (absVideo zm.ppu.video) := rfl
  rw [e, pair_body_after (w := true)] at k
  have v := (congrArg (fun x : GV => x.ppu.2) k).symm
  rw [body_after_real] at v
  exact v

#print axioms m_cycle_hdma_picture_eq
#print axioms m_cycle_picture_eq
#print axioms body_picture_eq

end Ratboy.Machine.Link.Video
