/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ChipNat
import RatboyModel.Machine.LinkApu
import RatboyModel.Machine.LinkPowerUp
/-! Plugging the chips' specifications into the machine link.

`cycle_link_chips`: for any display state `Q` reached by `f` from the model's and any sound state
`B` reached by `h`, with operations that agree, `Machine.cycle` mapped by both is the console's
specification running on those operations. For the sound unit this is done end to end
(`cycle_link_apu`, `run_link_apu`): `Machine.cycle` with `Apu.Apu` is the specification on the
APU's own specification (`Spec.ApuGsr`, what the contracts of `crates/apu` state), through
`absApu`.

For the display unit what is needed is `PortAgrees` and `CoreAgrees` for a map from the model's
state. The Rattle PPU keeps a render switch (`PpuState.render`, `set_render`) that the model does
not have, so no map from the model's state agrees with `set_render`; the map must go to a state
with the switch erased, and `Nat.cycle_video_nat` applied once from each side. -/

namespace Ratboy.Machine.Link

open Ratboy.Gb Ratboy.Apu RatboyModel.Spec

variable {P : Type} [MachinePpu P]

/-- The APU's specification as the console calls it: addresses are 16 bits and values 8. -/
def apuRustOps : GbMachine.GbApuOps ApuState.ApuCore :=
  { apuSpecOps with
    read := fun a addr => ApuGsr.apu_read a (addr % 65536)
    write := fun a addr v => ApuGsr.apu_write a (addr % 65536) (v % 256) }

instance apu_real : Nat.Agrees absApu (apuOf Ratboy.Apu.Apu) apuRustOps :=
  { tick := fun a => (apu_tick_eq a).symm
    read := fun a x => by
      show ApuGsr.apu_read (absApu a) (x % 65536) = (a.read x.toUInt16).toNat
      have e : x.toUInt16.toNat = x % 65536 := by
        show (UInt16.ofNat x).toNat = _
        simp [UInt16.toNat_ofNat']
      rw [apu_read_eq, e]
    write := fun a x v => by
      show ApuGsr.apu_write (absApu a) (x % 65536) (v % 256) = absApu (a.write x.toUInt16 v.toUInt8)
      have e : x.toUInt16.toNat = x % 65536 := by
        show (UInt16.ofNat x).toNat = _
        simp [UInt16.toNat_ofNat']
      have e' : v.toUInt8.toNat = v % 256 := by
        show (UInt8.ofNat v).toNat = _
        simp [UInt8.toNat_ofNat']
      rw [apu_write_eq, e, e']
    div_reset := fun a => (apu_div_reset_eq a).symm
    set_double_speed := fun a on => (apu_set_double_speed_eq a on).symm
    pcm12 := fun a => (apu_pcm12_eq a).symm
    pcm34 := fun a => (apu_pcm34_eq a).symm }

/-! ## Any chips -/

/-- The display operations agree with themselves. -/
instance portSame (x : GbMachine.GbPpuPort P) : Nat.PortAgrees (id : P → P) x x := by
  constructor <;> intros <;> rfl

instance coreSame (c : GbMachine.GbPpuCore P) : Nat.CoreAgrees (id : P → P) c c := by
  constructor <;> intros <;> rfl

/-- **`Gb::cycle` with chips plugged in**: `f` and `h` take the model's display and sound states
to those of the specifications' operations. -/
theorem cycle_link_chips {Q A B : Type} [MachineApu A] (f : P → Q) (h : A → B)
    (xB : GbMachine.GbPpuPort Q) (cB : GbMachine.GbPpuCore Q) (oB : GbMachine.GbApuOps B)
    [Nat.PortAgrees f (portOf P) xB] [Nat.CoreAgrees f (coreOf P) cB]
    [Nat.Agrees h (apuOf A) oB] (g : Gb P A) (i : Input) (inv : SerialBound g.serial) :
    Nat.mapC f h (absG (Machine.cycle g i).1) =
        GbCycle.cycle xB cB oB
          (fun s => GbPower.power_up s (f (power_up (pressed g i)).ppu)
            (h (power_up (pressed g i)).apu))
          (Nat.mapC f h (absG g)) i.buttons.toNat i.power ∧
      (Machine.cycle g i).2.serial.map UInt8.toNat =
        (GbCycle.cycle_sent xB cB
          (fun s => GbPower.power_up s (f (power_up (pressed g i)).ppu)
            (h (power_up (pressed g i)).apu))
          (Nat.mapC f h (absG g)) i.buttons.toNat i.power).toList := by
  have k := cycle_link_power g i inv
  have hu : ∀ s : GbMachine.GbCore P A,
      GbPower.power_up (Nat.mapC f h s) (f (power_up (pressed g i)).ppu)
          (h (power_up (pressed g i)).apu) =
        Nat.mapC f h (upFrom (pressed g i) s) :=
    fun s => Nat.GbPower_power_up s _ _
  refine ⟨?_, ?_⟩
  · rw [k.1]
    exact (Nat.cycle_nat (f := f) (h := h) (xA := portOf P) (cA := coreOf P) (oA := apuOf A)
      (xB := xB) (cB := cB) (oB := oB) _ _ hu _ _ _).symm
  · rw [k.2]
    exact congrArg Option.toList (Nat.cycle_sent_nat (f := f) (h := h) (xA := portOf P)
      (cA := coreOf P) (xB := xB) (cB := cB) _ _ hu _ _ _).symm

/-! ## The picture switch -/

/-- With the model's operations, asking for the picture or not changes nothing: the model has no
switch. So the specification of `Gb::cycle` with `Output::want_video` is `cycle_link`'s. -/
theorem cycle_video_model {A : Type} [MachineApu A]
    (up : GbMachine.GbCore P A → GbMachine.GbCore P A) (s : GbMachine.GbCore P A)
    (buttons : Nat) (power video : Bool) :
    GbCycle.cycle_video (portOf P) (coreOf P) (apuOf A) up s buttons power video =
      GbCycle.cycle (portOf P) (coreOf P) (apuOf A) up s buttons power := by
  have r : ∀ t : GbMachine.GbCore P A,
      GbCycle.switched (portOf P) (coreOf P) t power video = t := fun t => by
    cases power
    · rfl
    · cases video <;> rfl
  have e : GbCycle.cycle_video (portOf P) (coreOf P) (apuOf A) up s buttons power video =
      GbCycle.powered_cycle (portOf P) (coreOf P) (apuOf A) power
        (GbCycle.switched (portOf P) (coreOf P)
          (GbCycle.settled up (GbCycle.buttons_set s buttons) power) power video) := rfl
  rw [e, r]
  rfl

/-! ## The real sound unit -/

/-- The console as the specification's record, the sound unit as the APU specification's. -/
def absGA (g : Gb P Ratboy.Apu.Apu) : GbMachine.GbCore P ApuState.ApuCore :=
  Nat.mapC id absApu (absG g)

/-- Powering up, on the APU specification's state. -/
def upReal (h : Gb P Ratboy.Apu.Apu) (s : GbMachine.GbCore P ApuState.ApuCore) :
    GbMachine.GbCore P ApuState.ApuCore :=
  GbPower.power_up s (power_up h).ppu (absApu (power_up h).apu)

/-- **`Gb::cycle` with the real sound unit is the specification.** -/
theorem cycle_link_apu (g : Gb P Ratboy.Apu.Apu) (i : Input) (inv : SerialBound g.serial) :
    absGA (Machine.cycle g i).1 =
        GbCycle.cycle (portOf P) (coreOf P) apuRustOps (upReal (pressed g i)) (absGA g)
          i.buttons.toNat i.power ∧
      (Machine.cycle g i).2.serial.map UInt8.toNat =
        (GbCycle.cycle_sent (portOf P) (coreOf P) (upReal (pressed g i)) (absGA g)
          i.buttons.toNat i.power).toList :=
  cycle_link_chips id absApu (portOf P) (coreOf P) apuRustOps g i inv

/-- **A movie with the real sound unit** is the specification's cycle, input after input. -/
theorem run_link_apu (inputs : List Input) (g : Gb P Ratboy.Apu.Apu) (b : SerialBound g.serial) :
    absGA (Machine.run g inputs) =
      (inputs.foldl
        (fun (m : Gb P Ratboy.Apu.Apu × GbMachine.GbCore P ApuState.ApuCore) i =>
          ((Machine.cycle m.1 i).1,
            GbCycle.cycle (portOf P) (coreOf P) apuRustOps (upReal (pressed m.1 i)) m.2
              i.buttons.toNat i.power)) (g, absGA g)).2 := by
  induction inputs generalizing g with
  | nil => rfl
  | cons i is ih =>
    show absGA (Machine.run (Machine.cycle g i).1 is) = _
    rw [ih _ (cycle_bounded g i b), List.foldl_cons]
    dsimp only
    rw [(cycle_link_apu g i b).1]

#print axioms cycle_link_chips
#print axioms cycle_video_model
#print axioms cycle_link_apu
#print axioms run_link_apu

end Ratboy.Machine.Link
