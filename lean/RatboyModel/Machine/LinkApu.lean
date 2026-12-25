/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.Apu
import RatboyModel.Machine.LinkAbs
import RatboyModel.Apu.LinkRun
/-! The sound unit plugged into the machine link: each operation the console's specifications use
(`GbApuOps`), taken from the APU's own specification (`Spec.ApuGsr`, what the contracts of
`crates/apu` state), is the model's operation the machine runs, through `absApu`. So on the APU's
side the operations of `apuOf Apu` and the specification's agree; what `cycle_link` still needs to
speak of the APU's specification is that each console specification commutes with `absApu`. -/

namespace Ratboy.Machine.Link

open Ratboy.Apu RatboyModel.Spec

/-- The console's APU operations from the APU's specification (`GbMachineAbs.apu_ops`). -/
def apuSpecOps : GbMachine.GbApuOps ApuState.ApuCore :=
  { tick := ApuGsr.apu_tick, read := ApuGsr.apu_read, write := ApuGsr.apu_write,
    div_reset := ApuGsr.apu_div_reset, set_double_speed := ApuGsr.apu_set_double_speed,
    pcm12 := ApuGsr.apu_pcm12, pcm34 := ApuGsr.apu_pcm34 }

/-- The specification's operations `s` are the operations `m` on a unit seen through `f`, for every
address and byte the console passes. -/
structure ApuAgrees {A B : Type} (f : A → B) (m : GbMachine.GbApuOps A)
    (s : GbMachine.GbApuOps B) : Prop where
  tick : ∀ a, s.tick (f a) = f (m.tick a)
  read : ∀ a (addr : UInt16), s.read (f a) addr.toNat = m.read a addr.toNat
  write : ∀ a (addr : UInt16) (v : UInt8),
    s.write (f a) addr.toNat v.toNat = f (m.write a addr.toNat v.toNat)
  div_reset : ∀ a, s.div_reset (f a) = f (m.div_reset a)
  set_double_speed : ∀ a on, s.set_double_speed (f a) on = f (m.set_double_speed a on)
  pcm12 : ∀ a, s.pcm12 (f a) = m.pcm12 a
  pcm34 : ∀ a, s.pcm34 (f a) = m.pcm34 a

private theorem a16' (a : UInt16) : a.toNat.toUInt16 = a := by
  apply UInt16.toNat_inj.mp
  show (UInt16.ofNat a.toNat).toNat = _
  simp [UInt16.toNat_ofNat', Nat.mod_eq_of_lt a.toNat_lt]

private theorem a8' (v : UInt8) : v.toNat.toUInt8 = v := by
  apply UInt8.toNat_inj.mp
  show (UInt8.ofNat v.toNat).toNat = _
  simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt v.toNat_lt]

/-- **The APU plugged in**: the machine's APU operations are the APU's specification. -/
theorem apu_agrees : ApuAgrees absApu (apuOf Ratboy.Apu.Apu) apuSpecOps :=
  { tick := fun a => (apu_tick_eq a).symm
    read := fun a addr => by
      show ApuGsr.apu_read (absApu a) addr.toNat = (a.read addr.toNat.toUInt16).toNat
      rw [a16', apu_read_eq]
    write := fun a addr v => by
      show ApuGsr.apu_write (absApu a) addr.toNat v.toNat =
        absApu (a.write addr.toNat.toUInt16 v.toNat.toUInt8)
      rw [a16', a8', apu_write_eq]
    div_reset := fun a => (apu_div_reset_eq a).symm
    set_double_speed := fun a on => (apu_set_double_speed_eq a on).symm
    pcm12 := fun a => (apu_pcm12_eq a).symm
    pcm34 := fun a => (apu_pcm34_eq a).symm }

#print axioms apu_agrees

end Ratboy.Machine.Link
