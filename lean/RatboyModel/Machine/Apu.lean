/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.Classes
import RatboyModel.Apu.Apu
/-! The sound unit's model (`RatboyModel/Apu/`, `crates/apu`) plugged into the console: the
`Apu` calls of `crates/gb` (`power.rt` `apu_model` and `Apu::with_model`, `post_boot`, `read`,
`write`, `pcm12`, `pcm34`, `div_reset`, `tick`, `set_double_speed`, `levels`). -/

namespace Ratboy.Machine

open Ratboy.Gb

/-- `power.rt` `apu_model`: CGB revision 3 is CGB-C; the Game Boy Advance family's own unit. -/
def apu_model (config : PowerOn) : Ratboy.Apu.ApuModel :=
  if config.is_agb then .Agb
  else
    match config.model with
    | .Dmg => .Dmg
    | .Cgb =>
      match config.revision.toNat with
      | 0 | 1 | 2 => .CgbB
      | 3 => .CgbC
      | 4 => .CgbD
      | _ => .CgbE

/-- The power-on wave RAM: the 16 bytes `fresh` passes (the IO dump's $FF30-$FF3F). -/
def wave_of (b : ByteArray) : Vector UInt8 16 := Vector.ofFn fun i => b.get! i.val

instance : ApuPort Ratboy.Apu.Apu where
  power_on config wave := Ratboy.Apu.Apu.with_model (apu_model config) (wave_of wave)
  post_boot := Ratboy.Apu.Apu.post_boot
  boot_handover_after := Ratboy.Apu.Apu.boot_handover_after
  read := Ratboy.Apu.Apu.read
  write := Ratboy.Apu.Apu.write
  pcm12 := Ratboy.Apu.Apu.pcm12
  pcm34 := Ratboy.Apu.Apu.pcm34
  div_reset := Ratboy.Apu.Apu.div_reset

instance : ClockApu Ratboy.Apu.Apu where
  tick := Ratboy.Apu.Apu.tick
  set_double_speed := Ratboy.Apu.Apu.set_double_speed

instance : MachineApu Ratboy.Apu.Apu where
  levels := Ratboy.Apu.Apu.levels

end Ratboy.Machine
