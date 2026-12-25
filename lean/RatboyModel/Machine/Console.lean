/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine
import RatboyModel.Machine.Apu
import RatboyModel.Ppu.Port
/-! The concrete machine: the console glue with the display unit's model (`Ratboy.Ppu.Unit`: the
PPU and the picture it draws, `RatboyModel/Ppu/`) and the sound unit's model (`Ratboy.Apu.Apu`).
Every theorem of `Machine/*.lean` applies to it. -/

namespace Ratboy.Machine

/-- The Game Boy. -/
abbrev Console := Ratboy.Gb.Gb Ratboy.Ppu.Unit Ratboy.Apu.Apu

/-- One M-cycle of the Game Boy. -/
def Console.cycle (gb : Console) (input : Ratboy.Gb.Input) : Console × Output := Machine.cycle gb input

end Ratboy.Machine
