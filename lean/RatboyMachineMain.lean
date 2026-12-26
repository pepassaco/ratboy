/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyCheck.MachineDump
import RatboyModel.Machine.Console
/-! `ratboy-machine ROM [--boot F] [--model dmg|cgb|agb] [--poweron F] [--movie F] [--ticks N]
[--dump-every T] [--headless] --dump FILE`: `ratboy run --reference --dump` on the Lean model of
the whole console (`RatboyCheck/MachineDump.lean`). -/

def main (args : List String) : IO UInt32 :=
  Ratboy.Machine.Dump.main (P := Ratboy.Ppu.Unit) (A := Ratboy.Apu.Apu) args
