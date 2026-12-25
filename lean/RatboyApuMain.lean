/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Apu.State
import RatboyCheck.ApuTrace
/-! Replays `tools/apucheck`'s operation streams on the Lean model; the output must be the same
bytes. See `tools/apucheck/src/main.rt` for the formats. -/

def main : IO UInt32 := RatboyCheck.ApuTrace.main_
