/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyCheck.PpuTrace
/-! Replays `tools/ppucheck`'s operation streams on the Lean model of the display unit; the output
must be the same bytes. See `tools/ppucheck/src/main.rt` for the formats. -/

def main : IO UInt32 := RatboyCheck.PpuTrace.main_
