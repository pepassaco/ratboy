/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Types
/-! When the renderer next wakes (`specs.lib.wake`): with budget left (`cycles ≥ 0`) it may run
now, so the time is 0; otherwise it sleeps until `now` plus its debt in dots. -/

namespace Ratboy.Ppu

def wake (p : Core) : UInt64 :=
  if p.cycles < 0 then p.now + (if p.ds then 2 else 1) * (-p.cycles).toUInt64 else 0

end Ratboy.Ppu
