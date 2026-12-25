/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodWrite
import RatboyModel.Ppu.GoodPower
/-! **`GoodPpu.WriteLaw`** from lcd-good's `good_write_nr`: at single speed `GoodLy.G` and the
double-speed clock bound are vacuous. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Quick.Behind

/-- **The register writes at single speed keep `Good`** (the hypothesis of `good_power_on`). -/
theorem write_law : WriteLaw := by
  intro u a v g room ds
  unfold GoodR refreshP at g
  have hd : ({ u with ppu := { u.ppu with toCore := Ppu.refresh_ev_next u.ppu.toCore } } : Unit).ppu.ds =
      u.ppu.ds := by rw [GoodDot.refresh_eq]
  refine good_write_nr u a v g room (fun h => absurd (h.symm.trans ds) (by decide)) (fun h _ => ?_)
  rw [hd, ds] at h
  exact absurd h (by decide)

end Ratboy.Ppu.GoodPpu
