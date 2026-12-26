/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodWrite
import RatboyModel.Ppu.GoodPower
/-! **`GoodPpu.WriteLaw`** from lcd-good's `good_write_nr`: at single speed `GoodLy.G` and the
double-speed clock bound are vacuous. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Ppu Ratboy.Quick.Behind

/-- **The register writes at single speed keep `Good`** (the hypothesis of `good_power_on`). -/
theorem write_law : WriteLaw := fun u a v g room hd => by
  have e : (refreshP u.ppu).ds = u.ppu.ds := by rw [refreshP_eq]
  exact good_write_nr u a v g room (fun h => absurd (hd.symm.trans h) (by decide))
    (fun h _ => absurd (hd.symm.trans (e.symm.trans h)) (by decide))

end Ratboy.Ppu.GoodPpu
