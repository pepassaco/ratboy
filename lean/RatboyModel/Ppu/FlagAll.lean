/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.FlagNat
/-! `setF` through every function under `Render.update` and the events. -/

namespace Ratboy.Ppu
set_option maxHeartbeats 400000

set_nat_all setF

end Ratboy.Ppu
