/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.FlagAll
/-! `setF` through the predictor and the events. -/

namespace Ratboy.Ppu
set_option maxHeartbeats 400000

set_nat_predict setF

end Ratboy.Ppu
