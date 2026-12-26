/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.EvAll
/-! `setE` through the predictor and the events. -/

namespace Ratboy.Ppu
set_option maxHeartbeats 400000

set_nat_predict setE

end Ratboy.Ppu
