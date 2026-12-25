/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkPpuReal
import RatboyModel.Ppu.GoodWrite
import RatboyModel.Ppu.GoodHdma
import RatboyModel.Ppu.GoodOam
import RatboyModel.Ppu.GoodFlip
/-! The display unit's writes keep `Good` (`Machine/LinkPpuReal.lean` `Laws`), from the closures
`Ppu/GoodWrite.lean`, `GoodHdma.lean`, `GoodOam.lean` and `GoodFlip.lean`. -/

namespace Ratboy.Machine.Link.Real

open Ratboy.Ppu Ratboy.Ppu.GoodPpu

/-- **`Laws` holds** for the real display unit. -/
theorem laws : Laws :=
  { write := fun u a v g room two hG => good_write u a v g room (fun _ => two) hG
    enable_hdma := fun u g room => good_enable_hdma u g room
    set_oam_dma := fun u on g room => good_set_oam_dma u on g room
    set_double_speed := fun u on g room two hG => good_set_double_speed u on g room two hG }

end Ratboy.Machine.Link.Real
