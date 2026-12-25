/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.QuickObs
import RatboyModel.Ppu.GoodPpu
/-! # quick's `ObsLaws` for `Good`

`Good` gives `M1Near` below the clock room, which is all `ObsLaws.horizon` asks for. -/

namespace Ratboy.Ppu.GoodPpu

open Ratboy.Gb Ratboy.Quick Ratboy.Quick.Behind

variable {A : Type} [QuickApu A]

/-- **`ObsLaws`** for the concrete PPU's `Good`. -/
theorem obs_laws_good : CaseObs.ObsLaws (P := Unit) (A := A) (fun gb => Good gb.ppu) :=
  obs_laws Good (fun _ g room => (g.2 room).m1)

end Ratboy.Ppu.GoodPpu
