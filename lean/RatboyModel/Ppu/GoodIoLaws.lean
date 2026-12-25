/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodIo
import RatboyModel.Ppu.GoodOps
import RatboyModel.Ppu.VblankPut
/-! **quick's I/O laws for `Good`** (`CaseIo.IoLaws`): the T-cycles keep LCDC and the VRAM mapping
(`run_good`), and with the LCD on `Good` gives `EvLy` and an exact event cache. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Ppu Ratboy.Quick Ratboy.Quick.Behind

variable {A : Type} [QuickApu A]

theorem io_laws_good : CaseIo.IoLaws (P := Unit) (A := A) (fun gb => Good gb.ppu) Idle Caught :=
  io_laws_of _
    (fun q gb cart0 n good room => by
      have r := run_good (Assembly.base q gb cart0) n good room
      exact ⟨r.2.2.1, r.2.2.2.1, r.2.2.2.2.1⟩)
    (fun _ g on => ⟨g.1.evly on, g.1.refreshed⟩)
    (fun gb i v h => good_put gb.ppu i v h) run_put_vblank

end Ratboy.Ppu.GoodPpu
