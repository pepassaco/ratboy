/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodPpu
import RatboyModel.Ppu.LinkLcdOk
/-! `Good` gives the hypotheses of the LCD links (`LinkLcdOk.LcdOk`) below the clock room. -/

namespace Ratboy.Ppu.GoodPpu
open Ratboy.Ppu Ratboy.Quick.Behind

theorem good_lcdOk (u : Unit) (g : Good u) (room : u.ppu.cc.toNat < ROOM) :
    LinkLcdOk.LcdOk u.ppu.toCore := by
  have hR : ROOM = 2 ^ 60 := rfl
  obtain ⟨U, C⟩ := g
  refine ⟨U.bnd, by have := U.ly; omega, fun l => ?_⟩
  have T := (C room).tm l
  have := T.soon; have := T.big; have := CatchUp.stepN_cases u.ppu.toCore
  exact ⟨T.big, by omega⟩

end Ratboy.Ppu.GoodPpu
