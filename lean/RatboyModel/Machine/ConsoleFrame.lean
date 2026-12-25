/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.Console
import RatboyModel.Ppu.FrameLaw
/-! # VBlank once per frame, for the console's display unit

`Machine/FrameStructure.lean` states what "a frame is 70224 dots" means for any PPU (`FrameLaw`,
`vblank_once`); lean-ppu proved it for the PPU model `Ratboy.Ppu.Unit` (`Ppu/FrameLaw.lean`) in a
bounded form (`FrameLawUpTo`: the PPU compares absolute event times, so the law holds while its
clock `cc` is below 2^63, i.e. for the first 2^63 T-cycles, about 35,000 years at double speed).
Here it is instantiated: from any state of the PPU's invariant with the LCD on, the next 70224 dots
contain exactly one start of VBlank (VBlank is raised at frame position 144 × 456 − 2, as r717 and
the hardware do). `QuietInv` (no mode-0 STAT event and no HDMA scheduled) needs no hypothesis;
`Inv` carries lean-ppu's `GoodDot` (the mode-0/HDMA predictions land after the event being run),
which lean-ppu is still discharging. The post-boot PPU is in `QuietInv`. -/

namespace Ratboy.Machine

open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.FrameLaw

/-- **VBlank once per frame (quiet states).** -/
theorem unit_vblank_once_quiet (u : Ratboy.Ppu.Unit) (hi : QuietInv u)
    (h : DmaPpu.lcd_on u = true) (hc : FrameLaw.clock u + 140448 ≤ 9223372036854775808) :
    vblanks FRAME u = 1 :=
  vblank_once_upTo frameLawUpTo_quiet u hi h hc

/-- **VBlank once per frame (any state of the invariant).** -/
theorem unit_vblank_once (u : Ratboy.Ppu.Unit) (hi : FrameLaw.Inv u)
    (h : DmaPpu.lcd_on u = true) (hc : FrameLaw.clock u + 140448 ≤ 9223372036854775808) :
    vblanks FRAME u = 1 :=
  vblank_once_upTo frameLawUpTo u hi h hc

/-- From the state the boot leaves the PPU in, the first 70224 dots contain exactly one start of
VBlank. -/
theorem post_boot_vblank_once (cgb compat : Bool) (ly : UInt8) (dot : UInt16)
    (hly : ly.toNat < 154) (hdot : dot.toNat < 456) (v : Video) :
    vblanks FRAME (⟨Ppu.post_boot cgb compat ly dot, v⟩ : Ratboy.Ppu.Unit) = 1 := by
  obtain ⟨q, l, c⟩ := post_boot_quiet cgb compat ly dot hly hdot v
  exact unit_vblank_once_quiet _ q l (by rw [c]; decide)

end Ratboy.Machine
