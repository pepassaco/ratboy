/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Ported from SameBoy Core/display.c (MIT, Copyright (c) 2015-2024 Lior Halphon), as
-- crates/ppu/src/fifo.rt is; THIRD_PARTY_NOTICES.md.
import RatboyModel.Ppu.Types
/-! The constants of `fifo.rt` (in their own file because `fifo/line.rt` and `fifo/queue.rt` use them
and `Fifo.lean` imports those). -/

namespace Ratboy.Ppu.Fifo

/-- `fifo::LAG`. -/
def LAG : UInt64 := 4
/-- `fifo::LINE_OFFSET`. -/
def LINE_OFFSET : UInt32 := 8
/-- `fifo::LINE_OFFSET_CGB`. -/
def LINE_OFFSET_CGB : UInt32 := 8
/-- `fifo::QUEUE`. -/
def QUEUE : Nat := 16

end Ratboy.Ppu.Fifo
