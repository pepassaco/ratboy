/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.CaseIo
import RatboyModel.Quick.CaseBlockW
import RatboyModel.Quick.CaseStallDma
import RatboyModel.Quick.CaseObs
/-! # quick = cycle: everything the proof assumes of the PPU

One bundle, `QuickLaws`, of the facts about the PPU (and the sound unit's bulk run) that the
quick = cycle theorem takes as hypotheses. lean-ppu discharges it for the concrete PPU
(`Ppu.quick_laws`). The predicates:

* `Good gb`: the invariant of the console the PPU needs (a property of the PPU alone);
* `Idle gb`: the PPU's own OAM DMA flag is off (`ppu.oam_dma = false`);
* `Owned gb`: an OAM DMA owns OAM and no picture is drawn (`render = false ∧ oam_dma = true`);
* `Caught p`: the PPU has run every event due at its clock and its `ev_next` cache is exact. -/

namespace Ratboy.Quick.Laws

open Ratboy.Gb Ratboy.Quick.Behind Ratboy.Quick.Lib

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- HBlank DMA stays off behind quick's back: the T-cycles never enable it, the halt flag does not
touch it, and with it off the PPU has no request for the console. -/
structure HdmaLaws (P A : Type) [LibPpu P] [QuickApu A] : Prop where
  en_run_t : ∀ (n : Nat) (gb : Gb P A), DmaPpu.hdma_enabled gb.ppu = false →
    DmaPpu.hdma_enabled (Ratboy.Gb.Clock.run_t n gb).ppu = false
  en_halted : ∀ (p : P) (b : Bool), DmaPpu.hdma_enabled (DmaPpu.set_halted p b) = DmaPpu.hdma_enabled p
  /-- With HBlank DMA off, the T-cycles raise no request (a stale one is excluded by the
  invariant on the lagging console, not by this law). -/
  rq_run_t : ∀ (n : Nat) (gb : Gb P A), DmaPpu.hdma_enabled gb.ppu = false →
    DmaPpu.take_hdma_request gb.ppu = (gb.ppu, false) →
    DmaPpu.take_hdma_request (Ratboy.Gb.Clock.run_t n gb).ppu = ((Ratboy.Gb.Clock.run_t n gb).ppu, false)
  /-- Nor does the halt flag. -/
  rq_halted : ∀ (p : P) (b : Bool), DmaPpu.take_hdma_request p = (p, false) →
    DmaPpu.take_hdma_request (DmaPpu.set_halted p b) = (DmaPpu.set_halted p b, false)
  /-- With the sticky request flag clear, taking the request gives nothing. -/
  rq_flag : ∀ (p : P), LibPpu.hdma_request p = false → DmaPpu.take_hdma_request p = (p, false)

/-- `Idle` and `Owned` are properties of the PPU's DMA flags, which neither the T-cycles nor the
halt flag move: they can be read back from the real state onto the lagging one. -/
structure BackLaws (Idle Owned : Gb P A → Prop) : Prop where
  idle_ppu : ∀ g g' : Gb P A, g'.ppu = g.ppu → Idle g → Idle g'
  idle_back : ∀ (n : Nat) (g : Gb P A), Idle (Ratboy.Gb.Clock.run_t n g) → Idle g
  idle_halted_back : ∀ (g : Gb P A) (b : Bool), Idle { g with ppu := DmaPpu.set_halted g.ppu b } → Idle g
  own_back : ∀ (n : Nat) (g : Gb P A), Owned (Ratboy.Gb.Clock.run_t n g) → Owned g
  own_halted_back : ∀ (g : Gb P A) (b : Bool), Owned { g with ppu := DmaPpu.set_halted g.ppu b } → Owned g
  render_run_t : ∀ (n : Nat) (g : Gb P A), LibPpu.render (Ratboy.Gb.Clock.run_t n g).ppu = LibPpu.render g.ppu
  render_halted : ∀ (p : P) (b : Bool), LibPpu.render (DmaPpu.set_halted p b) = LibPpu.render p

/-- **What quick = cycle assumes of the PPU and the sound unit.** -/
structure QuickLaws (Good Idle Owned : Gb P A → Prop) (Caught : P → Prop) : Prop where
  /-- The catch-up, halt-flag and field laws (`BulkPpu`, `BulkApu` inside). -/
  laws : Assembly.Laws Good Idle
  /-- The IF and LY reads, the direct VRAM write. -/
  io : CaseIo.IoLaws Good Idle Caught
  /-- The block's direct VRAM store. -/
  put : CaseBlockW.PutLaws P
  /-- The reset stall. -/
  stall : CaseStallDma.StallLaws Good Idle
  /-- An OAM DMA M-cycle quick runs by itself. -/
  dma : CaseStallDma.DmaLaws Good Owned
  /-- Before the next PPU event no IF bit IE enables is set and no frame ends. -/
  quiet : QuietPpu Good
  /-- `Good` ignores the tick phase and the APU; the next PPU event is not absurdly far. -/
  obs : CaseObs.ObsLaws Good
  /-- `Stop::opcode`'s peek does not read the halt flag. -/
  peek : ∀ (p : P) (b : Bool) (a : UInt16), PpuPort.peek (DmaPpu.set_halted p b) a = PpuPort.peek p a
  /-- HBlank DMA stays off behind. -/
  hdma : HdmaLaws P A
  /-- The DMA flags read back from the real state. -/
  back : BackLaws Idle Owned

end Ratboy.Quick.Laws
