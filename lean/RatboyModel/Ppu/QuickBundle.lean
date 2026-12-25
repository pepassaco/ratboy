/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.QuickObs
import RatboyModel.Ppu.PeekHalt
/-! # `Quick.Laws.QuickLaws` for the concrete PPU

`Ppu.quick_laws`: every field of quick's PPU bundle, for a `Good` that reads only the PPU and gives
`M1Near` while the clock has room. What is not proven yet is a hypothesis: `bulk` (the catch_up theorem, see
`QuickBulk.lean`), `apu` (the sound unit's bulk run), and `settles`/`vblank` (the IO laws). -/

namespace Ratboy.Ppu

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick Ratboy.Quick.Behind Ratboy.Quick.Lib

variable {A : Type} [QuickApu A]

/-- **quick's PPU bundle** for the concrete PPU. -/
theorem quick_laws (G W : Unit → Prop)
    (halted : ∀ u b, G u → G (DmaPpu.set_halted u b))
    (bulk : BulkPpu (P := Unit) (A := A) (fun gb => G gb.ppu)) (apu : BulkApu A)
    (good_io : ∀ u, G u → Io u) (good_w : ∀ u, G u → W u)
    (good_put : ∀ u i v, G u → G (CaseIo.put u i v))
    (settles : Settles W) (w_ppu : ∀ u u' : Unit, u.ppu = u'.ppu → W u → W u')
    (vblank : RunPutVblank A (fun gb => G gb.ppu))
    (good_dma : ∀ u i v, G u → G (DmaPpu.dma_write u i v))
    (near : ∀ u, G u → u.ppu.cc.toNat < ROOM → M1Near u.ppu.toCore) :
    Quick.Laws.QuickLaws (P := Unit) (A := A) (fun gb => G gb.ppu) Idle Owned Caught where
  laws := laws G halted bulk apu
  io := io_laws (fun gb => G gb.ppu) W (fun gb h => good_io gb.ppu h) (fun gb h => good_w gb.ppu h)
    (fun gb i v h => good_put gb.ppu i v h) settles w_ppu vblank
  put := put_laws
  stall := stall_laws G (fun u => u.ppu.oam_dma = false)
  dma := dma_laws (fun gb => G gb.ppu) (fun gb i v h => good_dma gb.ppu i v h)
  quiet gb ie d g room hk := by
    refine quiet_ppu gb ie d ?_ room hk
    intro lcd e
    have hm := near gb.ppu g (show gb.ppu.ppu.cc.toNat < ROOM by
      have : gb.ppu.ppu.cc.toNat + 2 * d < ROOM := room
      omega) lcd
    have hr : gb.ppu.ppu.cc.toNat + 2 * d < 2 ^ 63 := Nat.lt_of_lt_of_le room (show 2 ^ 60 ≤ 2 ^ 63 from Nat.pow_le_pow_right (by decide) (by decide))
    rw [show gb.ppu.ppu.toCore.evAt EV_M1IRQ = gb.ppu.ppu.evAt EV_M1IRQ from rfl, e, dis_toNat] at hm
    unfold M1_AHEAD at hm
    omega
  obs := obs_laws G near
  peek := peek_halted_unit
  hdma := { en_run_t := en_run_t, en_halted := en_halted, rq_run_t := rq_run_t, rq_halted := rq_halted,
            rq_flag := fun u h => by
              have h' : u.ppu.hdma_request = false := h
              refine Prod.ext ?_ h'
              show ({ u with ppu := { u.ppu with hdma_request := false } } : Unit) = u
              rw [← h'] }
  back := back_laws

end Ratboy.Ppu
