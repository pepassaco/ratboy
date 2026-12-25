/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Link
/-! Axiom audit of the PPU port link theorems. No `sorryAx` may appear. -/

#print axioms Ratboy.Ppu.PortLink.is_cgb_abs
#print axioms Ratboy.Ppu.PortLink.cc_abs
#print axioms Ratboy.Ppu.PortLink.irq_cc_abs
#print axioms Ratboy.Ppu.PortLink.vblank_started_abs
#print axioms Ratboy.Ppu.PortLink.hblank_started_abs
#print axioms Ratboy.Ppu.PortLink.irq_lines_abs
#print axioms Ratboy.Ppu.PortLink.take_hdma_request_abs
#print axioms Ratboy.Ppu.PortLink.set_halted_abs
#print axioms Ratboy.Ppu.PortLink.set_stopped_eq
#print axioms Ratboy.Ppu.PortLink.set_hdma_in_progress_eq
#print axioms Ratboy.Ppu.PortLink.lcd_on_abs
#print axioms Ratboy.Ppu.PortLink.hdma_enabled_abs
#print axioms Ratboy.Ppu.PortLink.dma_write_abs
#print axioms Ratboy.Ppu.PortLink.vram_dma_write_abs
#print axioms Ratboy.Ppu.PortLink.refresh_ev_next_link
#print axioms Ratboy.Ppu.PortLink.disable_hdma_link
#print axioms Ratboy.Ppu.PortLink.copy_cgb_palettes_to_dmg_link
#print axioms Ratboy.Ppu.PortLink.set_compat_link
#print axioms Ratboy.Ppu.PortLink.load_extra_oam_link
#print axioms Ratboy.Ppu.PortLink.load_palettes_link
#print axioms Ratboy.Ppu.PortLink.push_pixel_link
#print axioms Ratboy.Ppu.PortLink.flush_link
