/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.RenderTheorems
import RatboyModel.Ppu.Frame
import RatboyModel.Ppu.LcdTheorems

set_option linter.unusedSimpArgs false

/-! # `catch_up n` is `n` dots, for the picture

The pixel pipeline's half of "`catch_up n` = `n` dots" (the machine-visible half is `.toCore`).
Main theorem `catch_up_pipe`: with the LCD on and no event inside the `n` dots, the `fifo` field and
the picture after `catch_up n` are those after `n` calls of `dot`. Steps:

- the pipeline reads the chip only through `SameRead` (the `g_*` lemmas);
- a dot keeps the pipeline's clock, LCDC and queue (`dot_ctl`);
- the skip of idle dots is the dots run one at a time (`dot_idle`, `go_skip`, `run_loop_go`);
- running to `t1` and then `t2 ≥ t1` is running to `t2` (`runTo_runTo`), under `Good`: the pipeline
  idles with the LCD off, or is a whole number of dots behind `t2` (always at single speed), or its
  LCD stays on (`OnQ`). At double speed `Good` is needed: a pipeline that goes dark part way and
  sits an odd number of clocks from the target would end one clock short of it in one long run,
  and on it in two runs.

`catch_up_pipe_lazy` is the form the quick engine needs: LY increments may fall anywhere in the `n`
dots and the timed events on the last one, with the LCD on or off. `catch_up_pipe` is the older,
narrower form (no event at all). -/

namespace Ratboy.Ppu.FifoSplit

open Ratboy.Ppu Ratboy.Ppu.Fifo

/-! ## What the pipeline reads of the chip -/

/-- `q` agrees with `p` on every field a dot of the pipeline reads (the clock `cc` is not one). -/
structure SameRead (p q : Ppu) : Prop where
  cgb : q.cgb = p.cgb
  cgb_dmg : q.cgb_dmg = p.cgb_dmg
  ds : q.ds = p.ds
  cpu_halted : q.cpu_halted = p.cpu_halted
  oam_dma : q.oam_dma = p.oam_dma
  oam : q.oam = p.oam
  vram : q.vram = p.vram
  bg_pal : q.bg_pal = p.bg_pal
  obj_pal : q.obj_pal = p.obj_pal
  dmg_colors : q.dmg_colors = p.dmg_colors
  io_opri : q.io_opri = p.io_opri
  pos : Line.position q = Line.position p

/-- `q` with the fields of `p` that the pipeline reads. -/
def graft (p q : Ppu) : Ppu :=
  { q with cgb := p.cgb, cgb_dmg := p.cgb_dmg, ds := p.ds, cpu_halted := p.cpu_halted,
           oam_dma := p.oam_dma, oam := p.oam, vram := p.vram, bg_pal := p.bg_pal,
           obj_pal := p.obj_pal, dmg_colors := p.dmg_colors, io_opri := p.io_opri }

theorem graft_eq {p q : Ppu} (cgb : q.cgb = p.cgb) (cgb_dmg : q.cgb_dmg = p.cgb_dmg)
    (ds : q.ds = p.ds) (cpu_halted : q.cpu_halted = p.cpu_halted) (oam_dma : q.oam_dma = p.oam_dma)
    (oam : q.oam = p.oam) (vram : q.vram = p.vram) (bg_pal : q.bg_pal = p.bg_pal)
    (obj_pal : q.obj_pal = p.obj_pal) (dmg_colors : q.dmg_colors = p.dmg_colors)
    (io_opri : q.io_opri = p.io_opri) : graft p q = q := by
  unfold graft
  rw [← cgb, ← cgb_dmg, ← ds, ← cpu_halted, ← oam_dma, ← oam, ← vram, ← bg_pal, ← obj_pal,
    ← dmg_colors, ← io_opri]

theorem gr_cgb (p q : Ppu) : (graft p q).cgb = p.cgb := rfl
theorem gr_cgb_dmg (p q : Ppu) : (graft p q).cgb_dmg = p.cgb_dmg := rfl
theorem gr_ds (p q : Ppu) : (graft p q).ds = p.ds := rfl
theorem gr_cpu_halted (p q : Ppu) : (graft p q).cpu_halted = p.cpu_halted := rfl
theorem gr_oam_dma (p q : Ppu) : (graft p q).oam_dma = p.oam_dma := rfl
theorem gr_oam (p q : Ppu) : (graft p q).oam = p.oam := rfl
theorem gr_vram (p q : Ppu) : (graft p q).vram = p.vram := rfl
theorem gr_bg_pal (p q : Ppu) : (graft p q).bg_pal = p.bg_pal := rfl
theorem gr_obj_pal (p q : Ppu) : (graft p q).obj_pal = p.obj_pal := rfl
theorem gr_dmg_colors (p q : Ppu) : (graft p q).dmg_colors = p.dmg_colors := rfl
theorem gr_io_opri (p q : Ppu) : (graft p q).io_opri = p.io_opri := rfl
theorem gr_oam_at (p q : Ppu) : Render.oam_at (graft p q).toCore = Render.oam_at p.toCore := rfl

theorem g_Pixel_bg_clear (p q : Ppu) : Pixel.bg_clear (graft p q) = Pixel.bg_clear p := by
  unfold Pixel.bg_clear
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at]
  all_goals rfl

theorem g_Pixel_ob_clear (p q : Ppu) : Pixel.ob_clear (graft p q) = Pixel.ob_clear p := by
  unfold Pixel.ob_clear
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear]
  all_goals rfl

theorem g_Pixel_push_bg_row (p q : Ppu) : Pixel.push_bg_row (graft p q) = Pixel.push_bg_row p := by
  unfold Pixel.push_bg_row
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear]
  all_goals rfl

theorem g_Pixel_insert_blank_bg (p q : Ppu) : Pixel.insert_blank_bg (graft p q) = Pixel.insert_blank_bg p := by
  unfold Pixel.insert_blank_bg
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row]
  all_goals rfl

theorem g_Pixel_overlay_object_row (p q : Ppu) : Pixel.overlay_object_row (graft p q) = Pixel.overlay_object_row p := by
  unfold Pixel.overlay_object_row
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg]
  all_goals rfl

theorem g_Pixel_bg_color (p q : Ppu) : Pixel.bg_color (graft p q) = Pixel.bg_color p := by
  unfold Pixel.bg_color
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row]
  all_goals rfl

theorem g_Pixel_obj_color (p q : Ppu) : Pixel.obj_color (graft p q) = Pixel.obj_color p := by
  unfold Pixel.obj_color
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color]
  all_goals rfl

theorem g_Pixel_bg_color0 (p q : Ppu) : Pixel.bg_color0 (graft p q) = Pixel.bg_color0 p := by
  unfold Pixel.bg_color0
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color]
  all_goals rfl

theorem g_Pixel_fine_scroll (p q : Ppu) : Pixel.fine_scroll (graft p q) = Pixel.fine_scroll p := by
  unfold Pixel.fine_scroll
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0]
  all_goals rfl

theorem g_Pixel_render (p q : Ppu) : Pixel.render (graft p q) = Pixel.render p := by
  unfold Pixel.render
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll]
  -- `simp` leaves these under the `have`s; `rfl` through them takes ten seconds
  rw [g_Pixel_fine_scroll, g_Pixel_obj_color, g_Pixel_bg_color]

theorem g_Fetch_vram_read (p q : Ppu) : Fetch.vram_read (graft p q) = Fetch.vram_read p := by
  unfold Fetch.vram_read
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render]
  all_goals rfl

theorem g_Fetch_fetcher_y (p q : Ppu) : Fetch.fetcher_y (graft p q) = Fetch.fetcher_y p := by
  unfold Fetch.fetcher_y
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read]
  all_goals rfl

theorem g_Fetch_update_wx_glitch (p q : Ppu) : Fetch.update_wx_glitch (graft p q) = Fetch.update_wx_glitch p := by
  unfold Fetch.update_wx_glitch
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y]
  all_goals rfl

theorem g_Fetch_get_tile_t1 (p q : Ppu) : Fetch.get_tile_t1 (graft p q) = Fetch.get_tile_t1 p := by
  unfold Fetch.get_tile_t1
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch]
  all_goals rfl

theorem g_Fetch_get_tile_t2 (p q : Ppu) : Fetch.get_tile_t2 (graft p q) = Fetch.get_tile_t2 p := by
  unfold Fetch.get_tile_t2
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1]
  all_goals rfl

theorem g_Fetch_data_t1 (p q : Ppu) : Fetch.data_t1 (graft p q) = Fetch.data_t1 p := by
  unfold Fetch.data_t1
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2]
  all_goals rfl

theorem g_Fetch_tile_sel_glitch_data (p q : Ppu) : Fetch.tile_sel_glitch_data (graft p q) = Fetch.tile_sel_glitch_data p := by
  unfold Fetch.tile_sel_glitch_data
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1]
  all_goals rfl

theorem g_Fetch_low_t2 (p q : Ppu) : Fetch.low_t2 (graft p q) = Fetch.low_t2 p := by
  unfold Fetch.low_t2
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data]
  all_goals rfl

theorem g_Fetch_push (p q : Ppu) : Fetch.push (graft p q) = Fetch.push p := by
  unfold Fetch.push
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2]
  all_goals rfl

theorem g_Fetch_high_t2 (p q : Ppu) : Fetch.high_t2 (graft p q) = Fetch.high_t2 p := by
  unfold Fetch.high_t2
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push]
  all_goals rfl

theorem g_Fetch_advance (p q : Ppu) : Fetch.advance (graft p q) = Fetch.advance p := by
  unfold Fetch.advance
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2]
  all_goals rfl

theorem g_Fetch_object_line_address (p q : Ppu) : Fetch.object_line_address (graft p q) = Fetch.object_line_address p := by
  unfold Fetch.object_line_address
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance]
  all_goals rfl

theorem g_Fetch_vram_byte (p q : Ppu) : Fetch.vram_byte (graft p q) = Fetch.vram_byte p := by
  unfold Fetch.vram_byte
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address]
  all_goals rfl

theorem g_Mode3_sleep (p q : Ppu) : Mode3.sleep (graft p q) = Mode3.sleep p := by
  unfold Mode3.sleep
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte]
  all_goals rfl

theorem g_Mode3_stop (p q : Ppu) : Mode3.stop (graft p q) = Mode3.stop p := by
  unfold Mode3.stop
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep]
  all_goals rfl

theorem g_Mode3_window_should_start (p q : Ppu) : Mode3.window_should_start (graft p q) = Mode3.window_should_start p := by
  unfold Mode3.window_should_start
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop]
  all_goals rfl

theorem g_Mode3_window_tail (p q : Ppu) : Mode3.window_tail (graft p q) = Mode3.window_tail p := by
  unfold Mode3.window_tail
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start]
  all_goals rfl

theorem g_Mode3_x_match (p q : Ppu) : Mode3.x_match (graft p q) = Mode3.x_match p := by
  unfold Mode3.x_match
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail]
  all_goals rfl

theorem g_Mode3_object_due (p q : Ppu) : Mode3.object_due (graft p q) = Mode3.object_due p := by
  unfold Mode3.object_due
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match]
  all_goals rfl

theorem g_Mode3_obj_oam (p q : Ppu) : Mode3.obj_oam (graft p q) = Mode3.obj_oam p := by
  unfold Mode3.obj_oam
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due]
  all_goals rfl

theorem g_Mode3_priority_by_x (p q : Ppu) : Mode3.priority_by_x (graft p q) = Mode3.priority_by_x p := by
  unfold Mode3.priority_by_x
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam]
  all_goals rfl

theorem g_Mode3_end_fill (p q : Ppu) : Mode3.end_fill (graft p q) = Mode3.end_fill p := by
  funext l n f v
  induction n generalizing f v with
  | zero => rfl
  | succ n ih => simp only [Mode3.end_fill, ih, g_Pixel_bg_color0]

theorem g_Mode3_end (p q : Ppu) : Mode3.end (graft p q) = Mode3.end p := by
  unfold Mode3.end
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill]
  all_goals rfl

theorem g_Mode3_abort_line (p q : Ppu) : Mode3.abort_line (graft p q) = Mode3.abort_line p := by
  unfold Mode3.abort_line
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end]
  all_goals rfl

theorem g_Mode3_finish (p q : Ppu) : Mode3.finish (graft p q) = Mode3.finish p := by
  unfold Mode3.finish
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line]
  all_goals rfl

theorem g_Mode3_obj_wait (p q : Ppu) : Mode3.obj_wait (graft p q) = Mode3.obj_wait p := by
  unfold Mode3.obj_wait
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish]
  all_goals rfl

theorem g_Mode3_obj_check (p q : Ppu) : Mode3.obj_check (graft p q) = Mode3.obj_check p := by
  unfold Mode3.obj_check
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait]
  all_goals rfl

theorem g_Mode3_after_window (p q : Ppu) : Mode3.after_window (graft p q) = Mode3.after_window p := by
  unfold Mode3.after_window
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check]
  all_goals rfl

theorem g_Mode3_top (p q : Ppu) : Mode3.top (graft p q) = Mode3.top p := by
  unfold Mode3.top
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window]
  all_goals rfl

theorem g_Mode3_start (p q : Ppu) : Mode3.start (graft p q) = Mode3.start p := by
  unfold Mode3.start
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top]
  all_goals rfl

theorem g_Mode3_obj_a (p q : Ppu) : Mode3.obj_a (graft p q) = Mode3.obj_a p := by
  unfold Mode3.obj_a
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start]
  all_goals rfl

theorem g_Mode3_obj_b (p q : Ppu) : Mode3.obj_b (graft p q) = Mode3.obj_b p := by
  unfold Mode3.obj_b
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a]
  all_goals rfl

theorem g_Mode3_obj_c (p q : Ppu) : Mode3.obj_c (graft p q) = Mode3.obj_c p := by
  unfold Mode3.obj_c
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b]
  all_goals rfl

theorem g_Mode3_obj_d (p q : Ppu) : Mode3.obj_d (graft p q) = Mode3.obj_d p := by
  unfold Mode3.obj_d
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c]
  all_goals rfl

theorem g_Mode3_tick (p q : Ppu) : Mode3.tick (graft p q) = Mode3.tick p := by
  unfold Mode3.tick
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d]
  all_goals rfl

theorem g_Line_mode3_start_dot (p q : Ppu) : Line.mode3_start_dot (graft p q) = Line.mode3_start_dot p := by
  unfold Line.mode3_start_dot
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick]
  all_goals rfl

theorem g_Line_idle_dots (p q : Ppu) : Line.idle_dots (graft p q) = Line.idle_dots p := by
  unfold Line.idle_dots
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot]
  all_goals rfl

theorem g_Line_resync (p q : Ppu) : Line.resync (graft p q) = Line.resync p := by
  unfold Line.resync
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots]
  all_goals rfl

theorem g_Line_wy_compare_line (p q : Ppu) : Line.wy_compare_line (graft p q) = Line.wy_compare_line p := by
  unfold Line.wy_compare_line
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync]
  all_goals rfl

theorem g_Line_wy_check (p q : Ppu) : Line.wy_check (graft p q) = Line.wy_check p := by
  unfold Line.wy_check
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync, g_Line_wy_compare_line]
  all_goals rfl

theorem g_Line_line_start (p q : Ppu) : Line.line_start (graft p q) = Line.line_start p := by
  unfold Line.line_start
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync, g_Line_wy_compare_line, g_Line_wy_check]
  all_goals rfl

theorem g_Line_scheduled_wy_check (p q : Ppu) : Line.scheduled_wy_check (graft p q) = Line.scheduled_wy_check p := by
  unfold Line.scheduled_wy_check
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync, g_Line_wy_compare_line, g_Line_wy_check, g_Line_line_start]
  all_goals rfl

theorem g_Line_add_object (p q : Ppu) : Line.add_object (graft p q) = Line.add_object p := by
  unfold Line.add_object
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync, g_Line_wy_compare_line, g_Line_wy_check, g_Line_line_start, g_Line_scheduled_wy_check]
  all_goals rfl

theorem g_Line_scan_dot (p q : Ppu) : Line.scan_dot (graft p q) = Line.scan_dot p := by
  unfold Line.scan_dot
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync, g_Line_wy_compare_line, g_Line_wy_check, g_Line_line_start, g_Line_scheduled_wy_check, g_Line_add_object]
  all_goals rfl

theorem g_Line_dot (p q : Ppu) (hp : Line.position (graft p q) = Line.position p) :
    Line.dot (graft p q) = Line.dot p := by
  unfold Line.dot
  simp (config := { zeta := false }) only [hp, gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync, g_Line_wy_compare_line, g_Line_wy_check, g_Line_line_start, g_Line_scheduled_wy_check, g_Line_add_object, g_Line_scan_dot]
  all_goals rfl

theorem g_Queue_lcd_on (p q : Ppu) : Queue.lcd_on (graft p q) = Queue.lcd_on p := by
  unfold Queue.lcd_on
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync, g_Line_wy_compare_line, g_Line_wy_check, g_Line_line_start, g_Line_scheduled_wy_check, g_Line_add_object, g_Line_scan_dot, g_Line_dot]
  all_goals rfl

theorem g_Queue_set_lcdc (p q : Ppu) : Queue.set_lcdc (graft p q) = Queue.set_lcdc p := by
  unfold Queue.set_lcdc
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync, g_Line_wy_compare_line, g_Line_wy_check, g_Line_line_start, g_Line_scheduled_wy_check, g_Line_add_object, g_Line_scan_dot, g_Line_dot, g_Queue_lcd_on]
  all_goals rfl

theorem g_Queue_apply_lcdc_kind (p q : Ppu) : Queue.apply_lcdc_kind (graft p q) = Queue.apply_lcdc_kind p := by
  unfold Queue.apply_lcdc_kind
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync, g_Line_wy_compare_line, g_Line_wy_check, g_Line_line_start, g_Line_scheduled_wy_check, g_Line_add_object, g_Line_scan_dot, g_Line_dot, g_Queue_lcd_on, g_Queue_set_lcdc]
  all_goals rfl

theorem g_Queue_apply (p q : Ppu) : Queue.«apply» (graft p q) = Queue.«apply» p := by
  unfold Queue.«apply»
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync, g_Line_wy_compare_line, g_Line_wy_check, g_Line_line_start, g_Line_scheduled_wy_check, g_Line_add_object, g_Line_scan_dot, g_Line_dot, g_Queue_lcd_on, g_Queue_set_lcdc, g_Queue_apply_lcdc_kind]
  all_goals rfl

theorem g_Queue_pop_front (p q : Ppu) : Queue.pop_front (graft p q) = Queue.pop_front p := by
  unfold Queue.pop_front
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync, g_Line_wy_compare_line, g_Line_wy_check, g_Line_line_start, g_Line_scheduled_wy_check, g_Line_add_object, g_Line_scan_dot, g_Line_dot, g_Queue_lcd_on, g_Queue_set_lcdc, g_Queue_apply_lcdc_kind, g_Queue_apply]
  all_goals rfl

theorem g_Queue_apply_due_loop (p q : Ppu) : Queue.apply_due_loop (graft p q) = Queue.apply_due_loop p := by
  funext t n f
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Queue.apply_due_loop, ih, g_Queue_pop_front]

theorem g_Queue_apply_due (p q : Ppu) : Queue.apply_due (graft p q) = Queue.apply_due p := by
  unfold Queue.apply_due
  simp (config := { zeta := false }) only [gr_cgb, gr_cgb_dmg, gr_ds, gr_cpu_halted, gr_oam_dma, gr_oam, gr_vram, gr_bg_pal, gr_obj_pal, gr_dmg_colors, gr_io_opri, gr_oam_at, g_Pixel_bg_clear, g_Pixel_ob_clear, g_Pixel_push_bg_row, g_Pixel_insert_blank_bg, g_Pixel_overlay_object_row, g_Pixel_bg_color, g_Pixel_obj_color, g_Pixel_bg_color0, g_Pixel_fine_scroll, g_Pixel_render, g_Fetch_vram_read, g_Fetch_fetcher_y, g_Fetch_update_wx_glitch, g_Fetch_get_tile_t1, g_Fetch_get_tile_t2, g_Fetch_data_t1, g_Fetch_tile_sel_glitch_data, g_Fetch_low_t2, g_Fetch_push, g_Fetch_high_t2, g_Fetch_advance, g_Fetch_object_line_address, g_Fetch_vram_byte, g_Mode3_sleep, g_Mode3_stop, g_Mode3_window_should_start, g_Mode3_window_tail, g_Mode3_x_match, g_Mode3_object_due, g_Mode3_obj_oam, g_Mode3_priority_by_x, g_Mode3_end_fill, g_Mode3_end, g_Mode3_abort_line, g_Mode3_finish, g_Mode3_obj_wait, g_Mode3_obj_check, g_Mode3_after_window, g_Mode3_top, g_Mode3_start, g_Mode3_obj_a, g_Mode3_obj_b, g_Mode3_obj_c, g_Mode3_obj_d, g_Mode3_tick, g_Line_mode3_start_dot, g_Line_idle_dots, g_Line_resync, g_Line_wy_compare_line, g_Line_wy_check, g_Line_line_start, g_Line_scheduled_wy_check, g_Line_add_object, g_Line_scan_dot, g_Line_dot, g_Queue_lcd_on, g_Queue_set_lcdc, g_Queue_apply_lcdc_kind, g_Queue_apply, g_Queue_pop_front, g_Queue_apply_due_loop]
  all_goals rfl

theorem SameRead.graft_eq {p q : Ppu} (h : SameRead p q) : graft p q = q :=
  FifoSplit.graft_eq h.cgb h.cgb_dmg h.ds h.cpu_halted h.oam_dma h.oam h.vram h.bg_pal h.obj_pal
    h.dmg_colors h.io_opri

theorem dot_same {p q : Ppu} (h : SameRead p q) : Line.dot q = Line.dot p := by
  have e := h.graft_eq
  have hp : Line.position (graft p q) = Line.position p := by rw [e]; exact h.pos
  rw [← e]; exact g_Line_dot p q hp
theorem idle_same {p q : Ppu} (h : SameRead p q) : Line.idle_dots q = Line.idle_dots p := by
  rw [← h.graft_eq]; exact g_Line_idle_dots p q
theorem due_same {p q : Ppu} (h : SameRead p q) : Queue.apply_due q = Queue.apply_due p := by
  rw [← h.graft_eq]; exact g_Queue_apply_due p q

/-- The position depends on the chip through `ds`, `cgb`, `ly`, `ly_time` only. -/
theorem position_congr {p q : Ppu} (ds : q.ds = p.ds) (cgb : q.cgb = p.cgb) (ly : q.ly = p.ly)
    (lt : q.ly_time = p.ly_time) : Line.position q = Line.position p := by
  funext t
  simp only [Line.position, ds, cgb, ly, lt]

/-! ## What a dot of the pipeline leaves alone: its clock, its LCDC and its queue -/

structure Ctl where
  cc : UInt64
  lcdc : UInt8
  q_n : UInt8
  q_kind : ByteArray
  q_val : ByteArray

@[reducible] def ctl (f : Fifo) : Ctl := ⟨f.cc, f.lcdc, f.q_n, f.q_kind, f.q_val⟩

macro "ctl_step" : tactic =>
  `(tactic| first
    | with_reducible rfl
    | split
    | dsimp only)

/-! ### pixel.rt -/

theorem bg_clear_ctl (p f) : ctl (Pixel.bg_clear p f) = ctl f := rfl
theorem ob_clear_ctl (p f) : ctl (Pixel.ob_clear p f) = ctl f := rfl

theorem push_bg_row_loop_ctl (lo hi pal pri flip) (n i f) :
    ctl (Pixel.push_bg_row_loop lo hi pal pri flip n i f) = ctl f := by
  induction n generalizing i f with
  | zero => rfl
  | succ n ih =>
    simp only [Pixel.push_bg_row_loop]
    split
    · exact ih _ _
    · rfl

theorem push_bg_row_ctl (p f lo hi pal pri flip) :
    ctl (Pixel.push_bg_row p f lo hi pal pri flip) = ctl f :=
  push_bg_row_loop_ctl _ _ _ _ _ _ _ _

theorem insert_blank_bg_ctl (p f) : ctl (Pixel.insert_blank_bg p f) = ctl f := rfl

theorem overlay_pad_ctl (n f) : ctl (Pixel.overlay_pad n f) = ctl f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [Pixel.overlay_pad]
    split
    · exact (ih _).trans rfl
    · rfl

theorem overlay_loop_ctl (lo hi pal pri order flip) (n i f) :
    ctl (Pixel.overlay_loop lo hi pal pri order flip n i f) = ctl f := by
  induction n generalizing i f with
  | zero => rfl
  | succ n ih =>
    simp only [Pixel.overlay_loop]
    split
    · refine (ih _ _).trans ?_
      split <;> split <;> rfl
    · rfl

theorem overlay_object_row_ctl (p f lo hi pal pri order flip) :
    ctl (Pixel.overlay_object_row p f lo hi pal pri order flip) = ctl f :=
  (overlay_loop_ctl _ _ _ _ _ _ _ _ _).trans (overlay_pad_ctl _ _)

theorem fine_scroll_ctl (p f) : ctl (Pixel.fine_scroll p f).1 = ctl f := by
  unfold Pixel.fine_scroll
  repeat' ctl_step

attribute [local irreducible] Pixel.fine_scroll

theorem fs_cc (p f) : (Pixel.fine_scroll p f).1.cc = f.cc := congrArg Ctl.cc (fine_scroll_ctl p f)
theorem fs_lcdc (p f) : (Pixel.fine_scroll p f).1.lcdc = f.lcdc := congrArg Ctl.lcdc (fine_scroll_ctl p f)
theorem fs_q_n (p f) : (Pixel.fine_scroll p f).1.q_n = f.q_n := congrArg Ctl.q_n (fine_scroll_ctl p f)
theorem fs_q_kind (p f) : (Pixel.fine_scroll p f).1.q_kind = f.q_kind := congrArg Ctl.q_kind (fine_scroll_ctl p f)
theorem fs_q_val (p f) : (Pixel.fine_scroll p f).1.q_val = f.q_val := congrArg Ctl.q_val (fine_scroll_ctl p f)

theorem render_ctl (p f v) : ctl (Pixel.render p f v).1 = ctl f := by
  simp only [Pixel.render, ctl, apply_ite Prod.fst, apply_ite Fifo.cc, apply_ite Fifo.lcdc,
    apply_ite Fifo.q_n, apply_ite Fifo.q_kind, apply_ite Fifo.q_val, fs_cc, fs_lcdc, fs_q_n,
    fs_q_kind, fs_q_val, ite_self]

/-! ### fetch.rt -/

attribute [local irreducible] Pixel.render Pixel.push_bg_row Pixel.insert_blank_bg
  Pixel.overlay_object_row Pixel.bg_clear Pixel.ob_clear

theorem update_wx_glitch_ctl (p f) : ctl (Fetch.update_wx_glitch p f) = ctl f := by
  unfold Fetch.update_wx_glitch
  repeat' ctl_step

attribute [local irreducible] Fetch.update_wx_glitch

theorem get_tile_t1_ctl (p f) : ctl (Fetch.get_tile_t1 p f) = ctl f := by
  unfold Fetch.get_tile_t1
  dsimp only
  refine Eq.trans (b := ctl (Fetch.update_wx_glitch p f)) ?_ (update_wx_glitch_ctl p f)
  generalize Fetch.update_wx_glitch p f = g
  split <;> rfl

attribute [local irreducible] Fetch.get_tile_t1

theorem get_tile_t2_ctl (p f) : ctl (Fetch.get_tile_t2 p f) = ctl f := by
  unfold Fetch.get_tile_t2
  dsimp only
  have h : ∀ g : Fifo, ctl g = ctl f → ctl g = ctl f := fun _ h => h
  split <;> split <;> (repeat' (first
    | with_reducible rfl
    | refine (get_tile_t1_ctl _ _).trans ?_
    | split
    | dsimp only))

theorem data_t1_ctl (p f b) : ctl (Fetch.data_t1 p f b) = ctl f :=
  Eq.trans (b := ctl (Fetch.update_wx_glitch p f)) rfl (update_wx_glitch_ctl p f)

theorem low_t2_ctl (p f) : ctl (Fetch.low_t2 p f) = ctl f := by
  unfold Fetch.low_t2
  repeat' ctl_step

theorem push_ctl (p f) : ctl (Fetch.push p f) = ctl f := by
  unfold Fetch.push
  repeat' (first
    | with_reducible rfl
    | refine (insert_blank_bg_ctl _ _).trans ?_
    | refine (push_bg_row_ctl _ _ _ _ _ _ _).trans ?_
    | split
    | dsimp only)

attribute [local irreducible] Fetch.push

theorem high_t2_ctl (p f) : ctl (Fetch.high_t2 p f) = ctl f := by
  -- `split` on this body takes eight seconds
  have h : ∀ (c : Prop) [Decidable c] (a b : Fifo), ctl a = ctl f → ctl b = ctl f →
      ctl (if c then a else b) = ctl f := by intro c _ a b x y; split <;> assumption
  unfold Fetch.high_t2
  refine h _ _ _ ?_ ?_
  · dsimp only
    exact h _ _ _ rfl rfl
  · dsimp only
    refine (push_ctl _ _).trans ?_
    repeat' (first
      | with_reducible exact rfl
      | refine h _ _ _ ?_ ?_
      | dsimp only)

attribute [local irreducible] Fetch.get_tile_t2 Fetch.data_t1 Fetch.low_t2 Fetch.high_t2

theorem advance_ctl (p f) : ctl (Fetch.advance p f) = ctl f := by
  unfold Fetch.advance
  split
  · exact get_tile_t1_ctl _ _
  · exact get_tile_t2_ctl _ _
  · exact data_t1_ctl _ _ _
  · exact low_t2_ctl _ _
  · exact data_t1_ctl _ _ _
  · exact high_t2_ctl _ _
  · exact push_ctl _ _

/-! ### mode3.rt -/

attribute [local irreducible] Fetch.advance

theorem window_should_start_ctl (p f) : ctl (Mode3.window_should_start p f).1 = ctl f := by
  unfold Mode3.window_should_start
  repeat' ctl_step

theorem window_tail_ctl (p f) : ctl (Mode3.window_tail p f) = ctl f := rfl
theorem stop_ctl (p f) : ctl (Mode3.stop p f) = ctl f := rfl
theorem sleep_ctl (p f n d) : ctl (Mode3.sleep p f n d) = ctl f := rfl

theorem end_fill_ctl (p l n f v) : ctl (Mode3.end_fill p l n f v).1 = ctl f := by
  induction n generalizing f v with
  | zero => rfl
  | succ n ih =>
    simp only [Mode3.end_fill]
    split
    · exact (ih _ _).trans rfl
    · rfl

theorem abort_fill_ctl (l w n f v) : ctl (Mode3.abort_fill l w n f v).1 = ctl f := by
  induction n generalizing f v with
  | zero => rfl
  | succ n ih =>
    simp only [Mode3.abort_fill]
    split
    · exact (ih _ _).trans rfl
    · rfl

attribute [local irreducible] Mode3.end_fill Mode3.abort_fill Mode3.window_should_start
  Mode3.stop Mode3.sleep Mode3.window_tail

theorem end_ctl (p f v) : ctl (Mode3.end p f v).1 = ctl f := by
  unfold Mode3.end
  dsimp only
  refine (stop_ctl _ _).trans ?_
  have key : ∀ (g : Fifo) (w : Video), ctl g = ctl f →
      ctl ({ (Mode3.end_fill p g.line.toUInt32 160 g w).1 with wx_triggered := false }) = ctl f :=
    fun g w h => (end_fill_ctl p _ 160 g w).trans h
  split <;> split <;> first
    | exact key _ _ rfl
    | (refine Eq.trans ?_ (key _ _ (by with_reducible rfl)); with_reducible rfl)

theorem abort_line_ctl (p f l v) : ctl (Mode3.abort_line p f l v).1 = ctl f := by
  unfold Mode3.abort_line
  dsimp only
  refine (stop_ctl _ _).trans ?_
  exact (abort_fill_ctl _ _ _ _ _).trans rfl

attribute [local irreducible] Mode3.end Mode3.abort_line

theorem finish_ctl (p f v) : ctl (Mode3.finish p f v).1 = ctl f := by
  unfold Mode3.finish
  dsimp only
  have h : ctl (Fetch.advance p (Pixel.render p
      { f with object_fetch_aborted := false, during_object_fetch := false } v).1) = ctl f :=
    ((advance_ctl _ _).trans (render_ctl _ _ _)).trans rfl
  split
  · exact (end_ctl _ _ _).trans h
  · exact (sleep_ctl _ _ _ _).trans h

attribute [local irreducible] Mode3.finish

theorem obj_wait_ctl (p f) : ctl (Mode3.obj_wait p f) = ctl f := by
  unfold Mode3.obj_wait
  split
  · exact (sleep_ctl _ _ _ _).trans (advance_ctl _ _)
  · exact (sleep_ctl _ _ _ _).trans (advance_ctl _ _)

attribute [local irreducible] Mode3.obj_wait

theorem obj_check_ctl (p f v) : ctl (Mode3.obj_check p f v).1 = ctl f := by
  unfold Mode3.obj_check
  split
  · exact obj_wait_ctl _ _
  · exact finish_ctl _ _ _

theorem drop_objects_ctl (x n f) : ctl (Mode3.drop_objects x n f) = ctl f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [Mode3.drop_objects]
    split
    · exact (ih _).trans rfl
    · rfl

attribute [local irreducible] Mode3.obj_check Mode3.drop_objects

theorem after_window_ctl (p f v) : ctl (Mode3.after_window p f v).1 = ctl f := by
  unfold Mode3.after_window
  dsimp only
  refine (obj_check_ctl _ _ _).trans ?_
  refine Eq.trans (b := ctl (Mode3.drop_objects _ _ _)) (by with_reducible rfl) ?_
  refine (drop_objects_ctl _ _ _).trans ?_
  split <;> rfl

attribute [local irreducible] Mode3.after_window

theorem top_ctl (p f v) : ctl (Mode3.top p f v).1 = ctl f := by
  unfold Mode3.top
  dsimp only
  split
  · exact (after_window_ctl _ _ _).trans rfl
  · split
    · refine (after_window_ctl _ _ _).trans ?_
      split
      · exact (window_tail_ctl _ _).trans ((bg_clear_ctl _ _).trans rfl)
      · rfl
    · split
      · have h := window_should_start_ctl p f
        split
        · split
          · exact (sleep_ctl _ _ _ _).trans ((bg_clear_ctl _ _).trans (Eq.trans rfl h))
          · exact (after_window_ctl _ _ _).trans
              ((window_tail_ctl _ _).trans ((bg_clear_ctl _ _).trans (Eq.trans rfl h)))
        · split
          · exact (after_window_ctl _ _ _).trans (Eq.trans rfl h)
          · exact (after_window_ctl _ _ _).trans h
      · exact after_window_ctl _ _ _

attribute [local irreducible] Mode3.top

theorem start_ctl (p f v) : ctl (Mode3.start p f v).1 = ctl f := by
  unfold Mode3.start
  extract_lets f1 f2 f3 f4 f5 f6 f7 on g1 g2 g3
  refine (top_ctl _ _ _).trans ?_
  have h4 : ctl f4 = ctl f :=
    (push_bg_row_ctl _ _ _ _ _ _ _).trans ((ob_clear_ctl _ _).trans ((bg_clear_ctl _ _).trans rfl))
  clear_value f4
  have h5 : ctl f5 = ctl f := Eq.trans (b := ctl f4) rfl h4
  clear_value f5
  have h6 : ctl f6 = ctl f := by
    unfold f6; split
    · exact Eq.trans (b := ctl f5) rfl h5
    · exact h5
  clear_value f6
  have h7 : ctl f7 = ctl f := Eq.trans (b := ctl f6) rfl h6
  clear_value f7
  have h9 : ctl g2 = ctl f := by
    unfold g2; split
    · split
      · unfold g1; exact Eq.trans (b := ctl f7) rfl h7
      · unfold g1; exact Eq.trans (b := ctl f7) rfl h7
    · exact h7
  clear_value g2
  exact Eq.trans (b := ctl g2) rfl h9

theorem obj_a_ctl (p f v) : ctl (Mode3.obj_a p f v).1 = ctl f := by
  unfold Mode3.obj_a
  split
  · exact finish_ctl _ _ _
  · dsimp only
    exact (sleep_ctl _ _ _ _).trans (Eq.trans rfl (advance_ctl p f))

theorem obj_b_ctl (p f v) : ctl (Mode3.obj_b p f v).1 = ctl f := by
  unfold Mode3.obj_b
  split
  · exact finish_ctl _ _ _
  · dsimp only
    exact (sleep_ctl _ _ _ _).trans rfl

theorem obj_c_ctl (p f v) : ctl (Mode3.obj_c p f v).1 = ctl f := by
  unfold Mode3.obj_c
  split
  · exact finish_ctl _ _ _
  · dsimp only
    exact (sleep_ctl _ _ _ _).trans rfl

theorem obj_d_ctl (p f v) : ctl (Mode3.obj_d p f v).1 = ctl f := by
  unfold Mode3.obj_d
  dsimp only
  refine (obj_check_ctl _ _ _).trans ?_
  exact Eq.trans (b := ctl (Pixel.overlay_object_row _ _ _ _ _ _ _ _)) (by with_reducible rfl)
    (overlay_object_row_ctl _ _ _ _ _ _ _ _)

attribute [local irreducible] Mode3.start Mode3.obj_a Mode3.obj_b Mode3.obj_c Mode3.obj_d

theorem tick_ctl (p f v) : ctl (Mode3.tick p f v).1 = ctl f := by
  unfold Mode3.tick
  split
  · rfl
  · dsimp only
    split
    · exact (top_ctl _ _ _).trans rfl
    · exact (after_window_ctl _ _ _).trans ((window_tail_ctl _ _).trans rfl)
    · split
      · exact (finish_ctl _ _ _).trans rfl
      · exact (obj_wait_ctl _ _).trans rfl
    · exact (obj_a_ctl _ _ _).trans rfl
    · exact (obj_b_ctl _ _ _).trans rfl
    · exact (obj_c_ctl _ _ _).trans rfl
    · exact (obj_d_ctl _ _ _).trans rfl

/-! ### line.rt -/

attribute [local irreducible] Mode3.tick

theorem resync_ctl (p f d) : ctl (Line.resync p f d) = ctl f := by
  unfold Line.resync
  dsimp only
  have h : ctl (Mode3.stop p { f with synced := true }) = ctl f := (stop_ctl _ _).trans rfl
  revert h
  generalize Mode3.stop p { f with synced := true } = g
  intro h
  refine Eq.trans ?_ h
  split <;> rfl

theorem wy_check_ctl (p f l) : ctl (Line.wy_check p f l) = ctl f := by
  unfold Line.wy_check
  split <;> rfl

attribute [local irreducible] Line.resync Line.wy_check

theorem line_start_ctl (p f v) : ctl (Line.line_start p f v).1 = ctl f := by
  unfold Line.line_start
  dsimp only
  have h : ∀ r : Fifo × Video, ctl r.1 = ctl f →
      ctl (if (if r.1.first_line && r.1.line != 0 then { r.1 with first_line := false } else r.1).line == 0
          then { (if r.1.first_line && r.1.line != 0 then { r.1 with first_line := false } else r.1) with
                 wy_triggered := false, window_y := 0xFF }
          else (if r.1.first_line && r.1.line != 0 then { r.1 with first_line := false } else r.1)) = ctl f := by
    intro r hr
    refine Eq.trans ?_ hr
    repeat' ctl_step
  have h0 : ctl (if f.m3 then Mode3.abort_line p f (if f.line == 0 then 153 else f.line - 1) v
      else (f, v)).1 = ctl f := by
    split
    · exact abort_line_ctl _ _ _ _
    · rfl
  have h1 := h _ h0
  revert h1
  generalize (if f.m3 then Mode3.abort_line p f (if f.line == 0 then 153 else f.line - 1) v
      else (f, v)) = r
  intro h1
  revert h1
  generalize (if (if r.1.first_line && r.1.line != 0 then { r.1 with first_line := false } else r.1).line == 0
          then { (if r.1.first_line && r.1.line != 0 then { r.1 with first_line := false } else r.1) with
                 wy_triggered := false, window_y := 0xFF }
          else (if r.1.first_line && r.1.line != 0 then { r.1 with first_line := false } else r.1)) = g
  intro h1
  split
  · exact (wy_check_ctl _ _ _).trans h1
  · exact h1

theorem scheduled_wy_check_ctl (p f) : ctl (Line.scheduled_wy_check p f) = ctl f := by
  unfold Line.scheduled_wy_check
  dsimp only
  split
  · rfl
  · have h : ctl (Line.wy_check p { f with wy_check_pending := false }
        (Line.wy_compare_line p { f with wy_check_pending := false })) = ctl f :=
      (wy_check_ctl _ _ _).trans rfl
    revert h
    generalize Line.wy_check p { f with wy_check_pending := false }
        (Line.wy_compare_line p { f with wy_check_pending := false }) = g
    intro h
    refine Eq.trans ?_ h
    split <;> rfl

theorem shift_up_ctl (j n k f) : ctl (Line.shift_up j n k f) = ctl f := by
  induction n generalizing k f with
  | zero => rfl
  | succ n ih =>
    simp only [Line.shift_up]
    split
    · exact (ih _ _).trans rfl
    · rfl

attribute [local irreducible] Line.shift_up Line.find_slot

theorem add_object_ctl (p f i) : ctl (Line.add_object p f i) = ctl f := by
  unfold Line.add_object
  dsimp only
  have h : ∀ (c : Prop) [Decidable c] (y x : UInt8),
      ctl (if c then f else { f with scan_y := y, scan_x := x }) = ctl f := by
    intro c _ y x; split <;> rfl
  generalize hg : (if (p.oam_dma && !p.cpu_halted) = true then f else _) = g
  have hg' : ctl g = ctl f := by rw [← hg]; exact h _ _ _
  refine Eq.trans ?_ hg'
  split
  · rfl
  · repeat' (first
      | with_reducible rfl
      | exact Eq.trans (b := ctl (Line.shift_up _ _ _ g)) (by with_reducible rfl) (shift_up_ctl _ _ _ _)
      | split
      | dsimp only)

attribute [local irreducible] Line.add_object

theorem scan_dot_ctl (p f d) : ctl (Line.scan_dot p f d) = ctl f := by
  unfold Line.scan_dot
  dsimp only
  have h : ctl (if (d == 4) = true then { Line.wy_check p f f.line with n_vis := 0 } else f) = ctl f := by
    split
    · exact Eq.trans (b := ctl (Line.wy_check p f f.line)) rfl (wy_check_ctl _ _ _)
    · rfl
  revert h
  generalize (if (d == 4) = true then { Line.wy_check p f f.line with n_vis := 0 } else f) = g
  intro h
  refine Eq.trans ?_ h
  repeat' (first
    | with_reducible rfl
    | exact add_object_ctl _ _ _
    | split)

attribute [local irreducible] Line.line_start Line.scheduled_wy_check Line.scan_dot

theorem dot_ctl (p f t v) : ctl (Line.dot p f t v).1 = ctl f := by
  unfold Line.dot
  extract_lets counting pos ln d f1 f2 r v' f3 f4
  have h1 : ctl f1 = ctl f := by
    unfold f1
    split
    · exact resync_ctl _ _ _
    · rfl
  have h2 : ctl f2 = ctl f := Eq.trans (b := ctl f1) rfl h1
  have h3 : ctl r.1 = ctl f := by
    unfold r
    split
    · exact (line_start_ctl _ _ _).trans h2
    · exact h2
  have h4 : ctl f3 = ctl f := by
    unfold f3
    split
    · exact (scheduled_wy_check_ctl _ _).trans h3
    · exact h3
  clear_value f3
  split
  · exact h4
  · split
    · exact (tick_ctl _ _ _).trans h4
    · have h5 : ctl f4 = ctl f := by
        unfold f4
        split
        · exact (scan_dot_ctl _ _ _).trans h4
        · exact h4
      clear_value f4
      split
      · exact (start_ctl _ _ _).trans h5
      · exact h5

/-! ## Skipping idle dots is running them -/

theorem mode3_start_ge (p : Ppu) (f : Fifo) : 89 ≤ (Line.mode3_start_dot p f).toNat := by
  unfold Line.mode3_start_dot Line.MODE3_START LINE_OFFSET_CGB LINE_OFFSET
  split
  · decide
  · split <;> decide

theorem u16_add_one (d : UInt16) (h : d.toNat < 455) : (d + 1).toNat = d.toNat + 1 := by
  rw [UInt16.toNat_add]; show (d.toNat + 1) % 65536 = _; omega

theorem u16_sub (a b : UInt16) (h : b.toNat ≤ a.toNat) : (a - b).toNat = a.toNat - b.toNat := by
  rw [UInt16.toNat_sub_of_le]; rw [UInt16.le_iff_toNat_le]; exact h

/-- `idle_dots` as a number. -/
def idleN (line : UInt8) (d m : Nat) : Nat :=
  if 455 ≤ d then 0
  else if line ≥ 144 then 455 - d
  else if d + 1 < 4 then 3 - d
  else if 84 < d + 1 ∧ d + 1 < m then m - (d + 1)
  else if m < d + 1 then 455 - d
  else 0

theorem idleN_succ (line : UInt8) (d m : Nat) (hd : d < 455) (hm : 89 ≤ m) (hmu : m ≤ 92)
    (h : 0 < idleN line d m) :
    idleN line (d + 1) m = idleN line d m - 1 := by
  unfold idleN at h ⊢
  rw [if_neg (show ¬ 455 ≤ d by omega)] at h ⊢
  by_cases hl : line ≥ 144
  · rw [if_pos hl, if_pos hl]
    by_cases e : 455 ≤ d + 1
    · rw [if_pos e]; omega
    · rw [if_neg e]; omega
  rw [if_neg hl] at h ⊢
  rw [if_neg hl]
  by_cases c1 : d + 1 < 4
  · rw [if_pos c1] at h ⊢
    rw [if_neg (show ¬ 455 ≤ d + 1 by omega)]
    by_cases c : d + 1 + 1 < 4
    · rw [if_pos c]; omega
    · rw [if_neg c, if_neg (fun x => by have := x.1; omega),
        if_neg (show ¬ m < d + 1 + 1 by omega)]
      omega
  rw [if_neg c1] at h ⊢
  by_cases c2 : 84 < d + 1 ∧ d + 1 < m
  · rw [if_pos c2] at h ⊢
    have c21 := c2.1
    have c22 := c2.2
    by_cases e : 455 ≤ d + 1
    · rw [if_pos e]; omega
    rw [if_neg e, if_neg (show ¬ d + 1 + 1 < 4 by omega)]
    by_cases c : d + 1 + 1 < m
    · rw [if_pos ⟨show 84 < d + 1 + 1 by omega, c⟩]; omega
    · rw [if_neg (fun x => c x.2), if_neg (show ¬ m < d + 1 + 1 by omega)]; omega
  rw [if_neg c2] at h ⊢
  by_cases c3 : m < d + 1
  · rw [if_pos c3] at h ⊢
    by_cases e : 455 ≤ d + 1
    · rw [if_pos e]; omega
    rw [if_neg e, if_neg (show ¬ d + 1 + 1 < 4 by omega),
      if_neg (fun x => by have := x.2; omega), if_pos (show m < d + 1 + 1 by omega)]
    omega
  rw [if_neg c3] at h
  exact absurd h (Nat.lt_irrefl 0)

theorem idle_val (p : Ppu) (f : Fifo) (hs : f.synced = true) (hm3 : f.m3 = false)
    (hwy : f.wy_check_pending = false) :
    (Line.idle_dots p f).toNat = idleN f.line f.dot.toNat (Line.mode3_start_dot p f).toNat := by
  have h455 : (455 : UInt16).toNat = 455 := rfl
  have h456 : (456 : UInt16).toNat = 456 := rfl
  have h4 : (4 : UInt16).toNat = 4 := rfl
  have h84 : (84 : UInt16).toNat = 84 := rfl
  unfold Line.idle_dots idleN
  simp only [hs, hm3, hwy, Bool.not_true, Bool.false_or, Bool.or_false, decide_eq_true_eq,
    ge_iff_le, gt_iff_lt, Bool.and_eq_true, UInt16.le_iff_toNat_le, UInt16.lt_iff_toNat_lt, h455]
  by_cases hd : 455 ≤ f.dot.toNat
  · simp only [if_pos hd]; rfl
  simp only [if_neg hd]
  have hnd := u16_add_one f.dot (by omega)
  by_cases hl : 144 ≤ f.line
  · simp only [if_pos hl]
    rw [u16_sub _ _ (by rw [h456, hnd]; omega), h456, hnd]; omega
  simp only [if_neg hl, hnd, h4, h84]
  by_cases c1 : f.dot.toNat + 1 < 4
  · simp only [if_pos c1]
    rw [u16_sub _ _ (by rw [h4, hnd]; omega), h4, hnd]; omega
  simp only [if_neg c1]
  by_cases c2 : 84 < f.dot.toNat + 1 ∧ f.dot.toNat + 1 < (Line.mode3_start_dot p f).toNat
  · simp only [if_pos c2]
    rw [u16_sub _ _ (by rw [hnd]; omega), hnd]
  simp only [if_neg c2]
  by_cases c3 : (Line.mode3_start_dot p f).toNat < f.dot.toNat + 1
  · simp only [if_pos c3]
    rw [u16_sub _ _ (by rw [h456, hnd]; omega), h456, hnd]; omega
  simp only [if_neg c3]; rfl

theorem idle_guard (p : Ppu) (f : Fifo) (h : 0 < (Line.idle_dots p f).toNat) :
    f.synced = true ∧ f.m3 = false ∧ f.wy_check_pending = false ∧ f.dot.toNat < 455 := by
  unfold Line.idle_dots at h
  split at h
  · exact absurd h (Nat.lt_irrefl 0)
  rename_i hg
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, Bool.not_eq_false,
    Bool.not_eq_true] at hg
  obtain ⟨⟨⟨hs, hm3⟩, hwy⟩, hd⟩ := hg
  refine ⟨hs, hm3, hwy, ?_⟩
  simp only [ge_iff_le, UInt16.le_iff_toNat_le] at hd
  have : (455 : UInt16).toNat = 455 := rfl
  omega

/-- A dot that `idle_dots` counts only moves the position on. -/
theorem dot_idle (p : Ppu) (f : Fifo) (t : UInt64) (v : Video) (h : 0 < (Line.idle_dots p f).toNat) :
    Line.dot p f t v = ({ f with dot := f.dot + 1 }, v) ∧
    (Line.idle_dots p { f with dot := f.dot + 1 }).toNat = (Line.idle_dots p f).toNat - 1 := by
  obtain ⟨hs, hm3, hwy, hd'⟩ := idle_guard p f h
  have hm := mode3_start_ge p f
  have hmg : ∀ g : Fifo, g.first_line = f.first_line →
      Line.mode3_start_dot p g = Line.mode3_start_dot p f := by
    intro g hg; unfold Line.mode3_start_dot; rw [hg]
  have hmu : (Line.mode3_start_dot p f).toNat ≤ 92 := by
    unfold Line.mode3_start_dot Line.MODE3_START LINE_OFFSET_CGB LINE_OFFSET
    split
    · decide
    · split <;> decide
  have hnd := u16_add_one f.dot hd'
  have hv := idle_val p f hs hm3 hwy
  have hv' : (Line.idle_dots p { f with dot := f.dot + 1 }).toNat
      = idleN f.line (f.dot.toNat + 1) (Line.mode3_start_dot p f).toNat := by
    have := idle_val p { f with dot := f.dot + 1 } hs hm3 hwy
    rw [hmg { f with dot := f.dot + 1 } rfl] at this
    rw [this]
    show idleN f.line (f.dot + 1).toNat _ = _
    rw [hnd]
  have h455 : (455 : UInt16).toNat = 455 := rfl
  have hne0 : (f.dot + 1 == 0) = false := by
    cases hb : f.dot + 1 == 0
    · rfl
    · have := congrArg UInt16.toNat (beq_iff_eq.mp hb); rw [hnd] at this; exact absurd this (Nat.succ_ne_zero _)
  have hne455 : (f.dot == 455) = false := by
    cases hb : f.dot == 455
    · rfl
    · have := congrArg UInt16.toNat (beq_iff_eq.mp hb); omega
  rw [hv] at h
  refine ⟨?_, ?_⟩
  · unfold Line.dot
    simp only [hs, hne455, bne, Bool.not_false, Bool.not_true, Bool.and_true, if_true, hne0,
      Bool.false_or, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_eq_true, if_false,
      hwy, hm3]
    have e : ({ f with line := f.line, dot := f.dot + 1 } : Fifo) = { f with dot := f.dot + 1 } := rfl
    try rw [e]
    by_cases hl : f.line ≥ 144
    · simp only [if_pos hl]
    · simp only [if_neg hl]
      have c : (f.dot + 1).toNat < 4 ∨ (84 < (f.dot + 1).toNat ∧ (f.dot + 1).toNat < (Line.mode3_start_dot p f).toNat)
          ∨ (Line.mode3_start_dot p f).toNat < (f.dot + 1).toNat := by
        unfold idleN at h
        rw [if_neg (show ¬ 455 ≤ f.dot.toNat by omega), if_neg hl] at h
        rw [hnd]
        by_cases c1 : f.dot.toNat + 1 < 4
        · exact Or.inl c1
        rw [if_neg c1] at h
        by_cases c2 : 84 < f.dot.toNat + 1 ∧ f.dot.toNat + 1 < (Line.mode3_start_dot p f).toNat
        · exact Or.inr (Or.inl c2)
        rw [if_neg c2] at h
        by_cases c3 : (Line.mode3_start_dot p f).toNat < f.dot.toNat + 1
        · exact Or.inr (Or.inr c3)
        rw [if_neg c3] at h
        exact absurd h (Nat.lt_irrefl 0)
      have hscan : ¬ ((decide (f.dot + 1 ≥ 4) && decide (f.dot + 1 ≤ 84) && ((f.dot + 1) &&& 1) == 0) = true) := by
        intro hc
        simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le] at hc
        have h4 : (4 : UInt16).toNat = 4 := rfl
        have h84 : (84 : UInt16).toNat = 84 := rfl
        omega
      rw [if_neg hscan]
      have hstart : ∀ g : Fifo, g.first_line = f.first_line →
          ((f.dot + 1) == Line.mode3_start_dot p g) = false := by
        intro g hg
        rw [hmg g hg]
        cases hb : (f.dot + 1 == Line.mode3_start_dot p f)
        · rfl
        · have := congrArg UInt16.toNat (beq_iff_eq.mp hb)
          omega
      simp (disch := rfl) only [hstart, Bool.false_eq_true, if_false]
      all_goals (cases f; simp only at hs hm3 hwy; subst hs hm3 hwy; rfl)
  · rw [hv', hv]
    exact idleN_succ _ _ _ hd' hm hmu h

/-! ## The loop without the skip -/

/-- One dot of `run_loop`, after the skip. -/
def step1 (p : Ppu) (step : UInt64) (f : Fifo) (v : Video) : Fifo × Video :=
  let start := f.cc
  let f : Fifo := if f.q_n != 0 then Queue.apply_due p f start else f
  let f : Fifo := { f with cc := start + step }
  if (f.lcdc &&& 0x80) != 0 then Line.dot p f start v else ({ f with synced := false }, v)

/-- `run_loop` with every dot run one at a time. -/
def go (p : Ppu) (target step : UInt64) : Nat → Fifo → Video → Fifo × Video
  | 0, f, v => (f, v)
  | n + 1, f, v =>
    if f.cc + step ≤ target then go p target step n (step1 p step f v).1 (step1 p step f v).2
    else (f, v)

theorem step1_cc (p step f v) : (step1 p step f v).1.cc = f.cc + step := by
  unfold step1
  dsimp only
  generalize (if (f.q_n != 0) = true then Queue.apply_due p f f.cc else f) = g
  split
  · exact congrArg Ctl.cc (dot_ctl p { g with cc := f.cc + step } f.cc v)
  · rfl

/-- A clock that does not wrap when a dot is added. -/
def Fits (step : UInt64) (f : Fifo) : Prop := f.cc.toNat + step.toNat < 2 ^ 64

theorem cc_add {step : UInt64} {f : Fifo} (h : Fits step f) :
    (f.cc + step).toNat = f.cc.toNat + step.toNat := by
  rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h

theorem le_iff {step t : UInt64} {f : Fifo} (h : Fits step f) :
    f.cc + step ≤ t ↔ f.cc.toNat + step.toNat ≤ t.toNat := by
  rw [UInt64.le_iff_toNat_le, cc_add h]

theorem step1_fits {p step f v t} (hf : Fits step f) (hle : f.cc + step ≤ t)
    (ht : t.toNat + step.toNat < 2 ^ 64) : Fits step (step1 p step f v).1 := by
  unfold Fits
  rw [step1_cc, cc_add hf]
  rw [le_iff hf] at hle
  omega

/-- `n` dots of fuel reach `t`. -/
def Enough (t step : UInt64) (n : Nat) (f : Fifo) : Prop := t.toNat - f.cc.toNat < (n + 1) * step.toNat

/-- More fuel than the dots left changes nothing. -/
theorem go_fuel (p : Ppu) (t step : UInt64) (hs : 0 < step.toNat) (ht : t.toNat + step.toNat < 2 ^ 64) :
    ∀ (n m : Nat) (f : Fifo) (v : Video), Fits step f → Enough t step n f → Enough t step m f →
      go p t step n f v = go p t step m f v := by
  unfold Enough
  intro n
  induction n with
  | zero =>
    intro m f v hf h0 _
    have hstop : ¬ f.cc + step ≤ t := by rw [le_iff hf]; omega
    cases m <;> simp [go, hstop]
  | succ n ih =>
    intro m f v hf hn hm
    cases m with
    | zero =>
      have hstop : ¬ f.cc + step ≤ t := by rw [le_iff hf]; omega
      simp [go, hstop]
    | succ m =>
      simp only [go]
      split
      · rename_i hle
        have hf' := step1_fits (p := p) (v := v) hf hle ht
        have hcc : (step1 p step f v).1.cc.toNat = f.cc.toNat + step.toNat := by
          rw [step1_cc, cc_add hf]
        have := (le_iff hf).mp hle
        rw [Nat.add_mul _ 1, Nat.one_mul] at hn hm
        exact ih m _ _ hf' (by omega) (by omega)
      · rfl

theorem u64_one_mul (x : UInt64) : 1 * x = x := by
  apply UInt64.toNat.inj
  rw [UInt64.toNat_mul]
  show (1 * x.toNat) % 18446744073709551616 = x.toNat
  rw [Nat.one_mul, Nat.mod_eq_of_lt x.toNat_lt]

/-! ## `run_loop` is the loop without the skip -/

/-- The skip of `run_loop`. -/
def skipped (p : Ppu) (target step : UInt64) (f : Fifo) : Fifo :=
  if f.q_n == 0 && (f.lcdc &&& 0x80) != 0 then
    let idle := (Line.idle_dots p f).toUInt64
    let room := (target - f.cc) / step - 1
    let k := if idle < room then idle else room
    if k > 0 then Line.skip p { f with cc := f.cc + k * step } k.toUInt16 else f
  else f

theorem run_loop_eq (p t step n f v) : Fifo.run_loop p t step (n + 1) f v =
    if f.cc + step ≤ t then
      Fifo.run_loop p t step n (step1 p step (skipped p t step f) v).1
        (step1 p step (skipped p t step f) v).2
    else (f, v) := by
  rfl

/-- `k` idle dots at once are `k` dots one at a time. -/
theorem go_skip (p : Ppu) (t step : UInt64) (ht : t.toNat + step.toNat < 2 ^ 64) :
    ∀ (k : Nat) (m : Nat) (f : Fifo) (v : Video), f.q_n = 0 → f.lcdc &&& 0x80 ≠ 0 →
      k ≤ (Line.idle_dots p f).toNat → f.cc.toNat + k * step.toNat ≤ t.toNat →
      go p t step (k + m) f v =
        go p t step m { f with cc := f.cc + k.toUInt64 * step, dot := f.dot + k.toUInt16 } v := by
  intro k
  induction k with
  | zero =>
    intro m f v _ _ _ _
    have : ({ f with cc := f.cc + (0 : Nat).toUInt64 * step, dot := f.dot + (0 : Nat).toUInt16 } : Fifo)
        = f := by
      have a : f.cc + (0 : Nat).toUInt64 * step = f.cc := by simp
      have b : f.dot + (0 : Nat).toUInt16 = f.dot := by simp
      rw [a, b]
    rw [this, Nat.zero_add]
  | succ k ih =>
    intro m f v hq hl hk hr
    rw [Nat.add_mul, Nat.one_mul] at hr
    have htlt : t.toNat < 2 ^ 64 := t.toNat_lt
    have hf : Fits step f := by unfold Fits; omega
    have hle : f.cc + step ≤ t := by rw [le_iff hf]; omega
    have hidle : 0 < (Line.idle_dots p { f with cc := f.cc + step }).toNat := by
      show 0 < (Line.idle_dots p f).toNat
      omega
    have hd := dot_idle p { f with cc := f.cc + step } f.cc v hidle
    have hs1 : step1 p step f v = ({ f with cc := f.cc + step, dot := f.dot + 1 }, v) := by
      unfold step1
      simp only [hq, bne_self_eq_false, Bool.false_eq_true, if_false]
      rw [if_pos (by simpa using hl)]
      rw [hq] at hd
      exact hd.1
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp only [go, if_pos hle, hs1]
    have hi2 : (Line.idle_dots p { f with cc := f.cc + step, dot := f.dot + 1 }).toNat
        = (Line.idle_dots p f).toNat - 1 := hd.2
    rw [ih m { f with cc := f.cc + step, dot := f.dot + 1 } v hq hl (by rw [hi2]; omega)
      (by show (f.cc + step).toNat + _ ≤ _; rw [cc_add hf]; omega)]
    have a : f.cc + step + k.toUInt64 * step = f.cc + (k + 1).toUInt64 * step := by
      have : (k + 1).toUInt64 = k.toUInt64 + 1 := by simp
      rw [this, UInt64.add_mul, u64_one_mul, UInt64.add_assoc, UInt64.add_comm step]
    have b : f.dot + 1 + k.toUInt16 = f.dot + (k + 1).toUInt16 := by
      have : (k + 1).toUInt16 = k.toUInt16 + 1 := by simp
      rw [this, UInt16.add_assoc, UInt16.add_comm 1]
    show go p t step m { f with cc := f.cc + step + k.toUInt64 * step, dot := f.dot + 1 + k.toUInt16 } v = _
    rw [a, b]

theorem run_loop_go (p : Ppu) (t step : UInt64) (hs : 0 < step.toNat)
    (ht : t.toNat + step.toNat < 2 ^ 64) :
    ∀ (n : Nat) (f : Fifo) (v : Video), Fits step f → Enough t step n f →
      Fifo.run_loop p t step n f v = go p t step n f v := by
  intro n
  induction n with
  | zero => intro f v _ _; rfl
  | succ n ih =>
    intro f v hf hn
    rw [run_loop_eq]
    by_cases hle : f.cc + step ≤ t
    rotate_left
    · simp [go, hle]
    rw [if_pos hle]
    have hle' := (le_iff hf).mp hle
    have htlt : t.toNat < 2 ^ 64 := t.toNat_lt
    -- the case without a skip
    have plain : ∀ g : Fifo, g = f →
        Fifo.run_loop p t step n (step1 p step g v).1 (step1 p step g v).2 = go p t step (n + 1) f v := by
      intro g hg
      rw [hg]
      simp only [go, if_pos hle]
      refine ih _ _ (step1_fits hf hle ht) ?_
      unfold Enough at hn ⊢
      rw [step1_cc, cc_add hf]
      rw [Nat.add_mul (n + 1), Nat.one_mul] at hn
      omega
    unfold Enough at hn
    unfold skipped
    split
    rotate_left
    · exact plain _ rfl
    rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
    obtain ⟨hq, hl⟩ := hc
    dsimp only
    generalize hk : (if (Line.idle_dots p f).toUInt64 < (t - f.cc) / step - 1 then
      (Line.idle_dots p f).toUInt64 else (t - f.cc) / step - 1) = k
    by_cases hk0 : k > 0
    rotate_left
    · rw [if_neg hk0]; exact plain _ rfl
    rw [if_pos hk0]
    have hsub : (t - f.cc).toNat = t.toNat - f.cc.toNat := by
      rw [UInt64.toNat_sub_of_le]
      rw [UInt64.le_iff_toNat_le]; omega
    have hdiv : ((t - f.cc) / step).toNat = (t.toNat - f.cc.toNat) / step.toNat := by
      rw [UInt64.toNat_div, hsub]
    have hq1 : 1 ≤ (t.toNat - f.cc.toNat) / step.toNat := by
      rw [Nat.le_div_iff_mul_le hs]; omega
    have hroom : ((t - f.cc) / step - 1).toNat = (t.toNat - f.cc.toNat) / step.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le]
      · rw [hdiv]; rfl
      · rw [UInt64.le_iff_toNat_le, hdiv]; exact hq1
    have hidle : (Line.idle_dots p f).toUInt64.toNat = (Line.idle_dots p f).toNat :=
      UInt16.toNat_toUInt64 _
    have hk1 : k.toNat ≤ (Line.idle_dots p f).toNat ∧
        k.toNat ≤ (t.toNat - f.cc.toNat) / step.toNat - 1 := by
      rw [← hk]
      split
      · rename_i c; rw [UInt64.lt_iff_toNat_lt, hidle, hroom] at c; rw [hidle]; refine ⟨?_, ?_⟩ <;> omega
      · rename_i c; rw [UInt64.lt_iff_toNat_lt, hidle, hroom] at c; rw [hroom]; refine ⟨?_, ?_⟩ <;> omega
    have hkpos : 0 < k.toNat := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at hk0; exact hk0
    have hmul : (k.toNat + 1) * step.toNat ≤ t.toNat - f.cc.toNat := by
      refine (Nat.le_div_iff_mul_le hs).mp ?_
      omega
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hkn : k.toNat < n + 1 := by
      have h1 : (t.toNat - f.cc.toNat) / step.toNat < n + 1 + 1 := by
        rw [Nat.div_lt_iff_lt_mul hs]; exact hn
      omega
    have hkk : k.toNat.toUInt64 = k := by simp
    have hk16 : k.toNat.toUInt16 = k.toUInt16 := by simp
    have hsplit : n + 1 = k.toNat + ((n - k.toNat) + 1) := by omega
    have hg := go_skip p t step ht k.toNat ((n - k.toNat) + 1) f v hq hl hk1.1 (by omega)
    rw [← hsplit, hkk, hk16] at hg
    rw [hg]
    have hgcc : (f.cc + k * step).toNat = f.cc.toNat + k.toNat * step.toNat := by
      rw [UInt64.toNat_add, UInt64.toNat_mul]
      rw [Nat.mod_eq_of_lt (show k.toNat * step.toNat < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (by omega)]
    show Fifo.run_loop p t step n (step1 p step { f with cc := f.cc + k * step, dot := f.dot + k.toUInt16 } v).1
      (step1 p step { f with cc := f.cc + k * step, dot := f.dot + k.toUInt16 } v).2 = _
    generalize hgd : ({ f with cc := f.cc + k * step, dot := f.dot + k.toUInt16 } : Fifo) = g
    have hgc : g.cc.toNat = f.cc.toNat + k.toNat * step.toNat := by rw [← hgd]; exact hgcc
    have hgf : Fits step g := by unfold Fits; omega
    have hgle : g.cc + step ≤ t := by rw [le_iff hgf]; omega
    have hfit' := step1_fits (p := p) (v := v) hgf hgle ht
    have hcc' : (step1 p step g v).1.cc.toNat = f.cc.toNat + (k.toNat + 1) * step.toNat := by
      rw [step1_cc, cc_add hgf, hgc, Nat.add_mul, Nat.one_mul]; omega
    have hfuel : Enough t step (n - k.toNat) (step1 p step g v).1 := by
      unfold Enough
      have e : (n + 1 + 1) * step.toNat
          = (n - k.toNat + 1) * step.toNat + (k.toNat + 1) * step.toNat := by
        rw [← Nat.add_mul]; congr 1; omega
      rw [hcc']
      have hB : 0 < (n - k.toNat + 1) * step.toNat := Nat.mul_pos (Nat.succ_pos _) hs
      generalize (n + 1 + 1) * step.toNat = A at hn e
      generalize (n - k.toNat + 1) * step.toNat = B at e hB ⊢
      generalize (k.toNat + 1) * step.toNat = C at e ⊢
      omega
    have hfuel' : Enough t step n (step1 p step g v).1 := by
      unfold Enough at hfuel ⊢
      exact Nat.lt_of_lt_of_le hfuel (Nat.mul_le_mul_right _ (by omega))
    rw [ih _ _ hfit' hfuel']
    simp only [go, if_pos hgle]
    exact go_fuel p t step hs ht _ _ _ _ hfit' hfuel' hfuel

/-! ## The loop with enough fuel, and running to two targets -/

/-- The fuel `Fifo.run` gives. -/
def fuelFor (t step : UInt64) (f : Fifo) : Nat := if f.cc ≤ t then ((t - f.cc) / step).toNat else 0

/-- The plain loop up to `t`. -/
def upto (p : Ppu) (t step : UInt64) (f : Fifo) (v : Video) : Fifo × Video :=
  go p t step (fuelFor t step f) f v

/-- What the theorems below need of the target and the step. -/
structure StepOk (t step : UInt64) : Prop where
  pos : 0 < step.toNat
  room : t.toNat + step.toNat < 2 ^ 64

theorem fuelFor_ok {t step : UInt64} (h : StepOk t step) (f : Fifo) :
    Enough t step (fuelFor t step f) f := by
  unfold Enough fuelFor
  split
  · rename_i hle
    rw [UInt64.le_iff_toNat_le] at hle
    have hsub : (t - f.cc).toNat = t.toNat - f.cc.toNat := by
      rw [UInt64.toNat_sub_of_le]; rw [UInt64.le_iff_toNat_le]; exact hle
    rw [UInt64.toNat_div, hsub]
    exact (Nat.div_lt_iff_lt_mul h.pos).mp (Nat.lt_succ_self _)
  · rename_i hle
    rw [UInt64.le_iff_toNat_le] at hle
    have := h.pos
    omega

/-- `upto` is the loop with any fuel that reaches. -/
theorem upto_eq {p t step} (h : StepOk t step) {n : Nat} {f : Fifo} {v : Video} (hf : Fits step f)
    (hn : Enough t step n f) : upto p t step f v = go p t step n f v :=
  go_fuel p t step h.pos h.room _ _ _ _ hf (fuelFor_ok h f) hn

theorem upto_unfold {p t step} (h : StepOk t step) {f : Fifo} {v : Video} (hf : Fits step f) :
    upto p t step f v =
      if f.cc + step ≤ t then upto p t step (step1 p step f v).1 (step1 p step f v).2 else (f, v) := by
  have big : ∀ g : Fifo, Enough t step t.toNat g := by
    intro g
    unfold Enough
    have : (t.toNat + 1) * 1 ≤ (t.toNat + 1) * step.toNat := Nat.mul_le_mul_left _ h.pos
    omega
  have big' : ∀ g : Fifo, Enough t step (t.toNat + 1) g := by
    intro g
    have := big g
    unfold Enough at this ⊢
    exact Nat.lt_of_lt_of_le this (Nat.mul_le_mul_right _ (by omega))
  rw [upto_eq h (n := t.toNat + 1) hf (big' f), go]
  split
  rotate_left
  · rfl
  rename_i hle
  exact (upto_eq h (step1_fits hf hle h.room) (big _)).symm

/-- Induction over the dots up to `t`. -/
theorem upto_induct {t step : UInt64} (h : StepOk t step) {motive : Fifo → Video → Prop}
    (stop : ∀ f v, Fits step f → ¬ f.cc + step ≤ t → motive f v)
    (next : ∀ p f v, Fits step f → f.cc + step ≤ t → Fits step (step1 p step f v).1 →
      motive (step1 p step f v).1 (step1 p step f v).2 → motive f v) (p : Ppu) :
    ∀ f v, Fits step f → motive f v := by
  have key : ∀ (n : Nat) (f : Fifo) (v : Video), Fits step f → t.toNat - f.cc.toNat ≤ n → motive f v := by
    intro n
    induction n with
    | zero =>
      intro f v hf hn
      refine stop f v hf ?_
      rw [le_iff hf]; have := h.pos; omega
    | succ n ih =>
      intro f v hf hn
      by_cases hle : f.cc + step ≤ t
      · have hf' := step1_fits (p := p) (v := v) hf hle h.room
        refine next p f v hf hle hf' (ih _ _ hf' ?_)
        rw [step1_cc, cc_add hf]; have := h.pos; omega
      · exact stop f v hf hle
  exact fun f v hf => key _ f v hf (Nat.le_refl _)

/-- Running to `t1` and then to `t2 ≥ t1` is running to `t2`. -/
theorem upto_upto (p : Ppu) {t1 t2 step : UInt64} (h1 : StepOk t1 step) (h2 : StepOk t2 step)
    (h12 : t1.toNat ≤ t2.toNat) (f : Fifo) (v : Video) (hf : Fits step f) :
    upto p t2 step (upto p t1 step f v).1 (upto p t1 step f v).2 = upto p t2 step f v ∧
    Fits step (upto p t1 step f v).1 := by
  refine upto_induct h1 (motive := fun f v =>
    upto p t2 step (upto p t1 step f v).1 (upto p t1 step f v).2 = upto p t2 step f v ∧
    Fits step (upto p t1 step f v).1) ?_ ?_ p f v hf
  · intro f v hf hstop
    rw [upto_unfold (t := t1) h1 hf, if_neg hstop]
    exact ⟨rfl, hf⟩
  · intro _ f v hf hle _ _
    -- the motive for `step1` of an arbitrary chip is not used: redo it for `p`
    have hf' := step1_fits (p := p) (v := v) hf hle h1.room
    have hle2 : f.cc + step ≤ t2 := by
      rw [le_iff hf]; have := (le_iff hf).mp hle; omega
    have e1 : upto p t1 step f v = upto p t1 step (step1 p step f v).1 (step1 p step f v).2 := by
      rw [upto_unfold (t := t1) h1 hf, if_pos hle]
    have e2 : upto p t2 step f v = upto p t2 step (step1 p step f v).1 (step1 p step f v).2 := by
      rw [upto_unfold (t := t2) h2 hf, if_pos hle2]
    rw [e1, e2]
    clear e1 e2 hle hle2
    have : ∀ (g : Fifo) (w : Video), Fits step g →
        upto p t2 step (upto p t1 step g w).1 (upto p t1 step g w).2 = upto p t2 step g w ∧
        Fits step (upto p t1 step g w).1 := by
      intro g w hg
      have key : ∀ (n : Nat) (g : Fifo) (w : Video), Fits step g → t1.toNat - g.cc.toNat ≤ n →
          upto p t2 step (upto p t1 step g w).1 (upto p t1 step g w).2 = upto p t2 step g w ∧
          Fits step (upto p t1 step g w).1 := by
        intro n
        induction n with
        | zero =>
          intro g w hg hn
          have hstop : ¬ g.cc + step ≤ t1 := by rw [le_iff hg]; have := h1.pos; omega
          rw [upto_unfold (t := t1) h1 hg, if_neg hstop]
          exact ⟨rfl, hg⟩
        | succ n ih =>
          intro g w hg hn
          by_cases hle : g.cc + step ≤ t1
          · have hg' := step1_fits (p := p) (v := w) hg hle h1.room
            have hle2 : g.cc + step ≤ t2 := by
              rw [le_iff hg]; have := (le_iff hg).mp hle; omega
            have e1 : upto p t1 step g w = upto p t1 step (step1 p step g w).1 (step1 p step g w).2 := by
              rw [upto_unfold (t := t1) h1 hg, if_pos hle]
            have e2 : upto p t2 step g w = upto p t2 step (step1 p step g w).1 (step1 p step g w).2 := by
              rw [upto_unfold (t := t2) h2 hg, if_pos hle2]
            rw [e1, e2]
            refine ih _ _ hg' ?_
            rw [step1_cc, cc_add hg]; have := h1.pos; omega
          · rw [upto_unfold (t := t1) h1 hg, if_neg hle]
            exact ⟨rfl, hg⟩
      exact key _ g w hg (Nat.le_refl _)
    exact this _ _ hf'

/-! ## The early exit of `Fifo.run`: LCD off and nothing queued -/

/-- The pipeline has nothing to do but follow the clock. -/
def Off (f : Fifo) : Prop := ((f.lcdc &&& 0x80) == 0 && f.q_n == 0) = true

instance (f : Fifo) : Decidable (Off f) := by unfold Off; infer_instance

/-- `Fifo.run` with the target and the step given (rendering on). -/
def runTo (p : Ppu) (t step : UInt64) (f : Fifo) (v : Video) : Fifo × Video :=
  if (f.lcdc &&& 0x80) == 0 && f.q_n == 0 then
    ({ f with cc := if f.cc < t then t else f.cc, synced := false }, v)
  else upto p t step f v

theorem run_eq_runTo (p : Ppu) (f : Fifo) (v : Video) (hr : p.render = true)
    (hok : StepOk (satSub p.cc LAG) (if p.ds then 2 else 1))
    (hf : Fits (if p.ds then 2 else 1) f) :
    Fifo.run p f v = runTo p (satSub p.cc LAG) (if p.ds then 2 else 1) f v := by
  unfold Fifo.run runTo
  simp only [hr, Bool.not_true, Bool.false_eq_true, if_false]
  split
  · rfl
  exact run_loop_go p _ _ hok.pos hok.room _ f v hf (fuelFor_ok hok f)

/-! ## The LCD stays on as the pipeline sees it -/

/-- Applying the queued effect `(kind, v)` leaves a lit pipeline lit. -/
def KeepsOn (kind v : UInt8) : Prop :=
  ∀ (p : Ppu) (f : Fifo), f.lcdc &&& 0x80 ≠ 0 → (Queue.«apply» p f kind v).lcdc &&& 0x80 ≠ 0

/-- The pipeline's LCD is on and nothing queued can put it out. -/
structure OnQ (f : Fifo) : Prop where
  lcd : f.lcdc &&& 0x80 ≠ 0
  ksize : f.q_kind.size = 16
  vsize : f.q_val.size = 16
  n : f.q_n.toNat ≤ 16
  keep : ∀ i, i < f.q_n.toNat → KeepsOn (f.q_kind.get! i) (f.q_val.get! i)

theorem onq_ctl {f g : Fifo} (h : ctl g = ctl f) (o : OnQ f) : OnQ g := by
  have h1 : g.lcdc = f.lcdc := congrArg Ctl.lcdc h
  have h2 : g.q_n = f.q_n := congrArg Ctl.q_n h
  have h3 : g.q_kind = f.q_kind := congrArg Ctl.q_kind h
  have h4 : g.q_val = f.q_val := congrArg Ctl.q_val h
  exact ⟨h1 ▸ o.lcd, h3 ▸ o.ksize, h4 ▸ o.vsize, h2 ▸ o.n, by rw [h2, h3, h4]; exact o.keep⟩

/-- A written value with the LCD bit set keeps the LCD on, whatever the kind. -/
theorem set_lcdc_lcdc (p : Ppu) (f : Fifo) (v : UInt8) : (Queue.set_lcdc p f v).lcdc = v := rfl

theorem u8_and_distrib (a b m : UInt8) : (a ||| b) &&& m = (a &&& m) ||| (b &&& m) := by
  apply UInt8.toBitVec_inj.mp
  ext j hj
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_or, BitVec.getElem_and, BitVec.getElem_or]
  cases a.toBitVec[j] <;> cases b.toBitVec[j] <;> cases m.toBitVec[j] <;> rfl

theorem keepsOn_of_bit (kind v : UInt8) (hv : v &&& 0x80 ≠ 0) : KeepsOn kind v := by
  intro p f hf
  -- bit 7 of a mix of two bytes
  have left : ∀ a b m n : UInt8, m &&& 0x80 = 0x80 → n &&& 0x80 = 0 →
      ((a &&& m) ||| (b &&& n)) &&& 0x80 = a &&& 0x80 := by
    intro a b m n hm hn
    rw [u8_and_distrib, UInt8.and_assoc, UInt8.and_assoc, hm, hn]; simp
  have right : ∀ a b m n : UInt8, m &&& 0x80 = 0 → n &&& 0x80 = 0x80 →
      ((a &&& m) ||| (b &&& n)) &&& 0x80 = b &&& 0x80 := by
    intro a b m n hm hn
    rw [u8_and_distrib, UInt8.and_assoc, UInt8.and_assoc, hm, hn]; simp
  have mask : ∀ a m : UInt8, m &&& 0x80 = 0x80 → (a &&& m) &&& 0x80 = a &&& 0x80 := by
    intro a m hm; rw [UInt8.and_assoc, hm]
  have low : ∀ a b m : UInt8, m &&& 0x80 = 0 → (a ||| (b &&& m)) &&& 0x80 = a &&& 0x80 := by
    intro a b m hm; rw [u8_and_distrib, UInt8.and_assoc, hm]; simp
  have s : ∀ (g : Fifo) (x : UInt8), x &&& 0x80 ≠ 0 → (Queue.set_lcdc p g x).lcdc &&& 0x80 ≠ 0 :=
    fun _ _ h => h
  have w : ∀ g : Fifo, (Fetch.update_wx_glitch p g).lcdc = g.lcdc := fun g =>
    congrArg Ctl.lcdc (update_wx_glitch_ctl p g)
  have dmg1 : ∀ g : Fifo, g.lcdc = f.lcdc →
      (Queue.apply_lcdc_kind p f Queue.K_LCDC_DMG1 v).lcdc &&& 0x80 ≠ 0 := by
    intro _ _
    unfold Queue.apply_lcdc_kind
    rw [if_pos (by decide)]
    extract_lets g o0 o1 o2
    refine s _ _ ?_
    have h0 : o0 &&& 0x80 ≠ 0 := by
      unfold o0; rw [left _ _ _ _ (by decide) (by decide)]; exact hf
    have h1 : o1 &&& 0x80 ≠ 0 := by
      unfold o1; split
      · rw [mask _ _ (by decide)]; exact h0
      · exact h0
    have h2 : o2 &&& 0x80 ≠ 0 := by
      unfold o2; split
      · rw [mask _ _ (by decide)]; exact h1
      · exact h1
    rw [low _ _ _ (by decide)]; exact h2
  have other : (Queue.apply_lcdc_kind p f kind v).lcdc &&& 0x80 ≠ 0 := by
    by_cases h1 : (kind == Queue.K_LCDC_DMG1) = true
    · rw [beq_iff_eq.mp h1]; exact dmg1 f rfl
    unfold Queue.apply_lcdc_kind
    rw [if_neg h1]
    dsimp only
    refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
    · split
      · exact hv
      · exact hv
    refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
    · refine s _ _ ?_
      rw [left _ _ _ _ (by decide) (by decide)]; exact hv
    refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
    · refine s _ _ ?_
      rw [left _ _ _ _ (by decide) (by decide)]; exact hf
    refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
    · exact hf
    refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
    · split
      · exact hf
      · exact hf
    refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
    · refine s _ _ ?_
      rw [right _ _ _ _ (by decide) (by decide)]; exact hf
    · exact s _ _ hv
  unfold Queue.«apply»
  refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
  · exact s _ _ hv
  refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
  · exact hf
  refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
  · exact hf
  refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
  · exact hf
  refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
  · exact hf
  refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
  · exact hf
  refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
  · exact hf
  refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
  · exact hf
  refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
  · dsimp only; rw [w]; exact hf
  refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
  · exact hf
  refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
  · exact hf
  exact other

/-- The effects that do not write LCDC keep the LCD on. -/
theorem keepsOn_other (kind v : UInt8)
    (h : kind ∈ [Queue.K_SCX, Queue.K_SCX_HI, Queue.K_SCY, Queue.K_BGP, Queue.K_OBP0, Queue.K_OBP1,
      Queue.K_WY, Queue.K_WX, Queue.K_WX_DMG, Queue.K_WX_DMG_END, Queue.K_TSG_END,
      Queue.K_TSG_START]) : KeepsOn kind v := by
  intro p f hf
  have w : ∀ g : Fifo, (Fetch.update_wx_glitch p g).lcdc = g.lcdc := fun g =>
    congrArg Ctl.lcdc (update_wx_glitch_ctl p g)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  all_goals
    simp (config := { decide := true }) only [Queue.«apply», Queue.apply_lcdc_kind, Queue.K_LCDC, Queue.K_SCX, Queue.K_SCX_HI, Queue.K_SCY, Queue.K_BGP, Queue.K_OBP0, Queue.K_OBP1, Queue.K_WY, Queue.K_WX, Queue.K_WX_DMG, Queue.K_WX_DMG_END, Queue.K_TSG_END, Queue.K_TSG_START, Queue.K_LCDC_DMG1, Queue.K_LCDC_DMG2, Queue.K_LCDC_CGB, Queue.K_LCDC_CGB_OBJ, Queue.K_LCDC_CGBDS1, if_true, if_false]
  all_goals first
    | exact hf
    | (rw [w]; exact hf)
    | (refine iteInduction (motive := fun g : Fifo => g.lcdc &&& 0x80 ≠ 0) (fun _ => ?_) (fun _ => ?_)
          <;> exact hf)

/-! ### The queue -/

structure Que where
  cc : UInt64
  q_n : UInt8
  q_kind : ByteArray
  q_val : ByteArray

@[reducible] def que (f : Fifo) : Que := ⟨f.cc, f.q_n, f.q_kind, f.q_val⟩

theorem stop_que (p f) : que (Mode3.stop p f) = que f := by unfold Mode3.stop; rfl

theorem set_lcdc_que (p f v) : que (Queue.set_lcdc p f v) = que f := by
  simp only [Queue.set_lcdc, Queue.lcd_on, Mode3.stop, que, apply_ite Fifo.cc, apply_ite Fifo.q_n,
    apply_ite Fifo.q_kind, apply_ite Fifo.q_val, ite_self]

theorem apply_que (p f k v) : que (Queue.«apply» p f k v) = que f := by
  have s : ∀ (g : Fifo) (x : UInt8), que g = que f → que (Queue.set_lcdc p g x) = que f :=
    fun g x h => (set_lcdc_que p g x).trans h
  have w : ∀ g : Fifo, que (Fetch.update_wx_glitch p g) = que g := fun g =>
    congrArg (fun c : Ctl => (⟨c.cc, c.q_n, c.q_kind, c.q_val⟩ : Que)) (update_wx_glitch_ctl p g)
  have other : que (Queue.apply_lcdc_kind p f k v) = que f := by
    unfold Queue.apply_lcdc_kind
    dsimp only
    refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
    · exact s _ _ rfl
    refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
    · have h := s f v rfl
      revert h
      generalize Queue.set_lcdc p f v = g
      intro h
      refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
      · exact Eq.trans (b := que g) rfl h
      · exact h
    refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
    · exact s _ _ rfl
    refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
    · exact s _ _ rfl
    refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
    · rfl
    refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
    · refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_) <;> rfl
    refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
    · exact s _ _ rfl
    · exact s _ _ rfl
  unfold Queue.«apply»
  refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
  · exact s _ _ rfl
  refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
  · rfl
  refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
  · rfl
  refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
  · rfl
  refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
  · rfl
  refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
  · rfl
  refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
  · rfl
  refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
  · rfl
  refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
  · exact (w _).trans rfl
  refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
  · rfl
  refine iteInduction (motive := fun g : Fifo => que g = que f) (fun _ => ?_) (fun _ => ?_)
  · rfl
  exact other

theorem ba_size_set (a : ByteArray) (i : Nat) (x : UInt8) : (a.set! i x).size = a.size := by
  cases a; simp [ByteArray.set!, ByteArray.size]

theorem ba_get_set (a : ByteArray) (i k : Nat) (x : UInt8) (hi : i < a.size) :
    (a.set! i x).get! k = if k = i then x else a.get! k := by
  obtain ⟨d⟩ := a
  have hi' : i < d.size := hi
  show (d.set! i x)[k]! = if k = i then x else d[k]!
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds]
  by_cases h : i = k
  · subst h; simp [hi']
  · have h' : ¬ k = i := fun e => h e.symm
    simp [h, h']

/-- One move of `pop_shift`. -/
def popStep (i : Nat) (f : Fifo) : Fifo :=
  { f with
    q_due := f.q_due.set! (i - 1) (f.q_due[i]!)
    q_kind := f.q_kind.set! (i - 1) (f.q_kind.get! i)
    q_val := f.q_val.set! (i - 1) (f.q_val.get! i) }

theorem pop_shift_spec (n : Nat) (hn : n ≤ 16) : ∀ (fuel i : Nat) (f : Fifo), 1 ≤ i → n ≤ i + fuel →
    f.q_kind.size = 16 → f.q_val.size = 16 →
    let g := Queue.pop_shift n fuel i f
    g.lcdc = f.lcdc ∧ g.q_kind.size = 16 ∧ g.q_val.size = 16 ∧
    (∀ k, g.q_kind.get! k = if i - 1 ≤ k ∧ k + 1 < n then f.q_kind.get! (k + 1) else f.q_kind.get! k) ∧
    (∀ k, g.q_val.get! k = if i - 1 ≤ k ∧ k + 1 < n then f.q_val.get! (k + 1) else f.q_val.get! k) := by
  intro fuel
  induction fuel with
  | zero =>
    intro i f hi hfu hk hv
    refine ⟨rfl, hk, hv, ?_, ?_⟩ <;> intro k <;> rw [if_neg (fun c => by omega)] <;> rfl
  | succ fuel ih =>
    intro i f hi hfu hk hv
    simp only [Queue.pop_shift]
    split
    case isFalse h =>
      refine ⟨rfl, hk, hv, ?_, ?_⟩ <;> intro k <;> rw [if_neg (fun c => by omega)] <;> rfl
    rename_i hin
    have := ih (i + 1) (popStep i f) (by omega) (by omega)
      (by show (f.q_kind.set! _ _).size = 16; rw [ba_size_set, hk])
      (by show (f.q_val.set! _ _).size = 16; rw [ba_size_set, hv])
    obtain ⟨a, b, c, d, e⟩ := this
    refine ⟨a, b, c, ?_, ?_⟩
    · intro k
      refine (d k).trans ?_
      show (if i + 1 - 1 ≤ k ∧ k + 1 < n then (f.q_kind.set! (i - 1) (f.q_kind.get! i)).get! (k + 1)
        else (f.q_kind.set! (i - 1) (f.q_kind.get! i)).get! k) = _
      rw [ba_get_set _ _ _ _ (by omega), ba_get_set _ _ _ _ (by omega)]
      by_cases h1 : i + 1 - 1 ≤ k ∧ k + 1 < n
      · rw [if_pos h1, if_neg (show ¬ k + 1 = i - 1 by omega), if_pos ⟨show i - 1 ≤ k by omega, h1.2⟩]
      · rw [if_neg h1]
        by_cases h2 : k = i - 1
        · rw [if_pos h2, if_pos ⟨show i - 1 ≤ k by omega, show k + 1 < n by omega⟩, show k + 1 = i by omega]
        · rw [if_neg h2, if_neg (fun c => h1 ⟨by have := c.1; omega, c.2⟩)]
    · intro k
      refine (e k).trans ?_
      show (if i + 1 - 1 ≤ k ∧ k + 1 < n then (f.q_val.set! (i - 1) (f.q_val.get! i)).get! (k + 1)
        else (f.q_val.set! (i - 1) (f.q_val.get! i)).get! k) = _
      rw [ba_get_set _ _ _ _ (by omega), ba_get_set _ _ _ _ (by omega)]
      by_cases h1 : i + 1 - 1 ≤ k ∧ k + 1 < n
      · rw [if_pos h1, if_neg (show ¬ k + 1 = i - 1 by omega), if_pos ⟨show i - 1 ≤ k by omega, h1.2⟩]
      · rw [if_neg h1]
        by_cases h2 : k = i - 1
        · rw [if_pos h2, if_pos ⟨show i - 1 ≤ k by omega, show k + 1 < n by omega⟩, show k + 1 = i by omega]
        · rw [if_neg h2, if_neg (fun c => h1 ⟨by have := c.1; omega, c.2⟩)]

theorem pop_front_onq (p : Ppu) (f : Fifo) (o : OnQ f) : OnQ (Queue.pop_front p f) := by
  unfold Queue.pop_front
  dsimp only
  split
  · exact o
  rename_i h0
  have hn0 : 0 < f.q_n.toNat := by
    simp only [beq_iff_eq] at h0; omega
  have hn := o.n
  obtain ⟨a, b, c, d, e⟩ := pop_shift_spec f.q_n.toNat o.n f.q_n.toNat 1 f (Nat.le_refl _) (by omega)
    o.ksize o.vsize
  have hk0 := o.keep 0 hn0
  generalize Queue.pop_shift f.q_n.toNat f.q_n.toNat 1 f = g at a b c d e
  have hm : (f.q_n.toNat - 1).toUInt8.toNat = f.q_n.toNat - 1 := by
    simp only [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    omega
  have q := apply_que p { g with q_n := (f.q_n.toNat - 1).toUInt8 } (f.q_kind.get! 0) (f.q_val.get! 0)
  have q1 := congrArg Que.q_n q
  have q2 := congrArg Que.q_kind q
  have q3 := congrArg Que.q_val q
  refine ⟨hk0 p _ ?_, ?_, ?_, ?_, ?_⟩
  · show g.lcdc &&& 0x80 ≠ 0
    rw [a]; exact o.lcd
  · rw [show (Queue.«apply» _ _ _ _).q_kind = _ from q2]; exact b
  · rw [show (Queue.«apply» _ _ _ _).q_val = _ from q3]; exact c
  · rw [show (Queue.«apply» _ _ _ _).q_n = _ from q1]
    show (f.q_n.toNat - 1).toUInt8.toNat ≤ 16
    rw [hm]; omega
  · intro i hi
    rw [show (Queue.«apply» _ _ _ _).q_n = _ from q1] at hi
    change i < (f.q_n.toNat - 1).toUInt8.toNat at hi
    rw [hm] at hi
    rw [show (Queue.«apply» _ _ _ _).q_kind = _ from q2, show (Queue.«apply» _ _ _ _).q_val = _ from q3]
    show KeepsOn (g.q_kind.get! i) (g.q_val.get! i)
    rw [d i, e i, if_pos ⟨show 1 - 1 ≤ i by omega, show i + 1 < f.q_n.toNat by omega⟩,
      if_pos ⟨show 1 - 1 ≤ i by omega, show i + 1 < f.q_n.toNat by omega⟩]
    exact o.keep (i + 1) (by omega)

theorem apply_due_loop_onq (p : Ppu) (t : UInt64) (n : Nat) : ∀ f, OnQ f →
    OnQ (Queue.apply_due_loop p t n f) := by
  induction n with
  | zero => intro f o; exact o
  | succ n ih =>
    intro f o
    simp only [Queue.apply_due_loop]
    split
    · exact ih _ (pop_front_onq p f o)
    · exact o

theorem step1_onq (p : Ppu) (step : UInt64) (f : Fifo) (v : Video) (o : OnQ f) :
    OnQ (step1 p step f v).1 := by
  unfold step1
  dsimp only
  have og : OnQ (if (f.q_n != 0) = true then Queue.apply_due p f f.cc else f) := by
    split
    · exact apply_due_loop_onq p _ _ f o
    · exact o
  generalize (if (f.q_n != 0) = true then Queue.apply_due p f f.cc else f) = g at og
  have og' : OnQ { g with cc := f.cc + step } :=
    ⟨og.lcd, og.ksize, og.vsize, og.n, og.keep⟩
  rw [if_pos (by simpa using og.lcd)]
  exact onq_ctl (dot_ctl _ _ _ _) og'

theorem onq_not_off {f : Fifo} (o : OnQ f) : ¬ Off f := by
  intro h
  unfold Off at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact o.lcd h.1

/-! ## Running `Fifo.run` in two parts -/

/-- The pipeline is a whole number of dots behind the target. -/
def Aligned (t step : UInt64) (f : Fifo) : Prop := (t.toNat - f.cc.toNat) % step.toNat = 0

/-- What it takes for two runs to compose: the pipeline idles with the LCD off, or it is on the dot
grid of the target (always so at single speed), or its LCD stays on. -/
def Good (t step : UInt64) (f : Fifo) : Prop := Off f ∨ Aligned t step f ∨ OnQ f

theorem aligned_single (t : UInt64) (f : Fifo) : Aligned t 1 f := by
  unfold Aligned
  exact Nat.mod_one _

theorem off_step (p : Ppu) (step : UInt64) (f : Fifo) (v : Video) (h : Off f) :
    step1 p step f v = ({ f with cc := f.cc + step, synced := false }, v) := by
  unfold Off at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hl, hq⟩ := h
  unfold step1
  simp only [hq, bne_self_eq_false, Bool.false_eq_true, if_false, hl]

/-- A pipeline that reached `Off` by running has stopped its position count. -/
theorem step1_synced (p : Ppu) (step : UInt64) (f : Fifo) (v : Video)
    (h : Off (step1 p step f v).1) : (step1 p step f v).1.synced = false := by
  revert h
  unfold step1
  dsimp only
  generalize (if (f.q_n != 0) = true then Queue.apply_due p f f.cc else f) = g
  by_cases hl : (g.lcdc &&& 0x80 != 0) = true
  · rw [if_pos hl]
    intro h
    have e := congrArg Ctl.lcdc (dot_ctl p { g with cc := f.cc + step } f.cc v)
    unfold Off at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [show (Line.dot p { g with cc := f.cc + step } f.cc v).1.lcdc = g.lcdc from e] at h
    simp [h.1] at hl
  · rw [if_neg hl]
    intro _; rfl

theorem upto_synced (p : Ppu) {t step : UInt64} (h : StepOk t step) (f : Fifo) (v : Video)
    (hf : Fits step f) (hs : Off f → f.synced = false) :
    Off (upto p t step f v).1 → (upto p t step f v).1.synced = false := by
  have key : ∀ (n : Nat) (g : Fifo) (w : Video), (Off g → g.synced = false) →
      Off (go p t step n g w).1 → (go p t step n g w).1.synced = false := by
    intro n
    induction n with
    | zero => intro g w hg; exact hg
    | succ n ih =>
      intro g w hg
      simp only [go]
      split
      · exact ih _ _ (step1_synced _ _ _ _)
      · exact hg
  exact key _ f v hs

theorem upto_good (p : Ppu) {t t2 step : UInt64} (h : StepOk t step) (h12 : t.toNat ≤ t2.toNat)
    (f : Fifo) (v : Video) (hf : Fits step f) (hg : Aligned t2 step f ∨ OnQ f) :
    Aligned t2 step (upto p t step f v).1 ∨ OnQ (upto p t step f v).1 := by
  have key : ∀ (n : Nat) (g : Fifo) (w : Video), Fits step g → Aligned t2 step g ∨ OnQ g →
      Aligned t2 step (go p t step n g w).1 ∨ OnQ (go p t step n g w).1 := by
    intro n
    induction n with
    | zero => intro g w _ hg; exact hg
    | succ n ih =>
      intro g w hf hg
      simp only [go]
      split
      case isFalse => exact hg
      rename_i hle
      refine ih _ _ (step1_fits hf hle h.room) ?_
      rcases hg with a | o
      · left
        unfold Aligned at a ⊢
        rw [step1_cc, cc_add hf]
        have := (le_iff hf).mp hle
        have e : t2.toNat - g.cc.toNat = (t2.toNat - (g.cc.toNat + step.toNat)) + step.toNat := by
          omega
        rw [e, Nat.add_mod_right] at a
        exact a
      · exact Or.inr (step1_onq _ _ _ _ o)
  exact key _ f v hf hg

/-- With the LCD off and nothing queued, on the grid, the loop is the early exit. -/
theorem upto_off (p : Ppu) {t step : UInt64} (h : StepOk t step) (f : Fifo) (v : Video)
    (hf : Fits step f) (ho : Off f) (hs : f.synced = false) (ha : Aligned t step f) :
    upto p t step f v = ({ f with cc := if f.cc < t then t else f.cc, synced := false }, v) := by
  have key : ∀ (n : Nat) (g : Fifo), Fits step g → Off g → g.synced = false → Aligned t step g →
      Enough t step n g →
      go p t step n g v = ({ g with cc := if g.cc < t then t else g.cc, synced := false }, v) := by
    intro n
    induction n with
    | zero =>
      intro g hg _ hs ha hn
      unfold Aligned at ha
      unfold Enough at hn
      rw [Nat.zero_add, Nat.one_mul] at hn
      rw [Nat.mod_eq_of_lt hn] at ha
      rw [if_neg (by rw [UInt64.lt_iff_toNat_lt]; omega), ← hs]
      rfl
    | succ n ih =>
      intro g hg ho hs ha hn
      simp only [go]
      split
      · rename_i hle
        have hle' := (le_iff hg).mp hle
        have hpos := h.pos
        have hcc : (g.cc + step).toNat = g.cc.toNat + step.toNat := cc_add hg
        rw [off_step p step g v ho]
        have hg' : Fits step { g with cc := g.cc + step, synced := false } := by
          unfold Fits
          show (g.cc + step).toNat + _ < _
          have := h.room
          omega
        rw [ih _ hg' ho rfl (by
          unfold Aligned at ha ⊢
          show (t.toNat - (g.cc + step).toNat) % _ = 0
          rw [hcc]
          have e : t.toNat - g.cc.toNat = (t.toNat - (g.cc.toNat + step.toNat)) + step.toNat := by
            omega
          rw [e, Nat.add_mod_right] at ha
          exact ha) (by
          unfold Enough at hn ⊢
          show t.toNat - (g.cc + step).toNat < _
          rw [hcc]
          rw [Nat.add_mul (n + 1), Nat.one_mul] at hn
          generalize (n + 1) * step.toNat = A at hn ⊢
          omega)]
        have hlt : g.cc < t := by rw [UInt64.lt_iff_toNat_lt]; omega
        rw [if_pos hlt]
        have : (if g.cc + step < t then t else g.cc + step) = t := by
          split
          · rfl
          · rename_i c
            rw [UInt64.lt_iff_toNat_lt, hcc] at c
            apply UInt64.toNat_inj.mp
            omega
        show ({ g with cc := if g.cc + step < t then t else g.cc + step, synced := false }, v) = _
        rw [this]
      · rename_i hle
        rw [le_iff hg] at hle
        unfold Aligned at ha
        rw [Nat.mod_eq_of_lt (by have := h.pos; omega)] at ha
        rw [if_neg (by rw [UInt64.lt_iff_toNat_lt]; omega), ← hs]
  exact key _ f hf ho hs ha (fuelFor_ok h f)

/-- Running to `t1` and then to `t2 ≥ t1` is running to `t2`, and the conditions for doing so again
carry over. -/
theorem runTo_runTo (p : Ppu) {t1 t2 step : UInt64} (h1 : StepOk t1 step) (h2 : StepOk t2 step)
    (h12 : t1.toNat ≤ t2.toNat) (f : Fifo) (v : Video) (hf : Fits step f) (hg : Good t2 step f) :
    runTo p t2 step (runTo p t1 step f v).1 (runTo p t1 step f v).2 = runTo p t2 step f v ∧
    Fits step (runTo p t1 step f v).1 ∧ Good t2 step (runTo p t1 step f v).1 := by
  by_cases ho : Off f
  · have ho' : ((f.lcdc &&& 0x80) == 0 && f.q_n == 0) = true := ho
    have e1 : runTo p t1 step f v
        = ({ f with cc := if f.cc < t1 then t1 else f.cc, synced := false }, v) := by
      unfold runTo; rw [if_pos ho']
    rw [e1]
    refine ⟨?_, ?_, Or.inl ho⟩
    · unfold runTo
      dsimp only
      rw [if_pos ho', if_pos ho']
      have : (if (if f.cc < t1 then t1 else f.cc) < t2 then t2 else if f.cc < t1 then t1 else f.cc)
          = (if f.cc < t2 then t2 else f.cc) := by
        apply UInt64.toNat_inj.mp
        simp only [apply_ite UInt64.toNat, UInt64.lt_iff_toNat_lt]
        repeat' split
        all_goals omega
      rw [this]
    · unfold Fits
      show (if f.cc < t1 then t1 else f.cc).toNat + _ < _
      split
      · exact h1.room
      · exact hf
  · have ho' : ¬ ((f.lcdc &&& 0x80) == 0 && f.q_n == 0) = true := ho
    have e1 : runTo p t1 step f v = upto p t1 step f v := by unfold runTo; rw [if_neg ho']
    have e2 : runTo p t2 step f v = upto p t2 step f v := by unfold runTo; rw [if_neg ho']
    have hg' : Aligned t2 step f ∨ OnQ f := by
      rcases hg with a | b
      · exact absurd a ho
      · exact b
    have c := upto_upto p h1 h2 h12 f v hf
    have g1 := upto_good p h1 h12 f v hf hg'
    have s1 := upto_synced p h1 f v hf (fun x => absurd x ho)
    rw [e1, e2]
    refine ⟨?_, c.2, Or.inr g1⟩
    generalize upto p t1 step f v = r at c g1 s1
    by_cases hr : Off r.1
    rotate_left
    · have hr' : ¬ ((r.1.lcdc &&& 0x80) == 0 && r.1.q_n == 0) = true := hr
      unfold runTo
      rw [if_neg hr']
      exact c.1
    · have hr' : ((r.1.lcdc &&& 0x80) == 0 && r.1.q_n == 0) = true := hr
      have a : Aligned t2 step r.1 := by
        rcases g1 with a | o
        · exact a
        · exact absurd hr (onq_not_off o)
      rw [← c.1, upto_off p h2 r.1 r.2 c.2 hr (s1 hr) a]
      unfold runTo
      rw [if_pos hr']

/-! ## The pipeline sees the chip only through `SameRead` -/

theorem step1_same {p q : Ppu} (h : SameRead p q) (step f v) : step1 q step f v = step1 p step f v := by
  unfold step1
  rw [due_same h, dot_same h]

theorem runTo_same {p q : Ppu} (h : SameRead p q) (t step f v) :
    runTo q t step f v = runTo p t step f v := by
  have g : ∀ (n : Nat) (f : Fifo) (v : Video), go q t step n f v = go p t step n f v := by
    intro n
    induction n with
    | zero => intros; rfl
    | succ n ih => intro f v; simp only [go, step1_same h, ih]
  unfold runTo upto
  rw [g]

/-! ## `catch_up n` is `n` dots, for the picture -/

/-- `n` calls of `Ppu::dot`. -/
def dots : Nat → Ppu → Video → Ppu × Video
  | 0, p, v => (p, v)
  | n + 1, p, v => let r := Ppu.Ppu.dot p v; dots n r.1 r.2

/-- The clock step of a dot. -/
def stepOf (p : Ppu) : UInt64 := if p.ds then 2 else 1

theorem stepOf_toNat (p : Ppu) : (stepOf p).toNat = if p.ds then 2 else 1 := by
  unfold stepOf; cases p.ds <;> rfl

theorem stepOf_pos (p : Ppu) : 0 < (stepOf p).toNat := by rw [stepOf_toNat]; split <;> omega

/-- The LCD is on, no event falls inside the `n` dots, and no pixel of the timing core is pending. -/
structure Quiet (p : Ppu) (n : Nat) : Prop where
  lcd : p.lcdc &&& 0x80 ≠ 0
  ev : p.cc.toNat + n * (stepOf p).toNat < p.ev_next.toNat
  r717 : p.r717_pixels = false
  pend : p.pend_n = 0

/-- The clock the pipeline runs to after `k` dots. -/
def target (p : Ppu) (k : Nat) : UInt64 := satSub (p.cc + k.toUInt64 * stepOf p) LAG

theorem clock_toNat (p : Ppu) (k : Nat) (h : p.cc.toNat + k * (stepOf p).toNat < 2 ^ 64) :
    (p.cc + k.toUInt64 * stepOf p).toNat = p.cc.toNat + k * (stepOf p).toNat := by
  have hk : k < 2 ^ 64 := by
    have : k * 1 ≤ k * (stepOf p).toNat := Nat.mul_le_mul_left _ (stepOf_pos p)
    omega
  rw [UInt64.toNat_add, UInt64.toNat_mul]
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show k * (stepOf p).toNat < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt h]

theorem target_toNat (p : Ppu) (k : Nat) (h : p.cc.toNat + k * (stepOf p).toNat < 2 ^ 64) :
    (target p k).toNat = p.cc.toNat + k * (stepOf p).toNat - 4 := by
  have c := clock_toNat p k h
  have h4 : LAG.toNat = 4 := rfl
  unfold target satSub
  split
  · rename_i g
    rw [UInt64.toNat_sub_of_le _ _ g, c, h4]
  · rename_i g
    rw [ge_iff_le, UInt64.le_iff_toNat_le, h4, c] at g
    show (0 : Nat) = _
    omega

theorem target_ok (p : Ppu) (k : Nat) (h : p.cc.toNat + k * (stepOf p).toNat < 2 ^ 64 - 1) :
    StepOk (target p k) (stepOf p) := by
  refine ⟨stepOf_pos p, ?_⟩
  rw [target_toNat p k (by omega)]
  have : (stepOf p).toNat ≤ 2 := by rw [stepOf_toNat]; split <;> omega
  omega

/-- One quiet dot: the timing core only runs the renderer. -/
theorem dot_core_quiet (p : Ppu) (v : Video) (q : Quiet p 1) :
    ∃ c : Core, Ppu.Ppu.dot_core p.toCore v = (c, v) ∧ c.lcdView =
      ({ p.toCore with hblank_edge := false, vblank_edge := false, cc := p.cc + stepOf p } : Core).lcdView ∧
      c.pend_n = 0 := by
  have hb : p.cc.toNat + (stepOf p).toNat < p.ev_next.toNat := by
    have := q.ev; rwa [Nat.one_mul] at this
  have hlt : p.cc + stepOf p < p.ev_next := by
    have := p.ev_next.toNat_lt
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)]
    exact hb
  unfold stepOf at hlt
  have hl : (p.lcdc &&& 0x80 == 0) = false := by
    have := q.lcd; simpa using this
  let c0 : Core := { p.toCore with hblank_edge := false, vblank_edge := false, cc := p.cc + stepOf p }
  have hr : c0.r717_pixels = false := q.r717
  have hp : (Render.update c0 c0.cc).pend_n = 0 := by
    rw [(Render.update_pend c0 c0.cc hr).1]; exact q.pend
  refine ⟨Render.update c0 c0.cc, ?_, Render.update_lcdView _ _, hp⟩
  have e : Ppu.Ppu.dot_core p.toCore v = Ppu.Ppu.flush (Render.update c0 c0.cc) v := by
    unfold Ppu.Ppu.dot_core
    dsimp only
    rw [if_neg (by simp [hl]), if_pos hlt]
    rfl
  rw [e]
  generalize Render.update c0 c0.cc = c at hp ⊢
  have f0 : Ppu.Ppu.flush_go 256 0 c v = (c, v) := by
    rw [show (256 : Nat) = 255 + 1 from rfl, Ppu.Ppu.flush_go]
    rw [if_neg (by rw [hp]; simp)]
  unfold Ppu.Ppu.flush
  rw [f0]
  show (({ c with pend_n := 0 } : Core), v) = (c, v)
  rw [← hp]

/-- What a quiet dot leaves: everything the pipeline reads, and the conditions for the next dot. -/
theorem dot_quiet (p : Ppu) (v : Video) (q : Quiet p 1) :
    ∃ p1 : Ppu, SameRead p p1 ∧ p1.cc = p.cc + stepOf p ∧ p1.lcdc = p.lcdc ∧
      p1.ev_next = p.ev_next ∧ p1.r717_pixels = p.r717_pixels ∧ p1.pend_n = 0 ∧
      p1.render = p.render ∧ p1.fifo = p.fifo ∧
      Ppu.Ppu.dot p v = if p.render then
        ({ p1 with fifo := (Fifo.run p1 p.fifo v).1 }, (Fifo.run p1 p.fifo v).2) else (p1, v) := by
  obtain ⟨c, e, lv, hp⟩ := dot_core_quiet p v q
  refine ⟨{ p with toCore := c }, ?_, congrArg LcdView.cc lv, congrArg LcdView.lcdc lv,
    congrArg LcdView.ev_next lv, congrArg LcdView.r717_pixels lv, hp, rfl, rfl, ?_⟩
  · exact ⟨congrArg LcdView.cgb lv, congrArg LcdView.cgb_dmg lv, congrArg LcdView.ds lv,
      congrArg LcdView.cpu_halted lv, congrArg LcdView.oam_dma lv, congrArg LcdView.oam lv,
      congrArg LcdView.vram lv, congrArg LcdView.bg_pal lv, congrArg LcdView.obj_pal lv,
      congrArg LcdView.dmg_colors lv, congrArg LcdView.io_opri lv,
      position_congr (congrArg LcdView.ds lv) (congrArg LcdView.cgb lv) (congrArg LcdView.ly lv)
        (congrArg LcdView.ly_time lv)⟩
  · unfold Ppu.Ppu.dot
    rw [e]

/-- What `n` quiet dots need of the pipeline when rendering is on. -/
def PipeOk (p : Ppu) (n : Nat) : Prop :=
  p.render = true → Fits (stepOf p) p.fifo ∧ Good (target p n) (stepOf p) p.fifo

theorem dots_pipe (n : Nat) : ∀ (p : Ppu) (v : Video), Quiet p (n + 1) → PipeOk p (n + 1) →
    (dots (n + 1) p v).1.fifo = (if p.render then
      (runTo p (target p (n + 1)) (stepOf p) p.fifo v).1 else p.fifo) ∧
    (dots (n + 1) p v).2 = (if p.render then
      (runTo p (target p (n + 1)) (stepOf p) p.fifo v).2 else v) := by
  induction n with
  | zero =>
    intro p v q ok
    obtain ⟨p1, sr, hcc, _, _, _, _, hr, hff, e⟩ := dot_quiet p v q
    have hev := q.ev
    have hmax := p.ev_next.toNat_lt
    have s1 : stepOf p1 = stepOf p := by unfold stepOf; rw [sr.ds]
    have t1 : satSub p1.cc LAG = target p 1 := by
      unfold target; rw [hcc, show (1 : Nat).toUInt64 = 1 from rfl, u64_one_mul]
    simp only [dots, e]
    cases hrr : p.render
    · simp only [Bool.false_eq_true, if_false]; exact ⟨hff, trivial⟩
    · simp only [if_true]
      have ok1 := target_ok p 1 (by omega)
      have run1 : Fifo.run p1 p.fifo v = runTo p (target p 1) (stepOf p) p.fifo v := by
        rw [run_eq_runTo p1 p.fifo v (hr.trans hrr)]
        · show runTo p1 (satSub p1.cc LAG) (stepOf p1) _ _ = _
          rw [t1, s1, runTo_same sr]
        · show StepOk (satSub p1.cc LAG) (stepOf p1)
          rw [t1, s1]; exact ok1
        · show Fits (stepOf p1) _
          rw [s1]; exact (ok hrr).1
      rw [run1]
      exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro p v q ok
    have hev := q.ev
    have hmax := p.ev_next.toNat_lt
    have hsp := stepOf_pos p
    have hm : (n + 1 + 1) * (stepOf p).toNat = (n + 1) * (stepOf p).toNat + (stepOf p).toNat := by
      rw [Nat.add_mul (n + 1), Nat.one_mul]
    have q1 : Quiet p 1 := ⟨q.lcd, by
      rw [Nat.one_mul]; rw [hm] at hev
      generalize (n + 1) * (stepOf p).toNat = A at hev
      omega, q.r717, q.pend⟩
    obtain ⟨p1, sr, hcc, hlcd, hevn, h717, hpend, hr, hff, e⟩ := dot_quiet p v q1
    have s1 : stepOf p1 = stepOf p := by unfold stepOf; rw [sr.ds]
    have hcc1 : p1.cc.toNat = p.cc.toNat + (stepOf p).toNat := by
      rw [hcc, UInt64.toNat_add, Nat.mod_eq_of_lt]
      have := q1.ev; rw [Nat.one_mul] at this; omega
    have tk : target p1 (n + 1) = target p (n + 1 + 1) := by
      unfold target
      rw [s1, hcc]
      have : (n + 1 + 1).toUInt64 = (n + 1).toUInt64 + 1 := by simp
      rw [this, UInt64.add_mul, u64_one_mul, UInt64.add_assoc,
        UInt64.add_comm (stepOf p)]
    have qn : ∀ x : Ppu, x.toCore = p1.toCore → Quiet x (n + 1) := by
      intro x hx
      have a : x.lcdc = p1.lcdc := congrArg Core.lcdc hx
      have b : x.cc = p1.cc := congrArg Core.cc hx
      have c : x.ds = p1.ds := congrArg Core.ds hx
      have d : x.ev_next = p1.ev_next := congrArg Core.ev_next hx
      have f : x.r717_pixels = p1.r717_pixels := congrArg Core.r717_pixels hx
      have g : x.pend_n = p1.pend_n := congrArg Core.pend_n hx
      have sx : stepOf x = stepOf p := by rw [← s1]; unfold stepOf; rw [c]
      refine ⟨by rw [a, hlcd]; exact q.lcd, ?_, by rw [f, h717]; exact q.r717, by rw [g]; exact hpend⟩
      rw [sx, b, d, hevn, hcc1]
      rw [hm] at hev
      omega
    show (dots (n + 1) (Ppu.Ppu.dot p v).1 (Ppu.Ppu.dot p v).2).1.fifo = _ ∧
      (dots (n + 1) (Ppu.Ppu.dot p v).1 (Ppu.Ppu.dot p v).2).2 = _
    rw [e]
    cases hrr : p.render
    · simp only [Bool.false_eq_true, if_false]
      have := ih p1 v (qn p1 rfl) (fun h => by rw [hr, hrr] at h; exact absurd h (by decide))
      rw [hr, hrr] at this
      simp only [Bool.false_eq_true, if_false] at this
      exact ⟨this.1.trans hff, this.2⟩
    · simp only [if_true]
      have ok1 := target_ok p 1 (by have := q1.ev; omega)
      have ok2 := target_ok p (n + 1 + 1) (by omega)
      have h12 : (target p 1).toNat ≤ (target p (n + 1 + 1)).toNat := by
        have := q1.ev
        rw [target_toNat p 1 (by omega), target_toNat p (n + 1 + 1) (by omega), Nat.one_mul, hm]
        omega
      have t1 : satSub p1.cc LAG = target p 1 := by
        unfold target; rw [hcc, show (1 : Nat).toUInt64 = 1 from rfl, u64_one_mul]
      have run1 : Fifo.run p1 p.fifo v = runTo p (target p 1) (stepOf p) p.fifo v := by
        rw [run_eq_runTo p1 p.fifo v (hr.trans hrr)]
        · show runTo p1 (satSub p1.cc LAG) (stepOf p1) _ _ = _
          rw [t1, s1, runTo_same sr]
        · show StepOk (satSub p1.cc LAG) (stepOf p1)
          rw [t1, s1]; exact ok1
        · show Fits (stepOf p1) _
          rw [s1]; exact (ok hrr).1
      rw [run1]
      have comp := runTo_runTo p ok1 ok2 h12 p.fifo v (ok hrr).1 (ok hrr).2
      generalize runTo p (target p 1) (stepOf p) p.fifo v = r at comp ⊢
      have := ih { p1 with fifo := r.1 } r.2 (qn _ rfl) (fun _ => by
        show Fits (stepOf p1) r.1 ∧ Good (target p1 (n + 1)) (stepOf p1) r.1
        rw [s1, tk]; exact comp.2)
      have hr2 : ({ p1 with fifo := r.1 } : Ppu).render = true := hr.trans hrr
      rw [if_pos hr2, if_pos hr2] at this
      have same : runTo { p1 with fifo := r.1 } (target { p1 with fifo := r.1 } (n + 1))
          (stepOf { p1 with fifo := r.1 }) r.1 r.2 = runTo p (target p (n + 1 + 1)) (stepOf p) r.1 r.2 := by
        show runTo { p1 with fifo := r.1 } (target p1 (n + 1)) (stepOf p1) r.1 r.2 = _
        rw [tk, s1]
        exact runTo_same (p := p) (q := { p1 with fifo := r.1 })
          ⟨sr.cgb, sr.cgb_dmg, sr.ds, sr.cpu_halted, sr.oam_dma, sr.oam, sr.vram, sr.bg_pal,
            sr.obj_pal, sr.dmg_colors, sr.io_opri, sr.pos⟩ _ _ _ _
      rw [show ({ p1 with fifo := r.1 } : Ppu).fifo = r.1 from rfl, same, comp.1] at this
      exact this

/-- The picture part of "`catch_up n` is `n` dots": with the LCD on and no event inside the `n` dots,
the pixel pipeline and the picture after `catch_up n` are those after `n` dots. -/
theorem catch_up_pipe (p : Ppu) (n : Nat) (v : Video) (q : Quiet p n) (ok : PipeOk p n) :
    (Ppu.Ppu.catch_up p n.toUInt64 v).1.fifo = (dots n p v).1.fifo ∧
    (Ppu.Ppu.catch_up p n.toUInt64 v).2 = (dots n p v).2 := by
  have hmax := p.ev_next.toNat_lt
  have hev := q.ev
  have hsp := stepOf_pos p
  have hn : n < 2 ^ 64 := by
    have : n * 1 ≤ n * (stepOf p).toNat := Nat.mul_le_mul_left _ hsp
    omega
  cases n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k =>
    have h0 : ((k + 1).toUInt64 == 0) = false := by
      cases h : (k + 1).toUInt64 == 0
      · rfl
      · have h2 := congrArg UInt64.toNat (beq_iff_eq.mp h)
        simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn] at h2
        cases h2
    have hsk : stepOf p * ((k + 1).toUInt64 - 1) = k.toUInt64 * stepOf p := by
      have : (k + 1).toUInt64 - 1 = k.toUInt64 := by simp
      rw [this, UInt64.mul_comm]
    have hm : (k + 1) * (stepOf p).toNat = k * (stepOf p).toNat + (stepOf p).toNat := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hm] at hev
    let p' : Ppu := { p with toCore := { p.toCore with cc := p.cc + k.toUInt64 * stepOf p } }
    have ec : Ppu.Ppu.catch_up p (k + 1).toUInt64 v = Ppu.Ppu.dot p' v := by
      unfold Ppu.Ppu.catch_up
      rw [if_neg (by rw [h0]; decide)]
      dsimp only
      rw [if_neg (by simpa using q.lcd)]
      show Ppu.Ppu.dot { p with toCore := { p.toCore with cc := p.cc + stepOf p * ((k + 1).toUInt64 - 1) } } v = _
      rw [hsk]
    have hcc : p'.cc.toNat = p.cc.toNat + k * (stepOf p).toNat :=
      clock_toNat p k (by omega)
    have sp : stepOf p' = stepOf p := rfl
    have q' : Quiet p' 1 := ⟨q.lcd, by
      rw [sp, hcc, Nat.one_mul]
      show _ < p.ev_next.toNat
      omega, q.r717, q.pend⟩
    have tk : target p' 1 = target p (k + 1) := by
      unfold target
      rw [sp]
      show satSub (p.cc + k.toUInt64 * stepOf p + (1 : Nat).toUInt64 * stepOf p) LAG = _
      have : (k + 1).toUInt64 = k.toUInt64 + 1 := by simp
      rw [this, UInt64.add_mul, UInt64.add_assoc, show (1 : Nat).toUInt64 = 1 from rfl]
    have ok' : PipeOk p' 1 := by
      intro h
      show Fits (stepOf p) p.fifo ∧ Good (target p' 1) (stepOf p) p.fifo
      rw [tk]; exact ok h
    have a := dots_pipe 0 p' v q' ok'
    have b := dots_pipe k p v q ok
    have d1 : dots 1 p' v = Ppu.Ppu.dot p' v := rfl
    have same : runTo p' (target p' (0 + 1)) (stepOf p') p'.fifo v
        = runTo p (target p (k + 1)) (stepOf p) p.fifo v := by
      show runTo p' (target p' 1) (stepOf p) p.fifo v = _
      rw [tk]
      exact runTo_same (p := p) (q := p')
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ _ _ _ _
    rw [same, show (0 + 1 : Nat) = 1 from rfl, d1] at a
    rw [ec, a.1, a.2, b.1, b.2]
    exact ⟨rfl, rfl⟩

/-- At single speed the pipeline is always on the dot grid: only its clock must not wrap. -/
theorem catch_up_pipe_single (p : Ppu) (n : Nat) (v : Video) (q : Quiet p n) (hds : p.ds = false)
    (hf : p.fifo.cc.toNat + 1 < 2 ^ 64) :
    (Ppu.Ppu.catch_up p n.toUInt64 v).1.fifo = (dots n p v).1.fifo ∧
    (Ppu.Ppu.catch_up p n.toUInt64 v).2 = (dots n p v).2 := by
  have e : stepOf p = 1 := by unfold stepOf; rw [hds]; rfl
  refine catch_up_pipe p n v q (fun _ => ⟨?_, Or.inr (Or.inl ?_)⟩)
  · unfold Fits; rw [e]; exact hf
  · rw [e]; exact aligned_single _ _

/-! ## Events inside the dots: the quick engine's law

`Quick/Behind.lean`'s `dots_to_event` bounds `n` by the timed events `ev[0..8]` only: the LY
counter's increments (`ev_ly`) may fall anywhere in the `n` dots, and a timed event may fall on the
last one. The pipeline reads of the LY counter only the position it gives, which an increment does
not change (`position_ly_event`). -/

/-- The line and the clocks to the next increment, at `t`, of an LY counter. -/
def lyAt (lt ly0 T t : UInt64) : UInt64 × UInt64 :=
  (if t < T then
      let d := T - t
      if d > lt then
        let k := (d - 1) / lt
        (ly0 + 154 * (1 + k / 154) - k) % 154
      else ly0
    else
      let k := (t - T) / lt + 1
      (ly0 + k) % 154,
   if t < T then
      let d := T - t
      if d > lt then
        let k := (d - 1) / lt
        d - k * lt
      else d
    else
      let k := (t - T) / lt + 1
      T + k * lt - t)

/-- The rest of `Line.position`. -/
def posOf (ds cgb : Bool) (r : UInt64 × UInt64) : UInt8 × UInt16 :=
  let back : UInt64 := if ds then (r.2 - 1) >>> 1 else r.2 - 1
  let lc := satSub 455 back
  let off : UInt32 := if cgb then LINE_OFFSET_CGB else LINE_OFFSET
  let dot0 := lc + off.toUInt64
  let ly2 : UInt64 := if dot0 ≥ 456 then (r.1 + 1) % 154 else r.1
  let dot : UInt64 := if dot0 ≥ 456 then dot0 - 456 else dot0
  (ly2.toUInt8, dot.toUInt16)

theorem position_eq (p : Ppu) (t : UInt64) :
    Line.position p t =
      posOf p.ds p.cgb (lyAt (if p.ds then 912 else 456) p.ly.toUInt64 p.ly_time t) := rfl

/-- An LY increment with its time moved on by a line gives the same line and clocks at any `t`. -/
theorem lyAt_event (lt ly0 ly1 T t : UInt64) (hlt : lt = 456 ∨ lt = 912) (h0 : ly0.toNat < 154)
    (h1 : ly1.toNat = (ly0.toNat + 1) % 154) (hT : T.toNat + lt.toNat < 2 ^ 64) :
    lyAt lt ly1 (T + lt) t = lyAt lt ly0 T t := by
  have hL : lt.toNat = 456 ∨ lt.toNat = 912 := by
    rcases hlt with h | h <;> subst h
    · exact Or.inl rfl
    · exact Or.inr rfl
  have htt := t.toNat_lt
  have hT' : (T + lt).toNat = T.toNat + lt.toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt hT
  have c154 : (154 : UInt64).toNat = 154 := rfl
  have c1 : (1 : UInt64).toNat = 1 := rfl
  have sub : ∀ a b : UInt64, b.toNat ≤ a.toNat → (a - b).toNat = a.toNat - b.toNat := by
    intro a b h
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)
  have add : ∀ a b : UInt64, a.toNat + b.toNat < 2 ^ 64 → (a + b).toNat = a.toNat + b.toNat := by
    intro a b h; rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt h
  have mul : ∀ a b : UInt64, a.toNat * b.toNat < 2 ^ 64 → (a * b).toNat = a.toNat * b.toNat := by
    intro a b h; rw [UInt64.toNat_mul]; exact Nat.mod_eq_of_lt h
  by_cases hb : t < T
  · have hb' : t.toNat < T.toNat := UInt64.lt_iff_toNat_lt.mp hb
    have hb2 : t < T + lt := by rw [UInt64.lt_iff_toNat_lt, hT']; omega
    have hd : (T - t).toNat = T.toNat - t.toNat := sub _ _ (by omega)
    have hd' : (T + lt - t).toNat = T.toNat + lt.toNat - t.toNat := by
      rw [sub _ _ (by omega), hT']
    have hgt : T + lt - t > lt := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hd']; omega
    have hk' : ((T + lt - t - 1) / lt).toNat = (T.toNat + lt.toNat - t.toNat - 1) / lt.toNat := by
      rw [UInt64.toNat_div, sub _ _ (by rw [c1, hd']; omega), hd', c1]
    -- the line, for a count of `j` lines back
    have line : ∀ (ly k : UInt64), ly.toNat < 154 → k.toNat < 2 ^ 56 →
        ((ly + 154 * (1 + k / 154) - k) % 154).toNat
          = (ly.toNat + 154 * (1 + k.toNat / 154) - k.toNat) % 154 := by
      intro ly k hly hk
      have q : (k / 154).toNat = k.toNat / 154 := by rw [UInt64.toNat_div, c154]
      have a : (1 + k / 154).toNat = 1 + k.toNat / 154 := by
        rw [add _ _ (by rw [c1, q]; omega), c1, q]
      have m : (154 * (1 + k / 154)).toNat = 154 * (1 + k.toNat / 154) := by
        rw [mul _ _ (by rw [c154, a]; omega), c154, a]
      have n : (ly + 154 * (1 + k / 154)).toNat = ly.toNat + 154 * (1 + k.toNat / 154) := by
        rw [add _ _ (by rw [m]; omega), m]
      rw [UInt64.toNat_mod, sub _ _ (by rw [n]; omega), n, c154]
    unfold lyAt
    simp only [if_pos hb, if_pos hb2, if_pos hgt]
    by_cases hf : T - t > lt
    · have hf' : lt.toNat < T.toNat - t.toNat := by
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hd] at hf; exact hf
      have hk : ((T - t - 1) / lt).toNat = (T.toNat - t.toNat - 1) / lt.toNat := by
        rw [UInt64.toNat_div, sub _ _ (by rw [c1, hd]; omega), hd, c1]
      have hkk : ((T + lt - t - 1) / lt).toNat = ((T - t - 1) / lt).toNat + 1 := by
        rw [hk', hk]; rcases hL with h | h <;> rw [h] <;> omega
      have hks : ((T - t - 1) / lt).toNat < 2 ^ 56 - 1 := by
        rw [hk]; have := T.toNat_lt; rcases hL with h | h <;> rw [h] <;> omega
      have hkm : ((T - t - 1) / lt).toNat * lt.toNat ≤ T.toNat - t.toNat - 1 := by
        rw [hk]; exact Nat.div_mul_le_self _ _
      simp only [if_pos hf]
      refine Prod.ext ?_ ?_
      · apply UInt64.toNat_inj.mp
        show ((ly1 + 154 * (1 + (T + lt - t - 1) / lt / 154) - (T + lt - t - 1) / lt) % 154).toNat
          = ((ly0 + 154 * (1 + (T - t - 1) / lt / 154) - (T - t - 1) / lt) % 154).toNat
        rw [line ly1 _ (by omega) (by rw [hkk]; omega), line ly0 _ h0 (by omega), hkk, h1]
        omega
      · apply UInt64.toNat_inj.mp
        show (T + lt - t - (T + lt - t - 1) / lt * lt).toNat = (T - t - (T - t - 1) / lt * lt).toNat
        have e : ((T + lt - t - 1) / lt).toNat * lt.toNat
            = ((T - t - 1) / lt).toNat * lt.toNat + lt.toNat := by
          rw [hkk, Nat.add_mul, Nat.one_mul]
        have m1 : ((T + lt - t - 1) / lt * lt).toNat
            = ((T - t - 1) / lt).toNat * lt.toNat + lt.toNat := by
          rw [mul _ _ (by rw [e]; have := T.toNat_lt; omega), e]
        have m2 : ((T - t - 1) / lt * lt).toNat = ((T - t - 1) / lt).toNat * lt.toNat :=
          mul _ _ (by have := T.toNat_lt; omega)
        rw [sub (T + lt - t) ((T + lt - t - 1) / lt * lt) (by rw [m1, hd']; omega),
          sub (T - t) ((T - t - 1) / lt * lt) (by rw [m2, hd]; omega), m1, m2, hd', hd]
        omega
    · have hf' : T.toNat - t.toNat ≤ lt.toNat := by
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hd] at hf; omega
      have hkk : ((T + lt - t - 1) / lt).toNat = 1 := by
        rw [hk']; rcases hL with h | h <;> rw [h] at hf' ⊢ <;> omega
      have hk1 : (T + lt - t - 1) / lt = 1 := UInt64.toNat_inj.mp (by rw [hkk]; rfl)
      simp only [if_neg hf, hk1]
      refine Prod.ext ?_ ?_
      · apply UInt64.toNat_inj.mp
        show ((ly1 + 154 * (1 + 1 / 154) - 1) % 154).toNat = ly0.toNat
        rw [line ly1 1 (by omega) (by rw [c1]; omega), c1, h1]
        omega
      · show T + lt - t - 1 * lt = T - t
        apply UInt64.toNat_inj.mp
        rw [u64_one_mul, sub _ _ (by rw [hd']; omega), hd', hd]
        omega
  · have hb' : T.toNat ≤ t.toNat := by
      rw [UInt64.lt_iff_toNat_lt] at hb; omega
    have hf : (t - T).toNat = t.toNat - T.toNat := sub _ _ hb'
    have hk : ((t - T) / lt + 1).toNat = (t.toNat - T.toNat) / lt.toNat + 1 := by
      have q : ((t - T) / lt).toNat = (t.toNat - T.toNat) / lt.toNat := by rw [UInt64.toNat_div, hf]
      rw [add _ _ (by rw [q, c1]; rcases hL with h | h <;> rw [h] <;> omega), q, c1]
    have hline : ∀ (ly k : UInt64), ly.toNat < 154 → k.toNat < 2 ^ 56 →
        ((ly + k) % 154).toNat = (ly.toNat + k.toNat) % 154 := by
      intro ly k hly hk
      rw [UInt64.toNat_mod, add _ _ (by omega), c154]
    have hks : (t.toNat - T.toNat) / lt.toNat + 1 < 2 ^ 56 := by
      rcases hL with h | h <;> rw [h] <;> omega
    unfold lyAt
    simp only [if_neg hb]
    by_cases hc : t < T + lt
    · have hc' : t.toNat < T.toNat + lt.toNat := by
        rw [UInt64.lt_iff_toNat_lt, hT'] at hc; exact hc
      have hd' : (T + lt - t).toNat = T.toNat + lt.toNat - t.toNat := by
        rw [sub _ _ (by omega), hT']
      have hngt : ¬ T + lt - t > lt := by
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, hd']; omega
      have hz : (t - T) / lt = 0 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_div, hf]
        exact Nat.div_eq_of_lt (by omega)
      simp only [if_pos hc, if_neg hngt, hz, show (0 : UInt64) + 1 = 1 from rfl]
      refine Prod.ext ?_ ?_
      · apply UInt64.toNat_inj.mp
        show ly1.toNat = ((ly0 + 1) % 154).toNat
        rw [hline ly0 1 h0 (by rw [c1]; omega), c1, h1]
      · show T + lt - t = T + 1 * lt - t
        rw [u64_one_mul]
    · have hc' : T.toNat + lt.toNat ≤ t.toNat := by
        rw [UInt64.lt_iff_toNat_lt, hT'] at hc; omega
      have hf2 : (t - (T + lt)).toNat = t.toNat - (T.toNat + lt.toNat) := by
        rw [sub _ _ (by rw [hT']; exact hc'), hT']
      have hkk : (t - T) / lt + 1 = ((t - (T + lt)) / lt + 1) + 1 := by
        have q : ((t - (T + lt)) / lt).toNat = (t.toNat - (T.toNat + lt.toNat)) / lt.toNat := by
          rw [UInt64.toNat_div, hf2]
        have a : ((t - (T + lt)) / lt + 1).toNat
            = (t.toNat - (T.toNat + lt.toNat)) / lt.toNat + 1 := by
          rw [add _ _ (by rw [q, c1]; rcases hL with h | h <;> rw [h] <;> omega), q, c1]
        have e : (t.toNat - T.toNat) / lt.toNat
            = (t.toNat - (T.toNat + lt.toNat)) / lt.toNat + 1 := by
          rcases hL with h | h <;> rw [h] at hc' ⊢ <;> omega
        apply UInt64.toNat_inj.mp
        rw [hk, add _ _ (by rw [a, c1]; rcases hL with h | h <;> rw [h] <;> omega), a, c1, e]
      simp only [if_neg hc]
      rw [hkk]
      have hj : ((t - (T + lt)) / lt + 1).toNat < 2 ^ 56 - 1 := by
        have : ((t - (T + lt)) / lt).toNat = (t.toNat - (T.toNat + lt.toNat)) / lt.toNat := by
          rw [UInt64.toNat_div, hf2]
        rw [add _ _ (by rw [this, c1]; rcases hL with h | h <;> rw [h] <;> omega), this, c1]
        rcases hL with h | h <;> rw [h] <;> omega
      generalize (t - (T + lt)) / lt + 1 = j at hj ⊢
      have j1 : (j + 1).toNat = j.toNat + 1 := by rw [add _ _ (by rw [c1]; omega), c1]
      refine Prod.ext ?_ ?_
      · apply UInt64.toNat_inj.mp
        show ((ly1 + j) % 154).toNat = ((ly0 + (j + 1)) % 154).toNat
        rw [hline ly1 j (by omega) (by omega), hline ly0 (j + 1) h0 (by omega), j1, h1]
        omega
      · show T + lt + j * lt - t = T + (j + 1) * lt - t
        rw [UInt64.add_mul, u64_one_mul, UInt64.add_comm (j * lt) lt, ← UInt64.add_assoc]

/-- The position of a timing core: `Line.position` reads nothing else of a `Ppu`. -/
def posC (c : Core) : UInt64 → UInt8 × UInt16 :=
  Line.position { toCore := c, render := true, fifo := Fifo.new }

theorem position_posC (p : Ppu) : Line.position p = posC p.toCore := rfl

/-- An LY increment does not move the position. -/
theorem position_ly_event (c : Core) (h : c.ly.toNat < 154) (hT : c.ly_time.toNat + 912 < 2 ^ 64) :
    posC (Lycnt.ly_event c) = posC c := by
  funext t
  unfold posC
  rw [position_eq, position_eq]
  show posOf (Lycnt.ly_event c).ds (Lycnt.ly_event c).cgb
      (lyAt (if (Lycnt.ly_event c).ds then 912 else 456) (Lycnt.ly_event c).ly.toUInt64
        (Lycnt.ly_event c).ly_time t)
    = posOf c.ds c.cgb (lyAt (if c.ds then 912 else 456) c.ly.toUInt64 c.ly_time t)
  have eds : (Lycnt.ly_event c).ds = c.ds := LcdTheorems.ly_event_ds c
  have ecgb : (Lycnt.ly_event c).cgb = c.cgb := by simp only [Lycnt.ly_event]
  have elt : (Lycnt.ly_event c).ly_time = c.ly_time + (if c.ds then 912 else 456) :=
    LcdTheorems.ly_event_ly_time c
  rw [eds, ecgb, elt]
  congr 1
  refine lyAt_event _ _ _ _ _ ?_ ?_ ?_ ?_
  · cases c.ds
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [UInt8.toNat_toUInt64]; exact h
  · rw [UInt8.toNat_toUInt64, UInt8.toNat_toUInt64]; exact LcdTheorems.ly_event_ly_toNat c h
  · cases c.ds
    · show c.ly_time.toNat + 456 < 2 ^ 64; omega
    · exact hT

/-! ### What the events leave alone -/

/-- The fields the pipeline, and the argument below, depend on. -/
structure MK where
  cgb : Bool
  cgb_dmg : Bool
  ds : Bool
  cpu_halted : Bool
  oam_dma : Bool
  oam : ByteArray
  vram : ByteArray
  bg_pal : ByteArray
  obj_pal : ByteArray
  dmg_colors : Array UInt16
  io_opri : UInt8
  lcdc : UInt8
  cc : UInt64
  r717 : Bool
  pend_n : UInt8
  ly : UInt8
  ly_time : UInt64
  ev_ly : UInt64

def mk (c : Core) : MK :=
  ⟨c.cgb, c.cgb_dmg, c.ds, c.cpu_halted, c.oam_dma, c.oam, c.vram, c.bg_pal, c.obj_pal,
    c.dmg_colors, c.io_opri, c.lcdc, c.cc, c.r717_pixels, c.pend_n, c.ly, c.ly_time, c.ev_ly⟩

theorem mk_of_kept {p q : Core} (h : q.kept = p.kept) (hr : p.r717_pixels = false) : mk q = mk p := by
  have v : q.lcdView = p.lcdView := congrArg Kept.view h
  have hq : q.r717_pixels = false := (congrArg LcdView.r717_pixels v).trans hr
  have pd := congrArg Kept.pend h
  simp only [Core.kept, hq, hr, Bool.false_eq_true, if_false, Option.some.injEq, Prod.mk.injEq] at pd
  unfold mk
  rw [show q.cgb = p.cgb from congrArg LcdView.cgb v,
    show q.cgb_dmg = p.cgb_dmg from congrArg LcdView.cgb_dmg v,
    show q.ds = p.ds from congrArg LcdView.ds v,
    show q.cpu_halted = p.cpu_halted from congrArg LcdView.cpu_halted v,
    show q.oam_dma = p.oam_dma from congrArg LcdView.oam_dma v,
    show q.oam = p.oam from congrArg LcdView.oam v,
    show q.vram = p.vram from congrArg LcdView.vram v,
    show q.bg_pal = p.bg_pal from congrArg LcdView.bg_pal v,
    show q.obj_pal = p.obj_pal from congrArg LcdView.obj_pal v,
    show q.dmg_colors = p.dmg_colors from congrArg LcdView.dmg_colors v,
    show q.io_opri = p.io_opri from congrArg LcdView.io_opri v,
    show q.lcdc = p.lcdc from congrArg LcdView.lcdc v,
    show q.cc = p.cc from congrArg LcdView.cc v,
    show q.r717_pixels = p.r717_pixels from congrArg LcdView.r717_pixels v,
    show q.ly = p.ly from congrArg LcdView.ly v,
    show q.ly_time = p.ly_time from congrArg LcdView.ly_time v,
    show q.ev_ly = p.ev_ly from congrArg LcdView.ev_ly v, pd.1]

theorem mk_r717 {p q : Core} (h : mk q = mk p) : q.r717_pixels = p.r717_pixels := congrArg MK.r717 h

theorem map_lines_mk (n i ly e : Nat) (p : Core) : mk (Sprites.map_lines n i ly e p) = mk p := by
  induction n generalizing ly p with
  | zero => simp only [Sprites.map_lines]
  | succ n ih =>
    unfold Sprites.map_lines
    extract_lets n1 p1 q ly'
    have h : mk q = mk p := by
      simp only [q]
      split <;> rfl
    clear_value q
    split
    · exact h
    · exact (ih _ _).trans h

attribute [local irreducible] Sprites.map_lines

theorem map_entries_mk (n i : Nat) (p : Core) : mk (Sprites.map_entries n i p) = mk p := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_entries
    split
    · extract_lets height bottom top ly e q
      have h : mk q = mk p := by
        simp only [q]
        split
        · exact map_lines_mk _ _ _ _ _
        · rfl
      clear_value q
      exact (ih _ _).trans h
    · rfl

attribute [local irreducible] Sprites.map_entries

theorem map_sprites_mk (p : Core) : mk (Sprites.map_sprites p) = mk p := by
  unfold Sprites.map_sprites
  extract_lets p1 p2
  have h : mk p2 = mk p := (map_entries_mk 40 0 p1 : _)
  clear_value p2
  exact h

attribute [local irreducible] Sprites.map_sprites

theorem sprites_event_mk (p : Core) (t : UInt64) (hr : p.r717_pixels = false) :
    mk (Sprites.do_event p t).1 = mk p := by
  unfold Sprites.do_event
  exact (map_sprites_mk _).trans (mk_of_kept (Sprites.reader_update_kept p t) hr)

theorem predict_mk (p : Core) (x : UInt32) (hr : p.r717_pixels = false) :
    mk (Predict.predicted_next_xpos_time p x).1 = mk p :=
  mk_of_kept (Predict.predicted_next_xpos_time_kept p x) hr

theorem set_ev_mk (p : Core) (i : Nat) (v : UInt64) : mk (Lcd.set_ev p i v) = mk p := rfl
theorem flag_irq_mk (p : Core) (b : UInt8) (t : UInt64) : mk (Lcd.flag_irq p b t) = mk p := rfl
theorem flag_hdma_mk (p : Core) : mk (Lcd.flag_hdma_video p) = mk p := by
  unfold Lcd.flag_hdma_video
  split <;> rfl

attribute [local irreducible] Sprites.do_event Predict.predicted_next_xpos_time Lcd.set_ev
  Lcd.flag_irq Lcd.flag_hdma_video

theorem m3change_mk (p : Core) (hr : p.r717_pixels = false) :
    mk (Lcd.mode3_cycles_change p) = mk p := by
  unfold Lcd.mode3_cycles_change
  extract_lets p1 rr p2
  have h1 : mk p1 = mk p := rfl
  clear_value p1
  have h2 : mk p2 = mk p := by
    unfold p2
    split
    · exact (set_ev_mk _ _ _).trans ((predict_mk _ _ ((mk_r717 h1).trans hr)).trans h1)
    · exact h1
  clear_value p2
  split
  · refine (set_ev_mk _ _ _).trans ?_
    exact Eq.trans (b := mk (Predict.predicted_next_xpos_time p2 167).1) rfl
      ((predict_mk _ _ ((mk_r717 h2).trans hr)).trans h2)
  · exact h2

attribute [local irreducible] Lcd.mode3_cycles_change

/-- An `if` around a flag keeps `mk`. -/
theorem flagged_mk {b : Bool} {a p : Core} {x : UInt8} {t : UInt64} (h : mk a = mk p) :
    mk (if b then Lcd.flag_irq a x t else a) = mk p := by
  split
  · exact (flag_irq_mk _ _ _).trans h
  · exact h

theorem m2_event_mk (p : Core) (t : UInt64) : mk (Lcd.mode2_irq_event p t) = mk p := by
  unfold Lcd.mode2_irq_event
  extract_lets ly stat lyc r p1 next
  refine (set_ev_mk _ _ _).trans ?_
  exact flagged_mk (rfl : mk r.1 = mk p)

theorem mem_event_mk (p : Core) (idx : Nat) (t : UInt64) (hr : p.r717_pixels = false) :
    mk (Lcd.mem_event p idx t) = mk p := by
  unfold Lcd.mem_event
  split
  · simp only [mk, Lcd.set_ev, Lcd.flag_irq, Irqs.ms_do_m1]
  · dsimp only
    refine (set_ev_mk _ _ _).trans ?_
    exact flagged_mk (rfl : mk (Irqs.lyc_do_event p).1 = mk p)
  · dsimp only
    have h := sprites_event_mk p t hr
    refine (m3change_mk _ ?_).trans ((set_ev_mk _ _ _).trans h)
    exact (mk_r717 ((set_ev_mk _ _ _).trans h)).trans hr
  · dsimp only
    have h := flag_hdma_mk p
    refine (set_ev_mk _ _ _).trans ?_
    exact Eq.trans (b := mk (Predict.predicted_next_xpos_time (Lcd.flag_hdma_video p) 167).1) rfl
      ((predict_mk _ _ ((mk_r717 h).trans hr)).trans h)
  · exact m2_event_mk p t
  · extract_lets ly stat lyc r p1
    have h : mk p1 = mk p := flagged_mk (rfl : mk r.1 = mk p)
    clear_value p1
    split
    · exact (set_ev_mk _ _ _).trans ((predict_mk _ _ ((mk_r717 h).trans hr)).trans h)
    · exact (set_ev_mk _ _ _).trans h
  · exact (set_ev_mk _ _ _).trans ((flag_irq_mk _ _ _).trans rfl)
  · dsimp only
    refine (set_ev_mk _ _ _).trans ?_
    exact (m3change_mk _ (by exact hr)).trans rfl

/-! ### The event loop -/

/-- The core `c` is one the pipeline cannot tell from `b`. -/
structure Inv (b c : Core) : Prop where
  cgb : c.cgb = b.cgb
  cgb_dmg : c.cgb_dmg = b.cgb_dmg
  ds : c.ds = b.ds
  cpu_halted : c.cpu_halted = b.cpu_halted
  oam_dma : c.oam_dma = b.oam_dma
  oam : c.oam = b.oam
  vram : c.vram = b.vram
  bg_pal : c.bg_pal = b.bg_pal
  obj_pal : c.obj_pal = b.obj_pal
  dmg_colors : c.dmg_colors = b.dmg_colors
  io_opri : c.io_opri = b.io_opri
  lcdc : c.lcdc = b.lcdc
  cc : c.cc = b.cc
  r717 : c.r717_pixels = false
  pend : c.pend_n = 0
  ly : c.ly.toNat < 154
  pos : posC c = posC b

/-- The LY counter and its event agree (while the LCD is on). -/
def LySync (c : Core) : Prop := c.ev_ly = c.ly_time

/-- A change that keeps `mk` keeps the invariant. -/
theorem inv_mk {b c d : Core} (i : Inv b c) (h : mk d = mk c) (s : LySync c) :
    Inv b d ∧ LySync d := by
  have f {α} (g : MK → α) : g (mk d) = g (mk c) := congrArg g h
  refine ⟨⟨(f MK.cgb).trans i.cgb, (f MK.cgb_dmg).trans i.cgb_dmg, (f MK.ds).trans i.ds,
    (f MK.cpu_halted).trans i.cpu_halted, (f MK.oam_dma).trans i.oam_dma, (f MK.oam).trans i.oam,
    (f MK.vram).trans i.vram, (f MK.bg_pal).trans i.bg_pal, (f MK.obj_pal).trans i.obj_pal,
    (f MK.dmg_colors).trans i.dmg_colors, (f MK.io_opri).trans i.io_opri, (f MK.lcdc).trans i.lcdc,
    (f MK.cc).trans i.cc, (f MK.r717).trans i.r717, (f MK.pend_n).trans i.pend, ?_, ?_⟩, ?_⟩
  · rw [show d.ly = c.ly from f MK.ly]; exact i.ly
  · refine Eq.trans ?_ i.pos
    exact position_congr (f MK.ds) (f MK.cgb) (f MK.ly) (f MK.ly_time)
  · unfold LySync at s ⊢
    rw [show d.ev_ly = c.ev_ly from f MK.ev_ly, show d.ly_time = c.ly_time from f MK.ly_time]
    exact s

theorem inv_render {b c : Core} (i : Inv b c) (s : LySync c) (t : UInt64) :
    Inv b (Render.update c t) ∧ LySync (Render.update c t) :=
  inv_mk i (mk_of_kept (Render.update_kept c t) i.r717) s

theorem inv_ly {b c : Core} (i : Inv b c) (hT : c.ly_time.toNat + 912 < 2 ^ 64) :
    Inv b { Lycnt.ly_event c with ev_ly := (Lycnt.ly_event c).ly_time } ∧
      LySync { Lycnt.ly_event c with ev_ly := (Lycnt.ly_event c).ly_time } := by
  have l : (Lycnt.ly_event c).ly.toNat < 154 := by
    rw [LcdTheorems.ly_event_ly_toNat c i.ly]; omega
  have ps : posC { Lycnt.ly_event c with ev_ly := (Lycnt.ly_event c).ly_time } = posC b :=
    Eq.trans (b := posC (Lycnt.ly_event c)) rfl ((position_ly_event c i.ly hT).trans i.pos)
  refine ⟨⟨i.cgb, i.cgb_dmg, ?_, i.cpu_halted, i.oam_dma, i.oam, i.vram, i.bg_pal, i.obj_pal,
    i.dmg_colors, i.io_opri, i.lcdc, i.cc, i.r717, i.pend, l, ps⟩, rfl⟩
  exact (LcdTheorems.ly_event_ds c).trans i.ds

theorem inv_loop (b : Core) (cc : UInt64) (hcc : cc.toNat + 912 < 2 ^ 64) :
    ∀ (n : Nat) (c : Core), Inv b c → LySync c →
      Inv b (Lcd.update_loop n c cc) ∧ LySync (Lcd.update_loop n c cc) := by
  intro n
  induction n with
  | zero => intro c i s; exact ⟨i, s⟩
  | succ n ih =>
    intro c i s
    unfold Lcd.update_loop
    extract_lets me ly_first t p1 p2 p3
    by_cases hge : cc < t
    · rw [if_pos hge]; exact ⟨i, s⟩
    rw [if_neg hge]
    have r := inv_render i s t
    have h2 : Inv b p3 ∧ LySync p3 := by
      unfold p3
      split
      · rename_i hf
        refine inv_ly r.1 ?_
        have e : p1.ly_time = c.ly_time := by
          have := congrArg LcdView.ly_time (Render.update_lcdView c t)
          exact this
        have te : t = c.ly_time := by
          show (if ly_first then c.ev_ly else me.1) = c.ly_time
          rw [if_pos hf]
          exact s
        show p1.ly_time.toNat + 912 < 2 ^ 64
        rw [e, ← te]
        rw [UInt64.lt_iff_toNat_lt] at hge
        omega
      · exact inv_mk r.1 (mem_event_mk _ _ _ r.1.r717) r.2
    exact ih _ h2.1 h2.2

attribute [local irreducible] Lcd.update_loop

theorem inv_update (b c : Core) (cc : UInt64) (hcc : cc.toNat + 912 < 2 ^ 64) (i : Inv b c)
    (s : LySync c) : Inv b (Lcd.update c cc) ∧ LySync (Lcd.update c cc) := by
  unfold Lcd.update
  split
  · exact ⟨i, s⟩
  have l := inv_loop b cc hcc 10000 c i s
  exact inv_render l.1 l.2 cc

/-! ### While no timed event is due: the events are LY increments, `ev` stands -/

theorem next_mem_go (c : Core) (cc : UInt64) (h : ∀ i < NUM_EVENTS, cc < c.evAt i) :
    ∀ (n i : Nat) (best : UInt64) (idx : Nat), i + n ≤ NUM_EVENTS → cc < best →
      cc < (Lcd.next_mem_event_go c n i best idx).1 := by
  intro n
  induction n with
  | zero => intro i best idx _ hb; exact hb
  | succ n ih =>
    intro i best idx hi hb
    simp only [Lcd.next_mem_event_go]
    split
    · exact ih _ _ _ (by omega) (h i (by omega))
    · exact ih _ _ _ (by omega) hb

theorem ev_render (c : Core) (t : UInt64) : (Render.update c t).ev = c.ev :=
  congrArg LcdView.ev (Render.update_lcdView c t)

theorem ev_loop (cc : UInt64) (hmax : cc < DISABLED) :
    ∀ (n : Nat) (c : Core), (∀ i < NUM_EVENTS, cc < c.evAt i) → (Lcd.update_loop n c cc).ev = c.ev := by
  intro n
  induction n with
  | zero => intro c _; unfold Lcd.update_loop; rfl
  | succ n ih =>
    intro c h
    have hm : cc < (Lcd.next_mem_event c).1 := next_mem_go c cc h _ _ _ _ (by omega) hmax
    unfold Lcd.update_loop
    extract_lets me ly_first t p1 p2 p3
    by_cases hge : cc < t
    · rw [if_pos hge]
    rw [if_neg hge]
    have hf : ly_first := by
      show c.ev_ly ≤ me.1
      by_cases c1 : c.ev_ly ≤ me.1
      · exact c1
      have c2 : ¬ ly_first := c1
      have et : t = me.1 := by
        show (if ly_first then c.ev_ly else me.1) = me.1
        rw [if_neg c2]
      rw [et] at hge
      exact absurd (show cc < me.1 from hm) hge
    have e : p3.ev = c.ev := by
      unfold p3
      rw [if_pos hf]
      show p2.ev = c.ev
      unfold p2
      rw [show (Lycnt.ly_event p1).ev = p1.ev by simp only [Lycnt.ly_event]]
      exact ev_render c t
    have h2 : ∀ i < NUM_EVENTS, cc < p3.evAt i := by
      intro i hi
      unfold Core.evAt
      rw [e]
      exact h i hi
    exact (ih p3 h2).trans e

theorem ev_update (c : Core) (cc : UInt64) (hmax : cc < DISABLED)
    (h : ∀ i < NUM_EVENTS, cc < c.evAt i) : (Lcd.update c cc).ev = c.ev := by
  unfold Lcd.update
  split
  · rfl
  exact (ev_render _ _).trans (ev_loop cc hmax 10000 c h)

/-! ### One dot -/

theorem refresh_mk (c : Core) : mk (Ppu.Ppu.refresh_ev_next c) = mk c := by
  simp only [mk, Ppu.Ppu.refresh_ev_next]

theorem refresh_ev (c : Core) : (Ppu.Ppu.refresh_ev_next c).ev = c.ev := by
  simp only [Ppu.Ppu.refresh_ev_next]

attribute [local irreducible] Lcd.update Render.update Ppu.Ppu.refresh_ev_next

/-- What any dot needs: nothing of the core queued for the picture, and an LY counter in order. -/
structure DotOk (p : Ppu) : Prop where
  r717 : p.r717_pixels = false
  pend : p.pend_n = 0
  ly : p.ly.toNat < 154
  sync : p.lcdc &&& 0x80 ≠ 0 → p.ev_ly = p.ly_time
  wrap : p.cc.toNat + (stepOf p).toNat + 912 < 2 ^ 64

theorem flush_empty (c : Core) (v : Video) (h : c.pend_n = 0) : Ppu.Ppu.flush c v = (c, v) := by
  have f0 : Ppu.Ppu.flush_go 256 0 c v = (c, v) := by
    rw [show (256 : Nat) = 255 + 1 from rfl, Ppu.Ppu.flush_go]
    rw [if_neg (by rw [h]; simp)]
  unfold Ppu.Ppu.flush
  rw [f0]
  show (({ c with pend_n := 0 } : Core), v) = (c, v)
  rw [← h]

/-- A dot of the timing core, seen from the pipeline: the clock moves, nothing else it reads does,
whatever events fall in it. -/
theorem dot_core_view (p : Ppu) (v : Video) (ok : DotOk p) :
    ∃ c : Core, Ppu.Ppu.dot_core p.toCore v = (c, v) ∧
      Inv { p.toCore with cc := p.cc + stepOf p } c ∧ (p.lcdc &&& 0x80 ≠ 0 → LySync c) ∧
      (p.lcdc &&& 0x80 ≠ 0 → (∀ i < NUM_EVENTS, p.cc.toNat + (stepOf p).toNat < (p.evAt i).toNat) →
        c.ev = p.ev) := by
  have hw := ok.wrap
  have hcc : (p.cc + stepOf p).toNat = p.cc.toNat + (stepOf p).toNat := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
  let b : Core := { p.toCore with cc := p.cc + stepOf p }
  let c0 : Core := { p.toCore with hblank_edge := false, vblank_edge := false, cc := p.cc + stepOf p }
  have i0 : Inv b c0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ok.r717, ok.pend, ok.ly, rfl⟩
  by_cases hl : p.lcdc &&& 0x80 = 0
  · -- LCD off: the frame counter only
    have key : ∃ x y, Ppu.Ppu.dot_core p.toCore v =
        ({ c0 with off_cycles := x, vblank_edge := y }, v) := by
      unfold Ppu.Ppu.dot_core
      dsimp only
      rw [if_pos (show (p.lcdc &&& 0x80 == 0) = true from beq_iff_eq.mpr hl)]
      have mm : ∀ (c : Prop) [Decidable c] (x1 x2 : UInt64) (y1 y2 : Bool),
          (if c then (({ c0 with off_cycles := x1, vblank_edge := y1 } : Core), v)
            else ({ c0 with off_cycles := x2, vblank_edge := y2 }, v))
          = ({ c0 with off_cycles := if c then x1 else x2, vblank_edge := if c then y1 else y2 }, v) := by
        intro c _ x1 x2 y1 y2; split <;> rfl
      exact ⟨_, _, mm _ 0 (p.off_cycles + stepOf p) true false⟩
    obtain ⟨x, y, e⟩ := key
    refine ⟨_, e, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ok.r717,
      ok.pend, ok.ly, rfl⟩, fun h => absurd hl h, fun h => absurd hl h⟩
  · have s0 : LySync c0 := ok.sync hl
    have hb : (p.lcdc &&& 0x80 == 0) = false := by
      cases h : (p.lcdc &&& 0x80 == 0)
      · rfl
      · exact absurd (beq_iff_eq.mp h) hl
    have e : Ppu.Ppu.dot_core p.toCore v = Ppu.Ppu.flush
        (if c0.cc < c0.ev_next then Render.update c0 c0.cc
         else Ppu.Ppu.refresh_ev_next (Lcd.update c0 c0.cc)) v := by
      unfold Ppu.Ppu.dot_core
      dsimp only
      rw [if_neg (show ¬ (p.lcdc &&& 0x80 == 0) = true by rw [hb]; decide)]
      rfl
    have hc0 : c0.cc = p.cc + stepOf p := rfl
    have u := inv_update b c0 c0.cc (by rw [hc0, hcc]; omega) i0 s0
    have r := inv_render i0 s0 c0.cc
    have u' : Inv b (Ppu.Ppu.refresh_ev_next (Lcd.update c0 c0.cc)) ∧
        LySync (Ppu.Ppu.refresh_ev_next (Lcd.update c0 c0.cc)) := inv_mk u.1 (refresh_mk _) u.2
    have big : (∀ i < NUM_EVENTS, p.cc.toNat + (stepOf p).toNat < (p.evAt i).toNat) →
        (Lcd.update c0 c0.cc).ev = p.ev := by
      intro h
      refine ev_update c0 c0.cc ?_ ?_
      · rw [UInt64.lt_iff_toNat_lt, hc0, hcc]
        have : DISABLED.toNat = 18446744073709551615 := by unfold DISABLED; rfl
        omega
      · intro i hi
        rw [UInt64.lt_iff_toNat_lt, hc0, hcc]
        exact h i hi
    rw [e]
    by_cases hn : c0.cc < c0.ev_next
    · rw [if_pos hn]
      refine ⟨_, flush_empty _ _ r.1.pend, r.1, fun _ => r.2, fun _ _ => ev_render _ _⟩
    · rw [if_neg hn]
      refine ⟨_, flush_empty _ _ u'.1.pend, u'.1, fun _ => u'.2, fun _ h => (refresh_ev _).trans (big h)⟩

theorem dot_view (p : Ppu) (v : Video) (ok : DotOk p) :
    ∃ p1 : Ppu, SameRead p p1 ∧ p1.cc = p.cc + stepOf p ∧ p1.lcdc = p.lcdc ∧
      p1.r717_pixels = false ∧ p1.pend_n = 0 ∧ p1.ly.toNat < 154 ∧
      (p.lcdc &&& 0x80 ≠ 0 → p1.ev_ly = p1.ly_time) ∧
      (p.lcdc &&& 0x80 ≠ 0 → (∀ i < NUM_EVENTS, p.cc.toNat + (stepOf p).toNat < (p.evAt i).toNat) →
        p1.ev = p.ev) ∧
      p1.render = p.render ∧ p1.fifo = p.fifo ∧
      Ppu.Ppu.dot p v = if p.render then
        ({ p1 with fifo := (Fifo.run p1 p.fifo v).1 }, (Fifo.run p1 p.fifo v).2) else (p1, v) := by
  obtain ⟨c, e, i, s, ev⟩ := dot_core_view p v ok
  refine ⟨{ p with toCore := c }, ?_, i.cc, i.lcdc, i.r717, i.pend, i.ly, s, ev, rfl, rfl, ?_⟩
  · exact ⟨i.cgb, i.cgb_dmg, i.ds, i.cpu_halted, i.oam_dma, i.oam, i.vram, i.bg_pal, i.obj_pal,
      i.dmg_colors, i.io_opri, (i.pos : posC c = posC p.toCore)⟩
  · unfold Ppu.Ppu.dot
    rw [e]

/-! ### `n` dots -/

/-- The quick engine's condition on `n` dots (`dots_to_event`): with the LCD on, no timed event
`ev[i]` is due before the last dot. LY increments may be due anywhere. -/
structure Lazy (p : Ppu) (n : Nat) : Prop where
  ev : p.lcdc &&& 0x80 ≠ 0 → ∀ i < NUM_EVENTS, p.cc.toNat + (n - 1) * (stepOf p).toNat < (p.evAt i).toNat
  r717 : p.r717_pixels = false
  pend : p.pend_n = 0
  ly : p.ly.toNat < 154
  sync : p.lcdc &&& 0x80 ≠ 0 → p.ev_ly = p.ly_time
  wrap : p.cc.toNat + n * (stepOf p).toNat + 912 < 2 ^ 64

theorem Lazy.dotOk {p : Ppu} {n : Nat} (q : Lazy p (n + 1)) : DotOk p := by
  refine ⟨q.r717, q.pend, q.ly, q.sync, ?_⟩
  have := q.wrap
  rw [Nat.add_mul, Nat.one_mul] at this
  generalize n * (stepOf p).toNat = A at this
  omega

theorem target_step (p p1 : Ppu) (k : Nat) (hs : stepOf p1 = stepOf p) (hc : p1.cc = p.cc + stepOf p) :
    target p1 k = target p (k + 1) := by
  unfold target
  rw [hs, hc]
  have : (k + 1).toUInt64 = k.toUInt64 + 1 := by simp
  rw [this, UInt64.add_mul, u64_one_mul, UInt64.add_assoc, UInt64.add_comm (stepOf p)]

theorem target_one (p p1 : Ppu) (hc : p1.cc = p.cc + stepOf p) : satSub p1.cc LAG = target p 1 := by
  unfold target
  rw [hc, show (1 : Nat).toUInt64 = 1 from rfl, u64_one_mul]

theorem dots_view (n : Nat) : ∀ (p : Ppu) (v : Video), Lazy p (n + 1) → PipeOk p (n + 1) →
    (dots (n + 1) p v).1.fifo = (if p.render then
      (runTo p (target p (n + 1)) (stepOf p) p.fifo v).1 else p.fifo) ∧
    (dots (n + 1) p v).2 = (if p.render then
      (runTo p (target p (n + 1)) (stepOf p) p.fifo v).2 else v) := by
  induction n with
  | zero =>
    intro p v q ok
    obtain ⟨p1, sr, hcc, _, _, _, _, _, _, hr, hff, e⟩ := dot_view p v q.dotOk
    have hw := q.wrap
    have s1 : stepOf p1 = stepOf p := by unfold stepOf; rw [sr.ds]
    have t1 := target_one p p1 hcc
    simp only [dots, e]
    cases hrr : p.render
    · simp only [Bool.false_eq_true, if_false]; exact ⟨hff, trivial⟩
    · simp only [if_true]
      have ok1 := target_ok p 1 (by omega)
      have run1 : Fifo.run p1 p.fifo v = runTo p (target p 1) (stepOf p) p.fifo v := by
        rw [run_eq_runTo p1 p.fifo v (hr.trans hrr)]
        · show runTo p1 (satSub p1.cc LAG) (stepOf p1) _ _ = _
          rw [t1, s1, runTo_same sr]
        · show StepOk (satSub p1.cc LAG) (stepOf p1)
          rw [t1, s1]; exact ok1
        · show Fits (stepOf p1) _
          rw [s1]; exact (ok hrr).1
      rw [run1]
      exact ⟨rfl, rfl⟩
  | succ n ih =>
    intro p v q ok
    have hw := q.wrap
    have hsp := stepOf_pos p
    have hm : (n + 1 + 1) * (stepOf p).toNat = (n + 1) * (stepOf p).toNat + (stepOf p).toNat := by
      rw [Nat.add_mul (n + 1), Nat.one_mul]
    have dok : DotOk p := q.dotOk
    obtain ⟨p1, sr, hcc, hlcd, h717, hpend, hly, hsync, hevs, hr, hff, e⟩ := dot_view p v dok
    have s1 : stepOf p1 = stepOf p := by unfold stepOf; rw [sr.ds]
    have hcc1 : p1.cc.toNat = p.cc.toNat + (stepOf p).toNat := by
      rw [hcc, UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by have := dok.wrap; omega)
    have tk := target_step p p1 (n + 1) s1 hcc
    have hn1 : (n + 1 + 1 - 1) = n + 1 := rfl
    have hn0 : (n + 1 - 1) = n := rfl
    have qn : ∀ x : Ppu, x.toCore = p1.toCore → Lazy x (n + 1) := by
      intro x hx
      have a : x.lcdc = p1.lcdc := congrArg Core.lcdc hx
      have b : x.cc = p1.cc := congrArg Core.cc hx
      have c : x.ds = p1.ds := congrArg Core.ds hx
      have d : x.ev = p1.ev := congrArg Core.ev hx
      have f : x.r717_pixels = p1.r717_pixels := congrArg Core.r717_pixels hx
      have g : x.pend_n = p1.pend_n := congrArg Core.pend_n hx
      have h : x.ly = p1.ly := congrArg Core.ly hx
      have i : x.ev_ly = p1.ev_ly := congrArg Core.ev_ly hx
      have j : x.ly_time = p1.ly_time := congrArg Core.ly_time hx
      have sx : stepOf x = stepOf p := by rw [← s1]; unfold stepOf; rw [c]
      refine ⟨?_, by rw [f, h717], by rw [g, hpend], by rw [h]; exact hly, ?_, ?_⟩
      · intro on k hk
        have on' : p.lcdc &&& 0x80 ≠ 0 := by rw [← hlcd, ← a]; exact on
        have big := q.ev on' k hk
        rw [hn1] at big
        have q1 : p.cc.toNat + (stepOf p).toNat < (p.evAt k).toNat → True := fun _ => trivial
        have first : ∀ i < NUM_EVENTS, p.cc.toNat + (stepOf p).toNat < (p.evAt i).toNat := by
          intro i hi
          have := q.ev on' i hi
          rw [hn1, Nat.add_mul, Nat.one_mul] at this
          generalize n * (stepOf p).toNat = A at this
          omega
        have ee : x.evAt k = p.evAt k := by
          unfold Core.evAt
          rw [d, hevs on' first]
        rw [sx, b, ee, hcc1, hn0]
        rw [Nat.add_mul, Nat.one_mul] at big
        generalize n * (stepOf p).toNat = A at big ⊢
        omega
      · intro on
        have on' : p.lcdc &&& 0x80 ≠ 0 := by rw [← hlcd, ← a]; exact on
        rw [i, j]; exact hsync on'
      · rw [sx, b, hcc1]
        rw [hm] at hw
        generalize (n + 1) * (stepOf p).toNat = A at hw ⊢
        omega
    show (dots (n + 1) (Ppu.Ppu.dot p v).1 (Ppu.Ppu.dot p v).2).1.fifo = _ ∧
      (dots (n + 1) (Ppu.Ppu.dot p v).1 (Ppu.Ppu.dot p v).2).2 = _
    rw [e]
    cases hrr : p.render
    · simp only [Bool.false_eq_true, if_false]
      have := ih p1 v (qn p1 rfl) (fun h => by rw [hr, hrr] at h; exact absurd h (by decide))
      rw [hr, hrr] at this
      simp only [Bool.false_eq_true, if_false] at this
      exact ⟨this.1.trans hff, this.2⟩
    · simp only [if_true]
      have ok1 := target_ok p 1 (by have := dok.wrap; omega)
      have ok2 := target_ok p (n + 1 + 1) (by omega)
      have h12 : (target p 1).toNat ≤ (target p (n + 1 + 1)).toNat := by
        have := dok.wrap
        rw [target_toNat p 1 (by omega), target_toNat p (n + 1 + 1) (by omega), Nat.one_mul, hm]
        generalize (n + 1) * (stepOf p).toNat = A
        omega
      have t1 := target_one p p1 hcc
      have run1 : Fifo.run p1 p.fifo v = runTo p (target p 1) (stepOf p) p.fifo v := by
        rw [run_eq_runTo p1 p.fifo v (hr.trans hrr)]
        · show runTo p1 (satSub p1.cc LAG) (stepOf p1) _ _ = _
          rw [t1, s1, runTo_same sr]
        · show StepOk (satSub p1.cc LAG) (stepOf p1)
          rw [t1, s1]; exact ok1
        · show Fits (stepOf p1) _
          rw [s1]; exact (ok hrr).1
      rw [run1]
      have comp := runTo_runTo p ok1 ok2 h12 p.fifo v (ok hrr).1 (ok hrr).2
      generalize runTo p (target p 1) (stepOf p) p.fifo v = r at comp ⊢
      have := ih { p1 with fifo := r.1 } r.2 (qn _ rfl) (fun _ => by
        show Fits (stepOf p1) r.1 ∧ Good (target p1 (n + 1)) (stepOf p1) r.1
        rw [s1, tk]; exact comp.2)
      have hr2 : ({ p1 with fifo := r.1 } : Ppu).render = true := hr.trans hrr
      rw [if_pos hr2, if_pos hr2] at this
      have same : runTo { p1 with fifo := r.1 } (target { p1 with fifo := r.1 } (n + 1))
          (stepOf { p1 with fifo := r.1 }) r.1 r.2 = runTo p (target p (n + 1 + 1)) (stepOf p) r.1 r.2 := by
        show runTo { p1 with fifo := r.1 } (target p1 (n + 1)) (stepOf p1) r.1 r.2 = _
        rw [tk, s1]
        exact runTo_same (p := p) (q := { p1 with fifo := r.1 })
          ⟨sr.cgb, sr.cgb_dmg, sr.ds, sr.cpu_halted, sr.oam_dma, sr.oam, sr.vram, sr.bg_pal,
            sr.obj_pal, sr.dmg_colors, sr.io_opri, sr.pos⟩ _ _ _ _
      rw [show ({ p1 with fifo := r.1 } : Ppu).fifo = r.1 from rfl, same, comp.1] at this
      exact this

/-- The picture part of the quick engine's law: while no timed event is due before the last of the
`n` dots (LCD on or off), `catch_up n` leaves the pixel pipeline and the picture as `n` dots do. -/
theorem catch_up_pipe_lazy (p : Ppu) (n : Nat) (v : Video) (q : Lazy p n) (ok : PipeOk p n) :
    (Ppu.Ppu.catch_up p n.toUInt64 v).1.fifo = (dots n p v).1.fifo ∧
    (Ppu.Ppu.catch_up p n.toUInt64 v).2 = (dots n p v).2 := by
  have hsp := stepOf_pos p
  have hw := q.wrap
  have hn : n < 2 ^ 64 := by
    have : n * 1 ≤ n * (stepOf p).toNat := Nat.mul_le_mul_left _ hsp
    omega
  cases n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k =>
    have h0 : ((k + 1).toUInt64 == 0) = false := by
      cases h : (k + 1).toUInt64 == 0
      · rfl
      · have h2 := congrArg UInt64.toNat (beq_iff_eq.mp h)
        simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt hn] at h2
        cases h2
    have hsk : stepOf p * ((k + 1).toUInt64 - 1) = k.toUInt64 * stepOf p := by
      have : (k + 1).toUInt64 - 1 = k.toUInt64 := by simp
      rw [this, UInt64.mul_comm]
    have hm : (k + 1) * (stepOf p).toNat = k * (stepOf p).toNat + (stepOf p).toNat := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [hm] at hw
    -- the chip `catch_up` hands to its one dot: the clock moved, and `off_cycles`
    obtain ⟨off, ec⟩ : ∃ off : UInt64, Ppu.Ppu.catch_up p (k + 1).toUInt64 v =
        Ppu.Ppu.dot { p with toCore := { p.toCore with cc := p.cc + k.toUInt64 * stepOf p,
                                                       off_cycles := off } } v := by
      refine ⟨if p.lcdc &&& 0x80 == 0 then p.off_cycles + k.toUInt64 * stepOf p else p.off_cycles, ?_⟩
      unfold Ppu.Ppu.catch_up
      rw [if_neg (by rw [h0]; decide)]
      dsimp only
      rw [show (if p.ds then (2 : UInt64) else 1) = stepOf p from rfl, hsk]
      split <;> rfl
    let p' : Ppu := { p with toCore := { p.toCore with cc := p.cc + k.toUInt64 * stepOf p,
                                                       off_cycles := off } }
    have hcc : p'.cc.toNat = p.cc.toNat + k * (stepOf p).toNat :=
      clock_toNat p k (by omega)
    have sp : stepOf p' = stepOf p := rfl
    have q' : Lazy p' (0 + 1) := by
      refine ⟨?_, q.r717, q.pend, q.ly, q.sync, ?_⟩
      · intro on i hi
        have := q.ev on i hi
        show p'.cc.toNat + 0 * (stepOf p').toNat < _
        rw [Nat.zero_mul, Nat.add_zero, hcc]
        exact this
      · rw [sp, hcc, show (0 + 1 : Nat) = 1 from rfl, Nat.one_mul]
        omega
    have tk : target p' 1 = target p (k + 1) := by
      unfold target
      rw [sp]
      show satSub (p.cc + k.toUInt64 * stepOf p + (1 : Nat).toUInt64 * stepOf p) LAG = _
      have : (k + 1).toUInt64 = k.toUInt64 + 1 := by simp
      rw [this, UInt64.add_mul, UInt64.add_assoc, show (1 : Nat).toUInt64 = 1 from rfl]
    have ok' : PipeOk p' (0 + 1) := by
      intro h
      show Fits (stepOf p) p.fifo ∧ Good (target p' 1) (stepOf p) p.fifo
      rw [tk]; exact ok h
    have a := dots_view 0 p' v q' ok'
    have b := dots_view k p v q ok
    have d1 : dots (0 + 1) p' v = Ppu.Ppu.dot p' v := rfl
    have same : runTo p' (target p' (0 + 1)) (stepOf p') p'.fifo v
        = runTo p (target p (k + 1)) (stepOf p) p.fifo v := by
      show runTo p' (target p' 1) (stepOf p) p.fifo v = _
      rw [tk]
      exact runTo_same (p := p) (q := p')
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          position_congr rfl rfl rfl rfl⟩ _ _ _ _
    rw [same, d1] at a
    rw [ec, a.1, a.2, b.1, b.2]
    exact ⟨rfl, rfl⟩

/-- The same at single speed: only the pipeline's clock must not wrap. -/
theorem catch_up_pipe_lazy_single (p : Ppu) (n : Nat) (v : Video) (q : Lazy p n) (hds : p.ds = false)
    (hf : p.fifo.cc.toNat + 1 < 2 ^ 64) :
    (Ppu.Ppu.catch_up p n.toUInt64 v).1.fifo = (dots n p v).1.fifo ∧
    (Ppu.Ppu.catch_up p n.toUInt64 v).2 = (dots n p v).2 := by
  have e : stepOf p = 1 := by unfold stepOf; rw [hds]; rfl
  refine catch_up_pipe_lazy p n v q (fun _ => ⟨?_, Or.inr (Or.inl ?_)⟩)
  · unfold Fits; rw [e]; exact hf
  · rw [e]; exact aligned_single _ _

end Ratboy.Ppu.FifoSplit
