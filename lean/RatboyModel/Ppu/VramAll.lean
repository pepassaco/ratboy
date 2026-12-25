/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.VramNat
/-! `vram_nat` for the functions under the events that fetch nothing (the LY counter, the sprite
tables, the leaves of the renderer that read no VRAM). -/

namespace Ratboy.Ppu
open Ratboy.Ppu
set_option maxHeartbeats 400000

vram_nat Core.push_pixel
vram_nat Render.m3_start_line_cycle
vram_nat Render.we_master_check_ly0
vram_nat Render.next_call
vram_nat Render.win_en
vram_nat Render.obj_en
vram_nat Render.oam_at
vram_nat Render.shl_ds
vram_nat Render.x0_sprite_wait
vram_nat Lycnt.line_time
vram_nat Lycnt.line_cycles
vram_nat Lycnt.frame_cycles
vram_nat Lycnt.next_line_cycle
vram_nat Lycnt.next_frame_cycle
vram_nat Lycnt.reset
vram_nat Lycnt.ly_event
vram_nat Render.next_m2_time
vram_nat Render.xpos_end
vram_nat Render.win_start_req
vram_nat Render.wx0_extra
vram_nat Render.skip_loop by 2
vram_nat Render.skip_pixels
vram_nat Palette.cgb_sp_color
vram_nat Sprites.to_pos_cycles
vram_nat Sprites.oam_src
vram_nat Sprites.copy_scanned_loop by 0
vram_nat Sprites.copy_scanned
vram_nat Sprites.reader_update
vram_nat Sprites.change
vram_nat Sprites.enable_display
vram_nat Sprites.inactive_after_enable
vram_nat Sprites.schedule
vram_nat Sprites.map_lines by 0
vram_nat Sprites.map_entries by 0
vram_nat Sprites.map_sprites
vram_nat Sprites.sort_shift by 2
vram_nat Sprites.sort_loop by 2
vram_nat Sprites.ensure_sorted
vram_nat Sprites.num_sprites
vram_nat Sprites.do_event

end Ratboy.Ppu
