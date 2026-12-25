/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.OamNat
/-! `oam_nat` for every function under `Render.update` and the events. -/

namespace Ratboy.Ppu
open Ratboy.Ppu
set_option maxHeartbeats 400000

-- leaves
oam_nat Core.push_pixel
oam_nat Render.m3_start_line_cycle
oam_nat Render.we_master_check_ly0
oam_nat Render.next_call
oam_nat Render.win_en
oam_nat Render.obj_en
oam_nat Render.vram_at
oam_nat Render.shl_ds
oam_nat Render.tile_addr
oam_nat Render.tile_byte
oam_nat Render.bg_map_row
oam_nat Render.win_map_row
oam_nat Render.fetch_map
oam_nat Render.x0_sprite_wait
oam_nat Lycnt.line_time
oam_nat Lycnt.line_cycles
oam_nat Lycnt.frame_cycles
oam_nat Lycnt.next_line_cycle
oam_nat Lycnt.next_frame_cycle
oam_nat Lycnt.reset
oam_nat Lycnt.ly_event
oam_nat Render.next_m2_time
oam_nat Render.xpos_end
oam_nat Render.win_start_req
oam_nat Render.wx0_extra
oam_nat Render.skip_loop by 2
oam_nat Render.skip_pixels
oam_nat Palette.cgb_sp_color
-- sprites
oam_nat Sprites.to_pos_cycles
oam_nat Sprites.oam_src
oam_nat Sprites.copy_scanned_loop by 0
oam_nat Sprites.copy_scanned
oam_nat Sprites.reader_update
oam_nat Sprites.change
oam_nat Sprites.enable_display
oam_nat Sprites.inactive_after_enable
oam_nat Sprites.schedule
oam_nat Sprites.map_lines by 0
oam_nat Sprites.map_entries by 0
oam_nat Sprites.map_sprites
oam_nat Sprites.sort_shift by 2
oam_nat Sprites.sort_loop by 2
oam_nat Sprites.ensure_sorted
oam_nat Sprites.num_sprites
oam_nat Sprites.do_event
-- fast paths
oam_nat Render.cur
oam_nat Render.sprite_row_addr
oam_nat Fast.run_length
oam_nat Fast.map_addr
oam_nat Fast.map_attrib
oam_nat Fast.whole_tiles
oam_nat Fast.sprite_load
oam_nat Fast.tile_steps
oam_nat Fast.tile_state
-- render
oam_nat Render.m2_ly0
oam_nat Render.m2_lynon0_f0
oam_nat Render.m2_lynon0_f1
oam_nat Render.m3_start_f0
oam_nat Render.m3_start_f1_loop by 0
oam_nat Render.load_sprite_list_loop by 2
oam_nat Render.load_sprite_list
oam_nat Render.m3_start_f1
oam_nat Render.mix_loop by 1
oam_nat Render.mix_sprites
oam_nat Render.shift_loop by 1
oam_nat Render.shift_sprites
oam_nat Render.plot_pixel
oam_nat Render.skip_sprites_at_x by 0
oam_nat Render.plot_pixel_if_no_sprite
oam_nat Render.check_win
oam_nat Render.end_of_tile
oam_nat Render.tile_inc
oam_nat Render.plot_n by 0
oam_nat Render.whole_tile
oam_nat Render.tile_f0
oam_nat Render.tile_simple
oam_nat Render.tile_f2
oam_nat Render.tile_f4
private theorem tail_setO (p : Core) (ho : ByteArray) (endx : UInt8) (n : Nat)
    (ih : ∀ q, Render.tile_f5_loop endx n (setO ho q) = setO ho (Render.tile_f5_loop endx n q)) :
    (if (setO ho p).xpos == endx then
        if endx.toUInt32 < Render.XPOS_END then Render.next_call (setO ho p) 1 PState.Tile0
        else Render.xpos_end (setO ho p)
      else
        let q := { setO ho p with cycles := (setO ho p).cycles - 1 }
        if q.cycles < 0 then q else Render.tile_f5_loop endx n q) =
    setO ho (if p.xpos == endx then
        if endx.toUInt32 < Render.XPOS_END then Render.next_call p 1 PState.Tile0
        else Render.xpos_end p
      else
        let q := { p with cycles := p.cycles - 1 }
        if q.cycles < 0 then q else Render.tile_f5_loop endx n q) := by
  simp only [setO.xpos, setO_ite, Render.next_call_setO, Render.xpos_end_setO]
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  exact ite_congr rfl (fun _ => rfl) (fun _ => ih { p with cycles := p.cycles - 1 })

@[oamk] theorem _root_.Ratboy.Ppu.Render.tile_f5_loop_setO (endx : UInt8) (n : Nat) (p : Core) (ho : ByteArray) :
    Render.tile_f5_loop endx n (setO ho p) = setO ho (Render.tile_f5_loop endx n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    unfold Render.tile_f5_loop
    simp only [Render.check_win_setO, setO1_fst, setO1_snd]
    rw [setO_ite]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    generalize (Render.check_win p).1 = q
    simp only [setO.sp_x, setO.next_sprite, setO.xpos, setO.cgb, Render.obj_en_setO]
    rw [setO_ite]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    have e : (if (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true then
          Render.skip_sprites_at_x 11 (setO ho q) else setO ho q) =
        setO ho (if (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true then
          Render.skip_sprites_at_x 11 q else q) := by
      rw [setO_ite, Render.skip_sprites_at_x_setO]
    rw [e, Render.plot_pixel_setO]
    exact tail_setO _ ho endx n ih
oam_nat Render.tile_f5
oam_nat Render.load_inc
oam_nat Render.load_f0
oam_nat Render.load_f1
oam_nat Render.load_byte
oam_nat Render.load_f3
oam_nat Render.load_f5
oam_nat Render.win_inc
oam_nat Render.win_f0
oam_nat Render.win_f2
oam_nat Render.win_f4
@[oamk] theorem _root_.Ratboy.Ppu.Render.dispatch_state_setO (p : Core) (ho : ByteArray) :
    Render.dispatch_state (setO ho p) = setO ho (Render.dispatch_state p) := by
  unfold Render.dispatch_state
  simp only [setO.state]
  cases p.state <;> simp only [oamk]
oam_nat Render.dispatch
oam_nat Render.run_loop by 0
oam_nat Render.run
oam_nat Render.update

end Ratboy.Ppu
