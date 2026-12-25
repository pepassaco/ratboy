/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.HaltNat
/-! `halt_nat` for every function under `Render.update` and the events. -/

namespace Ratboy.Ppu
set_option maxHeartbeats 400000

-- leaves
halt_nat Core.push_pixel
halt_nat Render.m3_start_line_cycle
halt_nat Render.we_master_check_ly0
halt_nat Render.next_call
halt_nat Render.win_en
halt_nat Render.obj_en
halt_nat Render.vram_at
halt_nat Render.oam_at
halt_nat Render.shl_ds
halt_nat Render.tile_addr
halt_nat Render.tile_byte
halt_nat Render.bg_map_row
halt_nat Render.win_map_row
halt_nat Render.fetch_map
halt_nat Render.x0_sprite_wait
halt_nat Lycnt.line_time
halt_nat Lycnt.line_cycles
halt_nat Lycnt.frame_cycles
halt_nat Lycnt.next_line_cycle
halt_nat Lycnt.next_frame_cycle
halt_nat Lycnt.reset
halt_nat Lycnt.ly_event
halt_nat Render.next_m2_time
halt_nat Render.xpos_end
halt_nat Render.win_start_req
halt_nat Render.wx0_extra
halt_nat Render.skip_loop by 2
halt_nat Render.skip_pixels
halt_nat Palette.cgb_sp_color
-- sprites
halt_nat Sprites.to_pos_cycles
halt_nat Sprites.oam_src
halt_nat Sprites.copy_scanned_loop by 0
halt_nat Sprites.copy_scanned
halt_nat Sprites.reader_update
halt_nat Sprites.change
halt_nat Sprites.enable_display
halt_nat Sprites.inactive_after_enable
halt_nat Sprites.schedule
halt_nat Sprites.map_lines by 0
halt_nat Sprites.map_entries by 0
halt_nat Sprites.map_sprites
halt_nat Sprites.sort_shift by 2
halt_nat Sprites.sort_loop by 2
halt_nat Sprites.ensure_sorted
halt_nat Sprites.num_sprites
halt_nat Sprites.do_event
-- fast paths
halt_nat Render.cur
halt_nat Render.sprite_row_addr
halt_nat Fast.run_length
halt_nat Fast.map_addr
halt_nat Fast.map_attrib
halt_nat Fast.whole_tiles
halt_nat Fast.sprite_load
halt_nat Fast.tile_steps
halt_nat Fast.tile_state
-- render
halt_nat Render.m2_ly0
halt_nat Render.m2_lynon0_f0
halt_nat Render.m2_lynon0_f1
halt_nat Render.m3_start_f0
halt_nat Render.m3_start_f1_loop by 0
halt_nat Render.load_sprite_list_loop by 2
halt_nat Render.load_sprite_list
halt_nat Render.m3_start_f1
halt_nat Render.mix_loop by 1
halt_nat Render.mix_sprites
halt_nat Render.shift_loop by 1
halt_nat Render.shift_sprites
halt_nat Render.plot_pixel
halt_nat Render.skip_sprites_at_x by 0
halt_nat Render.plot_pixel_if_no_sprite
halt_nat Render.check_win
halt_nat Render.end_of_tile
halt_nat Render.tile_inc
halt_nat Render.plot_n by 0
halt_nat Render.whole_tile
halt_nat Render.tile_f0
halt_nat Render.tile_simple
halt_nat Render.tile_f2
halt_nat Render.tile_f4
private theorem tail_halt (p : Core) (hb : Bool) (endx : UInt8) (n : Nat)
    (ih : ∀ q, Render.tile_f5_loop endx n (setH hb q) = setH hb (Render.tile_f5_loop endx n q)) :
    (if (setH hb p).xpos == endx then
        if endx.toUInt32 < Render.XPOS_END then Render.next_call (setH hb p) 1 PState.Tile0
        else Render.xpos_end (setH hb p)
      else
        let q := { setH hb p with cycles := (setH hb p).cycles - 1 }
        if q.cycles < 0 then q else Render.tile_f5_loop endx n q) =
    setH hb (if p.xpos == endx then
        if endx.toUInt32 < Render.XPOS_END then Render.next_call p 1 PState.Tile0
        else Render.xpos_end p
      else
        let q := { p with cycles := p.cycles - 1 }
        if q.cycles < 0 then q else Render.tile_f5_loop endx n q) := by
  simp only [setH.xpos, setH_ite, Render.next_call_halt, Render.xpos_end_halt]
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  exact ite_congr rfl (fun _ => rfl) (fun _ => ih { p with cycles := p.cycles - 1 })

@[halt] theorem _root_.Ratboy.Ppu.Render.tile_f5_loop_halt (endx : UInt8) (n : Nat) (p : Core) (hb : Bool) :
    Render.tile_f5_loop endx n (setH hb p) = setH hb (Render.tile_f5_loop endx n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    unfold Render.tile_f5_loop
    simp only [Render.check_win_halt, setH1_fst, setH1_snd]
    rw [setH_ite]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    generalize (Render.check_win p).1 = q
    simp only [setH.sp_x, setH.next_sprite, setH.xpos, setH.cgb, Render.obj_en_halt]
    rw [setH_ite]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    have e : (if (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true then
          Render.skip_sprites_at_x 11 (setH hb q) else setH hb q) =
        setH hb (if (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true then
          Render.skip_sprites_at_x 11 q else q) := by
      rw [setH_ite, Render.skip_sprites_at_x_halt]
    rw [e, Render.plot_pixel_halt]
    exact tail_halt _ hb endx n ih
halt_nat Render.tile_f5
halt_nat Render.load_inc
halt_nat Render.load_f0
halt_nat Render.load_f1
halt_nat Render.load_byte
halt_nat Render.load_f3
halt_nat Render.load_f5
halt_nat Render.win_inc
halt_nat Render.win_f0
halt_nat Render.win_f2
halt_nat Render.win_f4
@[halt] theorem _root_.Ratboy.Ppu.Render.dispatch_state_halt (p : Core) (hb : Bool) :
    Render.dispatch_state (setH hb p) = setH hb (Render.dispatch_state p) := by
  unfold Render.dispatch_state
  simp only [setH.state]
  cases p.state <;> simp only [halt]
halt_nat Render.dispatch
halt_nat Render.run_loop by 0
halt_nat Render.run
halt_nat Render.update

end Ratboy.Ppu
