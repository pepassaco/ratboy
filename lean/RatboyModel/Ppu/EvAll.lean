/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.EvNat
/-! `ev_nat` for every function under `Render.update` and the events. -/

namespace Ratboy.Ppu
set_option maxHeartbeats 400000

-- leaves
ev_nat Core.push_pixel
ev_nat Render.m3_start_line_cycle
ev_nat Render.we_master_check_ly0
ev_nat Render.next_call
ev_nat Render.win_en
ev_nat Render.obj_en
ev_nat Render.vram_at
ev_nat Render.oam_at
ev_nat Render.shl_ds
ev_nat Render.tile_addr
ev_nat Render.tile_byte
ev_nat Render.bg_map_row
ev_nat Render.win_map_row
ev_nat Render.fetch_map
ev_nat Render.x0_sprite_wait
ev_nat Lycnt.line_time
ev_nat Lycnt.line_cycles
ev_nat Lycnt.frame_cycles
ev_nat Lycnt.next_line_cycle
ev_nat Lycnt.next_frame_cycle
ev_nat Lycnt.reset
ev_nat Lycnt.ly_event
ev_nat Render.next_m2_time
ev_nat Render.xpos_end
ev_nat Render.win_start_req
ev_nat Render.wx0_extra
ev_nat Render.skip_loop by 2
ev_nat Render.skip_pixels
ev_nat Palette.cgb_sp_color
-- sprites
ev_nat Sprites.to_pos_cycles
ev_nat Sprites.oam_src
ev_nat Sprites.copy_scanned_loop by 0
ev_nat Sprites.copy_scanned
ev_nat Sprites.reader_update
ev_nat Sprites.change
ev_nat Sprites.enable_display
ev_nat Sprites.inactive_after_enable
ev_nat Sprites.schedule
ev_nat Sprites.map_lines by 0
ev_nat Sprites.map_entries by 0
ev_nat Sprites.map_sprites
ev_nat Sprites.sort_shift by 2
ev_nat Sprites.sort_loop by 2
ev_nat Sprites.ensure_sorted
ev_nat Sprites.num_sprites
ev_nat Sprites.do_event
-- fast paths
ev_nat Render.cur
ev_nat Render.sprite_row_addr
ev_nat Fast.run_length
ev_nat Fast.map_addr
ev_nat Fast.map_attrib
ev_nat Fast.whole_tiles
ev_nat Fast.sprite_load
ev_nat Fast.tile_steps
ev_nat Fast.tile_state
-- render
ev_nat Render.m2_ly0
ev_nat Render.m2_lynon0_f0
ev_nat Render.m2_lynon0_f1
ev_nat Render.m3_start_f0
ev_nat Render.m3_start_f1_loop by 0
ev_nat Render.load_sprite_list_loop by 2
ev_nat Render.load_sprite_list
ev_nat Render.m3_start_f1
ev_nat Render.mix_loop by 1
ev_nat Render.mix_sprites
ev_nat Render.shift_loop by 1
ev_nat Render.shift_sprites
ev_nat Render.plot_pixel
ev_nat Render.skip_sprites_at_x by 0
ev_nat Render.plot_pixel_if_no_sprite
ev_nat Render.check_win
ev_nat Render.end_of_tile
ev_nat Render.tile_inc
ev_nat Render.plot_n by 0
ev_nat Render.whole_tile
ev_nat Render.tile_f0
ev_nat Render.tile_simple
ev_nat Render.tile_f2
ev_nat Render.tile_f4
private theorem tail_evn (p : Core) (hb : UInt64 × UInt64) (endx : UInt8) (n : Nat)
    (ih : ∀ q, Render.tile_f5_loop endx n (setE hb q) = setE hb (Render.tile_f5_loop endx n q)) :
    (if (setE hb p).xpos == endx then
        if endx.toUInt32 < Render.XPOS_END then Render.next_call (setE hb p) 1 PState.Tile0
        else Render.xpos_end (setE hb p)
      else
        let q := { setE hb p with cycles := (setE hb p).cycles - 1 }
        if q.cycles < 0 then q else Render.tile_f5_loop endx n q) =
    setE hb (if p.xpos == endx then
        if endx.toUInt32 < Render.XPOS_END then Render.next_call p 1 PState.Tile0
        else Render.xpos_end p
      else
        let q := { p with cycles := p.cycles - 1 }
        if q.cycles < 0 then q else Render.tile_f5_loop endx n q) := by
  simp only [setE.xpos, setE_ite, Render.next_call_evn, Render.xpos_end_evn]
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  exact ite_congr rfl (fun _ => rfl) (fun _ => ih { p with cycles := p.cycles - 1 })

@[evn] theorem _root_.Ratboy.Ppu.Render.tile_f5_loop_evn (endx : UInt8) (n : Nat) (p : Core) (hb : UInt64 × UInt64) :
    Render.tile_f5_loop endx n (setE hb p) = setE hb (Render.tile_f5_loop endx n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    unfold Render.tile_f5_loop
    simp only [Render.check_win_evn, setE1_fst, setE1_snd]
    rw [setE_ite]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    generalize (Render.check_win p).1 = q
    simp only [setE.sp_x, setE.next_sprite, setE.xpos, setE.cgb, Render.obj_en_evn]
    rw [setE_ite]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    have e : (if (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true then
          Render.skip_sprites_at_x 11 (setE hb q) else setE hb q) =
        setE hb (if (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true then
          Render.skip_sprites_at_x 11 q else q) := by
      rw [setE_ite, Render.skip_sprites_at_x_evn]
    rw [e, Render.plot_pixel_evn]
    exact tail_evn _ hb endx n ih
ev_nat Render.tile_f5
ev_nat Render.load_inc
ev_nat Render.load_f0
ev_nat Render.load_f1
ev_nat Render.load_byte
ev_nat Render.load_f3
ev_nat Render.load_f5
ev_nat Render.win_inc
ev_nat Render.win_f0
ev_nat Render.win_f2
ev_nat Render.win_f4
@[evn] theorem _root_.Ratboy.Ppu.Render.dispatch_state_evn (p : Core) (hb : UInt64 × UInt64) :
    Render.dispatch_state (setE hb p) = setE hb (Render.dispatch_state p) := by
  unfold Render.dispatch_state
  simp only [setE.state]
  cases p.state <;> simp only [evn]
ev_nat Render.dispatch
ev_nat Render.run_loop by 0
ev_nat Render.run
ev_nat Render.update

end Ratboy.Ppu
