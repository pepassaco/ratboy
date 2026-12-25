/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.FlagNat
/-! `hf_nat` for every function under `Render.update` and the events. -/

namespace Ratboy.Ppu
set_option maxHeartbeats 400000

-- leaves
hf_nat Core.push_pixel
hf_nat Render.m3_start_line_cycle
hf_nat Render.we_master_check_ly0
hf_nat Render.next_call
hf_nat Render.win_en
hf_nat Render.obj_en
hf_nat Render.vram_at
hf_nat Render.oam_at
hf_nat Render.shl_ds
hf_nat Render.tile_addr
hf_nat Render.tile_byte
hf_nat Render.bg_map_row
hf_nat Render.win_map_row
hf_nat Render.fetch_map
hf_nat Render.x0_sprite_wait
hf_nat Lycnt.line_time
hf_nat Lycnt.line_cycles
hf_nat Lycnt.frame_cycles
hf_nat Lycnt.next_line_cycle
hf_nat Lycnt.next_frame_cycle
hf_nat Lycnt.reset
hf_nat Lycnt.ly_event
hf_nat Render.next_m2_time
hf_nat Render.xpos_end
hf_nat Render.win_start_req
hf_nat Render.wx0_extra
hf_nat Render.skip_loop by 2
hf_nat Render.skip_pixels
hf_nat Palette.cgb_sp_color
-- sprites
hf_nat Sprites.to_pos_cycles
hf_nat Sprites.oam_src
hf_nat Sprites.copy_scanned_loop by 0
hf_nat Sprites.copy_scanned
hf_nat Sprites.reader_update
hf_nat Sprites.change
hf_nat Sprites.enable_display
hf_nat Sprites.inactive_after_enable
hf_nat Sprites.schedule
hf_nat Sprites.map_lines by 0
hf_nat Sprites.map_entries by 0
hf_nat Sprites.map_sprites
hf_nat Sprites.sort_shift by 2
hf_nat Sprites.sort_loop by 2
hf_nat Sprites.ensure_sorted
hf_nat Sprites.num_sprites
hf_nat Sprites.do_event
-- fast paths
hf_nat Render.cur
hf_nat Render.sprite_row_addr
hf_nat Fast.run_length
hf_nat Fast.map_addr
hf_nat Fast.map_attrib
hf_nat Fast.whole_tiles
hf_nat Fast.sprite_load
hf_nat Fast.tile_steps
set_option maxHeartbeats 4000000 in
hf_nat Fast.tile_state
-- render
hf_nat Render.m2_ly0
hf_nat Render.m2_lynon0_f0
hf_nat Render.m2_lynon0_f1
hf_nat Render.m3_start_f0
hf_nat Render.m3_start_f1_loop by 0
hf_nat Render.load_sprite_list_loop by 2
hf_nat Render.load_sprite_list
hf_nat Render.m3_start_f1
hf_nat Render.mix_loop by 1
hf_nat Render.mix_sprites
hf_nat Render.shift_loop by 1
hf_nat Render.shift_sprites
hf_nat Render.plot_pixel
hf_nat Render.skip_sprites_at_x by 0
hf_nat Render.plot_pixel_if_no_sprite
hf_nat Render.check_win
hf_nat Render.end_of_tile
hf_nat Render.tile_inc
hf_nat Render.plot_n by 0
hf_nat Render.whole_tile
hf_nat Render.tile_f0
hf_nat Render.tile_simple
hf_nat Render.tile_f2
hf_nat Render.tile_f4
private theorem tail_hf (p : Core) (hb : HF) (endx : UInt8) (n : Nat)
    (ih : ∀ q, Render.tile_f5_loop endx n (setF hb q) = setF hb (Render.tile_f5_loop endx n q)) :
    (if (setF hb p).xpos == endx then
        if endx.toUInt32 < Render.XPOS_END then Render.next_call (setF hb p) 1 PState.Tile0
        else Render.xpos_end (setF hb p)
      else
        let q := { setF hb p with cycles := (setF hb p).cycles - 1 }
        if q.cycles < 0 then q else Render.tile_f5_loop endx n q) =
    setF hb (if p.xpos == endx then
        if endx.toUInt32 < Render.XPOS_END then Render.next_call p 1 PState.Tile0
        else Render.xpos_end p
      else
        let q := { p with cycles := p.cycles - 1 }
        if q.cycles < 0 then q else Render.tile_f5_loop endx n q) := by
  simp only [setF.xpos, setF_ite, Render.next_call_hf, Render.xpos_end_hf]
  refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
  exact ite_congr rfl (fun _ => rfl) (fun _ => ih { p with cycles := p.cycles - 1 })

@[hflag] theorem _root_.Ratboy.Ppu.Render.tile_f5_loop_hf (endx : UInt8) (n : Nat) (p : Core) (hb : HF) :
    Render.tile_f5_loop endx n (setF hb p) = setF hb (Render.tile_f5_loop endx n p) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    unfold Render.tile_f5_loop
    simp only [Render.check_win_hf, setF1_fst, setF1_snd]
    rw [setF_ite]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    generalize (Render.check_win p).1 = q
    simp only [setF.sp_x, setF.next_sprite, setF.xpos, setF.cgb, Render.obj_en_hf]
    rw [setF_ite]
    refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
    have e : (if (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true then
          Render.skip_sprites_at_x 11 (setF hb q) else setF hb q) =
        setF hb (if (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true then
          Render.skip_sprites_at_x 11 q else q) := by
      rw [setF_ite, Render.skip_sprites_at_x_hf]
    rw [e, Render.plot_pixel_hf]
    exact tail_hf _ hb endx n ih
hf_nat Render.tile_f5
hf_nat Render.load_inc
hf_nat Render.load_f0
hf_nat Render.load_f1
hf_nat Render.load_byte
hf_nat Render.load_f3
hf_nat Render.load_f5
hf_nat Render.win_inc
hf_nat Render.win_f0
hf_nat Render.win_f2
hf_nat Render.win_f4
@[hflag] theorem _root_.Ratboy.Ppu.Render.dispatch_state_hf (p : Core) (hb : HF) :
    Render.dispatch_state (setF hb p) = setF hb (Render.dispatch_state p) := by
  unfold Render.dispatch_state
  simp only [setF.state]
  cases p.state <;> simp only [hflag]
hf_nat Render.dispatch
hf_nat Render.run_loop by 0
hf_nat Render.run
hf_nat Render.update

end Ratboy.Ppu
