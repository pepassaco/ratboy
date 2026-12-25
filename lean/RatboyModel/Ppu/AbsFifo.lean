/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.AbsCore
/-! The Lean twin of `ppu_abs.fifo` (`crates/ppu/specs/PpuAbs.antt`): the model's pixel pipeline as
the specification's record. -/

namespace Ratboy.Ppu.PortLink

open RatboyModel.Spec
open Ratboy.Ppu

def absFifo (f : Fifo) : PpuState.PpuFifo :=
  {
    cc := f.cc.toNat
    line := f.line.toNat
    dot := f.dot.toNat
    synced := f.synced
    lcdc := f.lcdc.toNat
    scx := f.scx.toNat
    scy := f.scy.toNat
    bgp := f.bgp.toNat
    obp0 := f.obp0.toNat
    obp1 := f.obp1.toNat
    wy := f.wy.toNat
    wx := f.wx.toNat
    q_due := f.q_due.toList.map UInt64.toNat
    q_kind := bytes f.q_kind
    q_val := bytes f.q_val
    q_n := f.q_n.toNat
    lcdc_conflict_old := f.lcdc_conflict_old.toNat
    wx_just_changed := f.wx_just_changed
    tile_sel_glitch := f.tile_sel_glitch
    wy_check_pending := f.wy_check_pending
    wy_just_checked := f.wy_just_checked
    first_line := f.first_line
    wy_triggered := f.wy_triggered
    wx_triggered := f.wx_triggered
    window_y := f.window_y.toNat
    window_tile_x := f.window_tile_x.toNat
    window_is_being_fetched := f.window_is_being_fetched
    cgb_wx_glitch := f.cgb_wx_glitch
    disable_window_pixel_insertion_glitch := f.disable_window_pixel_insertion_glitch
    insert_bg_pixel := f.insert_bg_pixel
    win_pending := f.win_pending.toNat
    win_start_req := f.win_start_req
    n_vis := f.n_vis.toNat
    vis_idx := bytes f.vis_idx
    vis_x := bytes f.vis_x
    vis_y := bytes f.vis_y
    obj_tile := f.obj_tile.toNat
    obj_flags := f.obj_flags.toNat
    obj_addr := f.obj_addr.toNat
    obj_data := bytes f.obj_data
    during_object_fetch := f.during_object_fetch
    object_fetch_aborted := f.object_fetch_aborted
    fetcher_state := f.fetcher_state.toNat
    tile_index_addr := f.tile_index_addr.toNat
    tile_data_addr := f.tile_data_addr.toNat
    cur_tile := f.cur_tile.toNat
    cur_attr := f.cur_attr.toNat
    cur_data := bytes f.cur_data
    last_tileset := f.last_tileset
    data_for_sel_glitch := f.data_for_sel_glitch.toNat
    dma_t0 := f.dma_t0.toNat
    oam_old := bytes f.oam_old
    scan_y := f.scan_y.toNat
    scan_x := f.scan_x.toNat
    bg_px := bytes f.bg_px
    bg_pal := bytes f.bg_pal
    bg_pri := f.bg_pri.toList
    bg_read := f.bg_read.toNat
    bg_size := f.bg_size.toNat
    ob_px := bytes f.ob_px
    ob_pal := bytes f.ob_pal
    ob_pri := f.ob_pri.toList
    ob_order := bytes f.ob_order
    ob_read := f.ob_read.toNat
    ob_size := f.ob_size.toNat
    m3 := f.m3
    step := f.step.toNat
    wait := f.wait.toNat
    position_in_line := f.position_in_line.toNat
    lcd_x := f.lcd_x.toNat
    line_has_fractional_scrolling := f.line_has_fractional_scrolling
    last_color := f.last_color.toNat
    m3_end := f.m3_end.toNat }

end Ratboy.Ppu.PortLink
