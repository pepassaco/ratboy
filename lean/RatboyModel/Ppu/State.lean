/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Types
/-! The flat state encoding of the PPU (`crates/ppu/src/state.rt`). The Rattle code has one walker
(`visit`) that writes (save, key) or reads (load); here the writer (`W`, `put_*`) and the reader
(`R`, `get_*`) are separate, field for field in the same order.

- save: every field, little-endian, absolute times as they are;
- key: the same walk without the render switches, `cc`, the pending pixels and the pixel pipeline,
  with absolute times as a marker byte (0 disabled, 1 zero, 2 relative) and the offset from `cc`;
- load: reads exactly what save wrote. Rattle's walker keeps reading after an error and the caller
  then drops the result; the reader here stops at the first error. Both give `false` and leave the
  PPU and the offset unchanged. -/

namespace Ratboy.Ppu.State

open Ratboy.Ppu

/-! ## Writing -/

/-- The writer's state (`St` with `reading = false`). -/
structure W where
  out : ByteArray
  key : Bool
  base : UInt64

def W.u8 (w : W) (v : UInt8) : W := { w with out := w.out.push v }

def W.b (w : W) (v : Bool) : W := w.u8 (if v then 1 else 0)

/-- `u64n` when writing: the low `n` bytes of `v`, from byte `i`. -/
def W.u64n_go (v : UInt64) : Nat → Nat → W → W
  | 0, _, w => w
  | n + 1, i, w => W.u64n_go v n (i + 1) (w.u8 (v >>> (8 * i).toUInt64).toUInt8)

def W.u64n (w : W) (v : UInt64) (n : Nat) : W := W.u64n_go v n 0 w

def W.u16 (w : W) (v : UInt16) : W := w.u64n v.toUInt64 2
def W.u32 (w : W) (v : UInt32) : W := w.u64n v.toUInt64 4
def W.u64 (w : W) (v : UInt64) : W := w.u64n v 8
def W.i64 (w : W) (v : Int64) : W := w.u64n v.toUInt64 8

/-- `time`: an absolute time; in a key a marker and the offset from `base`. -/
def W.time (w : W) (v : UInt64) : W :=
  if !w.key then w.u64 v
  else if v == DISABLED then w.u8 0
  else if v == 0 then w.u8 1
  else (w.u8 2).u64 (v - w.base)

def W.bytes (w : W) (v : ByteArray) : W := v.foldl (fun w x => w.u8 x) w
def W.bools (w : W) (v : Array Bool) : W := v.foldl (fun w x => w.b x) w
def W.u16s (w : W) (v : Array UInt16) : W := v.foldl (fun w x => w.u16 x) w
def W.u32s (w : W) (v : Array UInt32) : W := v.foldl (fun w x => w.u32 x) w
def W.u64s (w : W) (v : Array UInt64) : W := v.foldl (fun w x => w.u64 x) w
def W.times (w : W) (v : Array UInt64) : W := v.foldl (fun w x => w.time x) w

def chip_code : Chip → UInt8
  | .DmgB => 0
  | .CgbC => 1
  | .CgbD => 2
  | .CgbE => 3

def chip_of : UInt8 → Option Chip
  | 0 => some .DmgB
  | 1 => some .CgbC
  | 2 => some .CgbD
  | 3 => some .CgbE
  | _ => none

/-- `PSTATES`, in order. -/
def PSTATES : Array PState :=
  #[.M2Ly0, .M2LyNon0F0, .M2LyNon0F1, .M3StartF0, .M3StartF1, .Tile0, .Tile1, .Tile2, .Tile3,
    .Tile4, .Tile5, .Load0, .Load1, .Load2, .Load3, .Load4, .Load5, .Win0, .Win1, .Win2, .Win3,
    .Win4, .Win5]

def pstate_code : PState → UInt8
  | .M2Ly0 => 0 | .M2LyNon0F0 => 1 | .M2LyNon0F1 => 2 | .M3StartF0 => 3 | .M3StartF1 => 4
  | .Tile0 => 5 | .Tile1 => 6 | .Tile2 => 7 | .Tile3 => 8 | .Tile4 => 9 | .Tile5 => 10
  | .Load0 => 11 | .Load1 => 12 | .Load2 => 13 | .Load3 => 14 | .Load4 => 15 | .Load5 => 16
  | .Win0 => 17 | .Win1 => 18 | .Win2 => 19 | .Win3 => 20 | .Win4 => 21 | .Win5 => 22

def put_memories (w : W) (p : Ppu) : W :=
  let w := w.u32 p.vram.size.toUInt32
  let w := w.bytes p.vram
  let w := w.bytes p.oam
  let w := w.bytes p.extra_oam
  let w := w.bytes p.bg_pal
  let w := w.bytes p.obj_pal
  let w := w.u16s p.dmg_colors
  let w := w.u16s p.bg_palette
  w.u16s p.sp_palette

def put_registers (w : W) (p : Ppu) : W :=
  let w := w.u8 p.io_lcdc
  let w := w.u8 p.io_stat
  let w := w.u8 p.io_scy
  let w := w.u8 p.io_scx
  let w := w.u8 p.io_lyc
  let w := w.u8 p.io_dma
  let w := w.u8 p.io_bgp
  let w := w.u8 p.io_obp0
  let w := w.u8 p.io_obp1
  let w := w.u8 p.io_wy
  let w := w.u8 p.io_wx
  let w := w.u8 p.io_vbk
  let w := w.u8 p.io_bcps
  let w := w.u8 p.io_ocps
  let w := w.u8 p.io_opri
  w.u8 p.vram_bank

def put_lcd (w : W) (p : Ppu) : W :=
  let w := w.u8 p.stat_reg
  let w := w.times p.ev
  let w := w.time p.ev_ly
  let w := w.time p.ev_next
  let w := w.time p.next_m0_time
  let w := w.u8 p.ms_lyc
  let w := w.u8 p.ms_stat
  let w := w.time p.lyc_time
  let w := w.u8 p.lyc_src
  let w := w.u8 p.lyc_stat_src
  let w := w.u8 p.lyc_cur
  let w := w.u8 p.lyc_stat_cur
  let w := w.u8 p.ly
  let w := w.time p.ly_time
  w.b p.ds

def put_render_state (w : W) (p : Ppu) : W :=
  let w := w.u8 (pstate_code p.state)
  let w := w.time p.now
  let w := w.time p.last_m0_time
  let w := w.i64 p.cycles
  let w := w.u32 p.tileword
  let w := w.u32 p.ntileword
  let w := w.u8 p.lcdc
  let w := w.u8 p.scy
  let w := w.u8 p.scx
  let w := w.u8 p.wy
  let w := w.u8 p.wy2
  let w := w.u8 p.wx
  let w := w.u8 p.win_draw_state
  let w := w.u8 p.wscx
  let w := w.u8 p.win_ypos
  let w := w.u8 p.reg0
  let w := w.u8 p.reg1
  let w := w.u8 p.attrib
  let w := w.u8 p.nattrib
  let w := w.u8 p.xpos
  let w := w.u8 p.endx
  w.b p.we_master

def put_sprite_state (w : W) (p : Ppu) : W :=
  let w := w.bytes p.sp_x
  let w := w.bytes p.sp_oampos
  let w := w.bytes p.sp_line
  let w := w.bytes p.sp_attrib
  let w := w.u32s p.sp_word
  let w := w.u8 p.next_sprite
  let w := w.u8 p.current_sprite
  let w := w.u8 p.fb_line
  let w := w.bytes p.oam_buf
  let w := w.bools p.oam_lsbuf
  let w := w.time p.oam_lu
  let w := w.u8 p.oam_last_change
  let w := w.b p.large_sprites_src
  let w := w.bytes p.sprite_map
  w.bytes p.sprite_num

def put_fifo_window_objects (w : W) (f : Fifo) : W :=
  let w := w.b f.wy_triggered
  let w := w.b f.wx_triggered
  let w := w.u8 f.window_y
  let w := w.u8 f.window_tile_x
  let w := w.b f.window_is_being_fetched
  let w := w.b f.cgb_wx_glitch
  let w := w.b f.disable_window_pixel_insertion_glitch
  let w := w.b f.insert_bg_pixel
  let w := w.u8 f.win_pending
  let w := w.b f.win_start_req
  let w := w.u8 f.n_vis
  let w := w.bytes f.vis_idx
  let w := w.bytes f.vis_x
  let w := w.bytes f.vis_y
  let w := w.u8 f.obj_tile
  let w := w.u8 f.obj_flags
  let w := w.u16 f.obj_addr
  let w := w.bytes f.obj_data
  let w := w.b f.during_object_fetch
  w.b f.object_fetch_aborted

def put_fifo_pipeline (w : W) (f : Fifo) : W :=
  let w := w.u8 f.fetcher_state
  let w := w.u16 f.tile_index_addr
  let w := w.u16 f.tile_data_addr
  let w := w.u8 f.cur_tile
  let w := w.u8 f.cur_attr
  let w := w.bytes f.cur_data
  let w := w.b f.last_tileset
  let w := w.u8 f.data_for_sel_glitch
  let w := w.u64 f.dma_t0
  let w := w.bytes f.oam_old
  let w := w.u8 f.scan_y
  let w := w.u8 f.scan_x
  let w := w.bytes f.bg_px
  let w := w.bytes f.bg_pal
  let w := w.bools f.bg_pri
  let w := w.u8 f.bg_read
  let w := w.u8 f.bg_size
  let w := w.bytes f.ob_px
  let w := w.bytes f.ob_pal
  let w := w.bools f.ob_pri
  let w := w.bytes f.ob_order
  let w := w.u8 f.ob_read
  let w := w.u8 f.ob_size
  let w := w.b f.m3
  let w := w.u8 f.step
  let w := w.u16 f.wait
  let w := w.u8 f.position_in_line
  let w := w.u8 f.lcd_x
  let w := w.b f.line_has_fractional_scrolling
  let w := w.u16 f.last_color
  w.u16 f.m3_end

def put_fifo (w : W) (f : Fifo) : W :=
  let w := w.u64 f.cc
  let w := w.u8 f.line
  let w := w.u16 f.dot
  let w := w.b f.synced
  let w := w.u8 f.lcdc
  let w := w.u8 f.scx
  let w := w.u8 f.scy
  let w := w.u8 f.bgp
  let w := w.u8 f.obp0
  let w := w.u8 f.obp1
  let w := w.u8 f.wy
  let w := w.u8 f.wx
  let w := w.u64s f.q_due
  let w := w.bytes f.q_kind
  let w := w.bytes f.q_val
  let w := w.u8 f.q_n
  let w := w.u8 f.lcdc_conflict_old
  let w := w.b f.wx_just_changed
  let w := w.b f.tile_sel_glitch
  let w := w.b f.wy_check_pending
  let w := w.b f.wy_just_checked
  let w := w.b f.first_line
  let w := put_fifo_window_objects w f
  put_fifo_pipeline w f

/-- `visit` when writing (save or key). -/
def put (w : W) (p : Ppu) : W :=
  let w := w.u8 (chip_code p.chip)
  let w := w.b p.cgb
  let w := w.b p.cgb_dmg
  let w := w.b p.cpu_halted
  let w := w.b p.oam_dma
  let w := if !w.key then ((w.b p.render).b p.r717_pixels).u64 p.cc else w
  let w := w.u8 p.accessed_oam_row
  let w := put_memories w p
  let w := put_registers w p
  let w := put_lcd w p
  let w := put_render_state w p
  let w := put_sprite_state w p
  let w := w.u8 p.irq
  let w := w.time p.irq_time
  let w := w.b p.hdma_request
  let w := w.b p.hblank_edge
  let w := w.b p.vblank_edge
  let w := w.u64 p.off_cycles
  if !w.key then put_fifo ((w.u64s p.pend_px).u8 p.pend_n) p.fifo else w

/-! ## Reading -/

/-- A reader: the bytes and the position; `none` on malformed input. -/
abbrev R (α : Type) := ByteArray → Nat → Option (α × Nat)

instance : Monad R where
  pure a := fun _ at_ => some (a, at_)
  bind x f := fun b at_ =>
    match x b at_ with
    | none => none
    | some (a, at') => f a b at'

def R.fail : R α := fun _ _ => none

def R.u8 : R UInt8 := fun b at_ => if at_ < b.size then some (b.get! at_, at_ + 1) else none

def R.b : R Bool := do
  let x ← R.u8
  if x > 1 then R.fail else pure (x == 1)

def R.u64n_go : Nat → Nat → UInt64 → R UInt64
  | 0, _, x => pure x
  | n + 1, i, x => do
    let v ← R.u8
    R.u64n_go n (i + 1) (x ||| (v.toUInt64 <<< (8 * i).toUInt64))

def R.u64n (n : Nat) : R UInt64 := R.u64n_go n 0 0

def R.u16 : R UInt16 := do return (← R.u64n 2).toUInt16
def R.u32 : R UInt32 := do return (← R.u64n 4).toUInt32
def R.u64 : R UInt64 := R.u64n 8
def R.i64 : R Int64 := do return (← R.u64n 8).toInt64

/-- `n` items read by `r`, in order. -/
def R.many_go (r : R α) : Nat → Array α → R (Array α)
  | 0, acc => pure acc
  | n + 1, acc => do
    let x ← r
    R.many_go r n (acc.push x)

def R.many (r : R α) (n : Nat) : R (Array α) := R.many_go r n #[]

def R.bytes (n : Nat) : R ByteArray := do return ⟨← R.many R.u8 n⟩

def get_fifo_window_objects (f : Fifo) : R Fifo := do
  let wy_triggered ← R.b
  let wx_triggered ← R.b
  let window_y ← R.u8
  let window_tile_x ← R.u8
  let window_is_being_fetched ← R.b
  let cgb_wx_glitch ← R.b
  let disable_window_pixel_insertion_glitch ← R.b
  let insert_bg_pixel ← R.b
  let win_pending ← R.u8
  let win_start_req ← R.b
  let n_vis ← R.u8
  if n_vis > 10 then R.fail else
  let vis_idx ← R.bytes 10
  let vis_x ← R.bytes 10
  let vis_y ← R.bytes 10
  let obj_tile ← R.u8
  let obj_flags ← R.u8
  let obj_addr ← R.u16
  let obj_data ← R.bytes 2
  let during_object_fetch ← R.b
  let object_fetch_aborted ← R.b
  pure { f with wy_triggered, wx_triggered, window_y, window_tile_x, window_is_being_fetched,
                cgb_wx_glitch, disable_window_pixel_insertion_glitch, insert_bg_pixel, win_pending,
                win_start_req, n_vis, vis_idx, vis_x, vis_y, obj_tile, obj_flags, obj_addr, obj_data,
                during_object_fetch, object_fetch_aborted }

def get_fifo_pipeline (f : Fifo) : R Fifo := do
  let fetcher_state ← R.u8
  let tile_index_addr ← R.u16
  let tile_data_addr ← R.u16
  let cur_tile ← R.u8
  let cur_attr ← R.u8
  let cur_data ← R.bytes 2
  let last_tileset ← R.b
  let data_for_sel_glitch ← R.u8
  let dma_t0 ← R.u64
  let oam_old ← R.bytes 160
  let scan_y ← R.u8
  let scan_x ← R.u8
  let bg_px ← R.bytes 8
  let bg_pal ← R.bytes 8
  let bg_pri ← R.many R.b 8
  let bg_read ← R.u8
  let bg_size ← R.u8
  let ob_px ← R.bytes 8
  let ob_pal ← R.bytes 8
  let ob_pri ← R.many R.b 8
  let ob_order ← R.bytes 8
  let ob_read ← R.u8
  let ob_size ← R.u8
  let m3 ← R.b
  let step ← R.u8
  let wait ← R.u16
  let position_in_line ← R.u8
  let lcd_x ← R.u8
  let line_has_fractional_scrolling ← R.b
  let last_color ← R.u16
  let m3_end ← R.u16
  if bg_read > 7 || bg_size > 8 || ob_read > 7 || ob_size > 8 then R.fail else
  pure { f with fetcher_state, tile_index_addr, tile_data_addr, cur_tile, cur_attr, cur_data,
                last_tileset, data_for_sel_glitch, dma_t0, oam_old, scan_y, scan_x, bg_px, bg_pal,
                bg_pri, bg_read, bg_size, ob_px, ob_pal, ob_pri, ob_order, ob_read, ob_size, m3, step,
                wait, position_in_line, lcd_x, line_has_fractional_scrolling, last_color, m3_end }

def get_fifo (f : Fifo) : R Fifo := do
  let cc ← R.u64
  let line ← R.u8
  let dot ← R.u16
  let synced ← R.b
  let lcdc ← R.u8
  let scx ← R.u8
  let scy ← R.u8
  let bgp ← R.u8
  let obp0 ← R.u8
  let obp1 ← R.u8
  let wy ← R.u8
  let wx ← R.u8
  let q_due ← R.many R.u64 16
  let q_kind ← R.bytes 16
  let q_val ← R.bytes 16
  let q_n ← R.u8
  if q_n > 16 then R.fail else
  let lcdc_conflict_old ← R.u8
  let wx_just_changed ← R.b
  let tile_sel_glitch ← R.b
  let wy_check_pending ← R.b
  let wy_just_checked ← R.b
  let first_line ← R.b
  let f := { f with cc, line, dot, synced, lcdc, scx, scy, bgp, obp0, obp1, wy, wx, q_due, q_kind,
                    q_val, q_n, lcdc_conflict_old, wx_just_changed, tile_sel_glitch,
                    wy_check_pending, wy_just_checked, first_line }
  let f ← get_fifo_window_objects f
  get_fifo_pipeline f

def get_memories (p : Ppu) : R Ppu := do
  let n ← R.u32
  if n != 0x2000 && n != 0x4000 then R.fail else
  let vram ← R.bytes n.toNat
  let oam ← R.bytes 160
  let extra_oam ← R.bytes 96
  let bg_pal ← R.bytes 64
  let obj_pal ← R.bytes 64
  let dmg_colors ← R.many R.u16 12
  let bg_palette ← R.many R.u16 32
  let sp_palette ← R.many R.u16 32
  pure { p with vram, oam, extra_oam, bg_pal, obj_pal, dmg_colors, bg_palette, sp_palette }

def get_registers (p : Ppu) : R Ppu := do
  let io_lcdc ← R.u8
  let io_stat ← R.u8
  let io_scy ← R.u8
  let io_scx ← R.u8
  let io_lyc ← R.u8
  let io_dma ← R.u8
  let io_bgp ← R.u8
  let io_obp0 ← R.u8
  let io_obp1 ← R.u8
  let io_wy ← R.u8
  let io_wx ← R.u8
  let io_vbk ← R.u8
  let io_bcps ← R.u8
  let io_ocps ← R.u8
  let io_opri ← R.u8
  let vram_bank ← R.u8
  pure { p with io_lcdc, io_stat, io_scy, io_scx, io_lyc, io_dma, io_bgp, io_obp0, io_obp1, io_wy,
                io_wx, io_vbk, io_bcps, io_ocps, io_opri, vram_bank }

def get_lcd (p : Ppu) : R Ppu := do
  let stat_reg ← R.u8
  let ev ← R.many R.u64 8
  let ev_ly ← R.u64
  let ev_next ← R.u64
  let next_m0_time ← R.u64
  let ms_lyc ← R.u8
  let ms_stat ← R.u8
  let lyc_time ← R.u64
  let lyc_src ← R.u8
  let lyc_stat_src ← R.u8
  let lyc_cur ← R.u8
  let lyc_stat_cur ← R.u8
  let ly ← R.u8
  let ly_time ← R.u64
  let ds ← R.b
  pure { p with stat_reg, ev, ev_ly, ev_next, next_m0_time, ms_lyc, ms_stat, lyc_time, lyc_src,
                lyc_stat_src, lyc_cur, lyc_stat_cur, ly, ly_time, ds }

def get_render_state (p : Ppu) : R Ppu := do
  let st ← R.u8
  if st.toNat ≥ 23 then R.fail else
  let now ← R.u64
  let last_m0_time ← R.u64
  let cycles ← R.i64
  let tileword ← R.u32
  let ntileword ← R.u32
  let lcdc ← R.u8
  let scy ← R.u8
  let scx ← R.u8
  let wy ← R.u8
  let wy2 ← R.u8
  let wx ← R.u8
  let win_draw_state ← R.u8
  let wscx ← R.u8
  let win_ypos ← R.u8
  let reg0 ← R.u8
  let reg1 ← R.u8
  let attrib ← R.u8
  let nattrib ← R.u8
  let xpos ← R.u8
  let endx ← R.u8
  let we_master ← R.b
  pure { p with state := PSTATES.getD st.toNat .M2Ly0, now, last_m0_time, cycles, tileword,
                ntileword, lcdc, scy, scx, wy, wy2, wx, win_draw_state, wscx, win_ypos, reg0, reg1,
                attrib, nattrib, xpos, endx, we_master }

def get_sprite_state (p : Ppu) : R Ppu := do
  let sp_x ← R.bytes 11
  let sp_oampos ← R.bytes 11
  let sp_line ← R.bytes 11
  let sp_attrib ← R.bytes 11
  let sp_word ← R.many R.u32 11
  let next_sprite ← R.u8
  let current_sprite ← R.u8
  let fb_line ← R.u8
  let oam_buf ← R.bytes 80
  let oam_lsbuf ← R.many R.b 40
  let oam_lu ← R.u64
  let oam_last_change ← R.u8
  let large_sprites_src ← R.b
  let sprite_map ← R.bytes 1440
  let sprite_num ← R.bytes 144
  pure { p with sp_x, sp_oampos, sp_line, sp_attrib, sp_word, next_sprite, current_sprite, fb_line,
                oam_buf, oam_lsbuf, oam_lu, oam_last_change, large_sprites_src, sprite_map,
                sprite_num }

/-- `visit` when reading. -/
def get (p : Ppu) : R Ppu := do
  let chip ← R.u8
  let some chip := chip_of chip | R.fail
  let cgb ← R.b
  let cgb_dmg ← R.b
  let cpu_halted ← R.b
  let oam_dma ← R.b
  let render ← R.b
  let r717_pixels ← R.b
  let cc ← R.u64
  let accessed_oam_row ← R.u8
  let p := { p with chip, cgb, cgb_dmg, cpu_halted, oam_dma, render, r717_pixels, cc,
                    accessed_oam_row }
  let p ← get_memories p
  let p ← get_registers p
  let p ← get_lcd p
  let p ← get_render_state p
  let p ← get_sprite_state p
  let irq ← R.u8
  let irq_time ← R.u64
  let hdma_request ← R.b
  let hblank_edge ← R.b
  let vblank_edge ← R.b
  let off_cycles ← R.u64
  let pend_px ← R.many R.u64 32
  let pend_n ← R.u8
  let fifo ← get_fifo p.fifo
  pure { p with irq, irq_time, hdma_request, hblank_edge, vblank_edge, off_cycles, pend_px, pend_n,
                fifo }

end Ratboy.Ppu.State
