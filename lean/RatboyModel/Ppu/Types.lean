/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/video* (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
/-! The display unit's data (`crates/ppu/src/lib.rt`, `fifo.rt`): `Ppu`, `Fifo`, `Video`, the
constants, and the small accessors several modules share.

Conventions of the PPU model (`lean/RatboyModel/Ppu/`), so that it can be audited side by side with
the Rattle code and linked to it later (docs/lean.md):

- One Lean function per Rattle function, same name, in the namespace of its module:
  `lcd.rt` → `Ratboy.Ppu.Lcd`, `render.rt` → `Ratboy.Ppu.Render`, `fifo/line.rt` →
  `Ratboy.Ppu.Fifo.Line`, … The methods of `impl Ppu` (lib.rt) are `Ratboy.Ppu.Ppu.*` (dot notation),
  except `Ppu::cc()`, which is the field accessor `Ppu.cc`.
- `p: &mut Ppu` becomes an argument and a result: `f (p : Ppu) … : Ppu`, or `Ppu × T` when the
  Rattle function also returns `T`; `p: &Ppu` is an argument only. `video: &mut Video` is an argument
  after `p` and a result after the `Ppu`: `Ppu × Video` (× `T`).
- The pixel pipeline (`fifo.rt`, `fifo/*.rt`) never writes a field of `Ppu` other than `p.fifo` (it
  reads the rest). Its functions therefore take `(p : Ppu) (f : Fifo)` and return the new `Fifo`
  (with the `Video` and a value where the Rattle function has them): `p.fifo.x` in Rattle is `f.x`
  here. That the timing core never depends on it is then a matter of types (`Ppu/Render*.lean`
  theorems).
- `u8`, `u16`, `u32`, `u64`, `i64` are `UInt8`, `UInt16`, `UInt32`, `UInt64`, `Int64`; `usize` is
  `Nat`. Rattle aborts where `+ - *` overflow or an index is out of range; the Lean operations wrap and
  `get!` gives 0. They agree on every run that does not abort (the differential tests check runs;
  `crates/ppu` is meant never to abort).
- `[u8; N]` and `Vec<u8>` are `ByteArray`; other arrays are `Array`. `while` loops are structural
  recursion on a fuel argument (`Nat`) that bounds the iterations.
-/

namespace Ratboy.Ppu

def WIDTH : Nat := 160
def HEIGHT : Nat := 144
def LINE_CYCLES : UInt64 := 456
def LINES_PER_FRAME : UInt64 := 154
def VRES : UInt64 := 144
def FRAME_CYCLES : UInt64 := 70224
@[noinline] def DISABLED : UInt64 := 0xFFFFFFFFFFFFFFFF

def EV_ONESHOT_STATIRQ : Nat := 0
def EV_ONESHOT_UPDATEWY2 : Nat := 1
def EV_M1IRQ : Nat := 2
def EV_LYCIRQ : Nat := 3
def EV_SPRITEMAP : Nat := 4
def EV_HDMA : Nat := 5
def EV_M2IRQ : Nat := 6
def EV_M0IRQ : Nat := 7
def NUM_EVENTS : Nat := 8

/-- A byte array of `n` copies of `v`. -/
def bytes (n : Nat) (v : UInt8) : ByteArray := ⟨Array.replicate n v⟩

/-- The picture leaving the PPU. Output only: never read back by the machine. -/
structure Video where
  frame : Array UInt16
  pixels : UInt64

namespace Video

def new : Video := { frame := Array.replicate 23040 0, pixels := 0 }

def put (v : Video) (x y : UInt32) (color : UInt16) : Video :=
  if x.toNat < WIDTH ∧ y.toNat < HEIGHT then
    let i := y.toNat * WIDTH + x.toNat
    { frame := v.frame.set! i color, pixels := v.pixels + 1 }
  else v

end Video

inductive Chip where
  | DmgB
  | CgbC
  | CgbD
  | CgbE
deriving Repr, DecidableEq, Inhabited

inductive PState where
  | M2Ly0
  | M2LyNon0F0
  | M2LyNon0F1
  | M3StartF0
  | M3StartF1
  | Tile0
  | Tile1
  | Tile2
  | Tile3
  | Tile4
  | Tile5
  | Load0
  | Load1
  | Load2
  | Load3
  | Load4
  | Load5
  | Win0
  | Win1
  | Win2
  | Win3
  | Win4
  | Win5
deriving Repr, DecidableEq, Inhabited

/-! ## The pixel pipeline's state (`fifo.rt` `Fifo`) -/

structure Fifo where
  cc : UInt64
  line : UInt8
  dot : UInt16
  synced : Bool
  lcdc : UInt8
  scx : UInt8
  scy : UInt8
  bgp : UInt8
  obp0 : UInt8
  obp1 : UInt8
  wy : UInt8
  wx : UInt8
  q_due : Array UInt64
  q_kind : ByteArray
  q_val : ByteArray
  q_n : UInt8
  lcdc_conflict_old : UInt8
  wx_just_changed : Bool
  tile_sel_glitch : Bool
  wy_check_pending : Bool
  wy_just_checked : Bool
  first_line : Bool
  wy_triggered : Bool
  wx_triggered : Bool
  window_y : UInt8
  window_tile_x : UInt8
  window_is_being_fetched : Bool
  cgb_wx_glitch : Bool
  disable_window_pixel_insertion_glitch : Bool
  insert_bg_pixel : Bool
  win_pending : UInt8
  win_start_req : Bool
  n_vis : UInt8
  vis_idx : ByteArray
  vis_x : ByteArray
  vis_y : ByteArray
  obj_tile : UInt8
  obj_flags : UInt8
  obj_addr : UInt16
  obj_data : ByteArray
  during_object_fetch : Bool
  object_fetch_aborted : Bool
  fetcher_state : UInt8
  tile_index_addr : UInt16
  tile_data_addr : UInt16
  cur_tile : UInt8
  cur_attr : UInt8
  cur_data : ByteArray
  last_tileset : Bool
  data_for_sel_glitch : UInt8
  dma_t0 : UInt64
  oam_old : ByteArray
  scan_y : UInt8
  scan_x : UInt8
  bg_px : ByteArray
  bg_pal : ByteArray
  bg_pri : Array Bool
  bg_read : UInt8
  bg_size : UInt8
  ob_px : ByteArray
  ob_pal : ByteArray
  ob_pri : Array Bool
  ob_order : ByteArray
  ob_read : UInt8
  ob_size : UInt8
  m3 : Bool
  step : UInt8
  wait : UInt16
  position_in_line : UInt8
  lcd_x : UInt8
  line_has_fractional_scrolling : Bool
  last_color : UInt16
  m3_end : UInt16

namespace Fifo

/-- `Fifo::new`. -/
def new : Fifo where
  cc := 0
  line := 0
  dot := 0
  synced := false
  lcdc := 0
  scx := 0
  scy := 0
  bgp := 0xFC
  obp0 := 0
  obp1 := 0
  wy := 0
  wx := 0
  q_due := Array.replicate 16 0
  q_kind := bytes 16 0
  q_val := bytes 16 0
  q_n := 0
  lcdc_conflict_old := 0
  wx_just_changed := false
  tile_sel_glitch := false
  wy_check_pending := false
  wy_just_checked := false
  first_line := false
  wy_triggered := false
  wx_triggered := false
  window_y := 0xFF
  window_tile_x := 0
  window_is_being_fetched := false
  cgb_wx_glitch := false
  disable_window_pixel_insertion_glitch := false
  insert_bg_pixel := false
  win_pending := 0
  win_start_req := false
  n_vis := 0
  vis_idx := bytes 10 0
  vis_x := bytes 10 0
  vis_y := bytes 10 0
  obj_tile := 0
  obj_flags := 0
  obj_addr := 0
  obj_data := bytes 2 0
  during_object_fetch := false
  object_fetch_aborted := false
  fetcher_state := 0
  tile_index_addr := 0
  tile_data_addr := 0
  cur_tile := 0
  cur_attr := 0
  cur_data := bytes 2 0
  last_tileset := false
  data_for_sel_glitch := 0
  dma_t0 := 0
  oam_old := bytes 160 0
  scan_y := 0
  scan_x := 0
  bg_px := bytes 8 0
  bg_pal := bytes 8 0
  bg_pri := Array.replicate 8 false
  bg_read := 0
  bg_size := 0
  ob_px := bytes 8 0
  ob_pal := bytes 8 0
  ob_pri := Array.replicate 8 false
  ob_order := bytes 8 0
  ob_read := 0
  ob_size := 0
  m3 := false
  step := 0
  wait := 0
  position_in_line := 0xF0
  lcd_x := 0
  line_has_fractional_scrolling := false
  last_color := 0
  m3_end := 0

end Fifo

instance : Inhabited Fifo := ⟨Fifo.new⟩

/-! ## The chip (`lib.rt` `Ppu`)

`Ppu` is `Core` (every field the timing core reads or writes) plus the render switch and the pixel
pipeline, which the timing core never reads: its functions take and return `Core`. -/

structure Core where
  -- What the console fixes
  chip : Chip
  cgb : Bool
  cgb_dmg : Bool
  cpu_halted : Bool
  oam_dma : Bool
  r717_pixels : Bool
  accessed_oam_row : UInt8
  -- Clock
  cc : UInt64
  -- Memories
  vram : ByteArray
  oam : ByteArray
  extra_oam : ByteArray
  bg_pal : ByteArray
  obj_pal : ByteArray
  dmg_colors : Array UInt16
  bg_palette : Array UInt16
  sp_palette : Array UInt16
  -- Register values as read back
  io_lcdc : UInt8
  io_stat : UInt8
  io_scy : UInt8
  io_scx : UInt8
  io_lyc : UInt8
  io_dma : UInt8
  io_bgp : UInt8
  io_obp0 : UInt8
  io_obp1 : UInt8
  io_wy : UInt8
  io_wx : UInt8
  io_vbk : UInt8
  io_bcps : UInt8
  io_ocps : UInt8
  io_opri : UInt8
  vram_bank : UInt8
  -- LCD
  stat_reg : UInt8
  ev : Array UInt64
  ev_ly : UInt64
  ev_next : UInt64
  next_m0_time : UInt64
  ms_lyc : UInt8
  ms_stat : UInt8
  lyc_time : UInt64
  lyc_src : UInt8
  lyc_stat_src : UInt8
  lyc_cur : UInt8
  lyc_stat_cur : UInt8
  -- LyCounter
  ly : UInt8
  ly_time : UInt64
  ds : Bool
  -- PPU proper
  state : PState
  now : UInt64
  last_m0_time : UInt64
  cycles : Int64
  tileword : UInt32
  ntileword : UInt32
  lcdc : UInt8
  scy : UInt8
  scx : UInt8
  wy : UInt8
  wy2 : UInt8
  wx : UInt8
  win_draw_state : UInt8
  wscx : UInt8
  win_ypos : UInt8
  reg0 : UInt8
  reg1 : UInt8
  attrib : UInt8
  nattrib : UInt8
  xpos : UInt8
  endx : UInt8
  we_master : Bool
  sp_x : ByteArray
  sp_oampos : ByteArray
  sp_line : ByteArray
  sp_attrib : ByteArray
  sp_word : Array UInt32
  next_sprite : UInt8
  current_sprite : UInt8
  fb_line : UInt8
  -- SpriteMapper / OamReader
  oam_buf : ByteArray
  oam_lsbuf : Array Bool
  oam_lu : UInt64
  oam_last_change : UInt8
  large_sprites_src : Bool
  sprite_map : ByteArray
  sprite_num : ByteArray
  -- Signals for the console
  irq : UInt8
  irq_time : UInt64
  hdma_request : Bool
  hblank_edge : Bool
  vblank_edge : Bool
  off_cycles : UInt64
  pend_px : Array UInt64
  pend_n : UInt8

structure Ppu extends Core where
  render : Bool
  fifo : Fifo

/-- `WriteTiming` (kept for the console's interface). -/
structure WriteTiming where
  glitch : Bool
  glitch_at : Int8
  «at» : Int8
deriving Repr, DecidableEq

/-! ## Accessors used across modules (`render.rt`) -/

namespace Render

/-- `render::shl_ds`. -/
def shl_ds (p : Core) (x : UInt64) : UInt64 := if p.ds then x + x else x

/-- `render::vram_at`. -/
def vram_at (p : Core) (i : Nat) : UInt8 := if i < p.vram.size then p.vram.get! i else 0

/-- `render::oam_at`: OAM, or Gambatte's 0xFF page while OAM DMA runs. -/
def oam_at (p : Core) (i : Nat) : UInt8 := if p.oam_dma || i ≥ 160 then 0xFF else p.oam.get! i

end Render

/-- `ev[i]` (index out of range: `DISABLED`; never happens). -/
def Core.evAt (p : Core) (i : Nat) : UInt64 := p.ev.getD i DISABLED

/-- Rattle `a.saturating_sub(b)` on `u64`. -/
def satSub (a b : UInt64) : UInt64 := if a ≥ b then a - b else 0

/-- Rattle `a.min(b)` / `a.max(b)`. -/
def umin (a b : UInt64) : UInt64 := if a ≤ b then a else b
def umax (a b : UInt64) : UInt64 := if a ≥ b then a else b

end Ratboy.Ppu
