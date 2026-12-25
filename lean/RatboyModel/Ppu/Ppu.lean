/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
-- Derived from Gambatte-Speedrun r717 libgambatte/src/video* (GPL-2.0-only),
-- Copyright (C) 2007 sinamas and contributors.
import RatboyModel.Ppu.OamBug
import RatboyModel.Ppu.Fifo
import RatboyModel.Ppu.State
/-! `impl Ppu` (`crates/ppu/src/lib.rt`): the operations the console calls. One Lean function per
Rattle method, same names (conventions: `Ppu/Types.lean`).

`dot` is split in two for the proofs: `dot_core` is everything but the pixel pipeline's run, and
`dot` is `dot_core` followed by `Fifo.run` when rendering is on; `Fifo.run` returns only the new
pipeline state (and pixels). -/

namespace Ratboy.Ppu.Ppu

open Ratboy.Ppu

/-- `Ppu::with_chip`. -/
def with_chip (chip : Chip) : Ppu :=
  let cgb := chip != .DmgB
  let vram_len := if cgb then 0x4000 else 0x2000
  let p : Ppu := {
    chip, cgb
    cgb_dmg := false
    cpu_halted := false
    oam_dma := false
    render := true
    r717_pixels := false
    accessed_oam_row := 0xFF
    cc := 0
    vram := bytes vram_len 0
    oam := bytes 160 0
    extra_oam := bytes 96 0
    bg_pal := bytes 64 0
    obj_pal := bytes 64 0
    dmg_colors := Array.replicate 12 0
    bg_palette := Array.replicate 32 0
    sp_palette := Array.replicate 32 0
    io_lcdc := 0
    io_stat := 0x80
    io_scy := 0
    io_scx := 0
    io_lyc := 0
    io_dma := 0
    io_bgp := 0xFC
    io_obp0 := 0
    io_obp1 := 0
    io_wy := 0
    io_wx := 0
    io_vbk := if cgb then 0xFE else 0xFF
    io_bcps := if cgb then 0xC0 else 0xFF
    io_ocps := if cgb then 0xC1 else 0xFF
    io_opri := if cgb then 0xFE else 0xFF
    vram_bank := 0
    stat_reg := 0
    ev := Array.replicate 8 DISABLED
    ev_ly := DISABLED
    ev_next := 0
    next_m0_time := 0
    ms_lyc := 0
    ms_stat := 0
    lyc_time := DISABLED
    lyc_src := 0
    lyc_stat_src := 0
    lyc_cur := 0
    lyc_stat_cur := 0
    ly := 0
    ly_time := LINE_CYCLES
    ds := false
    state := .M2Ly0
    now := 0
    last_m0_time := 0
    cycles := -4396
    tileword := 0
    ntileword := 0
    lcdc := 0
    scy := 0
    scx := 0
    wy := 0
    wy2 := 0
    wx := 0
    win_draw_state := 0
    wscx := 0
    win_ypos := 0xFF
    reg0 := 0
    reg1 := 0
    attrib := 0
    nattrib := 0
    xpos := 0
    endx := 0
    we_master := false
    sp_x := bytes 11 0
    sp_oampos := bytes 11 0
    sp_line := bytes 11 0
    sp_attrib := bytes 11 0
    sp_word := Array.replicate 11 0
    next_sprite := 0
    current_sprite := 0
    fb_line := 0
    oam_buf := bytes 80 0
    oam_lsbuf := Array.replicate 40 false
    oam_lu := 0
    oam_last_change := 0xFF
    large_sprites_src := false
    sprite_map := bytes 1440 0
    sprite_num := bytes 144 0x80
    irq := 0
    irq_time := DISABLED
    hdma_request := false
    hblank_edge := false
    vblank_edge := false
    off_cycles := 0
    pend_px := Array.replicate 32 0
    pend_n := 0
    fifo := Fifo.new }
  { p with toCore := Palette.power_on_palettes p.toCore }

/-- `Ppu::power_on`. -/
def power_on (cgb : Bool) : Ppu := with_chip (if cgb then .CgbC else .DmgB)

/-- The loop of `refresh_ev_next`. -/
def refresh_ev_next_go (p : Core) : Nat → Nat → UInt64 → UInt64
  | 0, _, m => m
  | n + 1, i, m => refresh_ev_next_go p n (i + 1) (if p.evAt i < m then p.evAt i else m)

/-- `refresh_ev_next`: recomputes the cache of the earliest event. -/
def refresh_ev_next (p : Core) : Core :=
  { p with ev_next := refresh_ev_next_go p NUM_EVENTS 0 p.ev_ly }

/-- `post_boot`. -/
def post_boot (cgb compat : Bool) (ly : UInt8) (dot : UInt16) : Ppu :=
  let p := power_on cgb
  let c := Lcd.post_boot p.toCore compat (ly.toUInt64 * LINE_CYCLES + dot.toUInt64)
  let p := { p with toCore := refresh_ev_next c }
  { p with fifo := Fifo.load_registers p p.fifo }

/-- The loop of `flush`. -/
def flush_go : Nat → Nat → Core → Video → Core × Video
  | 0, _, p, v => (p, v)
  | n + 1, i, p, v =>
    if i < p.pend_n.toNat then
      let w := p.pend_px.getD i 0
      let v := v.put (w &&& 0xFF).toUInt32 ((w >>> 8) &&& 0xFF).toUInt32 ((w >>> 16) &&& 0xFFFF).toUInt16
      flush_go n (i + 1) { p with pend_px := p.pend_px.set! i 0 } v
    else (p, v)

/-- `flush`: hands the queued pixels to `video`. -/
def flush (p : Core) (v : Video) : Core × Video :=
  let r := flush_go 256 0 p v
  ({ r.1 with pend_n := 0 }, r.2)

/-- `dot` without the pixel pipeline's run. -/
def dot_core (p : Core) (v : Video) : Core × Video :=
  let p := { p with hblank_edge := false, vblank_edge := false }
  let step : UInt64 := if p.ds then 2 else 1
  let p := { p with cc := p.cc + step }
  if p.lcdc &&& 0x80 == 0 then
    let oc := p.off_cycles + step
    let frame := if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES
    if oc ≥ frame then ({ p with off_cycles := 0, vblank_edge := true }, v)
    else ({ p with off_cycles := oc }, v)
  else
    let cc := p.cc
    let p := if cc < p.ev_next then Render.update p cc else refresh_ev_next (Lcd.update p cc)
    flush p v

/-- `dot`: runs one dot. -/
def dot (p : Ppu) (v : Video) : Ppu × Video :=
  let r := dot_core p.toCore v
  let p := { p with toCore := r.1 }
  if p.render then
    let f := Fifo.run p p.fifo r.2
    ({ p with fifo := f.1 }, f.2)
  else (p, r.2)

/-- `catch_up`: the same as `dots` calls of `dot`, for `dots` up to the distance to
`next_event_cc`. -/
def catch_up (p : Ppu) (dots : UInt64) (v : Video) : Ppu × Video :=
  if dots == 0 then (p, v)
  else
    let step : UInt64 := if p.ds then 2 else 1
    let skip := step * (dots - 1)
    let c := { p.toCore with cc := p.cc + skip }
    let c := if c.lcdc &&& 0x80 == 0 then { c with off_cycles := c.off_cycles + skip } else c
    dot { p with toCore := c } v

/-- The loop of `next_event_cc`. -/
def next_event_go (p : Core) : Nat → Nat → UInt64 → UInt64
  | 0, _, m => m
  | n + 1, i, m => next_event_go p n (i + 1) (if p.evAt i < m then p.evAt i else m)

/-- `next_event_cc`: the earliest clock at which a `dot` may change something the console reads
between dots. -/
def next_event_cc (p : Ppu) : UInt64 :=
  let step : UInt64 := if p.ds then 2 else 1
  if p.irq != 0 then p.cc + step
  else if p.lcdc &&& 0x80 == 0 then
    let frame := if p.ds then FRAME_CYCLES * 2 else FRAME_CYCLES
    p.cc + satSub frame p.off_cycles
  else next_event_go p.toCore NUM_EVENTS 0 DISABLED

/-- `sync_ahead`. -/
def sync_ahead (p : Ppu) (ahead : UInt8) (v : Video) : Ppu × Video :=
  let cc := p.cc + ahead.toUInt64
  let r := flush (refresh_ev_next (Lcd.update p.toCore cc)) v
  ({ p with toCore := r.1 }, r.2)

def is_cgb (p : Ppu) : Bool := p.cgb

/-- `irq_lines`: IF bits requested since the last call; clears them. -/
def irq_lines (p : Ppu) : Ppu × UInt8 := ({ p with irq := 0, irq_time := DISABLED }, p.irq)

def irq_cc (p : Ppu) : UInt64 := p.irq_time

def hblank_started (p : Ppu) : Bool := p.hblank_edge || p.hdma_request

def take_hdma_request (p : Ppu) : Ppu × Bool := ({ p with hdma_request := false }, p.hdma_request)

def vblank_started (p : Ppu) : Bool := p.vblank_edge

def next_mode1_irq_time (p : Ppu) : UInt64 := p.evAt EV_M1IRQ

def lcd_on (p : Ppu) : Bool := p.lcdc &&& 0x80 != 0

/-- `dma_write`: OAM DMA writes OAM[index], ignoring blocking. -/
def dma_write (p : Ppu) (index v : UInt8) : Ppu :=
  if index.toNat < 160 then { p with oam := p.oam.set! index.toNat v } else p

/-- `set_oam_dma`. -/
def set_oam_dma (p : Ppu) (active : Bool) : Ppu :=
  -- The pipeline's copy (`fifo.dma_t0`, `fifo.oam_old`) is taken first; nothing below reads it.
  let f := if active then { p.fifo with dma_t0 := p.cc, oam_old := p.oam } else p.fifo
  let cc := p.cc
  let c :=
    if active == p.oam_dma then p.toCore
    else
      let c := Lcd.update p.toCore cc
      let c := Sprites.oam_change_source c active cc
      let c := if c.lcdc &&& 0x80 != 0 then Lcd.set_ev c EV_SPRITEMAP (Sprites.schedule c cc) else c
      refresh_ev_next c
  { p with toCore := c, fifo := f }

/-- `vram_dma_write`: HDMA/GDMA writes a byte to VRAM in the bank VBK selects. -/
def vram_dma_write (p : Ppu) (offset : UInt16) (v : UInt8) : Ppu :=
  let base : Nat := if p.vram_bank != 0 && p.vram.size > 0x2000 then 0x2000 else 0
  { p with vram := p.vram.set! (base + (offset &&& 0x1FFF).toNat) v }

/-- `set_compat`. -/
def set_compat (p : Ppu) (on : Bool) : Ppu :=
  if on && p.cgb then { p with toCore := { Palette.copy_cgb_palettes_to_dmg p.toCore with cgb_dmg := true } }
  else p

/-- `set_double_speed`. -/
def set_double_speed (p : Ppu) (on : Bool) : Ppu :=
  if on == p.ds then p
  else
    let stop_cc := p.cc
    let at_ := if p.ds then stop_cc else stop_cc + 8
    let p := { p with toCore := refresh_ev_next (Lcd.speed_change p.toCore at_) }
    { p with fifo := Fifo.follow p p.fifo }

/-- `set_render`: headless mode off/on. -/
def set_render (p : Ppu) (on : Bool) : Ppu :=
  let p := if on && !p.render then { p with fifo := Fifo.follow p p.fifo } else p
  { p with render := on }

def set_halted (p : Ppu) (on : Bool) : Ppu := { p with cpu_halted := on }

def set_stopped (p : Ppu) (_on : Bool) : Ppu := p

def set_hdma_in_progress (p : Ppu) (_on : Bool) : Ppu := p

def enable_hdma (p : Ppu) : Ppu := { p with toCore := refresh_ev_next (Lcd.enable_hdma p.toCore) }

def disable_hdma (p : Ppu) : Ppu :=
  { p with toCore := refresh_ev_next (Lcd.set_ev p.toCore EV_HDMA DISABLED) }

def hdma_enabled (p : Ppu) : Bool := p.evAt EV_HDMA != DISABLED

def oam_bug (p : Ppu) (addr : UInt16) (kind : UInt8) : Ppu :=
  { p with toCore := refresh_ev_next (OamBug.trigger p.toCore addr kind) }

/-- `read`: a CPU read at the clock, with r717's side effects. -/
def read (p : Ppu) (addr : UInt16) : Ppu × UInt8 :=
  let r := Lcd.cpu_read p.toCore addr
  ({ p with toCore := refresh_ev_next r.1 }, r.2)

/-- `peek`: a side-effect-free read. -/
def peek (p : Ppu) (addr : UInt16) : UInt8 := (Lcd.cpu_read p.toCore addr).2

/-- `write`: a CPU write at the clock. -/
def write (p : Ppu) (addr : UInt16) (v : UInt8) : Ppu :=
  let p := { p with toCore := refresh_ev_next (Lcd.cpu_write p.toCore addr v) }
  if addr ≥ 0xFF40 && addr ≤ 0xFF4B then { p with fifo := Fifo.Queue.cpu_write p p.fifo addr v } else p

def write_timing (_p : Ppu) (_addr : UInt16) (_v : UInt8) : WriteTiming :=
  { glitch := false, glitch_at := 0, «at» := 0 }

def write_glitch (p : Ppu) (_addr : UInt16) (_v : UInt8) : Ppu := p

def hdma_period (p : Ppu) : Ppu × Bool :=
  let r := Lcd.is_hdma_period p.toCore p.cc
  ({ p with toCore := refresh_ev_next r.1 }, r.2)

def stat_mode (p : Ppu) : Ppu × UInt8 :=
  let r := Lcd.get_stat p.toCore p.io_lyc p.cc
  ({ p with toCore := refresh_ev_next r.1 }, r.2 &&& 3)

def oam_read_blocked (p : Ppu) : Ppu × Bool :=
  let r := Lcd.oam_readable p.toCore p.cc
  ({ p with toCore := refresh_ev_next r.1 }, !r.2)

def oam_write_blocked (p : Ppu) : Ppu × Bool :=
  let r := Lcd.oam_writable p.toCore p.cc
  ({ p with toCore := refresh_ev_next r.1 }, !r.2)

/-- The loop of `load_palettes`. -/
def load_palettes_go (bg obj : ByteArray) : Nat → Nat → Ppu → Ppu
  | 0, _, p => p
  | n + 1, i, p =>
    let p := if i < bg.size then { p with bg_pal := p.bg_pal.set! i (bg.get! i) } else p
    let p := if i < obj.size then { p with obj_pal := p.obj_pal.set! i (obj.get! i) } else p
    load_palettes_go bg obj n (i + 1) p

def load_palettes (p : Ppu) (bg obj : ByteArray) : Ppu :=
  let p := load_palettes_go bg obj 64 0 p
  { p with toCore := Palette.refresh_palettes p.toCore }

/-- `save_state`: every field as flat little-endian bytes, appended to `out`. -/
def save_state (p : Ppu) (out : ByteArray) : ByteArray :=
  out ++ (State.put { out := .empty, key := false, base := 0 } p).out

/-- `state::in_bounds`: the values the code indexes and subtracts with are in range. -/
def in_bounds (p : Ppu) : Bool :=
  decide (p.ly.toNat < 154) && decide (p.fifo.line.toNat < 154) && decide (p.fifo.dot.toNat < 456)
    && (List.range 144).all (fun i => decide ((p.sprite_num.get! i &&& 0x7F).toNat ≤ 10))
    && (List.range 1440).all (fun i => decide ((p.sprite_map.get! i).toNat ≤ 78))

/-- `state::close`: `t` at most 2^19 behind or ahead of `cc`. -/
def close (t cc : UInt64) : Bool := decide (t - cc + 524288 ≤ 1048576)

def close_or_off (t cc : UInt64) : Bool := t == DISABLED || close t cc

def not_ahead (t cc : UInt64) : Bool := t == DISABLED || decide (t ≤ cc) || decide (t - cc ≤ 524288)

/-- `state::ly_close`: the LY event is at its time, within a line of the clock. -/
def ly_close (ev_ly ly_time cc : UInt64) : Bool :=
  ev_ly == ly_time && decide (ly_time - cc + 1024 ≤ 2048)

/-- `state::times_ok`: the loaded times fit the clock. -/
def times_ok (p : Ppu) : Bool :=
  if decide (4611686018427387904 ≤ p.cc) || decide (2 * FRAME_CYCLES < p.off_cycles) then false
  else if p.render && !close p.fifo.cc p.cc then false
  else if p.lcdc &&& 0x80 == 0 then true
  else close p.now p.cc && ly_close p.ev_ly p.ly_time p.cc
    && close_or_off p.ev_next p.cc
    && (List.range 8).all (fun i => close_or_off (p.toCore.evAt i) p.cc)
    && not_ahead p.next_m0_time p.cc && not_ahead p.lyc_time p.cc && not_ahead p.irq_time p.cc

/-- `load_state`: reads what `save_state` wrote, from `bytes[at]`; the new PPU and offset, or
`none` (Rattle: `false`, `self` and `at` unchanged) on malformed input. A state with
`r717_pixels` set is malformed (the console never sets it), and so is one with more than 32
queued pixels or with a value `in_bounds` or a time `times_ok` refuses. -/
def load_state (p : Ppu) (bytes : ByteArray) (at_ : Nat) : Option (Ppu × Nat) :=
  match State.get p bytes at_ with
  | some (q, n) => if q.r717_pixels || decide (q.pend_n > 32) || !in_bounds q || !times_ok q then none else some (q, n)
  | none => none

/-- `key`: `save_state` without pure output, absolute times relative to `cc`. -/
def key (p : Ppu) (out : ByteArray) : ByteArray :=
  out ++ (State.put { out := .empty, key := true, base := p.cc } p).out

/-- The loop of `load_extra_oam`. -/
def load_extra_oam_go (b : ByteArray) : Nat → Nat → Ppu → Ppu
  | 0, _, p => p
  | n + 1, i, p =>
    if i < b.size then load_extra_oam_go b n (i + 1) { p with extra_oam := p.extra_oam.set! i (b.get! i) }
    else p

def load_extra_oam (p : Ppu) (b : ByteArray) : Ppu := load_extra_oam_go b 96 0 p

end Ratboy.Ppu.Ppu
