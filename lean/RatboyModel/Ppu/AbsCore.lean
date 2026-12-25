/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Types
import RatboyModel.Spec.PpuState
/-! The Lean twin of `crates/ppu/specs/PpuAbs.antt`: the model's PPU core as the specification's
record. -/

namespace Ratboy.Ppu.PortLink

open RatboyModel.Spec
open Ratboy.Ppu

def bytes (b : ByteArray) : List Nat := b.data.toList.map UInt8.toNat

def absChip : Chip → PpuState.PpuChip
  | .DmgB => .ChipDmgB
  | .CgbC => .ChipCgbC
  | .CgbD => .ChipCgbD
  | .CgbE => .ChipCgbE

def absPState : PState → PpuState.PpuPState
  | .M2Ly0 => .PsM2Ly0
  | .M2LyNon0F0 => .PsM2LyNon0F0
  | .M2LyNon0F1 => .PsM2LyNon0F1
  | .M3StartF0 => .PsM3StartF0
  | .M3StartF1 => .PsM3StartF1
  | .Tile0 => .PsTile0
  | .Tile1 => .PsTile1
  | .Tile2 => .PsTile2
  | .Tile3 => .PsTile3
  | .Tile4 => .PsTile4
  | .Tile5 => .PsTile5
  | .Load0 => .PsLoad0
  | .Load1 => .PsLoad1
  | .Load2 => .PsLoad2
  | .Load3 => .PsLoad3
  | .Load4 => .PsLoad4
  | .Load5 => .PsLoad5
  | .Win0 => .PsWin0
  | .Win1 => .PsWin1
  | .Win2 => .PsWin2
  | .Win3 => .PsWin3
  | .Win4 => .PsWin4
  | .Win5 => .PsWin5

def absCore (p : Core) : PpuState.PpuCore :=
  {
    chip := absChip p.chip
    cgb := p.cgb
    cgb_dmg := p.cgb_dmg
    cpu_halted := p.cpu_halted
    oam_dma := p.oam_dma
    r717_pixels := p.r717_pixels
    accessed_oam_row := p.accessed_oam_row.toNat
    cc := p.cc.toNat
    vram := bytes p.vram
    oam := bytes p.oam
    extra_oam := bytes p.extra_oam
    bg_pal := bytes p.bg_pal
    obj_pal := bytes p.obj_pal
    dmg_colors := p.dmg_colors.toList.map UInt16.toNat
    bg_palette := p.bg_palette.toList.map UInt16.toNat
    sp_palette := p.sp_palette.toList.map UInt16.toNat
    io_lcdc := p.io_lcdc.toNat
    io_stat := p.io_stat.toNat
    io_scy := p.io_scy.toNat
    io_scx := p.io_scx.toNat
    io_lyc := p.io_lyc.toNat
    io_dma := p.io_dma.toNat
    io_bgp := p.io_bgp.toNat
    io_obp0 := p.io_obp0.toNat
    io_obp1 := p.io_obp1.toNat
    io_wy := p.io_wy.toNat
    io_wx := p.io_wx.toNat
    io_vbk := p.io_vbk.toNat
    io_bcps := p.io_bcps.toNat
    io_ocps := p.io_ocps.toNat
    io_opri := p.io_opri.toNat
    vram_bank := p.vram_bank.toNat
    stat_reg := p.stat_reg.toNat
    ev := p.ev.toList.map UInt64.toNat
    ev_ly := p.ev_ly.toNat
    ev_next := p.ev_next.toNat
    next_m0_time := p.next_m0_time.toNat
    ms_lyc := p.ms_lyc.toNat
    ms_stat := p.ms_stat.toNat
    lyc_time := p.lyc_time.toNat
    lyc_src := p.lyc_src.toNat
    lyc_stat_src := p.lyc_stat_src.toNat
    lyc_cur := p.lyc_cur.toNat
    lyc_stat_cur := p.lyc_stat_cur.toNat
    ly := p.ly.toNat
    ly_time := p.ly_time.toNat
    ds := p.ds
    state := absPState p.state
    now := p.now.toNat
    last_m0_time := p.last_m0_time.toNat
    cycles := p.cycles.toInt
    tileword := p.tileword.toNat
    ntileword := p.ntileword.toNat
    lcdc := p.lcdc.toNat
    scy := p.scy.toNat
    scx := p.scx.toNat
    wy := p.wy.toNat
    wy2 := p.wy2.toNat
    wx := p.wx.toNat
    win_draw_state := p.win_draw_state.toNat
    wscx := p.wscx.toNat
    win_ypos := p.win_ypos.toNat
    reg0 := p.reg0.toNat
    reg1 := p.reg1.toNat
    attrib := p.attrib.toNat
    nattrib := p.nattrib.toNat
    xpos := p.xpos.toNat
    endx := p.endx.toNat
    we_master := p.we_master
    sp_x := bytes p.sp_x
    sp_oampos := bytes p.sp_oampos
    sp_line := bytes p.sp_line
    sp_attrib := bytes p.sp_attrib
    sp_word := p.sp_word.toList.map UInt32.toNat
    next_sprite := p.next_sprite.toNat
    current_sprite := p.current_sprite.toNat
    fb_line := p.fb_line.toNat
    oam_buf := bytes p.oam_buf
    oam_lsbuf := p.oam_lsbuf.toList
    oam_lu := p.oam_lu.toNat
    oam_last_change := p.oam_last_change.toNat
    large_sprites_src := p.large_sprites_src
    sprite_map := bytes p.sprite_map
    sprite_num := bytes p.sprite_num
    irq := p.irq.toNat
    irq_time := p.irq_time.toNat
    hdma_request := p.hdma_request
    hblank_edge := p.hblank_edge
    vblank_edge := p.vblank_edge
    off_cycles := p.off_cycles.toNat
    pend_px := p.pend_px.toList.map UInt64.toNat
    pend_n := p.pend_n.toNat }

end Ratboy.Ppu.PortLink
