/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Ppu
import RatboyModel.Machine.Classes
/-! The PPU model as the console and the whole machine use it: `instance : MachinePpu Unit`.

In Rattle the picture is not part of `Ppu`: the console passes its `Output::video` to every call that
can make pixels (`dot`, `sync_ahead`). The console interfaces (`PpuPort`, `DmaPpu`, `MachinePpu`)
have no video argument, so the instance is for `Unit`: the PPU and the picture it draws into
(`Output::video`). `frame` is that live buffer; the copy of the last completed frame is the host's
(src/main.rt). Nothing in `Unit.ppu`'s transitions reads `video`. -/

namespace Ratboy.Ppu

/-- The PPU with its picture. -/
structure Unit where
  ppu : Ppu
  video : Video

namespace Unit

def ofPpu (p : Ppu) : Unit := { ppu := p, video := Video.new }

def dot (u : Unit) : Unit :=
  let r := Ppu.dot u.ppu u.video
  { ppu := r.1, video := r.2 }

def dots : Nat → Ppu → Video → Ppu
  | 0, p, _ => p
  | n + 1, p, v =>
    let r := Ppu.dot p v
    dots n r.1 r.2

/-- `power.rt` `boot_ppu` from `set_render(false)` on: the dots draw into a scratch picture. -/
def boot_lcd (u : Unit) (n : Nat) : Unit :=
  let p := Ppu.write (Ppu.set_render u.ppu false) 0xFF40 0x91
  let p := dots n p Video.new
  let p := (Ppu.irq_lines p).1
  let p := (Ppu.take_hdma_request p).1
  { u with ppu := Ppu.set_render p true }

/-- `blit`'s painting (`crates/gb/src/clock.rt`): every entry of `Video::frame` becomes `colour`. -/
def paint (u : Unit) (colour : UInt16) : Unit :=
  { u with video := { u.video with frame := Array.replicate u.video.frame.size colour } }

def sync_ahead (u : Unit) (ahead : UInt8) : Unit :=
  let r := Ppu.sync_ahead u.ppu ahead u.video
  { u with ppu := r.1, video := r.2 }

/-- The picture survives a power cycle: in Rattle it is the host's `Output::video`, not part of the
PPU, so a fresh PPU after a power cycle keeps drawing into the old picture. Output only. -/
def carry_output (fresh old : Unit) : Unit := { fresh with video := old.video }

def map (u : Unit) (f : Ppu → Ppu) : Unit := { u with ppu := f u.ppu }

end Unit

open Ratboy.Gb Ratboy.Machine in
instance : MachinePpu Unit where
  power_on cgb := Unit.ofPpu (Ppu.power_on cgb)
  post_boot cgb compat ly dot := Unit.ofPpu (Ppu.post_boot cgb compat ly dot)
  read u a := let r := Ppu.read u.ppu a; ({ u with ppu := r.1 }, r.2)
  peek u a := Ppu.peek u.ppu a
  write u a v := u.map (Ppu.write · a v)
  oam_read_blocked u := let r := Ppu.oam_read_blocked u.ppu; ({ u with ppu := r.1 }, r.2)
  oam_write_blocked u := let r := Ppu.oam_write_blocked u.ppu; ({ u with ppu := r.1 }, r.2)
  vram u := u.ppu.vram
  set_vram u b := u.map ({ · with vram := b })
  oam u := u.ppu.oam
  set_oam u b := u.map ({ · with oam := b })
  load_extra_oam u b := u.map (Ppu.load_extra_oam · b)
  load_palettes u bg obj := u.map (Ppu.load_palettes · bg obj)
  set_compat u on := u.map (Ppu.set_compat · on)
  boot_lcd u n := u.boot_lcd n
  sync_ahead u n := u.sync_ahead n
  take_hdma_request u := let r := Ppu.take_hdma_request u.ppu; ({ u with ppu := r.1 }, r.2)
  enable_hdma u := u.map Ppu.enable_hdma
  disable_hdma u := u.map Ppu.disable_hdma
  hdma_enabled u := Ppu.hdma_enabled u.ppu
  hdma_period u := let r := Ppu.hdma_period u.ppu; ({ u with ppu := r.1 }, r.2)
  lcd_on u := Ppu.lcd_on u.ppu
  set_oam_dma u on := u.map (Ppu.set_oam_dma · on)
  dma_write u i v := u.map (Ppu.dma_write · i v)
  vram_bank u := u.ppu.vram_bank
  set_hdma_in_progress u on := u.map (Ppu.set_hdma_in_progress · on)
  set_halted u on := u.map (Ppu.set_halted · on)
  set_stopped u on := u.map (Ppu.set_stopped · on)
  set_double_speed u on := u.map (Ppu.set_double_speed · on)
  oam_bug u a k := u.map (Ppu.oam_bug · a k)
  dot u := u.dot
  vblank_started u := Ppu.vblank_started u.ppu
  cc u := u.ppu.cc
  irq_cc u := Ppu.irq_cc u.ppu
  irq_lines u := let r := Ppu.irq_lines u.ppu; ({ u with ppu := r.1 }, r.2)
  bg_pal u := if u.ppu.cgb then u.ppu.bg_pal else .empty
  obj_pal u := if u.ppu.cgb then u.ppu.obj_pal else .empty
  frame u := u.video.frame
  paint u c := u.paint c
  carry_output fresh old := Unit.carry_output fresh old

end Ratboy.Ppu
