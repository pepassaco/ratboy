/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Hdma
import RatboyModel.Gb.Power
import RatboyCheck.Trace
/-! Replays `tools/consolecheck`'s operation streams on the Lean model of the console glue; the
output must be what the tool printed after each line's `|`. The input is the tool's with its
"oracle" values (what its PPU and APU would answer) after each operation; see
tests/test_consolecheck.py. -/

open Ratboy.Gb RatboyCheck.Trace

/-- A PPU that answers what the real one would, and holds VRAM, OAM and the compatibility latch. -/
structure OPpu where
  cgb : Bool
  vram : ByteArray
  oam : ByteArray
  compat : Bool := false
  rd : UInt8 := 0
  rb : Bool := false
  wb : Bool := false
  en : Bool := false
  lcd : Bool := false
  lcd_after : Bool := false
  req : Bool := false
  bank : UInt8 := 0
  /-- The write of this operation reached `write`. -/
  wrote : Bool := false

structure OApu where
  wrote : Bool := false
  rd : UInt8 := 0
  p12 : UInt8 := 0
  p34 : UInt8 := 0

def OPpu.new (cgb : Bool) : OPpu :=
  { cgb := cgb, vram := zeros (if cgb then 0x4000 else 0x2000), oam := zeros 160 }

instance : PpuPort OPpu where
  power_on := OPpu.new
  post_boot cgb _ _ _ := OPpu.new cgb
  read p _ := (p, p.rd)
  peek p _ := p.rd
  write p a _ := { p with wrote := true, lcd := if a == 0xFF40 then p.lcd_after else p.lcd }
  oam_read_blocked p := (p, p.rb)
  oam_write_blocked p := (p, p.wb)
  vram p := p.vram
  set_vram p v := { p with vram := v }
  oam p := p.oam
  set_oam p v := { p with oam := v }
  load_extra_oam p _ := p
  load_palettes p _ _ := p
  set_compat p on := { p with compat := p.compat || (on && p.cgb) }
  boot_lcd p _ := p
  sync_ahead p _ := p
  carry_output fresh _ := fresh

instance : ApuPort OApu where
  power_on _ _ := {}
  post_boot _ := {}
  boot_handover_after a _ _ := a
  read a _ := a.rd
  write a _ _ := { a with wrote := true }
  pcm12 a := a.p12
  pcm34 a := a.p34
  div_reset a := a



instance : DmaPpu OPpu where
  take_hdma_request p := ({ p with req := false }, p.req)
  enable_hdma p := { p with en := true }
  disable_hdma p := { p with en := false }
  hdma_enabled p := p.en
  hdma_period p := (p, false)
  lcd_on p := p.lcd
  set_oam_dma p _ := p
  dma_write p _ _ := p
  vram_bank p := p.bank
  set_hdma_in_progress p _ := p
  set_halted p _ := p
  set_stopped p _ := p
  set_double_speed p _ := p
  oam_bug p _ _ := p
  dot p := p
  vblank_started _ := false
  cc _ := 0
  irq_cc _ := 0
  irq_lines p := (p, 0)
  paint p _ := p

instance : ClockApu OApu where
  tick a := a
  set_double_speed a _ := a

abbrev M := Gb OPpu OApu

/-- The real DMA and HDMA functions of the model. -/
def hooks : BusHooks OPpu OApu := Hdma.hooks

/-! ## The state as bytes (the same order as the tool) -/

def putLe (out : ByteArray) (v bytes : Nat) : ByteArray :=
  (List.range bytes).foldl (fun o i => o.push (UInt8.ofNat (v / 256 ^ i % 256))) out

def putFlag (out : ByteArray) (v : Bool) : ByteArray := out.push (if v then 1 else 0)

def phaseNo : Ratboy.Cpu.Phase → UInt8
  | .fetch => 0 | .exec => 1 | .interrupt => 2 | .halted => 3 | .stopped => 4 | .locked => 5

def cpuBytes (gb : M) : ByteArray := Id.run do
  let c := gb.cpu
  let mut o : ByteArray := ⟨#[c.a, c.f, c.b, c.c, c.d, c.e, c.h, c.l]⟩
  o := putLe (putLe o c.sp.toNat 2) c.pc.toNat 2
  o := putFlag (putFlag (putFlag o c.ime) c.ime_scheduled) c.halt_bug
  o := o.push (phaseNo c.phase)
  o := match c.next with
    | .read a => putLe (o.push 0) a.toNat 2
    | .write a v => (putLe (o.push 1) a.toNat 2).push v
    | .idle => o.push 2
  o := ⟨o.data ++ #[c.opcode, c.cb_opcode, c.step, c.z, c.w, c.irq_latch]⟩
  o := match c.irq_ack with
    | some v => (o.push 1).push v
    | none => o.push 0
  o := putFlag o c.joypad_held
  o := match c.idu_addr with
    | some a => putLe (o.push 1) a.toNat 2
    | none => o.push 0
  return putFlag o c.gambatte_halt



def reloadNo : Ratboy.Timer.Reload → UInt8
  | .Idle => 0 | .Overflowed => 1 | .Reloaded => 2

def sourceNo : DmaSrc → UInt8
  | .Off => 0 | .Rom => 1 | .Sram => 2 | .Vram => 3 | .Wram => 4 | .Invalid => 5

def sourceOf (n : Nat) : DmaSrc :=
  match n with
  | 0 => .Off | 1 => .Rom | 2 => .Sram | 3 => .Vram | 4 => .Wram | _ => .Invalid

def deviceBytes (gb : M) : ByteArray := Id.run do
  let t := gb.timer
  let mut o := putLe ByteArray.empty t.counter.toNat 2
  o := ⟨o.data ++ #[t.tima, t.tma, t.tac, reloadNo t.reload, t.reload_t]⟩
  o := putFlag o t.irq_sent
  let s := gb.serial
  let d := gb.dma
  o := ⟨o.data ++ #[d.reg, d.pos, d.start_pos]⟩
  o := putFlag o d.running
  o := o.push (sourceNo d.src)
  o := putFlag o d.halted_before
  let h := gb.hdma
  o := putLe (putLe o h.src.toNat 2) h.dst.toNat 2
  o := (o.push h.ff55).push (match h.request with | .None => 0 | .Hblank => 1 | .General => 2)
  o := putFlag o h.off_active
  o := ⟨o.data ++ #[s.sb, s.sc]⟩
  o := putLe (putFlag o s.active) s.left.toNat 4
  o := putFlag (o.push s.cnt) s.fast
  return ⟨o.data ++ #[gb.joypad.select, gb.joypad.buttons, gb.joypad.lines]⟩

def consoleBytes (gb : M) : ByteArray := Id.run do
  let mut o : ByteArray := ⟨#[gb.ie, gb.iflag, gb.svbk, gb.key0]⟩
  o := putFlag (putFlag o gb.double_speed) gb.speed_armed
  o := putLe o gb.switch_pause.toNat 4
  o := putFlag (putFlag o gb.counter_reset_due) gb.stop_mode
  o := putLe o gb.stall.toNat 4
  o := putFlag (putFlag o gb.boot_mapped) gb.cgb_mode
  o := ⟨o.data ++ #[gb.ff72, gb.ff73, gb.ff74, gb.ff75, gb.rp]⟩
  o := putFlag o gb.powered
  o := putLe (o.push gb.tick_phase) gb.lcd_off_dots.toNat 4
  o := putFlag o gb.blank_lcd
  o := putLe (putLe o gb.counters.ticks.toNat 8) gb.counters.cycles.toNat 8
  return putLe (putLe o gb.counters.frames.toNat 8) gb.counters.resets.toNat 8

/-- FNV-1a of the parts, one after another (without joining them). -/
def fnvParts (parts : List ByteArray) : Nat :=
  (parts.foldl (fun h b => b.foldl (fun h x => (h ^^^ x.toUInt64) * 0x100000001b3) h)
    (0xcbf29ce484222325 : UInt64)).toNat

def fnv (b : ByteArray) : Nat := fnvParts [b]

def stateLine (gb : M) : String :=
  s!" {fnv (cpuBytes gb)} {fnvParts [gb.wram, gb.hram, gb.fea0]} {fnv (deviceBytes gb)} {fnv (consoleBytes gb)} {fnv gb.cart.key} {gb.boot_mapped} {gb.cgb_mode} {gb.iflag.toNat}"

def ppuLine (gb : M) : String :=
  s!" {fnv gb.ppu.vram} {fnv gb.ppu.oam} {gb.ppu.compat}"

/-! ## The operations -/

def busAccess (gb : M) (a : UInt16) (v : UInt8) (write : Bool) : M × String :=
  if write then
    let (gb, o) := cpu_write hooks gb a v {}
    (gb, " w" ++ String.join (o.serial.map fun b => s!" s{b.toNat}"))
  else
    let (gb, r) := cpu_read hooks gb a
    (gb, s!" r{r.toNat}")

def runSerial : Nat → M → Nat → M × Nat
  | 0, gb, d => (gb, d)
  | n + 1, gb, d =>
    let gb := { gb with timer := { gb.timer with counter := gb.timer.counter + 1 } }
    let (s, done) := gb.serial.tick
    let gb := { gb with serial := s, iflag := if done then gb.iflag ||| 0x08 else gb.iflag }
    runSerial n gb (if done then d + 1 else d)

def runTimer : Nat → M → M
  | 0, gb => gb
  | n + 1, gb =>
    let (t, e) := gb.timer.tick (Ratboy.Timer.apu_bit gb.double_speed) 0
    runTimer n { gb with timer := t, iflag := if e.irq then gb.iflag ||| 0x04 else gb.iflag }

def boundary (gb : M) (a : UInt16) (v : UInt8) : String :=
  let phase : Ratboy.Cpu.Phase := match v.toNat % 6 with
    | 0 => .fetch | 1 => .exec | 2 => .interrupt | 3 => .halted | 4 => .stopped | _ => .locked
  let gb : M := { gb with
    cpu := { gb.cpu with phase := phase, ime := v &&& 0x80 != 0 }
    stall := ((v >>> 6) &&& 1).toUInt32
    ie := a.toUInt8
    iflag := (a >>> 8).toUInt8 &&& 0x1F }
  s!" b{at_boundary gb}"

def dmaAccess (gb : M) (a : UInt16) (v : UInt8) : M × String :=
  let running := gb.dma.running
  let pos := gb.dma.pos
  let gb := { gb with dma := { gb.dma with running := true, pos := 7 } }
  let (gb, s) := busAccess gb (0xFE00 ||| (a &&& 0xFF)) v (v &&& 1 != 0)
  ({ gb with dma := { gb.dma with running := running, pos := pos } }, s)

def powerOff (buttons : UInt8) : Nat → M → M
  | 0, gb => gb
  | n + 1, gb =>
    powerOff buttons n (cycle (fun g o => (g, o)) gb { buttons := buttons, power := false } {}).1

def consoleOp (gb : M) (code : Nat) (a : UInt16) (v : UInt8) : M × String :=
  match code with
  | 0 => busAccess gb a v true
  | 1 => busAccess gb a v false
  | 2 => (gb, s!" k{(peek_plain gb a).toNat}")
  | 3 => (joypad_update { gb with joypad := { gb.joypad with buttons := v } }, "")
  | 4 => let (gb, d) := runSerial a.toNat gb 0; (gb, s!" d{d}")
  | 5 => (runTimer v.toNat gb, "")
  | 6 => (hard_reset gb, "")
  | 7 => (powerOff a.toUInt8 v.toNat gb, "")
  | 8 => let (gb, ran) := settle gb true; (gb, s!" p{ran}")
  | 9 => (gb, boundary gb a v)
  | 10 => dmaAccess gb a v
  | 11 => ({ gb with double_speed := v &&& 1 != 0 }, "")
  | _ => ({ gb with dma := { gb.dma with
      pos := UInt8.ofNat ((a &&& 0xFF).toNat % 162), reg := (a >>> 8).toUInt8,
      src := sourceOf (v.toNat % 6), running := v < 0xC0 } }, "")

/-! ## Cases -/

def pattern (seed : UInt8) (len : Nat) : ByteArray :=
  ⟨Array.ofFn (n := len) fun i => UInt8.ofNat (seed.toNat + i.val * 13 + i.val / 256)⟩

def image (cart_type ram_code cgb_flag seed : UInt8) : ByteArray :=
  (((pattern seed 0x8000).set! 0x143 cgb_flag).set! 0x147 cart_type).set! 0x149 ram_code

def initData (seed : UInt8) : InitData :=
  { wram := pattern seed 0x8000, vram := pattern (seed + 1) 0x4000, fe00 := pattern (seed + 2) 0x100,
    io := pattern (seed + 3) 0x100, bg_pal := pattern (seed + 4) 0x40,
    obj_pal := pattern (seed + 5) 0x40 }

def oamAt (gb : M) : UInt8 :=
  if gb.dma.pos.toNat < 160 then gb.ppu.oam.get! gb.dma.pos.toNat else 0

def routed (b : Bool) : String := if b then "W" else "N"

def step (gb : M) : Read (M × String) := do
  let code ← u8
  let a ← u16
  let v ← u8
  let pread ← u8
  let apu : OApu := { rd := ← u8, p12 := ← u8, p34 := ← u8 }
  let rb ← u8
  let wb ← u8
  let en ← u8
  let lcd ← u8
  let lcd_after ← u8
  let req ← u8
  let bank ← u8
  let oam ← u8
  let ppu : OPpu := { gb.ppu with
    rd := pread, rb := rb != 0, wb := wb != 0, en := en != 0, lcd := lcd != 0,
    lcd_after := lcd_after != 0, req := req != 0, bank := bank, wrote := false }
  let ppu : OPpu :=
    if gb.dma.pos.toNat < 160 then { ppu with oam := ppu.oam.set! gb.dma.pos.toNat oam } else ppu
  let gb : M := { gb with ppu := ppu, apu := apu }
  let resets := gb.counters.resets
  let (gb, s) := consoleOp gb code.toNat a v
  let line := s ++ stateLine gb
  let line := if gb.counters.resets != resets then line ++ ppuLine gb else line
  let line := if code == 0 then line ++ s!" {routed gb.ppu.wrote}{routed gb.apu.wrote}" else line
  pure (gb, if code.toNat ≤ 1 && gb.dma.busy then line ++ s!" o{(oamAt gb).toNat}" else line)

def consoleCase : Read (Array String) := do
  let cgb ← u8
  let counter ← u16
  let cart_type ← u8
  let ram_code ← u8
  let cgb_flag ← u8
  let rom_seed ← u8
  let init_seed ← u8
  let boot_len ← u16
  let boot_seed ← u8
  let count ← u16
  let config : PowerOn := { model := if cgb != 0 then .Cgb else .Dmg, counter := counter }
  match Ratboy.Cart.Cart.new (image cart_type ram_code cgb_flag rom_seed) with
  | .error _ =>
    for _ in [0:count.toNat * 16] do
      let _ ← u8
    pure #["refused\n"]
  | .ok cart =>
    let mut gb : M :=
      power_on cart (pattern boot_seed boot_len.toNat) (initData init_seed) config
    let mut out := #[stateLine gb ++ ppuLine gb ++ "\n"]
    for _ in [0:count.toNat] do
      let (gb', s) ← step gb
      gb := gb'
      out := out.push (s ++ "\n")
    pure out

/-- Writes each case's lines as soon as it is done. -/
partial def consoleCases (stdout : IO.FS.Stream) (c : Cursor) : IO Unit := do
  if c.pos < c.buf.size then
    let (out, c) := consoleCase.run c
    stdout.write (String.join out.toList).toUTF8
    consoleCases stdout c

def main : IO UInt32 := do
  let input ← (← IO.getStdin).readBinToEnd
  if input.size < 4 then return 2
  consoleCases (← IO.getStdout) { buf := input, pos := 4 }
  return 0
