/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Clock
import RatboyModel.Cart.Save
/-! `ratboy-dma-check`: replays the traces of `tools/dmacheck` (the real console) on the model of
`RatboyModel/Gb/Clock.lean` and requires the same state after every M-cycle. See
`tools/dmacheck/src/main.rt` for the format. -/

open Ratboy Ratboy.Gb Ratboy.Timer

abbrev W := Array UInt32

def flagW (b : Bool) : UInt32 := if b then 1 else 0

def phaseCode : Cpu.Phase → UInt32
  | .fetch => 0 | .exec => 1 | .interrupt => 2 | .halted => 3 | .stopped => 4 | .locked => 5

def phaseOf : Nat → Cpu.Phase
  | 0 => .fetch | 1 => .exec | 2 => .interrupt | 3 => .halted | 4 => .stopped | _ => .locked

def srcCode : DmaSrc → UInt32
  | .Off => 0 | .Rom => 1 | .Sram => 2 | .Vram => 3 | .Wram => 4 | .Invalid => 5

def srcOf : Nat → DmaSrc
  | 0 => .Off | 1 => .Rom | 2 => .Sram | 3 => .Vram | 4 => .Wram | _ => .Invalid

def reqCode : Request → UInt32
  | .None => 0 | .Hblank => 1 | .General => 2

def reqOf : Nat → Request
  | 0 => .None | 1 => .Hblank | _ => .General

def reloadCode : Reload → UInt32
  | .Idle => 0 | .Overflowed => 1 | .Reloaded => 2

def reloadOf : Nat → Reload
  | 0 => .Idle | 1 => .Overflowed | _ => .Reloaded

/-! ## The PPU of the replay

What the real PPU does on its own comes from the trace; the console's calls act on this record. -/

structure OPpu where
  cgb_mode : Bool := false
  vram : ByteArray := ByteArray.empty
  oam : ByteArray := ByteArray.empty
  lcd : Bool := false
  enabled : Bool := false
  request : Bool := false
  period : Bool := false
  enable_req : Bool := false
  oam_dma : Bool := false
  bank : UInt8 := 0
  now : UInt64 := 0
  lcdc_written : Bool := false

def OPpu.vram_at (p : OPpu) (addr : UInt16) : Nat :=
  (if p.bank != 0 && decide (p.vram.size > 0x2000) then 0x2000 else 0) + (addr &&& 0x1FFF).toNat

def OPpu.read (p : OPpu) (addr : UInt16) : UInt8 :=
  if addr ≥ 0x8000 && addr < 0xA000 then p.vram.get! (p.vram_at addr)
  else if addr ≥ 0xFE00 && addr < 0xFEA0 then
    (if p.oam_dma then 0xFF else p.oam.get! (addr.toNat - 0xFE00))
  else 0xFF

def OPpu.write (p : OPpu) (addr : UInt16) (v : UInt8) : OPpu :=
  if addr ≥ 0x8000 && addr < 0xA000 then
    let i := p.vram_at addr
    { p with vram := p.vram.set! i v }
  else if addr ≥ 0xFE00 && addr < 0xFEA0 then
    (if p.oam_dma then p else { p with oam := p.oam.set! (addr.toNat - 0xFE00) v })
  else if addr == 0xFF40 then { p with lcd := v &&& 0x80 != 0, lcdc_written := true }
  else if addr == 0xFF4F then (if p.cgb_mode then { p with bank := v &&& 1 } else p)
  else p

instance : PpuPort OPpu where
  power_on _ := {}
  post_boot _ _ _ _ := {}
  read p a := (p, p.read a)
  peek p a := p.read a
  write p a v := p.write a v
  oam_read_blocked p := (p, false)
  oam_write_blocked p := (p, false)
  vram p := p.vram
  set_vram p v := { p with vram := v }
  oam p := p.oam
  set_oam p v := { p with oam := v }
  load_extra_oam p _ := p
  load_palettes p _ _ := p
  set_compat p _ := p
  boot_lcd p _ := p
  sync_ahead p _ := p
  carry_output fresh _ := fresh

instance : DmaPpu OPpu where
  take_hdma_request p := ({ p with request := false }, p.request)
  enable_hdma p := { p with enabled := true, request := p.request || p.enable_req }
  disable_hdma p := { p with enabled := false }
  hdma_enabled p := p.enabled
  hdma_period p := (p, p.period)
  lcd_on p := p.lcd
  set_oam_dma p on := { p with oam_dma := on }
  dma_write p i v := if i < 160 then { p with oam := p.oam.set! i.toNat v } else p
  vram_bank p := p.bank
  set_hdma_in_progress p _ := p
  set_halted p _ := p
  set_stopped p _ := p
  set_double_speed p _ := p
  oam_bug p _ _ := p
  dot p := p
  vblank_started _ := false
  cc p := p.now
  irq_cc _ := 0
  irq_lines p := (p, 0)
  paint p _ := p

instance : ClockApu Unit where
  power_on _ _ := ()
  post_boot _ := ()
  boot_handover_after a _ _ := a
  read _ _ := 0xFF
  write a _ _ := a
  pcm12 _ := 0xFF
  pcm34 _ := 0xFF
  div_reset a := a
  tick a := a
  set_double_speed a _ := a

abbrev M := Gb OPpu Unit

def cpuWords (w : W) (c : Cpu.Cpu) : W :=
  let w := w.push c.a.toUInt32 |>.push c.f.toUInt32 |>.push c.b.toUInt32 |>.push c.c.toUInt32
    |>.push c.d.toUInt32 |>.push c.e.toUInt32 |>.push c.h.toUInt32 |>.push c.l.toUInt32
    |>.push c.sp.toUInt32 |>.push c.pc.toUInt32 |>.push (flagW c.ime) |>.push (flagW c.ime_scheduled)
    |>.push (flagW c.halt_bug) |>.push (phaseCode c.phase)
  let w := match c.next with
    | .read a => w.push 0 |>.push a.toUInt32 |>.push 0
    | .write a v => w.push 1 |>.push a.toUInt32 |>.push v.toUInt32
    | .idle => w.push 2 |>.push 0 |>.push 0
  let w := w.push c.opcode.toUInt32 |>.push c.cb_opcode.toUInt32 |>.push c.step.toUInt32
    |>.push c.z.toUInt32 |>.push c.w.toUInt32 |>.push c.irq_latch.toUInt32
  let w := w.push (match c.irq_ack with | some x => 0x100 ||| x.toUInt32 | none => 0)
  let w := w.push (flagW c.joypad_held)
  let w := w.push (match c.idu_addr with | some x => 0x10000 ||| x.toUInt32 | none => 0)
  w.push (flagW c.gambatte_halt)

def dmaWords (w : W) (g : M) : W :=
  let d := g.dma
  let h := g.hdma
  w.push d.reg.toUInt32 |>.push d.pos.toUInt32 |>.push d.start_pos.toUInt32 |>.push (flagW d.running)
    |>.push (srcCode d.src) |>.push (flagW d.halted_before)
    |>.push h.src.toUInt32 |>.push h.dst.toUInt32 |>.push h.ff55.toUInt32 |>.push (reqCode h.request)
    |>.push (flagW h.copying) |>.push h.bytes_left.toUInt32 |>.push h.after_len.toUInt32
    |>.push (flagW h.tail) |>.push (flagW h.resume) |>.push h.fetched.toUInt32
    |>.push (flagW h.was_halted) |>.push h.halt_state.toUInt32 |>.push h.halt_snapshot.toUInt32
    |>.push (flagW h.short) |>.push (flagW h.no_irq) |>.push h.halt_opcode.toUInt32
    |>.push (flagW h.prefetched) |>.push (flagW h.off_active)

/-- Bytes four to a word, little-endian. -/
def byteWords (w : W) (b : ByteArray) : W := Id.run do
  let mut w := w
  let mut v : UInt32 := 0
  for i in [0:b.size] do
    v := v ||| ((b.get! i).toUInt32 <<< (8 * (i % 4)).toUInt32)
    if i % 4 == 3 || i + 1 == b.size then
      w := w.push v
      v := 0
  return w

/-- The state, in the order of `words` in the tool. -/
def words (g : M) : W :=
  let w := cpuWords (Array.mkEmpty 160) g.cpu
  let t := g.timer
  let w := w.push g.ie.toUInt32 |>.push g.iflag.toUInt32 |>.push t.counter.toUInt32
    |>.push t.tima.toUInt32 |>.push t.tma.toUInt32 |>.push t.tac.toUInt32 |>.push (reloadCode t.reload)
    |>.push t.reload_t.toUInt32 |>.push (flagW t.irq_sent)
  let w := dmaWords w g
  let w := w.push (flagW g.ppu.lcd) |>.push (flagW g.ppu.enabled)
    |>.push (flagW g.ppu.request) |>.push (flagW g.ppu.oam_dma) |>.push g.ppu.bank.toUInt32
    |>.push g.svbk.toUInt32 |>.push (flagW g.double_speed) |>.push (flagW g.speed_armed)
    |>.push g.switch_pause |>.push (flagW g.counter_reset_due) |>.push (flagW g.stop_mode)
    |>.push g.stall |>.push g.ppu_irq_hold.toUInt32 |>.push g.halt_cycles
    |>.push g.counters.instructions.toUInt32 |>.push (flagW g.cgb_mode)
  let s := g.serial
  let w := w.push s.sb.toUInt32 |>.push s.sc.toUInt32 |>.push (flagW s.active) |>.push s.left
    |>.push s.cnt.toUInt32 |>.push (flagW s.fast) |>.push g.joypad.select.toUInt32
    |>.push g.joypad.lines.toUInt32 |>.push g.tick_phase.toUInt32 |>.push g.counters.cycles.toUInt32
    |>.push g.counters.ticks.toUInt32
  byteWords (byteWords (byteWords w g.ppu.oam) g.hram) g.fea0

def mix (h v : UInt64) : UInt64 := (h ^^^ v) * 0x100000001b3
def HASH0 : UInt64 := 0xcbf29ce484222325
def hashWords (w : W) : UInt64 := w.foldl (fun h v => mix h v.toUInt64) HASH0
def hashBytes (h : UInt64) (b : ByteArray) : UInt64 := Id.run do
  let mut h := h
  for i in [0:b.size] do
    h := mix h (b.get! i).toUInt64
  return h

/-! ## Reading -/

structure In where
  buf : ByteArray
  pos : Nat := 0

abbrev P := StateM In

def u8 : P UInt8 := fun s => (s.buf.get! s.pos, { s with pos := s.pos + 1 })
def u32 : P UInt32 := do
  let mut v : UInt32 := 0
  for i in [0:4] do
    v := v ||| ((← u8).toUInt32 <<< (8 * i).toUInt32)
  return v
def u64 : P UInt64 := do
  let lo ← u32
  let hi ← u32
  return lo.toUInt64 ||| (hi.toUInt64 <<< 32)
def block : P ByteArray := fun s =>
  let (n, s) := u32 s
  (s.buf.extract s.pos (s.pos + n.toNat), { s with pos := s.pos + n.toNat })
def wordsIn (n : Nat) : P W := do
  let mut w : W := Array.mkEmpty n
  for _ in [0:n] do
    w := w.push (← u32)
  return w

def initial (is_cgb : Bool) : P (Option M) := do
  let n ← u32
  let w ← wordsIn n.toNat
  let oam ← block
  let fea0 ← block
  let wram ← block
  let vram ← block
  let hram ← block
  let sram ← block
  let rom ← block
  let n (i : Nat) : Nat := w[i]!.toNat
  let b (i : Nat) : Bool := w[i]!.toNat != 0
  let u (i : Nat) : UInt8 := w[i]!.toNat.toUInt8
  let h (i : Nat) : UInt16 := w[i]!.toNat.toUInt16
  let next : Cpu.Access := match n 14 with
    | 0 => .read (h 15)
    | 1 => .write (h 15) (u 16)
    | _ => .idle
  let cpu : Cpu.Cpu :=
    { a := u 0, f := u 1, b := u 2, c := u 3, d := u 4, e := u 5, h := u 6, l := u 7,
      sp := h 8, pc := h 9, ime := b 10, ime_scheduled := b 11, halt_bug := b 12,
      phase := phaseOf (n 13), next := next, opcode := u 17, cb_opcode := u 18, step := u 19,
      z := u 20, w := u 21, irq_latch := u 22,
      irq_ack := if n 23 ≥ 0x100 then some (u 23) else none,
      joypad_held := b 24,
      idu_addr := if n 25 ≥ 0x10000 then some (h 25) else none,
      gambatte_halt := b 26 }
  let timer : Timer.Timer :=
    { counter := h 29, tima := u 30, tma := u 31, tac := u 32, reload := reloadOf (n 33),
      reload_t := u 34, irq_sent := b 35 }
  let dma : OamDma :=
    { reg := u 36, pos := u 37, start_pos := u 38, running := b 39, src := srcOf (n 40),
      halted_before := b 41 }
  let hd : Hdma :=
    { src := h 42, dst := h 43, ff55 := u 44, request := reqOf (n 45), copying := b 46,
      bytes_left := h 47, after_len := h 48, tail := b 49, resume := b 50, fetched := u 51,
      was_halted := b 52, halt_state := u 53, halt_snapshot := u 54, short := b 55,
      no_irq := b 56, halt_opcode := u 57, prefetched := b 58, off_active := b 59 }
  let ppu : OPpu :=
    { lcd := b 60, enabled := b 61, request := b 62, oam_dma := b 63, bank := u 64,
      cgb_mode := b 75, vram := vram, oam := oam }
  let serial : Serial :=
    { sb := u 76, sc := u 77, active := b 78, left := w[79]!, cnt := u 80, fast := b 81 }
  let .ok cart := Cart.Cart.new rom | return none
  let cart := cart.load_sram sram
  let config : PowerOn := { model := if is_cgb then .Cgb else .Dmg }
  let init : InitData :=
    { wram := .empty, vram := .empty, fe00 := .empty, io := .empty, bg_pal := .empty, obj_pal := .empty }
  let counters : Counters :=
    { instructions := w[74]!.toUInt64, cycles := w[85]!.toUInt64, ticks := w[86]!.toUInt64 }
  return some {
           config := config, init := init, boot := .empty, counters := counters,
           cpu := cpu, ppu := ppu, apu := (), cart := cart, wram := wram, hram := hram, fea0 := fea0,
           ie := u 27, iflag := u 28, timer := timer, dma := dma, hdma := hd, serial := serial,
           joypad := { select := u 82, lines := u 83 }, tick_phase := u 84, svbk := u 65,
           double_speed := b 66, speed_armed := b 67, switch_pause := w[68]!,
           counter_reset_due := b 69, stop_mode := b 70, stall := w[71]!, ppu_irq_hold := u 72,
           halt_cycles := w[73]!, boot_mapped := false, cgb_mode := b 75,
           ppu_irq_due := 0xFFFFFFFFFFFFFFFF }

/-! ## Replaying -/

structure Totals where
  cases : Nat := 0
  cycles : Nat := 0
  oam_bytes : Nat := 0
  hdma_bytes : Nat := 0
  services : Nat := 0
  halted : Nat := 0
  paused : Nat := 0
  stop_mode : Nat := 0
  switches : Nat := 0

/-- One M-cycle of the trace: the inputs, the model's step, then what the real PPU did. -/
def step (g : M) (buttons flags post_if post_hold : UInt8) : M :=
  let f (i : UInt8) := (flags >>> i) &&& 1 != 0
  let ppu := { g.ppu with period := f 0, enable_req := f 1, now := if f 2 then 2 else 0,
                          lcdc_written := false }
  let g := { g with ppu := ppu, irq_time := 0, joypad := { g.joypad with buttons := buttons } }
  let (g, _) := Clock.m_cycle g {}
  let ppu := { g.ppu with request := f 3,
                          enabled := if g.ppu.lcdc_written then f 4 else g.ppu.enabled }
  { g with ppu := ppu, iflag := (g.iflag &&& ~~~0x03) ||| post_if, ppu_irq_hold := post_hold }

def moved (old g : M) : Nat := (g.hdma.dst - old.hdma.dst).toNat

def count (t : Totals) (old g : M) : Totals :=
  { t with cycles := t.cycles + 1,
           oam_bytes := t.oam_bytes + (if g.dma.busy && g.dma.pos != old.dma.pos then 1 else 0),
           hdma_bytes := t.hdma_bytes +
             (if old.hdma.copying || g.hdma.copying then moved old g else 0),
           services := t.services + (if g.hdma.copying && !old.hdma.copying then 1 else 0),
           halted := t.halted + (if g.cpu.phase == .halted then 1 else 0),
           paused := t.paused + (if g.cpu.phase == .stopped && g.switch_pause > 0 then 1 else 0),
           stop_mode := t.stop_mode + (if g.stop_mode then 1 else 0),
           switches := t.switches + (if g.double_speed != old.double_speed then 1 else 0) }

def diff (a b : W) : String := Id.run do
  let mut s := ""
  if a.size != b.size then s := s!"sizes {a.size} {b.size};"
  for i in [0:min a.size b.size] do
    if a[i]! != b[i]! then s := s ++ s!" word {i}: rattle {a[i]!} lean {b[i]!};"
  return s

/-- The HDMA bytes of this M-cycle: the real VRAM holds what the model wrote, or, with the LCD
on (mode 3), what was there before. The model takes the real byte. -/
def sync_vram (old g : M) (bytes : Array UInt8) (lcd : Bool) : Option M := Id.run do
  let mut p := g.ppu
  for h : k in [0:bytes.size] do
    let i := p.vram_at (old.hdma.dst + k.toUInt16)
    let real := bytes[k]'h.upper
    if real != p.vram.get! i && !(lcd && real == old.ppu.vram.get! i) then return none
    p := { p with vram := p.vram.set! i real }
  if bytes.size != (g.hdma.dst - old.hdma.dst).toNat && bytes.size != 0 then return none
  return some { g with ppu := p }

def runCase (number : Nat) (t : Totals) : P (Except String Totals) := do
  let cgb ← u8
  let lcd ← u8
  let verbose ← u8
  let cycles ← u32
  let some start ← initial (cgb != 0) | return .error s!"case {number}: the cartridge is not accepted"
  let mut g := start
  let mut t := { t with cases := t.cases + 1 }
  for i in [0:cycles.toNat] do
    let buttons ← u8
    let flags ← u8
    let pif ← u8
    let hold ← u8
    let wrote ← u8
    let mut bytes : Array UInt8 := #[]
    for _ in [0:wrote.toNat] do
      bytes := bytes.push (← u8)
    let want ← u64
    let expected ← if verbose != 0 then (do let n ← u32; wordsIn n.toNat) else pure #[]
    let old := g
    g := step g buttons flags pif hold
    let some synced := sync_vram old g bytes (lcd != 0)
      | return .error s!"case {number} (cgb {cgb}, lcd {lcd}) M-cycle {i}: VRAM write differs"
    g := synced
    t := count t old g
    let got := words g
    if hashWords got != want then
      return .error s!"case {number} (cgb {cgb}, lcd {lcd}) M-cycle {i}: state differs {diff expected got} before: pc {old.cpu.pc} op {old.cpu.opcode} step {old.cpu.step} pins {repr old.cpu.next} dma {repr old.dma} hdma {repr old.hdma} lcd {old.ppu.lcd} period {g.ppu.period} ds {old.double_speed} pause {old.switch_pause}"
  let want ← u64
  let mut h := hashBytes (hashBytes HASH0 g.wram) g.cart.sram
  h := hashBytes h g.ppu.vram
  if h != want then return .error s!"case {number} (cgb {cgb}, lcd {lcd}): memory differs at the end"
  return .ok t

partial def readAll (s : IO.FS.Stream) (acc : ByteArray) : IO ByteArray := do
  let chunk ← s.read 65536
  if chunk.isEmpty then return acc else readAll s (acc ++ chunk)

partial def loop (s : In) (number : Nat) (t : Totals) : Except String Totals :=
  if s.pos ≥ s.buf.size then .ok t
  else
    match runCase number t s with
    | (.ok t, s) => loop s (number + 1) t
    | (.error e, _) => .error e

def main : IO UInt32 := do
  let buf ← readAll (← IO.getStdin) ByteArray.empty
  if buf.size < 4 || buf.extract 0 4 != "DMT1".toUTF8 then
    IO.eprintln "not a dmacheck trace"
    return 2
  match loop { buf := buf, pos := 4 } 0 {} with
  | .error e =>
    IO.println e
    return 1
  | .ok t =>
    IO.println s!"cases {t.cases} cycles {t.cycles} oam_dma_bytes {t.oam_bytes} hdma_bytes {t.hdma_bytes} services {t.services} halted {t.halted} paused {t.paused} stop_mode {t.stop_mode} switches {t.switches}"
    return 0
