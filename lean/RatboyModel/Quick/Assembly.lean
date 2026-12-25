/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Equiv
import RatboyModel.Quick.Frame
import RatboyModel.Quick.Lib
import RatboyModel.Quick.CartRom
import RatboyModel.Quick.Commute
import RatboyModel.Gb.Power
/-! # quick = cycle: assembling the steps

The lagging state of `quick::run` stands for a reference state (`real`): lean-quick's `flushed`
(everything behind caught up) with the PPU told whether the CPU is held, as `m_cycle_tail` and
`settle` do. `LagOk` is the catch-up invariant in the form of lean-quick's `flushed_eq_run_t`:
the console lags `n` T-cycles behind a base state, the console as it stood at `q.synced` with the
CPU's side as it is now.

This file proves, for each kind of quick step, that the real state moves by reference cycles.
The PPU facts the proofs use are the fields of `Laws`; they are hypotheses, discharged for the
concrete PPU by lean-ppu. -/

namespace Ratboy.Quick.Assembly

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Frame

variable {P A : Type} [QuickPpu P] [QuickApu A]

/-- What quick's steps rely on in the PPU and the APU, beyond lean-quick's `BulkPpu`. `Idle`: the
PPU's own OAM DMA flag is off (for the concrete PPU, `ppu.oam_dma = false`; the console keeps it
off while `dma.running` is false). -/
structure Laws (Good Idle : Gb P A → Prop) : Prop where
  bulk : BulkPpu Good
  apu : BulkApu A
  /-- `Good` does not depend on the CPU's side nor on the tick count. -/
  good_cpu : ∀ (gb : Gb P A) c w h cy ins tk, Good gb →
    Good { Gc c w h cy ins gb with counters := { (Gc c w h cy ins gb).counters with ticks := tk } }
  /-- Nor on the halted-time counter. -/
  good_hc : ∀ (gb : Gb P A) h, Good gb → Good { gb with halt_cycles := h }
  /-- Telling the PPU twice whether the CPU is held: the second answer counts. -/
  halted_twice : ∀ (p : P) (a b : Bool), DmaPpu.set_halted (DmaPpu.set_halted p a) b = DmaPpu.set_halted p b
  /-- **The halt flag law.** With no OAM DMA and HBlank DMA off, the T-cycles do not read the
  flag (crates/ppu reads `cpu_halted` only in `lcd.rt flag_hdma_video` and, while OAM DMA runs,
  in `fifo/line.rt add_object`). -/
  halt_flag : ∀ (n : Nat) (gb : Gb P A) (b : Bool), Idle gb →
    DmaPpu.hdma_enabled gb.ppu = false →
    run_t n { gb with ppu := DmaPpu.set_halted gb.ppu b } =
      { run_t n gb with ppu := DmaPpu.set_halted (run_t n gb).ppu b }
  /-- The T-cycles and the CPU's side keep the OAM DMA flag (only `dma::begin` moves it). -/
  idle_run_t : ∀ (n : Nat) (gb : Gb P A), Idle gb → Idle (run_t n gb)
  idle_gc : ∀ (gb : Gb P A) c w h cy ins, Idle gb → Idle (Gc c w h cy ins gb)
  idle_hc : ∀ (gb : Gb P A) h, Idle gb → Idle (Commute.Hc h gb)
  /-- Nor the HDMA/OAM DMA registers, IE or the joypad (only `dma::begin` moves the PPU's flag). -/
  good_wr : ∀ (gb : Gb P A) h hd d ie jp, Good gb → Good (Commute.Wr h hd d ie jp gb)
  idle_wr : ∀ (gb : Gb P A) h hd d ie jp, Idle gb → Idle (Commute.Wr h hd d ie jp gb)
  /-- Nor whether the PPU has been told the CPU is held. -/
  good_halted : ∀ (gb : Gb P A) b, Good gb → Good { gb with ppu := DmaPpu.set_halted gb.ppu b }
  idle_halted : ∀ (gb : Gb P A) b, Idle gb → Idle { gb with ppu := DmaPpu.set_halted gb.ppu b }
  /-- The operations quick applies to the lagging PPU besides the T-cycles keep its clock. -/
  cc_halted : ∀ (p : P) (b : Bool), DmaPpu.cc (DmaPpu.set_halted p b) = DmaPpu.cc p
  cc_write : ∀ (p : P) (i v : UInt8), DmaPpu.cc (DmaPpu.dma_write p i v) = DmaPpu.cc p
  cc_vram : ∀ (p : P) (b : ByteArray), DmaPpu.cc (PpuPort.set_vram p b) = DmaPpu.cc p

/-- The PPU is told whether the CPU is held (`m_cycle_tail`, `settle`). -/
def tail (g : Gb P A) : Gb P A := { g with ppu := DmaPpu.set_halted g.ppu (held g) }

/-- The reference state a lagging console stands for. -/
def real (chunk : Bool) (q : Lag) (gb : Gb P A) : Gb P A := tail (flushed chunk q gb)

/-- The console as it stood at `q.synced`, with the CPU's side as it is now. -/
def base (q : Lag) (gb : Gb P A) (cart0 : Cart.Cart) : Gb P A :=
  { gb with counters := { gb.counters with ticks := q.synced }, cart := cart0,
            apu := iter ClockApu.tick q.apu_owed.toNat gb.apu }

/-- **The catch-up invariant**: the hypotheses of `flushed_eq_run_t`. -/
structure LagOk (Good : Gb P A → Prop) (q : Lag) (gb : Gb P A) (n : Nat) (cart0 : Cart.Cart) : Prop where
  good : Good gb
  sync : q.synced.toNat ≤ q.cart_at.toNat
  cart : q.cart_at.toNat ≤ gb.counters.ticks.toNat
  len : gb.counters.ticks.toNat - q.synced.toNat = n * ticks_per_t gb
  crystal : gb.cart = iter Cart.Cart.tick
    (hits gb.tick_phase.toNat (q.cart_at.toNat - q.synced.toNat) 256) cart0
  owed : q.apu_owed.toNat + hits gb.tick_phase.toNat (n * ticks_per_t gb) 2 < 2 ^ 64
  /-- The PPU clock is no further on than twice the tick count it was caught up to. -/
  clock : (DmaPpu.cc gb.ppu).toNat ≤ 2 * q.synced.toNat + 2 ^ 19
  /-- The tick count has room (the PPU laws need the clock far from wrapping). -/
  tick : gb.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18
  /-- The sound unit is one `Apu::run` is meant for. -/
  apu : QuickApu.wf gb.apu

/-- The PPU clock has room over the T-cycles behind (`flushed_eq_run_t`'s `hroom`). -/
theorem room_of {cc s ca t len : Nat} (hc : cc ≤ 2 * s + 2 ^ 19) (ht : t < 2 ^ 59 - 2 ^ 18) (hl : t - s = len)
    (h1 : s ≤ ca) (h2 : ca ≤ t) : cc + 2 * len < ROOM := by
  show _ < 2 ^ 60
  omega

theorem flushed_base (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A}
    {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) :
    flushed chunk q gb = run_t n (base q gb cart0) :=
  flushed_eq_run_t chunk Good law.bulk law.apu q gb cart0 n h.good h.sync h.cart h.len h.crystal h.owed
    (room_of h.clock h.tick h.len h.sync h.cart) h.apu

/-- A quick M-cycle on the lagging console: the CPU's side as `Gc` writes it, the tick count one
M-cycle on. -/
def adv (gb : Gb P A) (c : Cpu.Cpu) (w h : ByteArray) (cy ins : UInt64) : Gb P A :=
  { Gc c w h cy ins gb with
    counters := { (Gc c w h cy ins gb).counters with
      ticks := gb.counters.ticks + UInt64.ofNat (4 * ticks_per_t gb) } }

theorem base_adv (q : Lag) (gb : Gb P A) (cart0 : Cart.Cart) (c : Cpu.Cpu) (w h : ByteArray)
    (cy ins : UInt64) : base q (adv gb c w h cy ins) cart0 = Gc c w h cy ins (base q gb cart0) := rfl

theorem tpt_adv (gb : Gb P A) (c : Cpu.Cpu) (w h : ByteArray) (cy ins : UInt64) :
    ticks_per_t (adv gb c w h cy ins) = ticks_per_t gb := rfl

/-- A quick M-cycle keeps the catch-up invariant, four T-cycles further behind. -/
theorem lagok_adv {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A} {n : Nat}
    {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) (c : Cpu.Cpu) (w hh : ByteArray) (cy ins : UInt64)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64) :
    LagOk Good q (adv gb c w hh cy ins) (n + 4) cart0 := by
  have ht : (adv gb c w hh cy ins).counters.ticks.toNat = gb.counters.ticks.toNat + 4 * ticks_per_t gb := by
    have : 4 * ticks_per_t gb ≤ 8 := by unfold ticks_per_t; split <;> omega
    show (gb.counters.ticks + UInt64.ofNat (4 * ticks_per_t gb)).toNat = _
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := 4 * ticks_per_t gb) (by omega)]
    omega
  refine ⟨law.good_cpu _ _ _ _ _ _ _ h.good, h.sync, ?_, ?_, h.crystal, howed, h.clock, ?_, h.apu⟩
  · rw [ht]; have := h.cart; omega
  · rw [ht, tpt_adv]; have := h.len; have := h.cart; have := h.sync
    rw [Nat.add_mul]; omega
  · rw [ht]
    have : 4 * ticks_per_t gb ≤ 8 := by unfold ticks_per_t; split <;> omega
    omega

/-- **A quick M-cycle is a reference M-cycle of the real state.** The lagging console `gb` and the
console `adv gb ..` after the quick M-cycle both keep the catch-up invariant; the M-cycle neither
stops the CPU nor runs with OAM DMA or HBlank DMA; and the body of the reference M-cycle on the
real state is the same CPU part (`Equiv.plain_read_body`, `Steps.cpu_access_*`). Then the
reference M-cycle of the real state is the real state of `adv gb ..`. -/
theorem cpu_part_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A}
    {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) (c : Cpu.Cpu) (w hh : ByteArray)
    (cy ins : UInt64) (h' : LagOk Good q (adv gb c w hh cy ins) (n + 4) cart0)
    (hs : (c.phase == .stopped) = (gb.cpu.phase == .stopped))
    (hidle : Idle (base q gb cart0)) (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (out : Output)
    (hbody : m_cycle_body (real chunk q gb) out = (Gc c w hh cy ins (real chunk q gb), out, true)) :
    m_cycle (real chunk q gb) out = (real chunk q (adv gb c w hh cy ins), out) := by
  have hR := flushed_base chunk law h
  have hR' := flushed_base chunk law h'
  have rest := run_t_rest n (base q gb cart0)
  simp only [m_cycle, hbody, if_true]
  generalize hRdef : flushed chunk q gb = R at hR hen hbody
  -- `Gc` of the real state is `Gc R` told whether the CPU is held
  have e1 : Gc c w hh cy ins (real chunk q gb) =
      { Gc c w hh cy ins R with ppu := DmaPpu.set_halted (Gc c w hh cy ins R).ppu (held R) } := by
    simp only [real, tail, hRdef]; rfl
  have hd : Idle (Gc c w hh cy ins R) := by
    rw [hR]; exact law.idle_gc _ _ _ _ _ _ (law.idle_run_t n _ hidle)
  have e2 := law.halt_flag M_T (Gc c w hh cy ins R) (held R) hd hen
  rw [e1, e2]
  have e3 : run_t M_T (Gc c w hh cy ins R) = flushed chunk q (adv gb c w hh cy ins) := by
    rw [hR', base_adv, hR]
    exact (Equiv.lag_mcycle n (base q gb cart0) c w hh cy ins hs).symm
  rw [e3]
  simp only [m_cycle_tail, real, tail, law.halted_twice]
  rfl

/-- The real state has the lagging console's CPU side. -/
theorem rest_real (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A}
    {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) : SameRest gb (real chunk q gb) := by
  have r := run_t_rest n (base q gb cart0)
  rw [← flushed_base chunk law h] at r
  exact ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8, r.9, r.10, r.11, r.12, r.13, r.14, r.15, r.16,
    r.17, r.18, r.19, r.20, r.21⟩

/-- What a read of WRAM, HRAM or IE returns depends on nothing the T-cycles write. -/
theorem read_other_rest (g g' : Gb P A) (hr : SameRest g g') (a : UInt16)
    (ha : (0xC000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨ (0xFF80 ≤ a.toNat ∧ a.toNat < 0xFFFF) ∨ a = 0xFFFF) :
    read_other g' a = read_other g a := by
  have hw : wram_index g' a = wram_index g a := by
    unfold wram_index; rw [hr.cgb_mode, hr.svbk, hr.wram]
  rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ | e
  · rw [PlainBus.read_other_wram _ _ h1 h2, PlainBus.read_other_wram _ _ h1 h2, hw, hr.wram]
  · rw [PlainBus.read_other_hram _ _ h1 h2, PlainBus.read_other_hram _ _ h1 h2, hr.hram]
  · subst e; rw [PlainBus.read_other_ie, PlainBus.read_other_ie, hr.ie]

/-- What `plain`, `runnable` and `quick_cycle` (as fixed) check before quick runs an M-cycle by
itself, for a CPU that completes with byte `d`. -/
structure PlainCond (gb : Gb P A) (d : UInt8) : Prop where
  lines : gb.joypad.lines_now = gb.joypad.lines
  jheld : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F)
  stop : gb.stop_mode = false
  phase : gb.cpu.phase ≠ .halted
  phase2 : gb.cpu.phase ≠ .stopped
  was : gb.hdma.was_halted = false
  copy : gb.hdma.copying = false
  stall : gb.stall = 0
  halt : gb.halt_cycles = 0
  req : gb.hdma.request = .None
  dma : gb.dma.running = false
  before : gb.dma.halted_before = false
  pre : gb.hdma.prefetched = false
  noirq : gb.hdma.no_irq = false
  chk : halt_checking gb.cpu = false
  pause : gb.switch_pause = 0
  oam : gb.config.model = .Dmg → ∀ x, gb.cpu.idu_addr = some x → (x.toNat < 0xFE00 ∨ 0xFEFF < x.toNat)
  ack : (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }).irq_ack = none
  cstop : (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase ≠ .stopped

/-- The conditions carry over to a console with the same CPU side and the same `IE & IF`. -/
theorem PlainCond.transfer {gb R : Gb P A} {d : UInt8} (c : PlainCond gb d) (rr : SameRest gb R)
    (hpend : R.ie &&& R.iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F) : PlainCond R d := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals first
    | (rw [rr.joypad]; exact c.lines)
    | (rw [rr.cpu, rr.joypad]; exact c.jheld)
    | (rw [rr.stop_mode]; exact c.stop)
    | (rw [rr.cpu]; exact c.phase)
    | (rw [rr.cpu]; exact c.phase2)
    | (rw [rr.hdma]; exact c.was)
    | (rw [rr.hdma]; exact c.copy)
    | (rw [rr.stall]; exact c.stall)
    | (rw [rr.halt_cycles]; exact c.halt)
    | (rw [rr.hdma]; exact c.req)
    | (rw [rr.dma]; exact c.dma)
    | (rw [rr.dma]; exact c.before)
    | (rw [rr.hdma]; exact c.pre)
    | (rw [rr.hdma]; exact c.noirq)
    | (rw [rr.cpu]; exact c.chk)
    | (rw [rr.switch_pause]; exact c.pause)
    | (rw [rr.config, rr.cpu]; exact c.oam)
    | (rw [rr.cpu, hpend]; exact c.ack)
    | (rw [rr.cpu, hpend]; exact c.cstop)

theorem PlainCond.quiet {R : Gb P A} {d : UInt8} (c : PlainCond R d)
    (hrq : DmaPpu.take_hdma_request R.ppu = (R.ppu, false)) : Steps.Quiet R :=
  ⟨c.lines, c.jheld, c.stop, hrq⟩

theorem PlainCond.plain {R : Gb P A} {d : UInt8} (c : PlainCond R d) :
    Steps.PlainCpu { R with counters := { R.counters with cycles := R.counters.cycles + 1 } } d := by
  have hheld : held R = false := by
    have e1 : (R.cpu.phase == .halted) = false := by have := c.phase; cases e : R.cpu.phase <;> simp_all
    have e2 : (R.cpu.phase == .stopped) = false := by have := c.phase2; cases e : R.cpu.phase <;> simp_all
    simp [held, e1, e2]
  exact ⟨c.dma, c.before, hheld, c.pre, c.noirq, c.chk, c.oam, c.ack, c.cstop, c.pause⟩

/-- The core of every plain step: the reference body on the real state is the quick M-cycle's CPU
part with the lagging console's byte and `IE & IF`. -/
theorem plain_core (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) (out : Output)
    (d : UInt8) (w' h' : ByteArray) (c : PlainCond gb d)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false) (hidle : Idle (base q gb cart0))
    (hbody : m_cycle_body (real chunk q gb) out =
      (Gc (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }) w' h' (gb.counters.cycles + 1)
        (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)
        (real chunk q gb), out, true)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }) w' h'
          (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) := by
  have hstop' : ((Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase
      == .stopped) = (gb.cpu.phase == .stopped) := by
    have e2 : (gb.cpu.phase == .stopped) = false := by have := c.phase2; cases e : gb.cpu.phase <;> simp_all
    rw [e2]
    have := c.cstop
    cases e : (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase <;> simp_all
  exact cpu_part_step chunk law h _ _ _ _ _ (lagok_adv law h _ _ _ _ _ hroom howed) hstop' hidle hen out hbody

/-- The real state's view of the lagging console: same CPU side, same `IE & IF`. -/
theorem real_view (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A}
    {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F) :
    SameRest gb (real chunk q gb) ∧
      (real chunk q gb).ie &&& (real chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F := by
  have rr := rest_real chunk law h
  refine ⟨rr, ?_⟩
  show (real chunk q gb).ie &&& (flushed chunk q gb).iflag &&& 0x1F = _
  rw [rr.ie, hpend]

/-- **A plain read M-cycle of WRAM, HRAM or IE** (lib.rt `quick_cycle`; a block's read M-cycle). -/
theorem plain_read_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) (out : Output)
    (a : UInt16)
    (ha : (0xC000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨ (0xFF80 ≤ a.toNat ∧ a.toNat < 0xFFFF) ∨ a = 0xFFFF)
    (hpins : gb.cpu.next = .read a) (c : PlainCond gb (read_other gb a))
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (hidle : Idle (base q gb cart0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu (read_other gb a) { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) := by
  obtain ⟨rr, hp⟩ := real_view chunk law h hpend
  have hrd : read_other (real chunk q gb) a = read_other gb a := read_other_rest gb _ rr a ha
  have cR := c.transfer rr hp
  rw [← hrd] at cR
  have ha' : a.toNat < 0x8000 ∨ (0xA000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨ 0xFF80 ≤ a.toNat := by
    rcases ha with ⟨h1, h2⟩ | ⟨h1, _⟩ | e
    · exact Or.inr (Or.inl ⟨by omega, h2⟩)
    · exact Or.inr (Or.inr h1)
    · subst e; exact Or.inr (Or.inr (by decide))
  have hbody := Equiv.plain_read_body _ out a (cR.quiet hrq) cR.phase cR.phase2 cR.was cR.copy cR.stall
    cR.halt cR.req (by rw [rr.cpu]; exact hpins) ha' cR.plain
  rw [rr.cpu, hrd, hp, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  exact plain_core chunk law h out _ _ _ c hroom howed hen hidle hbody

/-- **A plain write M-cycle to WRAM.** -/
theorem plain_wram_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) (out : Output)
    (a : UInt16) (v : UInt8) (h1 : 0xC000 ≤ a.toNat) (h2 : a.toNat < 0xFE00)
    (hpins : gb.cpu.next = .write a v) (c : PlainCond gb 0xFF)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (hidle : Idle (base q gb cart0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F })
          (gb.wram.set! (wram_index gb a) v) gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) := by
  obtain ⟨rr, hp⟩ := real_view chunk law h hpend
  have cR := c.transfer rr hp
  have hbody := Equiv.plain_wram_body _ out a v (cR.quiet hrq) cR.phase cR.phase2 cR.was cR.copy cR.stall
    cR.halt cR.req (by rw [rr.cpu]; exact hpins) h1 h2 cR.plain
  have hwi : wram_index (real chunk q gb) a = wram_index gb a := by
    unfold wram_index; rw [rr.cgb_mode, rr.svbk, rr.wram]
  rw [rr.cpu, hp, hwi, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  exact plain_core chunk law h out _ _ _ c hroom howed hen hidle hbody

/-- **A plain write M-cycle to HRAM.** -/
theorem plain_hram_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) (out : Output)
    (a : UInt16) (v : UInt8) (h1 : 0xFF80 ≤ a.toNat) (h2 : a.toNat < 0xFFFF)
    (hpins : gb.cpu.next = .write a v) (c : PlainCond gb 0xFF)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (hidle : Idle (base q gb cart0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram (gb.hram.set! (a - 0xFF80).toNat v) (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) := by
  obtain ⟨rr, hp⟩ := real_view chunk law h hpend
  have cR := c.transfer rr hp
  have hbody := Equiv.plain_hram_body _ out a v (cR.quiet hrq) cR.phase cR.phase2 cR.was cR.copy cR.stall
    cR.halt cR.req (by rw [rr.cpu]; exact hpins) h1 h2 cR.plain
  rw [rr.cpu, hp, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  exact plain_core chunk law h out _ _ _ c hroom howed hen hidle hbody

/-- **An idle M-cycle** of a running CPU. -/
theorem plain_idle_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) (out : Output)
    (hpins : gb.cpu.next = .idle) (c : PlainCond gb 0xFF)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (hidle : Idle (base q gb cart0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) := by
  obtain ⟨rr, hp⟩ := real_view chunk law h hpend
  have cR := c.transfer rr hp
  have hbody := Equiv.plain_idle_body _ out (cR.quiet hrq) cR.phase cR.phase2 cR.was cR.copy cR.stall
    cR.halt cR.req (by rw [rr.cpu]; exact hpins) cR.plain
  rw [rr.cpu, hp, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  exact plain_core chunk law h out _ _ _ c hroom howed hen hidle hbody

/-- A ROM read depends only on the boot ROM latch and the ROM map. -/
theorem read_other_rom (g g' : Gb P A) (hr : SameRest g g') (hc : CartRom.SameRom g.cart g'.cart)
    (a : UInt16) (ha : a.toNat < 0x8000) : read_other g' a = read_other g a := by
  have hb : boot_read g' a = boot_read g a := by unfold boot_read; rw [hr.boot_mapped, hr.boot]
  have hlt : a < 0x8000 := by rw [UInt16.lt_iff_toNat_lt]; exact ha
  unfold read_other
  rw [if_pos hlt, if_pos hlt, hb]
  cases boot_read g a with
  | some v => rfl
  | none =>
    show (g'.cart.read_driven a).getD 0xFF = (g.cart.read_driven a).getD 0xFF
    unfold Cart.Cart.read_driven
    rw [if_pos hlt, if_pos hlt, hc.1, hc.2 a]

/-- The real state's cartridge maps ROM as the lagging console's does. -/
theorem rom_real (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A}
    {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) :
    CartRom.SameRom gb.cart (real chunk q gb).cart := by
  have r := CartRom.run_t_rom n (base q gb cart0)
  rw [← flushed_base chunk law h] at r
  have c := CartRom.iter_rom (hits gb.tick_phase.toNat (q.cart_at.toNat - q.synced.toNat) 256) cart0
  rw [← h.crystal] at c
  -- `gb.cart` and the real cartridge both map ROM as `cart0` does
  exact ⟨r.1.trans c.1.symm, fun a => (r.2 a).trans (c.2 a).symm⟩

/-- **A plain read M-cycle of ROM or the boot ROM.** -/
theorem plain_rom_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) (out : Output)
    (a : UInt16) (ha : a.toNat < 0x8000)
    (hpins : gb.cpu.next = .read a) (c : PlainCond gb (read_other gb a))
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (hidle : Idle (base q gb cart0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q (adv gb (Cpu.clock gb.cpu (read_other gb a) { pending := gb.ie &&& gb.iflag &&& 0x1F })
          gb.wram gb.hram (gb.counters.cycles + 1)
          (if Cpu.at_fetch gb.cpu then gb.counters.instructions + 1 else gb.counters.instructions)), out) := by
  obtain ⟨rr, hp⟩ := real_view chunk law h hpend
  have hrd : read_other (real chunk q gb) a = read_other gb a :=
    read_other_rom gb _ rr (rom_real chunk law h) a ha
  have cR := c.transfer rr hp
  rw [← hrd] at cR
  have hbody := Equiv.plain_read_body _ out a (cR.quiet hrq) cR.phase cR.phase2 cR.was cR.copy cR.stall
    cR.halt cR.req (by rw [rr.cpu]; exact hpins) (Or.inl ha) cR.plain
  rw [rr.cpu, hrd, hp, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  exact plain_core chunk law h out _ _ _ c hroom howed hen hidle hbody

/-! ## Halted M-cycles -/

/-- A halted M-cycle on the lagging console (`skip_halt`, one M-cycle of it): the M-cycle and
the halted time counted, the tick count one M-cycle on. -/
def advh (gb : Gb P A) : Gb P A :=
  { gb with counters := { gb.counters with cycles := gb.counters.cycles + 1,
                                           ticks := gb.counters.ticks + UInt64.ofNat (4 * ticks_per_t gb) },
            halt_cycles := Lib.sat_add gb.halt_cycles 1 }

theorem advh_eq (gb : Gb P A) :
    advh gb = Commute.Hc (Lib.sat_add gb.halt_cycles 1)
      (adv gb gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions) := rfl

theorem base_advh (q : Lag) (gb : Gb P A) (cart0 : Cart.Cart) :
    base q (advh gb) cart0 = Commute.Hc (Lib.sat_add gb.halt_cycles 1)
      (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions (base q gb cart0)) := rfl

theorem lagok_advh {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A} {n : Nat}
    {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64) :
    LagOk Good q (advh gb) (n + 4) cart0 := by
  have a := lagok_adv law h gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions hroom howed
  rw [advh_eq]
  exact ⟨law.good_hc _ _ a.good, a.sync, a.cart, a.len, a.crystal, a.owed, a.clock, a.tick, a.apu⟩

/-- **A halted M-cycle with nothing pending is a reference M-cycle of the real state.** -/
theorem halted_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A}
    {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hidle : Idle (base q gb cart0)) (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (out : Output)
    (hbody : m_cycle_body (real chunk q gb) out =
      ({ real chunk q gb with
          counters := { (real chunk q gb).counters with cycles := (real chunk q gb).counters.cycles + 1 },
          halt_cycles := Lib.sat_add (real chunk q gb).halt_cycles 1 }, out, true)) :
    m_cycle (real chunk q gb) out = (real chunk q (advh gb), out) := by
  have hR := flushed_base chunk law h
  have hR' := flushed_base chunk law (lagok_advh law h hroom howed)
  have rest := Frame.run_t_rest n (base q gb cart0)
  have rr := rest_real chunk law h
  simp only [m_cycle, hbody, if_true]
  generalize hRdef : flushed chunk q gb = R at hR hen hbody
  have e1 : ({ real chunk q gb with
          counters := { (real chunk q gb).counters with cycles := (real chunk q gb).counters.cycles + 1 },
          halt_cycles := Lib.sat_add (real chunk q gb).halt_cycles 1 } : Gb P A) =
      { Commute.Hc (Lib.sat_add gb.halt_cycles 1)
          (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions R) with
        ppu := DmaPpu.set_halted (Commute.Hc (Lib.sat_add gb.halt_cycles 1)
          (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions R)).ppu (held R) } := by
    have c1 : (real chunk q gb).cpu = gb.cpu := rr.cpu
    have c2 : (real chunk q gb).wram = gb.wram := rr.wram
    have c3 : (real chunk q gb).hram = gb.hram := rr.hram
    have c4 : (real chunk q gb).counters.cycles = gb.counters.cycles := rr.cycles
    have c5 : (real chunk q gb).counters.instructions = gb.counters.instructions := rr.instructions
    have c6 : (real chunk q gb).halt_cycles = gb.halt_cycles := rr.halt_cycles
    rw [c4, c6]
    revert c1 c2 c3 c5
    simp only [real, tail, hRdef]
    intro c1 c2 c3 c5
    rw [← c1, ← c2, ← c3, ← c5]
    rfl
  have hd : Idle (Commute.Hc (Lib.sat_add gb.halt_cycles 1)
      (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions R)) := by
    rw [hR]; exact law.idle_hc _ _ (law.idle_gc _ _ _ _ _ _ (law.idle_run_t n _ hidle))
  rw [e1, law.halt_flag M_T _ (held R) hd hen]
  have hs : (gb.cpu.phase == .stopped) = ((base q gb cart0).cpu.phase == .stopped) := rfl
  have e3 : run_t M_T (Commute.Hc (Lib.sat_add gb.halt_cycles 1)
      (Gc gb.cpu gb.wram gb.hram (gb.counters.cycles + 1) gb.counters.instructions R)) =
      flushed chunk q (advh gb) := by
    rw [hR', base_advh, Commute.run_t_Hc, Commute.run_t_Hc, hR]
    congr 1
    exact (Equiv.lag_mcycle n (base q gb cart0) gb.cpu gb.wram gb.hram _ _ hs).symm
  rw [e3]
  simp only [m_cycle_tail, real, tail, law.halted_twice]
  rfl

/-- With the power on and the buttons as they were, `Gb::cycle` is the powered M-cycle. -/
theorem whole_m_cycle (g : Gb P A) (input : Input) (out : Output) (hp : g.powered = true)
    (hi : input.power = true) (hb : g.joypad.buttons = input.buttons) :
    Ratboy.Gb.cycle m_cycle g input out = m_cycle g out := by
  unfold Ratboy.Gb.cycle
  have e : ({ g with joypad := { g.joypad with buttons := input.buttons } } : Gb P A) = g := by
    rw [← hb]
  rw [e]
  unfold Ratboy.Gb.settle
  dsimp only
  rw [if_pos hp, if_pos hi]
  rfl

/-- **A halted M-cycle of `skip_halt`**, from the lagging console's conditions. -/
theorem halted_plain_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) (out : Output)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hl : gb.joypad.lines_now = gb.joypad.lines) (hh : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F))
    (hs : gb.stop_mode = false)
    (hph : gb.cpu.phase = .halted) (hnext : gb.cpu.next = .idle) (hidu : gb.cpu.idu_addr = none)
    (hack : gb.cpu.irq_ack = none) (hwas : gb.hdma.was_halted = true) (hcopy : gb.hdma.copying = false)
    (hstall : gb.stall = 0) (hreq : gb.hdma.request = .None) (hnoirq : gb.hdma.no_irq = false)
    (hpre : gb.hdma.prefetched = false) (hdma : gb.dma.running = false)
    (hbefore : gb.dma.halted_before = true) (hpause : gb.switch_pause = 0)
    (hpend0 : gb.ie &&& gb.iflag &&& 0x1F = 0)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (hidle : Idle (base q gb cart0)) :
    m_cycle (real chunk q gb) out = (real chunk q (advh gb), out) := by
  obtain ⟨rr, hp⟩ := real_view chunk law h hpend
  have hbody := Steps.body_halted (real chunk q gb) out
    ⟨by rw [rr.joypad]; exact hl, by rw [rr.cpu, rr.joypad]; exact hh, by rw [rr.stop_mode]; exact hs, hrq⟩
    (by rw [rr.cpu]; exact hph) (by rw [rr.cpu]; exact hnext) (by rw [rr.cpu]; exact hidu)
    (by rw [rr.cpu]; exact hack) (by rw [rr.hdma]; exact hwas) (by rw [rr.hdma]; exact hcopy)
    (by rw [rr.stall]; exact hstall) (by rw [rr.hdma]; exact hreq) (by rw [rr.hdma]; exact hnoirq)
    (by rw [rr.hdma]; exact hpre) (by rw [rr.dma]; exact hdma) (by rw [rr.dma]; exact hbefore)
    (by rw [rr.switch_pause]; exact hpause) (by rw [hp, hpend0])
  exact halted_step chunk law h hroom howed hidle hen out hbody

/-- `k` halted M-cycles. -/
def advhN : Nat → Gb P A → Gb P A
  | 0, g => g
  | k + 1, g => advhN k (advh g)

theorem advh_fields (g : Gb P A) : (advh g).cpu = g.cpu ∧ (advh g).joypad = g.joypad ∧
    (advh g).stop_mode = g.stop_mode ∧ (advh g).hdma = g.hdma ∧ (advh g).stall = g.stall ∧
    (advh g).dma = g.dma ∧ (advh g).switch_pause = g.switch_pause ∧ (advh g).ie = g.ie ∧
    (advh g).iflag = g.iflag ∧ (advh g).powered = g.powered ∧ (advh g).tick_phase = g.tick_phase ∧
    ticks_per_t (advh g) = ticks_per_t g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- What the real state must agree on at each halted M-cycle (from the invariant: `IE & IF`
quiet before the next event, HBlank DMA off, the tick count and the APU's debt in range). -/
structure HaltedAt (chunk : Bool) (q : Lag) (g : Gb P A) (n : Nat) : Prop where
  room : g.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18
  owed : q.apu_owed.toNat + hits g.tick_phase.toNat ((n + 4) * ticks_per_t g) 2 < 2 ^ 64
  pend : g.ie &&& (flushed chunk q g).iflag &&& 0x1F = g.ie &&& g.iflag &&& 0x1F
  en : DmaPpu.hdma_enabled (flushed chunk q g).ppu = false
  rq : DmaPpu.take_hdma_request (real chunk q g).ppu = ((real chunk q g).ppu, false)

/-- **`k` halted M-cycles** (`skip_halt`) move the real state by `k` reference cycles. -/
theorem halted_iter (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (input : Input)
    (hi : input.power = true) (out : Output) :
    ∀ (k : Nat) (q : Lag) (gb : Gb P A) (n : Nat) (cart0 : Cart.Cart), LagOk Good q gb n cart0 →
    gb.powered = true → gb.joypad.buttons = input.buttons →
    gb.joypad.lines_now = gb.joypad.lines → gb.cpu.joypad_held = (gb.joypad.lines != 0x0F) →
    gb.stop_mode = false → gb.cpu.phase = .halted → gb.cpu.next = .idle → gb.cpu.idu_addr = none →
    gb.cpu.irq_ack = none → gb.hdma.was_halted = true → gb.hdma.copying = false → gb.stall = 0 →
    gb.hdma.request = .None → gb.hdma.no_irq = false → gb.hdma.prefetched = false →
    gb.dma.running = false → gb.dma.halted_before = true → gb.switch_pause = 0 →
    gb.ie &&& gb.iflag &&& 0x1F = 0 → Idle (base q gb cart0) →
    (∀ j, j < k → HaltedAt chunk q (advhN j gb) (n + 4 * j)) →
    (real chunk q (advhN k gb), out) =
      Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k (real chunk q gb, out) := by
  intro k
  induction k with
  | zero => intro q gb n cart0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl
  | succ k ih =>
    intro q gb n cart0 h hpw hbt hl hh hs hph hnext hidu hack hwas hcopy hstall hreq hnoirq hpre hdma
      hbefore hpause hpend0 hidle hat
    have a0 := hat 0 (by omega)
    simp only [advhN, Nat.mul_zero, Nat.add_zero] at a0
    have rr := rest_real chunk law h
    have step := halted_plain_step chunk law h out a0.room a0.owed hl hh hs hph hnext hidu hack hwas
      hcopy hstall hreq hnoirq hpre hdma hbefore hpause hpend0 a0.pend a0.en a0.rq hidle
    have hw : Ratboy.Gb.cycle m_cycle (real chunk q gb) input out = m_cycle (real chunk q gb) out :=
      whole_m_cycle _ input out (by rw [rr.powered]; exact hpw) hi (by rw [rr.joypad]; exact hbt)
    show (real chunk q (advhN k (advh gb)), out) =
      Sim.iter (fun s => Ratboy.Gb.cycle m_cycle s.1 input s.2) k
        (Ratboy.Gb.cycle m_cycle (real chunk q gb) input out)
    rw [hw, step]
    obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, _, _⟩ := advh_fields gb
    have h' := lagok_advh law h a0.room a0.owed
    refine ih q (advh gb) (n + 4) cart0 h' (by rw [f10]; exact hpw) (by rw [f2]; exact hbt)
      (by rw [f2]; exact hl) (by rw [f1, f2]; exact hh) (by rw [f3]; exact hs) (by rw [f1]; exact hph)
      (by rw [f1]; exact hnext) (by rw [f1]; exact hidu) (by rw [f1]; exact hack)
      (by rw [f4]; exact hwas) (by rw [f4]; exact hcopy) (by rw [f5]; exact hstall)
      (by rw [f4]; exact hreq) (by rw [f4]; exact hnoirq) (by rw [f4]; exact hpre)
      (by rw [f6]; exact hdma) (by show (advh gb).dma.halted_before = true; exact hbefore)
      (by rw [f7]; exact hpause) (by rw [f8, f9]; exact hpend0)
      (by rw [base_advh]; exact law.idle_hc _ _ (law.idle_gc _ _ _ _ _ _ hidle)) ?_
    intro j hj
    have := hat (j + 1) (by omega)
    rw [show n + 4 * (j + 1) = n + 4 + 4 * j by omega] at this
    exact this

/-! ## Any CPU-side update -/

/-- **A quick M-cycle with any CPU-side update `U` is a reference M-cycle of the real state.**
`U` is what the M-cycle's body does (the CPU, plain memory, counters, HDMA/OAM DMA registers, ...),
none of which the T-cycles read; the console after the quick M-cycle lags four T-cycles more
behind the base `U` of the old one. -/
theorem step_generic (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb gb' : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0)
    (h' : LagOk Good q gb' (n + 4) cart0) (U : Gb P A → Gb P A)
    (hbase : base q gb' cart0 = U (base q gb cart0))
    (hrun : ∀ k, run_t k (U (base q gb cart0)) = U (run_t k (base q gb cart0)))
    (hppu : ∀ g : Gb P A, (U g).ppu = g.ppu)
    (hset : ∀ (g : Gb P A) (p : P), U { g with ppu := p } = { U g with ppu := p })
    (hidle : Idle (U (run_t n (base q gb cart0))))
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false) (out out' : Output)
    (hbody : m_cycle_body (real chunk q gb) out = (U (real chunk q gb), out', true)) :
    m_cycle (real chunk q gb) out = (real chunk q gb', out') := by
  have hR := flushed_base chunk law h
  have hR' := flushed_base chunk law h'
  simp only [m_cycle, hbody, if_true]
  generalize hRdef : flushed chunk q gb = R at hR hen hbody
  have e1 : U (real chunk q gb) = { U R with ppu := DmaPpu.set_halted (U R).ppu (held R) } := by
    simp only [real, tail, hRdef]
    rw [hset, hppu]
  have hd : Idle (U R) := by rw [hR]; exact hidle
  have hen' : DmaPpu.hdma_enabled (U R).ppu = false := by rw [hppu]; exact hen
  rw [e1, law.halt_flag M_T _ (held R) hd hen']
  have e3 : run_t M_T (U R) = flushed chunk q gb' := by
    rw [hR', hbase, hR, ← hrun, ← Equiv.run_t_add]
    rfl
  rw [e3]
  simp only [m_cycle_tail, real, tail, law.halted_twice]
  rfl

/-- Telling the lagging console's PPU whether the CPU is held changes no real state: the T-cycles
behind don't read the flag, and `real` tells the PPU again. -/
theorem real_set_halted (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart} (b : Bool)
    (h : LagOk Good q gb n cart0) (h' : LagOk Good q { gb with ppu := DmaPpu.set_halted gb.ppu b } n cart0)
    (hidle : Idle (base q gb cart0)) (hen : DmaPpu.hdma_enabled (base q gb cart0).ppu = false) :
    real chunk q { gb with ppu := DmaPpu.set_halted gb.ppu b } = real chunk q gb := by
  unfold real tail
  rw [flushed_base chunk law h', flushed_base chunk law h]
  have e : base q { gb with ppu := DmaPpu.set_halted gb.ppu b } cart0 =
      { base q gb cart0 with ppu := DmaPpu.set_halted (base q gb cart0).ppu b } := rfl
  rw [e, law.halt_flag n _ b hidle hen]
  simp only [law.halted_twice]
  rfl

/-! ## `halted_cycle` -/

/-- The CPU-side part of a halted M-cycle (`halted_cycle`, `m_cycle_body` of a halted CPU): count
the M-cycle and the halted time, note the HALT for HBlank DMA and OAM DMA, clock the CPU. -/
def Uh (gb : Gb P A) (g : Gb P A) : Gb P A :=
  Commute.Wr (Lib.sat_add gb.halt_cycles 1)
    { gb.hdma with halt_state := if gb.hdma.was_halted then gb.hdma.halt_state else gb.hdma.halt_snapshot,
                   was_halted := true }
    { gb.dma with halted_before := true } gb.ie gb.joypad
    (Gc (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F }) gb.wram gb.hram
      (gb.counters.cycles + 1) gb.counters.instructions g)

/-- quick's console after `halted_cycle`, before it tells the PPU whether the CPU is held. -/
def advhc (gb : Gb P A) : Gb P A :=
  { Uh gb gb with counters := { (Uh gb gb).counters with
      ticks := gb.counters.ticks + UInt64.ofNat (4 * ticks_per_t gb) } }

theorem m_ticks_eq (g : Gb P A) : Lib.m_ticks g = UInt64.ofNat (4 * ticks_per_t g) := by
  unfold Lib.m_ticks ticks_per_t; cases g.double_speed <;> rfl

theorem halted_cycle_some (gb : Gb P A) (g' : Gb P A) (hc : Lib.halted_cycle gb = some g')
    (hph : gb.cpu.phase = .halted) :
    g' = { advhc gb with ppu := DmaPpu.set_halted (advhc gb).ppu (held (advhc gb)) } := by
  have hck : ∀ g : Gb P A, g.cpu = gb.cpu →
      (g.cpu.phase == .exec && g.cpu.opcode == 0x76 && g.cpu.step == 1) = false := by
    intro g e; rw [e, hph]; rfl
  unfold Lib.halted_cycle at hc
  dsimp only at hc
  split at hc
  · cases hc
  · injection hc with hc
    subst hc
    rw [m_ticks_eq]
    unfold advhc Uh Commute.Wr Gc
    cases hw : gb.hdma.was_halted
    · simp only [hw, Bool.not_false, if_true, Bool.false_eq_true, if_false]
      rw [Lib.complete_nocheck _ _ (by exact hck _ rfl)]
      rfl
    · simp only [hw, Bool.not_true, Bool.false_eq_true, if_false, if_true]
      rw [Lib.complete_nocheck _ _ (by exact hck _ rfl)]
      rfl

theorem advhc_eq (gb : Gb P A) :
    advhc gb = Commute.Wr (Lib.sat_add gb.halt_cycles 1)
      { gb.hdma with halt_state := if gb.hdma.was_halted then gb.hdma.halt_state else gb.hdma.halt_snapshot,
                     was_halted := true }
      { gb.dma with halted_before := true } gb.ie gb.joypad
      (adv gb (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F }) gb.wram gb.hram
        (gb.counters.cycles + 1) gb.counters.instructions) := rfl

theorem lagok_advhc {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A} {n : Nat}
    {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64) :
    LagOk Good q (advhc gb) (n + 4) cart0 := by
  have a := lagok_adv law h (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F }) gb.wram gb.hram
    (gb.counters.cycles + 1) gb.counters.instructions hroom howed
  rw [advhc_eq]
  exact ⟨law.good_wr _ _ _ _ _ _ a.good, a.sync, a.cart, a.len, a.crystal, a.owed, a.clock, a.tick, a.apu⟩

/-- **`halted_cycle` is a reference M-cycle of the real state.** -/
theorem halted_cycle_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0) (out : Output)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64)
    (hl : gb.joypad.lines_now = gb.joypad.lines) (hh : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F))
    (hs : gb.stop_mode = false) (hph : gb.cpu.phase = .halted) (hidu : gb.cpu.idu_addr = none)
    (hack : gb.cpu.irq_ack = none) (hcopy : gb.hdma.copying = false) (hstall : gb.stall = 0)
    (hreq : gb.hdma.request = .None) (hpre : gb.hdma.prefetched = false) (hdma : gb.dma.running = false)
    (hpause : gb.switch_pause = 0)
    (hpend : gb.ie &&& (flushed chunk q gb).iflag &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false)
    (hen0 : DmaPpu.hdma_enabled gb.ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false))
    (hidle : Idle (base q gb cart0)) (g' : Gb P A) (hc : Lib.halted_cycle gb = some g') :
    m_cycle (real chunk q gb) out = (real chunk q g', out) := by
  have hcond : gb.hdma.no_irq = false ∧ (gb.config.is_cgb = false → gb.ie &&& gb.iflag &&& 0x1F = 0) ∧
      gb.cpu.next = .idle := by
    unfold Lib.halted_cycle at hc
    dsimp only at hc
    split at hc
    · cases hc
    · rename_i hn
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq] at hn
      obtain ⟨⟨h1, h2⟩, h3⟩ := hn
      refine ⟨h1, fun hcg => ?_, h3⟩
      rw [hcg] at h2
      simpa using h2
  obtain ⟨hnoirq, hdmg, hnext⟩ := hcond
  rw [halted_cycle_some gb g' hc hph]
  have ha := lagok_advhc law h hroom howed
  have hflag : LagOk Good q { advhc gb with ppu := DmaPpu.set_halted (advhc gb).ppu (held (advhc gb)) }
      (n + 4) cart0 := ⟨law.good_halted _ _ ha.good, ha.sync, ha.cart, ha.len, ha.crystal, ha.owed,
        by show (DmaPpu.cc (DmaPpu.set_halted (advhc gb).ppu _)).toNat ≤ _; rw [law.cc_halted]; exact ha.clock,
        ha.tick, ha.apu⟩
  have hidle' : Idle (base q (advhc gb) cart0) := by
    show Idle (Uh gb (base q gb cart0))
    exact law.idle_wr _ _ _ _ _ _ (law.idle_gc _ _ _ _ _ _ hidle)
  rw [real_set_halted chunk law _ ha hflag hidle' hen0]
  obtain ⟨rr, hp⟩ := real_view chunk law h hpend
  have hbody := Steps.body_halted_any (real chunk q gb) out
    ⟨by rw [rr.joypad]; exact hl, by rw [rr.cpu, rr.joypad]; exact hh, by rw [rr.stop_mode]; exact hs, hrq⟩
    (by rw [rr.cpu]; exact hph) (by rw [rr.cpu]; exact hnext) (by rw [rr.cpu]; exact hidu)
    (by rw [rr.cpu]; exact hack) (by rw [rr.hdma]; exact hcopy) (by rw [rr.stall]; exact hstall)
    (by rw [rr.hdma]; exact hreq) (by rw [rr.hdma]; exact hnoirq) (by rw [rr.hdma]; exact hpre)
    (by rw [rr.dma]; exact hdma) (by rw [rr.switch_pause]; exact hpause)
    (by rw [rr.config, hp]; exact hdmg)
  have hU : m_cycle_body (real chunk q gb) out = (Uh gb (real chunk q gb), out, true) := by
    rw [hbody]
    unfold Uh Commute.Wr Gc
    rw [← hp, ← rr.wram, ← rr.hram, ← rr.cycles, ← rr.instructions, ← rr.ie, ← rr.joypad, ← rr.hdma,
      ← rr.dma, ← rr.halt_cycles, ← rr.cpu]
  have hs' : ((Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase == .stopped) =
      ((base q gb cart0).cpu.phase == .stopped) := by
    show _ = (gb.cpu.phase == .stopped)
    simp only [Cpu.clock, hph, Cpu.halted_done]
    split
    · rfl
    · rw [hph]
  exact step_generic chunk law h ha (Uh gb) rfl
    (fun k => by
      unfold Uh
      rw [Commute.run_t_Wr, Behind.run_t_Gc k _ _ _ _ _ _ hs'])
    (fun _ => rfl) (fun _ _ => rfl)
    (law.idle_wr _ _ _ _ _ _ (law.idle_gc _ _ _ _ _ _ (law.idle_run_t n _ hidle))) hen out out hU

end Ratboy.Quick.Assembly
