/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Clock
import RatboyModel.Quick.PlainBus
import RatboyModel.Quick.Lib
/-! # What the reference does in the M-cycles quick does not step

Facts about `Clock.m_cycle_body` (crates/gb clock.rt) in the states in which crates/quick replaces
an M-cycle by something shorter. Each says that the M-cycle's bookkeeping, up to its four
T-cycles, comes down to what quick does by itself:

* `body_halted`: a halted CPU with nothing pending (quick's `skip_halt`) only counts the M-cycle
  and the halted time;
* `body_stall`: an M-cycle of the reset stall (quick's `skip_stall`) only counts it and the stall.

The T-cycles (`run_t`) are the parts that quick leaves behind; `Behind.lean` (lean-quick) relates
them to `sync`. -/

namespace Ratboy.Quick.Steps

set_option linter.unusedSectionVars false

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.PlainBus

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- The prologue's conditions that `plain` (crates/quick lib.rt `plain_but_dma`) checks: the joypad
lines are already computed, no STOP mode, the PPU raises no HBlank-DMA request. -/
structure Quiet (gb : Gb P A) : Prop where
  lines : gb.joypad.lines_now = gb.joypad.lines
  held : gb.cpu.joypad_held = (gb.joypad.lines != 0x0F)
  stop : gb.stop_mode = false
  request : DmaPpu.take_hdma_request gb.ppu = (gb.ppu, false)

theorem joypad_quiet (gb : Gb P A) (h : Quiet gb) : joypad_update gb = gb := by
  obtain ⟨hl, hh, _, _⟩ := h
  cases gb with
  | mk config init boot counters cpu ppu apu cart wram hram fea0 ie iflag timer dma hdma serial
      joypad svbk key0 double_speed speed_armed switch_pause counter_reset_due stop_mode stall
      boot_mapped cgb_mode ff72 ff73 ff74 ff75 rp powered tick_phase lcd_off_dots ppu_irq_hold
      ppu_irq_due blank_lcd irq_time halt_cycles =>
    cases cpu
    simp only at hl hh
    have : (joypad.lines == 0x0F && joypad.lines != 0x0F) = false := by
      cases h : joypad.lines == 0x0F <;> simp_all
    simp [joypad_update, hl, hh, this]

theorem stop_wake_quiet (gb : Gb P A) (h : gb.stop_mode = false) : Speed.stop_wake gb = gb := by
  simp [Speed.stop_wake, h]

theorem poll_quiet (gb : Gb P A) (h : DmaPpu.take_hdma_request gb.ppu = (gb.ppu, false)) :
    Hdma.poll gb = gb := by
  simp [Hdma.poll, Hdma.take_request, h]

/-- An M-cycle of the reset stall with the CPU running and no OAM DMA (quick's `skip_stall`
conditions): it counts the M-cycle and one stall M-cycle, and does nothing else. -/
theorem body_stall (gb : Gb P A) (out : Output) (hq : Quiet gb)
    (hph : gb.cpu.phase ≠ .halted) (hpause : gb.switch_pause = 0)
    (hwas : gb.hdma.was_halted = false) (hcopy : gb.hdma.copying = false) (hstall : gb.stall ≠ 0)
    (hbefore : gb.dma.halted_before = false) (hrun : gb.dma.running = false) :
    m_cycle_body gb out =
      ({ gb with counters := { gb.counters with cycles := gb.counters.cycles + 1 },
                 stall := gb.stall - 1 }, out, true) := by
  have e1 : (gb.cpu.phase == .halted) = false := by
    cases h : gb.cpu.phase <;> simp_all
  have hst : (0 : UInt32) < gb.stall := by
    rw [UInt32.lt_iff_toNat_lt]
    have : gb.stall.toNat ≠ 0 := fun h => hstall (UInt32.toNat_inj.mp (by simpa using h))
    simp; omega
  obtain ⟨hl, hh, hs, hr⟩ := hq
  cases gb with
  | mk config init boot counters cpu ppu apu cart wram hram fea0 ie iflag timer dma hdma serial
      joypad svbk key0 double_speed speed_armed switch_pause counter_reset_due stop_mode stall
      boot_mapped cgb_mode ff72 ff73 ff74 ff75 rp powered tick_phase lcd_off_dots ppu_irq_hold
      ppu_irq_due blank_lcd irq_time halt_cycles =>
  cases cpu
  cases hdma
  cases dma
  simp only at hl hh hs hr hph hwas hcopy hstall hbefore hpause hrun e1 hst
  subst hwas hcopy hbefore hpause hs hrun
  have hj : (joypad.lines == 0x0F && joypad.lines_now != 0x0F) = false := by
    rw [hl]; cases h : joypad.lines == 0x0F <;> simp_all
  simp [m_cycle_body, prologue, joypad_update, hl, hh, hj, Speed.stop_wake, Hdma.track_halt,
    Hdma.poll, Hdma.take_request, hr, held, e1, Dma.begin, hst]

/-- A running CPU's M-cycle under `plain` and `runnable` (crates/quick lib.rt): the prologue,
`dmg_early_wake` and the HDMA check do nothing, so the M-cycle is `cpu_access` after the count. -/
theorem body_running (gb : Gb P A) (out : Output) (hq : Quiet gb)
    (hph : gb.cpu.phase ≠ .halted) (hph2 : gb.cpu.phase ≠ .stopped)
    (hwas : gb.hdma.was_halted = false) (hcopy : gb.hdma.copying = false) (hstall : gb.stall = 0)
    (hhalt : gb.halt_cycles = 0) (hreq : gb.hdma.request = .None) :
    m_cycle_body gb out =
      let (g, o) := cpu_access { gb with counters := { gb.counters with cycles := gb.counters.cycles + 1 } } out
      (g, o, true) := by
  have e1 : (gb.cpu.phase == .halted) = false := by
    cases h : gb.cpu.phase <;> simp_all
  have e2 : (gb.cpu.phase == .stopped) = false := by
    cases h : gb.cpu.phase <;> simp_all
  obtain ⟨hl, hh, hs, hr⟩ := hq
  cases gb with
  | mk config init boot counters cpu ppu apu cart wram hram fea0 ie iflag timer dma hdma serial
      joypad svbk key0 double_speed speed_armed switch_pause counter_reset_due stop_mode stall
      boot_mapped cgb_mode ff72 ff73 ff74 ff75 rp powered tick_phase lcd_off_dots ppu_irq_hold
      ppu_irq_due blank_lcd irq_time halt_cycles =>
  cases cpu
  cases hdma
  simp only at hl hh hs hr hph hph2 hwas hcopy hstall hhalt hreq e1 e2
  subst hwas hcopy hstall hs hhalt hreq
  have hj : (joypad.lines == 0x0F && joypad.lines_now != 0x0F) = false := by
    rw [hl]; cases h : joypad.lines == 0x0F <;> simp_all
  simp [m_cycle_body, prologue, joypad_update, hl, hh, hj, Speed.stop_wake, Hdma.track_halt,
    Hdma.poll, Hdma.take_request, hr, held, e1, e2, dmg_early_wake, serves]

/-- What `cpu_access` needs of a state for quick to run its M-cycle by itself (lib.rt
`quick_cycle` under `plain` and `runnable`, with the HALT check left to `behind_cycle`). `d` and
`irq` are the byte the CPU completes with and the lines it is shown. -/
structure PlainCpu (gb : Gb P A) (d : UInt8) : Prop where
  dma : gb.dma.running = false
  before : gb.dma.halted_before = false
  held : held gb = false
  prefetched : gb.hdma.prefetched = false
  noirq : gb.hdma.no_irq = false
  check : halt_checking gb.cpu = false
  oam : gb.config.model = .Dmg → ∀ x, gb.cpu.idu_addr = some x → (x.toNat < 0xFE00 ∨ 0xFEFF < x.toNat)
  ack : (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }).irq_ack = none
  stop : (Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase ≠ .stopped
  pause : gb.switch_pause = 0

/-- The CPU's part of a plain M-cycle: count a fetch, the access's effect `g` on memory, then
`Cpu.clock` with the byte read and `IE & IF`. -/
def plain_done (gb : Gb P A) (g : Gb P A) (d : UInt8) : Gb P A :=
  { g with cpu := Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F } }

theorem cpu_ack_none (c : Cpu.Cpu) (h : c.irq_ack = none) : { c with irq_ack := none } = c := by
  cases c; simp_all

theorem hdma_noirq_false (x : Ratboy.Gb.Hdma) (h : x.no_irq = false) : { x with no_irq := false } = x := by
  cases x; simp_all

theorem gb_switch_same (g : Gb P A) (h : g.switch_pause = 0) : { g with switch_pause := 0 } = g := by
  rw [← h]

theorem complete_plain (g : Gb P A) (d : UInt8) (hnoirq : g.hdma.no_irq = false)
    (hchk : halt_checking g.cpu = false)
    (hack : (Cpu.clock g.cpu d { pending := g.ie &&& g.iflag &&& 0x1F }).irq_ack = none)
    (hstop : (Cpu.clock g.cpu d { pending := g.ie &&& g.iflag &&& 0x1F }).phase ≠ .stopped)
    (hpause : g.switch_pause = 0) :
    complete_cpu g d = { g with cpu := Cpu.clock g.cpu d { pending := g.ie &&& g.iflag &&& 0x1F } } := by
  have e : ((Cpu.clock g.cpu d { pending := g.ie &&& g.iflag &&& 0x1F }).phase == .stopped) = false := by
    cases h : (Cpu.clock g.cpu d { pending := g.ie &&& g.iflag &&& 0x1F }).phase <;> simp_all
  simp only [complete_cpu, clock_cpu, cpu_irq, hnoirq, hchk, Bool.false_eq_true, if_false,
    hdma_noirq_false _ hnoirq, halt_prefetched, Bool.false_and, acknowledge, Cpu.ack,
    hack, cpu_ack_none _ hack, Speed.after_clock, e, Bool.not_false, if_true, Speed.after_running,
    hpause]
  have z : decide ((0 : UInt32) > 0) = false := by decide
  rw [z, Bool.false_and, if_neg (by simp)]

theorem begin_idle (gb : Gb P A) (hrun : gb.dma.running = false) (hb : gb.dma.halted_before = false)
    (hh : held gb = false) : Dma.begin gb = gb := by
  simp only [Dma.begin, hh, hrun, hb, Bool.not_false, Bool.true_or, if_true]
  cases gb with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ dma => cases dma; simp_all

theorem count_fetch_fields (gb : Gb P A) :
    (count_fetch gb).cpu = gb.cpu ∧ (count_fetch gb).dma = gb.dma ∧ (count_fetch gb).hdma = gb.hdma ∧
    (count_fetch gb).switch_pause = gb.switch_pause ∧ (count_fetch gb).ie = gb.ie ∧
    (count_fetch gb).iflag = gb.iflag ∧ (count_fetch gb).config = gb.config := by
  unfold count_fetch; split <;> simp

theorem held_count_fetch (gb : Gb P A) : held (count_fetch gb) = held gb := by
  unfold count_fetch held; split <;> rfl

/-- The DMG OAM bug does nothing when neither the access nor the IDU address is in $FE00-$FEFF. -/
theorem oam_bug_plain (g : Gb P A) (acc : Cpu.Access)
    (hidu : g.config.model = .Dmg → ∀ x, g.cpu.idu_addr = some x → (x.toNat < 0xFE00 ∨ 0xFEFF < x.toNat))
    (hacc : match acc with
      | .read a => (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false
      | .write a _ => (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false
      | .idle => True)
    (hm : g.config.model = .Dmg) : oam_bug g acc = g := by
  have hi := hidu hm
  have hx : ∀ x, g.cpu.idu_addr = some x → (decide (x ≥ 0xFE00) && decide (x ≤ 0xFEFF)) = false := by
    intro x h
    have := hi x h
    bool_false
  have tail : ∀ g2 : Gb P A, g2.cpu = g.cpu →
      (match g2.cpu.idu_addr with
        | some a => if (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = true then
            { g2 with ppu := DmaPpu.oam_bug g2.ppu a 2 } else g2
        | none => g2) = g2 := by
    intro g2 hc
    cases h : g2.cpu.idu_addr with
    | none => rfl
    | some x =>
      dsimp only
      rw [if_neg (by rw [hx x (by rw [← hc]; exact h)]; exact Bool.false_ne_true)]
  have inner : oam_bug_access g acc = g := by
    unfold oam_bug_access
    cases acc with
    | read a =>
      dsimp only
      rw [if_neg (by rw [show (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false from hacc]; exact Bool.false_ne_true)]
      exact tail g rfl
    | write a v =>
      dsimp only
      rw [if_neg (by rw [show (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false from hacc]; exact Bool.false_ne_true)]
      exact tail g rfl
    | idle =>
      dsimp only
      exact tail g rfl
  unfold oam_bug
  split
  · rfl
  · exact inner

/-- **A plain read M-cycle** (lib.rt `quick_cycle`, `Access::Read` of ROM, the boot ROM,
cartridge RAM, WRAM, HRAM or IE): in the reference it is the count of a fetch and `Cpu.clock` with
`read_other`'s byte and `IE & IF`, nothing else. -/
theorem cpu_access_read (gb : Gb P A) (out : Output) (a : UInt16) (hpins : gb.cpu.next = .read a)
    (ha : a.toNat < 0x8000 ∨ (0xA000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨ 0xFF80 ≤ a.toNat)
    (hp : PlainCpu gb (read_other gb a)) :
    cpu_access gb out = (plain_done gb (count_fetch gb) (read_other gb a), out) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := count_fetch_fields gb
  have hb : Dma.begin (count_fetch gb) = count_fetch gb :=
    begin_idle _ (by rw [c2]; exact hp.dma) (by rw [c2]; exact hp.before)
      (by rw [held_count_fetch]; exact hp.held)
  have hbusy : (count_fetch gb).dma.busy = false := by
    simp [OamDma.busy, c2, hp.dma]
  have hread := PlainBus.cpu_read_plain Hdma.hooks (count_fetch gb) a hbusy ha
  have hro : read_other (count_fetch gb) a = read_other gb a := by
    unfold count_fetch; split <;> rfl
  have hoam : (count_fetch gb).config.model = .Dmg →
      oam_bug (count_fetch gb) (Cpu.Access.read a) = count_fetch gb := by
    intro hm
    apply oam_bug_plain _ _ _ _ hm
    · rw [c1]; intro hm x hx; exact hp.oam (by rw [← c7]; exact hm) x hx
    · show (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false
      bool_false
  have hcomp := complete_plain (count_fetch gb) (read_other gb a) (by rw [c3]; exact hp.noirq)
    (by rw [c1]; exact hp.check) (by rw [c1, c5, c6]; exact hp.ack) (by rw [c1, c5, c6]; exact hp.stop)
    (by rw [c4]; exact hp.pause)
  have hpre : (count_fetch gb).hdma.prefetched = false := by rw [c3]; exact hp.prefetched
  simp only [cpu_access, Cpu.pins, hpins, hb, hpre, Bool.false_and, Bool.false_eq_true, if_false,
    access, hread, hro]
  split
  · rename_i hm; rw [hoam (by simpa using hm), hcomp, plain_done, c1, c5, c6]
  · rw [hcomp, plain_done, c1, c5, c6]

/-- Two states that agree on what `complete_cpu` and the OAM bug look at. -/
structure SameCpuSide (g g' : Gb P A) : Prop where
  cpu : g'.cpu = g.cpu
  hdma : g'.hdma = g.hdma
  dma : g'.dma = g.dma
  pause : g'.switch_pause = g.switch_pause
  ie : g'.ie = g.ie
  iflag : g'.iflag = g.iflag
  config : g'.config = g.config

/-- **A plain write M-cycle** (lib.rt `quick_cycle`, `Access::Write` to WRAM, HRAM, the cartridge
or free VRAM): the count of a fetch, the write's effect on memory, `Cpu.clock` with $FF. -/
theorem cpu_access_write (gb : Gb P A) (out : Output) (a : UInt16) (v : UInt8)
    (hpins : gb.cpu.next = .write a v)
    (ha : (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false)
    (g' : Gb P A) (hw : cpu_write Hdma.hooks (count_fetch gb) a v out = (g', out))
    (hs : SameCpuSide (count_fetch gb) g')
    (hp : PlainCpu gb 0xFF) :
    cpu_access gb out = (plain_done gb g' 0xFF, out) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := count_fetch_fields gb
  have hb : Dma.begin (count_fetch gb) = count_fetch gb :=
    begin_idle _ (by rw [c2]; exact hp.dma) (by rw [c2]; exact hp.before)
      (by rw [held_count_fetch]; exact hp.held)
  have hoam : g'.config.model = .Dmg → oam_bug g' (Cpu.Access.write a v) = g' := by
    intro hm
    apply oam_bug_plain _ _ _ ha hm
    rw [hs.cpu, c1]; intro hm' x hx
    exact hp.oam (by rw [← c7, ← hs.config]; exact hm) x hx
  have e1 : g'.cpu = gb.cpu := by rw [hs.cpu, c1]
  have e2 : g'.ie = gb.ie := by rw [hs.ie, c5]
  have e3 : g'.iflag = gb.iflag := by rw [hs.iflag, c6]
  have hcomp := complete_plain g' 0xFF (by rw [hs.hdma, c3]; exact hp.noirq)
    (by rw [e1]; exact hp.check) (by rw [e1, e2, e3]; exact hp.ack) (by rw [e1, e2, e3]; exact hp.stop)
    (by rw [hs.pause, c4]; exact hp.pause)
  have hpre : (count_fetch gb).hdma.prefetched = false := by rw [c3]; exact hp.prefetched
  simp only [cpu_access, Cpu.pins, hpins, hb, hpre, Bool.false_and, Bool.false_eq_true, if_false,
    access, hw]
  have hmod : g'.config.model = gb.config.model := by rw [hs.config, c7]
  split
  · rename_i hm; rw [hoam (by simpa using hm), hcomp, plain_done, e1, e2, e3]
  · rw [hcomp, plain_done, e1, e2, e3]

/-- **An idle M-cycle** of a running CPU under `plain`. -/
theorem cpu_access_idle (gb : Gb P A) (out : Output) (hpins : gb.cpu.next = .idle)
    (hp : PlainCpu gb 0xFF) :
    cpu_access gb out = (plain_done gb (count_fetch gb) 0xFF, out) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := count_fetch_fields gb
  have hb : Dma.begin (count_fetch gb) = count_fetch gb :=
    begin_idle _ (by rw [c2]; exact hp.dma) (by rw [c2]; exact hp.before)
      (by rw [held_count_fetch]; exact hp.held)
  have hoam : (count_fetch gb).config.model = .Dmg →
      oam_bug (count_fetch gb) Cpu.Access.idle = count_fetch gb := by
    intro hm
    apply oam_bug_plain _ _ _ trivial hm
    rw [c1]; intro hm' x hx; exact hp.oam (by rw [← c7]; exact hm) x hx
  have hcomp := complete_plain (count_fetch gb) 0xFF (by rw [c3]; exact hp.noirq)
    (by rw [c1]; exact hp.check) (by rw [c1, c5, c6]; exact hp.ack) (by rw [c1, c5, c6]; exact hp.stop)
    (by rw [c4]; exact hp.pause)
  have hpre : (count_fetch gb).hdma.prefetched = false := by rw [c3]; exact hp.prefetched
  simp only [cpu_access, Cpu.pins, hpins, hb, hpre, Bool.false_and, Bool.false_eq_true, if_false,
    access]
  split
  · rename_i hm; rw [hoam (by simpa using hm), hcomp, plain_done, c1, c5, c6]
  · rw [hcomp, plain_done, c1, c5, c6]

theorem sat_add_one (h : UInt32) :
    (if h == 0xFFFFFFFF then h else h + 1) = Lib.sat_add h 1 := by
  unfold Lib.sat_add
  by_cases e : h = 0xFFFFFFFF
  · subst e; decide
  · have : h.toNat < 0xFFFFFFFF := by
      have := h.toNat_lt; have : h.toNat ≠ 0xFFFFFFFF := fun x => e (UInt32.toNat_inj.mp (by simpa using x))
      omega
    rw [if_neg (by simpa using e), if_neg (by simp; omega)]

/-- `m_cycle_body` past the HDMA and stall checks. -/
theorem body_unfold (gb : Gb P A) (out : Output) (h1 : (prologue gb).hdma.copying = false)
    (h2 : (prologue gb).stall = 0) :
    m_cycle_body gb out =
      if serves (dmg_early_wake (prologue gb)) then (dmg_early_wake (prologue gb), out, false)
      else ((cpu_access (dmg_early_wake (prologue gb)) out).1,
            (cpu_access (dmg_early_wake (prologue gb)) out).2, true) := by
  unfold m_cycle_body
  generalize prologue gb = g at *
  have : ¬ (g.stall > 0) := by rw [h2]; decide
  simp only [h1, Bool.false_eq_true, if_false, this]

/-- A halted M-cycle that `halted_cycle` (lib.rt) takes: the body of `m_cycle` notes the HALT for
HBlank DMA and OAM DMA, counts the halted time and clocks the CPU with `IE & IF`. -/
theorem body_halted_any (gb : Gb P A) (out : Output) (hq : Quiet gb)
    (hph : gb.cpu.phase = .halted) (hnext : gb.cpu.next = .idle) (hidu : gb.cpu.idu_addr = none)
    (hack : gb.cpu.irq_ack = none) (hcopy : gb.hdma.copying = false) (hstall : gb.stall = 0)
    (hreq : gb.hdma.request = .None) (hnoirq : gb.hdma.no_irq = false)
    (hpre : gb.hdma.prefetched = false) (hrun : gb.dma.running = false) (hpause : gb.switch_pause = 0)
    (hdmg : gb.config.is_cgb = false → gb.ie &&& gb.iflag &&& 0x1F = 0) :
    m_cycle_body gb out =
      ({ gb with counters := { gb.counters with cycles := gb.counters.cycles + 1 },
                 hdma := { gb.hdma with
                   halt_state := if gb.hdma.was_halted then gb.hdma.halt_state else gb.hdma.halt_snapshot,
                   was_halted := true },
                 halt_cycles := Lib.sat_add gb.halt_cycles 1,
                 dma := { gb.dma with halted_before := true },
                 cpu := Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F } }, out, true) := by
  obtain ⟨hl, hh, hs, hr⟩ := hq
  have hk_ack : (Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F }).irq_ack = none := by
    simp only [Cpu.clock, hph, Cpu.halted_done]; split <;> simp [Cpu.finish, hack]
  have hk_stop : ((Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F }).phase == .stopped) = false := by
    simp only [Cpu.clock, hph, Cpu.halted_done]; split <;> simp [Cpu.finish, hph]
  have hearly : ∀ (g : Gb P A), g.cpu = gb.cpu → g.config = gb.config → g.ie = gb.ie → g.iflag = gb.iflag →
      dmg_early_wake g = { g with halt_cycles := Lib.sat_add g.halt_cycles 1 } := by
    intro g c1 c2 c3 c4
    have e : (g.cpu.phase == .halted) = true := by rw [c1, hph]; rfl
    simp only [dmg_early_wake, e, Bool.not_true, Bool.false_eq_true, if_false, sat_add_one]
    dsimp only
    cases hc : g.config.is_cgb with
    | true => rw [if_pos (by rw [Bool.true_or, Bool.true_or])]
    | false =>
      have := hdmg (by rw [← c2]; exact hc)
      rw [if_pos (by rw [c3, c4, this, Bool.or_eq_true]; exact Or.inr rfl)]
  let g0 : Gb P A := { gb with counters := { gb.counters with cycles := gb.counters.cycles + 1 } }
  have q0 : Quiet g0 := ⟨hl, hh, hs, hr⟩
  have hheld : held g0 = true := by simp [held, g0, hph]
  have p1 : prologue gb = { g0 with hdma := { gb.hdma with
      halt_state := if gb.hdma.was_halted then gb.hdma.halt_state else gb.hdma.halt_snapshot,
      was_halted := true } } := by
    show Hdma.track_halt (Speed.stop_wake (joypad_update g0)) = _
    rw [joypad_quiet _ q0, stop_wake_quiet g0 hs]
    unfold Hdma.track_halt
    rw [poll_quiet g0 hr]; dsimp only; rw [hheld]
    by_cases hw : gb.hdma.was_halted = true
    · simp [g0, hw]
    · have hw' : gb.hdma.was_halted = false := by simpa using hw
      simp [g0, hw', Hdma.halt_entry, hreq]
  -- the rest of the body
  have hcopy1 : (prologue gb).hdma.copying = false := by rw [p1]; exact hcopy
  have hstall1 : (prologue gb).stall = 0 := by rw [p1]; exact hstall
  rw [body_unfold gb out hcopy1 hstall1]
  rw [hearly _ (by rw [p1]) (by rw [p1]) (by rw [p1]) (by rw [p1])]
  generalize hP2 : ({ prologue gb with halt_cycles := Lib.sat_add (prologue gb).halt_cycles 1 } : Gb P A) = P2
  have s1 : serves P2 = false := by
    rw [← hP2, p1]; simp [serves, g0, hreq]
  have f1 : P2.cpu = gb.cpu := by rw [← hP2, p1]
  have f2 : P2.dma.running = false := by rw [← hP2, p1]; exact hrun
  have f3 : held P2 = true := by simp [held, f1, hph]
  have f4 : P2.hdma.prefetched = false := by rw [← hP2, p1]; exact hpre
  have f5 : P2.config = gb.config := by rw [← hP2, p1]
  have hcf : count_fetch P2 = P2 := by simp [count_fetch, Cpu.at_fetch, f1, hph]
  have hb : Dma.begin P2 = { P2 with dma := { P2.dma with halted_before := true } } := by
    simp only [Dma.begin, f3, f2, Bool.not_false, Bool.true_or, if_true]
  generalize hP3 : ({ P2 with dma := { P2.dma with halted_before := true } } : Gb P A) = P3
  have g1 : P3.cpu = gb.cpu := by rw [← hP3, f1]
  have g2 : P3.hdma = P2.hdma := by rw [← hP3]
  have hoam : P3.config.model = .Dmg → oam_bug P3 Cpu.Access.idle = P3 := by
    intro hm
    apply oam_bug_plain _ _ _ trivial hm
    intro _ x hx; rw [g1, hidu] at hx; cases hx
  have hie : P3.ie = gb.ie := by rw [← hP3, ← hP2, p1]
  have hif : P3.iflag = gb.iflag := by rw [← hP3, ← hP2, p1]
  have hcomp := complete_plain P3 0xFF (by rw [g2, ← hP2, p1]; exact hnoirq)
    (by simp [halt_checking, g1, hph]) (by rw [g1, hie, hif]; exact hk_ack)
    (by rw [g1, hie, hif]; simpa using hk_stop) (by rw [← hP3, ← hP2, p1]; exact hpause)
  have hpre3 : (P3.hdma.prefetched && Cpu.at_fetch P3.cpu) = false := by
    rw [g2, f4]; rfl
  simp only [s1, Bool.false_eq_true, if_false]
  unfold cpu_access
  rw [show Cpu.pins P2.cpu = .idle by simp [Cpu.pins, f1, hnext], hcf, hb, hP3]
  dsimp only
  rw [hpre3]
  simp only [Bool.false_eq_true, if_false, access]
  have hmod : P3.config.model = gb.config.model := by rw [← hP3, f5]
  split
  all_goals first
    | (rename_i hm; rw [hoam (by simpa using hm), hcomp])
    | rw [hcomp]
  all_goals (subst hP3; subst hP2; rw [p1])

/-- A halted CPU with nothing pending, the HALT already noted by HBlank DMA and OAM DMA (quick's
`skip_halt` conditions): the M-cycle up to its T-cycles counts the M-cycle and the halted time, and
does nothing else. -/
theorem body_halted (gb : Gb P A) (out : Output) (hq : Quiet gb)
    (hph : gb.cpu.phase = .halted) (hnext : gb.cpu.next = .idle) (hidu : gb.cpu.idu_addr = none)
    (hack : gb.cpu.irq_ack = none)
    (hwas : gb.hdma.was_halted = true) (hcopy : gb.hdma.copying = false) (hstall : gb.stall = 0)
    (hreq : gb.hdma.request = .None) (hnoirq : gb.hdma.no_irq = false)
    (hpre : gb.hdma.prefetched = false) (hrun : gb.dma.running = false)
    (hbefore : gb.dma.halted_before = true) (hpause : gb.switch_pause = 0)
    (hpend : gb.ie &&& gb.iflag &&& 0x1F = 0) :
    m_cycle_body gb out =
      ({ gb with counters := { gb.counters with cycles := gb.counters.cycles + 1 },
                 halt_cycles := Lib.sat_add gb.halt_cycles 1 }, out, true) := by
  rw [body_halted_any gb out hq hph hnext hidu hack hcopy hstall hreq hnoirq hpre hrun hpause
    (fun _ => hpend)]
  have hc : Cpu.clock gb.cpu 0xFF { pending := gb.ie &&& gb.iflag &&& 0x1F } = gb.cpu := by
    simp only [Cpu.clock, hph, Cpu.halted_done]
    rw [hpend, if_neg (by decide)]
  have hh : { gb.hdma with
      halt_state := if gb.hdma.was_halted then gb.hdma.halt_state else gb.hdma.halt_snapshot,
      was_halted := true } = gb.hdma := by
    rw [hwas, if_pos rfl]; cases h : gb.hdma; rw [h] at hwas; cases hwas; rfl
  have hd : { gb.dma with halted_before := true } = gb.dma := by
    cases h : gb.dma; rw [h] at hbefore; cases hbefore; rfl
  rw [hc, hh, hd]

end Ratboy.Quick.Steps
