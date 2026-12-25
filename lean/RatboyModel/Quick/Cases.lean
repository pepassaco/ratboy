/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Laws
import RatboyModel.Quick.CaseHalt
/-! # quick = cycle: the assembly of the cases

The loop invariant of the final theorem is `InvX`: `Sound.Inv` (the lagging state stands for
the reference) plus

* `sane`: a property `Sane` of the **real** state. It is any invariant of the reference machine
  (preserved by `Final.ref`), so it is kept by every step for free (`CaseOk` moves the real state
  by reference cycles). The facts the cases need about the reachable machine (OAM DMA flags, the
  halted CPU's pins, no pending acknowledgement, HDMA bookkeeping) live there, proved once for the
  concrete machine;
* `serial`: a serial transfer under way has bits left (`CaseObs.SerialOk`, on the lagging console);
* `owed`: the sound unit owes no more dots than ticks have passed. -/

namespace Ratboy.Quick.Cases

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
  Ratboy.Quick.Assembly Ratboy.Quick.Sound

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- The extended loop invariant. -/
structure InvX (chunk : Bool) (Good Sane : Gb P A → Prop) (l : Final.L P A) : Prop where
  inv : Inv Good l
  sane : Sane (real chunk l.1.lag l.2.1)
  serial : CaseObs.SerialOk l.2.1
  owed : l.1.lag.apu_owed.toNat ≤ l.1.lag.synced.toNat

/-- `Sane` is an invariant of the reference machine with input `input`. -/
def SaneRef (input : Input) (Sane : Gb P A → Prop) : Prop :=
  ∀ (g : Gb P A) (out : Output), Sane g → g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18 → Sane (Final.ref input (g, out)).1

theorem sane_iter {input : Input} {Sane : Gb P A → Prop} (hs : SaneRef input Sane) :
    ∀ (k : Nat) (s : Gb P A × Output), Sane s.1 →
      (∀ j, j < k → (Sim.iter (Final.ref input) j s).1.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18) →
      Sane (Sim.iter (Final.ref input) k s).1
  | 0, _, h, _ => h
  | k + 1, s, h, hr => sane_iter hs k (Final.ref input s) (hs s.1 s.2 h (hr 0 (Nat.zero_lt_succ _)))
      (fun j hj => hr (j + 1) (Nat.succ_lt_succ hj))

/-- **A case for `Inv` is a case for `InvX`** once the step keeps the serial and sound-unit facts. -/
theorem caseOk_x (chunk : Bool) {Good Sane : Gb P A → Prop} {input : Input} (hs : SaneRef input Sane)
    {stop : Stop} {f0 : UInt64} {s0 : Nat} {l l' : Final.L P A} (hl : InvX chunk Good Sane l)
    (c : CaseOk chunk input stop f0 s0 (Inv Good) l l')
    (hst : stop.ticks.toNat ≤ 2 ^ 59 - 2 ^ 18)
    (hser : CaseObs.SerialOk l'.2.1) (how : l'.1.lag.apu_owed.toNat ≤ l'.1.lag.synced.toNat) :
    CaseOk chunk input stop f0 s0 (InvX chunk Good Sane) l l' := by
  obtain ⟨k, hk, hr, hb, hi⟩ := c
  refine ⟨k, hk, hr, hb, { inv := hi, sane := ?_, serial := hser, owed := how }⟩
  have := sane_iter hs k (real chunk l.1.lag l.2.1, l.2.2) hl.sane (fun j hj => by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      show (real chunk l.1.lag l.2.1).counters.ticks.toNat < _
      rw [Stop.real_ticks]; have := hl.inv.room; omega
    · have := (CaseHalt.not_stopped (hb j h0 hj)).1; omega)
  rw [← hr] at this
  exact this

/-- The PPU's sticky HBlank DMA flag is clear at a plain step. -/
theorem plain_rq {gb : Gb P A} {input : Input} (h : plain_but_dma gb input = true) :
    LibPpu.hdma_request gb.ppu = false := by
  cases hr : LibPpu.hdma_request gb.ppu
  · rfl
  · unfold plain_but_dma at h; simp [hr] at h

theorem plain_rq' {gb : Gb P A} {input : Input} (h : plain gb input = true) :
    LibPpu.hdma_request gb.ppu = false := by
  unfold plain at h
  simp only [Bool.and_eq_true] at h
  exact plain_rq h.2

/-! ## HBlank DMA off behind -/

theorem hen_flushed (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (hl : Laws.HdmaLaws P A) {q : Lag} {gb : Gb P A} {n : Nat} (h : CaseCart.LagW Good q gb n)
    (hen : DmaPpu.hdma_enabled gb.ppu = false) :
    DmaPpu.hdma_enabled (flushed chunk q gb).ppu = false := by
  rw [CaseCart.flushed_lagW chunk law h gb.cart]
  exact hl.en_run_t n _ hen

theorem hrq_real (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    (hl : Laws.HdmaLaws P A) {q : Lag} {gb : Gb P A} {n : Nat} (h : CaseCart.LagW Good q gb n)
    (hen : DmaPpu.hdma_enabled gb.ppu = false)
    (hnr : DmaPpu.take_hdma_request gb.ppu = (gb.ppu, false)) :
    DmaPpu.take_hdma_request (real chunk q gb).ppu = ((real chunk q gb).ppu, false) := by
  show DmaPpu.take_hdma_request (DmaPpu.set_halted (flushed chunk q gb).ppu _) = _
  apply hl.rq_halted
  rw [CaseCart.flushed_lagW chunk law h gb.cart]
  exact hl.rq_run_t n (base q gb gb.cart) hen hnr

/-! ## What the reachable machine gives -/

/-- The facts about a reachable reference state that the cases use. -/
structure SaneFacts (Good Idle Owned : Gb P A → Prop) (g : Gb P A) : Prop where
  /-- A halted CPU has idle pins and no pending IDU address. -/
  halted_pins : g.cpu.phase = .halted → g.cpu.next = .idle ∧ g.cpu.idu_addr = none
  /-- No acknowledgement is left between M-cycles. -/
  ack : g.cpu.irq_ack = none
  /-- With no OAM DMA under way the PPU's DMA flag is off. -/
  idle : g.dma.running = false → Idle g
  /-- A DMA from the ROM area has a source page below $80. -/
  rom : g.dma.src = .Rom → g.dma.reg < 0x80
  /-- A started OAM DMA under way owns OAM when no picture is drawn. -/
  own : g.dma.running = true → g.dma.start_pos = 0 → g.dma.pos.toNat < 0xFE → LibPpu.render g.ppu = false →
    Owned g
  /-- An interrupt dispatch is past its first step. -/
  istep : g.cpu.phase = .interrupt → g.cpu.step.toNat ≠ 0
  /-- HALT's check cycle shows no write. -/
  wrchk : ∀ a v, g.cpu.next = .write a v → halt_checking g.cpu = false
  /-- The PPU invariant holds of every reachable state. -/
  good : Good g
  /-- The PPU clock moves at most two dots per tick, after the boot ROM's dots (machine-link). -/
  clock : (DmaPpu.cc g.ppu).toNat ≤ 2 * g.counters.ticks.toNat + 2 ^ 19
  /-- A serial transfer under way has bits left. -/
  serial : CaseObs.SerialOk g
  /-- The PPU has been told whether the CPU is held (every cycle ends with `m_cycle_tail`). -/
  flag : Assembly.tail g = g
  /-- The sound unit is well formed (`QuickApu.wf`). -/
  apu : QuickApu.wf g.apu

theorem idle_base (chunk : Bool) {Good Idle Owned : Gb P A → Prop} (law : Laws Good Idle)
    (bl : Laws.BackLaws Idle Owned) {q : Lag} {gb : Gb P A} {n : Nat} (h : CaseCart.LagW Good q gb n)
    (hi : Idle (real chunk q gb)) (c : Cart.Cart) : Idle (base q gb c) := by
  have h1 : Idle (flushed chunk q gb) := bl.idle_halted_back _ _ hi
  rw [CaseCart.flushed_lagW chunk law h gb.cart] at h1
  have h2 : Idle (Ratboy.Gb.Clock.run_t n (base q gb gb.cart)) := bl.idle_ppu (CaseCart.Sc (cart_sync q gb).2.cart (Ratboy.Gb.Clock.run_t n (base q gb gb.cart))) _ rfl h1
  exact bl.idle_ppu (base q gb gb.cart) _ rfl (bl.idle_back n _ h2)

theorem own_base (chunk : Bool) {Good Idle Owned : Gb P A → Prop} (law : Laws Good Idle)
    (dl : CaseStallDma.DmaLaws Good Owned)
    (bl : Laws.BackLaws Idle Owned) {q : Lag} {gb : Gb P A} {n : Nat} (h : CaseCart.LagW Good q gb n)
    (hi : Owned (real chunk q gb)) (c : Cart.Cart) : Owned (base q gb c) := by
  have h1 : Owned (flushed chunk q gb) := bl.own_halted_back _ _ hi
  rw [CaseCart.flushed_lagW chunk law h gb.cart] at h1
  have h2 : Owned (Ratboy.Gb.Clock.run_t n (base q gb gb.cart)) := dl.own_rest (CaseCart.Sc (cart_sync q gb).2.cart (Ratboy.Gb.Clock.run_t n (base q gb gb.cart))) _ rfl h1
  exact dl.own_rest (base q gb gb.cart) _ rfl (bl.own_back n _ h2)

theorem render_real (chunk : Bool) {Good Idle Owned : Gb P A → Prop} (law : Laws Good Idle)
    (bl : Laws.BackLaws Idle Owned) {q : Lag} {gb : Gb P A} {n : Nat} (h : CaseCart.LagW Good q gb n) :
    LibPpu.render (real chunk q gb).ppu = LibPpu.render gb.ppu := by
  show LibPpu.render (DmaPpu.set_halted (flushed chunk q gb).ppu _) = _
  rw [bl.render_halted, CaseCart.flushed_lagW chunk law h gb.cart]
  exact bl.render_run_t n _

/-! ## Arithmetic in a clean context -/

theorem ar_owed {o s c t : Nat} (h1 : o ≤ s) (h2 : s ≤ c) (h3 : c ≤ t) (h4 : t < 2 ^ 59 - 2 ^ 18) : o < 2 ^ 59 - 2 ^ 18 := by
  omega
theorem ar_skip {t k m st j : Nat} (hb : t + (k - 1) * m < st) (hs : st ≤ 2 ^ 59 - 2 ^ 18 - 16) (hj : j < k)
    (hm : j * m ≤ (k - 1) * m) : t + j * m < 2 ^ 59 - 2 ^ 18 - 8 := by
  omega
theorem ar_mul {j k m : Nat} (hj : j < k) : j * m ≤ (k - 1) * m := Nat.mul_le_mul_right _ (by omega)

/-! ## The cases -/

/-- The facts every case takes from the invariant and the laws. -/
structure Env (chunk : Bool) (input : Input) (stop : Stop) (Good Idle Owned Sane : Gb P A → Prop) : Prop where
  law : Laws Good Idle
  hdma : Laws.HdmaLaws P A
  back : Laws.BackLaws Idle Owned
  quiet : CaseObs.Quiets Good
  obs : CaseObs.ObsLaws Good
  facts : ∀ g, Sane g → SaneFacts Good Idle Owned g
  sane : SaneRef input Sane
  /-- The stop tick (the release bound 2^58 is far inside): a block's 600000 M-cycles from below it
  stay below `2^59 - 2^18`. -/
  ticks23 : stop.ticks.toNat ≤ 2 ^ 59 - 2 ^ 18 - 2 ^ 23
  /-- `Idle` and `Owned` do not read the VRAM. -/
  vidle : ∀ (g : Gb P A) (b : ByteArray), Idle g → Idle (Stop.vr g b)
  vown : ∀ (g : Gb P A) (b : ByteArray), Owned g → Owned (Stop.vr g b)
  /-- A reference cycle moves the tick count by at most one M-cycle (machine-link). -/
  step_ticks : ∀ (g : Gb P A) (out : Output), g.counters.ticks.toNat < 2 ^ 62 →
    (Final.ref input (g, out)).1.counters.ticks.toNat ≤ g.counters.ticks.toNat + 8
  /-- The VRAM store leaves the sticky HBlank DMA request alone. -/
  vrq : ∀ (p : P) (b : ByteArray), LibPpu.hdma_request (PpuPort.set_vram p b) = LibPpu.hdma_request p
  /-- With the LCD on, the next LY change is near the PPU clock (lean-ppu: `Tm.soon`). -/
  lyt : ∀ g : Gb P A, Good g → (DmaPpu.cc g.ppu).toNat < 2 ^ 60 →
    (QuickPpu.lcdc g.ppu &&& 0x80 == 0) = false →
    (LibPpu.ly_time g.ppu).toNat ≤ (DmaPpu.cc g.ppu).toNat + 1000
  /-- With the power on, a reachable CPU at a fetch is at an instruction boundary (machine-link). -/
  fin : ∀ g : Gb P A, Sane g → input.power = true → g.powered = true → g.cpu.phase = .fetch →
    Block.finalize g.cpu = g.cpu

theorem Env.ticks64 {chunk : Bool} {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Env chunk input stop Good Idle Owned Sane) : stop.ticks.toNat ≤ 2 ^ 59 - 2 ^ 18 - 64 := by
  have := E.ticks23; omega

theorem Env.ticks {chunk : Bool} {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Env chunk input stop Good Idle Owned Sane) : stop.ticks.toNat ≤ 2 ^ 59 - 2 ^ 18 - 16 := by
  have := E.ticks64; omega

theorem owed_lt {chunk : Bool} {Good Sane : Gb P A → Prop} {l : Final.L P A} (hx : InvX chunk Good Sane l) :
    l.1.lag.apu_owed.toNat < 2 ^ 59 - 2 ^ 18 := by
  obtain ⟨b1, b2⟩ := bounds hx.inv
  exact ar_owed hx.owed b1 b2 hx.inv.room

/-- **`StepKind.skip`.** -/
theorem step_skip (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Env chunk input stop Good Idle Owned Sane) (f0 : UInt64) (s0 : Nat) (l : Final.L P A) (g : Gb P A)
    (hx : InvX chunk Good Sane l) (hs : should_stop l.2.1 l.2.2 stop f0 s0 = false)
    (hi : input.power = true) (hpw : l.2.1.powered = true) (hpl : plain l.2.1 input = true)
    (hstall : ¬ l.2.1.stall > 0) (hph : l.2.1.cpu.phase = .halted)
    (hk : skip_halt l.2.1 l.1.next_event stop = some g) :
    CaseOk chunk input stop f0 s0 (InvX chunk Good Sane) l (l.1, g, l.2.2) := by
  have howe := owed_lt hx
  obtain ⟨q, gb, out⟩ := l
  have inv := hx.inv
  obtain ⟨n, w⟩ := inv.lag
  dsimp only at hs hpw hpl hstall hph hk howe w
  have sf := E.facts _ hx.sane
  have rr := AssemblyW.rest_real_w chunk E.law w
  have p := CaseHalt.plain_facts hpl
  have hph' : (real chunk q.lag gb).cpu.phase = .halted := by rw [rr.cpu]; exact hph
  obtain ⟨hnext, hidu⟩ := sf.halted_pins hph'
  rw [rr.cpu] at hnext hidu
  have hack : gb.cpu.irq_ack = none := by have := sf.ack; rw [rr.cpu] at this; exact this
  have hidle := idle_base chunk E.law E.back w (sf.idle (by rw [rr.dma]; exact p.dma)) gb.cart
  have hpos := (CaseHalt.skip_halt_cond hk).2.2.2
  have b := CaseHalt.cycles_to_bounds gb q.next_event stop hpos
  have wj : ∀ j, j < cycles_to gb q.next_event stop →
      CaseCart.LagW Good q.lag (advhN j gb) (n + 4 * j) := fun j hj =>
    CaseHalt.lagw_advhN E.law howe j gb n w (ar_skip b.2.1 E.ticks hj (ar_mul hj))
  have en : ∀ j, DmaPpu.hdma_enabled (advhN j gb).ppu = false := fun j => by
    rw [CaseHalt.advhN_eq]; exact p.en
  have c := CaseHalt.case_skip chunk E.law input stop f0 s0 (q, gb, out) g inv hs hi hpw hpl hstall hph hk
    hnext hidu hack howe (Or.inr E.ticks) hidle
    (fun j hj => hen_flushed chunk E.law E.hdma (wj j hj) (en j))
    (fun j hj => hrq_real chunk E.law E.hdma (wj j hj) (en j) (by rw [CaseHalt.advhN_eq]; exact E.hdma.rq_flag _ (plain_rq' hpl)))
  refine caseOk_x chunk E.sane hx c (by have := E.ticks; omega) ?_ hx.owed
  rw [CaseHalt.skip_halt_eq hk, CaseHalt.advhN_eq]
  exact hx.serial

end Ratboy.Quick.Cases
