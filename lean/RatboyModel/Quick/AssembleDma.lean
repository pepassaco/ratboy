/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.AssembleStall
import RatboyModel.Quick.CaseQCycle
/-! # quick = cycle: the OAM DMA step for `Cases.InvX`

`dma_cycle` runs one M-cycle of an OAM DMA with the CPU in HRAM. What `CaseDmaStall.case_dma` asks
beyond `Inv` comes from what `dma_cycle` checked (a runnable CPU, no STOP opcode, a started transfer
with no picture drawn), from the reachable machine (`SaneFacts`: no pending acknowledgement, a DMA
that has started owns OAM, a ROM source below $80) and from `Inv.hold` (no request IE enables is held
on the real state when HALT checks). -/

namespace Ratboy.Quick.AssembleDma

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
  Ratboy.Quick.Assembly Ratboy.Quick.CaseCart

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- `plain_but_dma` refuses a held PPU request. -/
theorem plain_hold {gb : Gb P A} {input : Input} (h : plain_but_dma gb input = true) :
    gb.ppu_irq_hold = 0 := by
  cases e : (gb.ppu_irq_hold != 0)
  · simpa using e
  · unfold plain_but_dma at h; simp [e] at h

/-- `dma_cycle` runs only a runnable CPU. -/
theorem dma_cycle_runnable {gb g : Gb P A} (h : dma_cycle gb = some g) : runnable gb = true := by
  cases e : runnable gb
  · unfold dma_cycle at h
    dsimp only at h
    rw [e] at h
    simp at h
  · rfl

/-- `dma_cycle` refuses a STOP opcode outside a fetch. -/
theorem dma_cycle_op {gb g : Gb P A} (h : dma_cycle gb = some g) :
    gb.cpu.phase ≠ .fetch → gb.cpu.opcode ≠ 0x10 := by
  intro hf ho
  have e1 : (gb.cpu.phase == .fetch) = false := by
    cases e : gb.cpu.phase <;> first | rfl | exact absurd e hf
  have e2 : (gb.cpu.opcode == 0x10) = true := by rw [ho]; rfl
  unfold dma_cycle at h
  dsimp only at h
  split at h
  · cases h
  · rw [if_pos (by rw [e1, e2]; rfl)] at h
    cases h

theorem run_step {gb : Gb P A} (h : running gb = true) (e : gb.cpu.phase = .interrupt) :
    gb.cpu.step.toNat < 4 := by
  unfold running at h
  rw [e] at h
  have : decide (gb.cpu.step < 4) = true := by simpa using h
  have := of_decide_eq_true this
  rw [UInt8.lt_iff_toNat_lt] at this
  exact this

theorem run_ns {gb : Gb P A} (h : running gb = true) : gb.cpu.phase ≠ .stopped := by
  intro e; unfold running at h; rw [e] at h; exact Bool.noConfusion h

theorem run_nh {gb : Gb P A} (h : running gb = true) : gb.cpu.phase ≠ .halted := by
  intro e; unfold running at h; rw [e] at h; exact Bool.noConfusion h

/-- **`StepKind.dma`.** -/
theorem step_dma (chunk : Bool) {input : Input} {stop : Stop} {Good Idle Owned Sane : Gb P A → Prop}
    (E : Cases.Env chunk input stop Good Idle Owned Sane) (dl : CaseStallDma.DmaLaws Good Owned)
    (f0 : UInt64) (s0 : Nat) (l : Final.L P A) (g : Gb P A)
    (hx : Cases.InvX chunk Good Sane l) (hs : should_stop l.2.1 l.2.2 stop f0 s0 = false)
    (hlt : l.2.1.counters.ticks.toNat < l.1.next_event.toNat)
    (hi : input.power = true) (hpw : l.2.1.powered = true) (hrunning : l.2.1.dma.running = true)
    (hpl : plain_but_dma l.2.1 input = true) (hc : dma_cycle l.2.1 = some g) :
    Sound.CaseOk chunk input stop f0 s0 (Cases.InvX chunk Good Sane) l (l.1, g, l.2.2) := by
  have howe := Cases.owed_lt hx
  obtain ⟨q, gb, out⟩ := l
  have inv := hx.inv
  obtain ⟨n, w⟩ := inv.lag
  dsimp only at hs hpw hrunning hpl hc howe w hlt
  have sf := E.facts _ hx.sane
  have rr := AssemblyW.rest_real_w chunk E.law w
  have p := CaseDmaStall.plain_dma_facts hpl
  have hrb := dma_cycle_runnable hc
  have hrn : running gb = true := by
    unfold runnable at hrb
    simp only [Bool.and_eq_true] at hrb
    exact hrb.1.1.1
  obtain ⟨⟨hstart, hpos, _, _, _, hrender, _⟩, eg⟩ := CaseStallDma.dma_cycle_some gb g hc p.req p.en
    (fun i v => dl.en_write _ i v) hrunning (run_nh hrn) (run_ns hrn)
  -- the CPU's update acknowledges nothing and does not stop
  have hack : (CaseStallDma.dmaCpu gb).irq_ack = none := by
    unfold CaseStallDma.dmaCpu
    rw [CaseQCycle.clock_ak _ _ _ (fun e => ⟨by have := sf.istep; rw [rr.cpu] at this; exact this e,
      run_step hrn e⟩)]
    have := sf.ack; rw [rr.cpu] at this; exact this
  have hcstop : (CaseStallDma.dmaCpu gb).phase ≠ .stopped := by
    unfold CaseStallDma.dmaCpu
    exact CaseQCycle.clock_ns _ _ _ (fun hf _ => dma_cycle_op hc hf) (run_ns hrn)
  -- no request IE enables is held on the real state
  have hhold : halt_checking gb.cpu = true → (flushed chunk q.lag gb).ppu_irq_hold &&& gb.ie = 0 := by
    intro _
    have F := flushed_lagW chunk E.law w gb.cart
    have before : q.lag.synced.toNat + n * ticks_per_t gb < q.next_event.toNat := by
      have := w.len; have := w.sync; have := w.cart; omega
    have ih : ∀ c, Stop.QuietH q gb c := hx.inv.hold
    have hq := ih gb.cart n before (by
      have := w.len; have := w.sync; have := w.cart; have := w.tick; omega)
    have e : (flushed chunk q.lag gb).ppu_irq_hold = (run_t n (base q.lag gb gb.cart)).ppu_irq_hold := by
      rw [F]; rfl
    rw [e]
    refine hq.trans ?_
    rw [plain_hold hpl, UInt8.zero_and]
  -- a started transfer owns OAM
  have hown : Owned (real chunk q.lag gb) := by
    refine sf.own (by rw [rr.dma]; exact hrunning) (by rw [rr.dma]; exact hstart)
      (by rw [rr.dma]; omega) ?_
    rw [Cases.render_real chunk E.law E.back w]
    exact hrender
  have c := CaseDmaStall.case_dma chunk E.law dl input stop f0 s0 (q, gb, out) g inv hs hi hpw hrunning hpl hc
    howe hlt (Or.inr E.ticks) (by have := sf.rom; rw [rr.dma] at this; exact this) hack hcstop hhold
    (Cases.hen_flushed chunk E.law E.hdma w p.en)
    (Cases.hrq_real chunk E.law E.hdma w p.en (E.hdma.rq_flag _ (Cases.plain_rq hpl)))
    (Cases.own_base chunk E.law dl E.back w hown gb.cart)
    E.quiet.vram (fun b => E.vown _ b (Cases.own_base chunk E.law dl E.back w hown gb.cart))
  refine Cases.caseOk_x chunk E.sane hx c (by have := E.ticks; omega) ?_ hx.owed
  show CaseObs.SerialOk g
  rw [eg]
  exact hx.serial

end Ratboy.Quick.AssembleDma
