/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BehindEq
import RatboyModel.Quick.Steps
import RatboyModel.Quick.Sim
/-! # quick = cycle: the lagging cases

`real` (docs/lean.md "quick = cycle") is lean-quick's `Behind.flushed`: the console with the
timer, serial port, PPU, cartridge crystal and APU caught up to `counters.ticks`. lean-quick's
`flushed_eq_run_t` says that a lagging console stands for `n` T-cycles of the reference from a
base state `G` (the console as it was at `q.synced`, with the CPU's side as it is now). This file
shows that quick's own M-cycles keep that form, one reference M-cycle at a time:

* `run_t_add`, `lag_mcycle`: an M-cycle whose CPU part (`Gc`: CPU, WRAM, HRAM, counters) runs
  ahead and whose four T-cycles stay behind is the reference M-cycle (the access, then the four
  T-cycles) of the state that stands for it;
* `plain_cycle_lag`: so a quick M-cycle (`quick_cycle`, a block's M-cycle) on a console standing
  for `R = run_t n G` gives a console standing for `run_t 4 (body R)`, which is `m_cycle R` up to
  its tail, as soon as the body of `m_cycle R` is that same CPU part (`Steps.cpu_access_*`,
  `Steps.body_running`).

The tail (`m_cycle_tail`, the PPU's halt flag) and the agreement of `IE & IF` between the lagging
and the real console (lean-quick's `QuietPpu`, still to come) are the remaining hypotheses of the
whole-step theorem. -/

namespace Ratboy.Quick.Equiv

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind

variable {P A : Type} [QuickPpu P] [QuickApu A]

theorem run_t_add (a b : Nat) (gb : Gb P A) : run_t (a + b) gb = run_t b (run_t a gb) := by
  induction a generalizing gb with
  | zero => simp [run_t]
  | succ a ih =>
    rw [Nat.add_right_comm]
    simp only [run_t]
    exact ih (t_cycle gb)

/-- **An M-cycle with its T-cycles behind.** The CPU's part of the M-cycle applied to the base
state, followed by `n + 4` T-cycles, is the same part applied to the state that stands for the
lagging console (`run_t n G`), followed by the M-cycle's own four T-cycles. -/
theorem lag_mcycle (n : Nat) (G : Gb P A) (c : Cpu.Cpu) (w h : ByteArray) (cy ins : UInt64)
    (hs : (c.phase == .stopped) = (G.cpu.phase == .stopped)) :
    run_t (n + 4) (Gc c w h cy ins G) = run_t 4 (Gc c w h cy ins (run_t n G)) := by
  rw [run_t_add, run_t_Gc n c w h cy ins G hs]

/-- **A quick M-cycle is a reference M-cycle of the real console.** `gb` lags by `n` T-cycles
behind base `G`, and the quick M-cycle leaves `gb'`, which lags by `n + 4` behind `G` with the
same CPU part applied (both from lean-quick's `flushed_eq_run_t`). If the body of the reference
M-cycle on the real console `R` is exactly that CPU part (`Steps.body_running` with
`Steps.cpu_access_read`/`_write`/`_idle`), then the reference M-cycle of `R` is `gb'` caught up,
with the tail on top. -/
theorem plain_cycle_lag (chunk : Bool) (q q' : Lag) (gb gb' G : Gb P A) (n : Nat) (out : Output)
    (c : Cpu.Cpu) (w h : ByteArray) (cy ins : UInt64)
    (hR : flushed chunk q gb = run_t n G)
    (hR' : flushed chunk q' gb' = run_t (n + 4) (Gc c w h cy ins G))
    (hs : (c.phase == .stopped) = (G.cpu.phase == .stopped))
    (hbody : m_cycle_body (flushed chunk q gb) out = (Gc c w h cy ins (flushed chunk q gb), out, true)) :
    m_cycle (flushed chunk q gb) out = (m_cycle_tail (flushed chunk q' gb'), out) := by
  rw [hR', lag_mcycle n G c w h cy ins hs, ← hR]
  simp only [m_cycle, hbody, if_true]
  rfl

/-- The same for an M-cycle that quick takes with everything caught up to its access and its
four T-cycles left behind (lib.rt `behind_cycle`): after `sync`, the console lags by nothing, so
`n = 0` and the body is whatever `m_cycle_body` does. -/
theorem behind_cycle_lag (chunk : Bool) (q' : Lag) (R gb' : Gb P A) (out out' : Output)
    (B : Gb P A) (hbody : m_cycle_body R out = (B, out', true))
    (hR' : flushed chunk q' gb' = run_t 4 B) :
    m_cycle R out = (m_cycle_tail (flushed chunk q' gb'), out') := by
  rw [hR']
  simp only [m_cycle, hbody, if_true]
  rfl

/-- The body of a plain read M-cycle on the real console is a CPU part in the form
`plain_cycle_lag` needs: `Steps.body_running` then `Steps.cpu_access_read`. -/
theorem plain_read_body (R : Gb P A) (out : Output) (a : UInt16) (hq : Steps.Quiet R)
    (hph : R.cpu.phase ≠ .halted) (hph2 : R.cpu.phase ≠ .stopped)
    (hwas : R.hdma.was_halted = false) (hcopy : R.hdma.copying = false) (hstall : R.stall = 0)
    (hhalt : R.halt_cycles = 0) (hreq : R.hdma.request = .None)
    (hpins : R.cpu.next = .read a)
    (ha : a.toNat < 0x8000 ∨ (0xA000 ≤ a.toNat ∧ a.toNat < 0xFE00) ∨ 0xFF80 ≤ a.toNat)
    (hp : Steps.PlainCpu { R with counters := { R.counters with cycles := R.counters.cycles + 1 } }
      (read_other R a)) :
    m_cycle_body R out =
      (Gc (Cpu.clock R.cpu (read_other R a) { pending := R.ie &&& R.iflag &&& 0x1F }) R.wram R.hram
        (R.counters.cycles + 1)
        (if Cpu.at_fetch R.cpu then R.counters.instructions + 1 else R.counters.instructions) R,
       out, true) := by
  rw [Steps.body_running R out hq hph hph2 hwas hcopy hstall hhalt hreq]
  rw [Steps.cpu_access_read ({ R with counters := { R.counters with cycles := R.counters.cycles + 1 } })
    out a hpins ha hp]
  simp only [Steps.plain_done, count_fetch, Gc]
  split <;> rfl

/-- The body of a plain write M-cycle to WRAM on the real console. -/
theorem plain_wram_body (R : Gb P A) (out : Output) (a : UInt16) (v : UInt8) (hq : Steps.Quiet R)
    (hph : R.cpu.phase ≠ .halted) (hph2 : R.cpu.phase ≠ .stopped)
    (hwas : R.hdma.was_halted = false) (hcopy : R.hdma.copying = false) (hstall : R.stall = 0)
    (hhalt : R.halt_cycles = 0) (hreq : R.hdma.request = .None)
    (hpins : R.cpu.next = .write a v) (h1 : 0xC000 ≤ a.toNat) (h2 : a.toNat < 0xFE00)
    (hp : Steps.PlainCpu { R with counters := { R.counters with cycles := R.counters.cycles + 1 } } 0xFF) :
    m_cycle_body R out =
      (Gc (Cpu.clock R.cpu 0xFF { pending := R.ie &&& R.iflag &&& 0x1F })
        (R.wram.set! (wram_index R a) v) R.hram (R.counters.cycles + 1)
        (if Cpu.at_fetch R.cpu then R.counters.instructions + 1 else R.counters.instructions) R,
       out, true) := by
  rw [Steps.body_running R out hq hph hph2 hwas hcopy hstall hhalt hreq]
  have hbusy : (count_fetch { R with counters := { R.counters with cycles := R.counters.cycles + 1 } }).dma.busy
      = false := by
    have := hp.dma; simp only [count_fetch] at *; split <;> simp [OamDma.busy, this]
  have hw := PlainBus.cpu_write_wram Hdma.hooks _ a v out hbusy h1 h2
  have hx : (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false := by
    rw [Bool.eq_false_iff]; intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le,
      UInt16.reduceToNat] at hc; omega
  rw [Steps.cpu_access_write ({ R with counters := { R.counters with cycles := R.counters.cycles + 1 } })
    out a v hpins hx _ hw (by unfold count_fetch; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hp]
  simp only [Steps.plain_done, count_fetch, Gc]
  have hwi : ∀ g : Gb P A, g.cgb_mode = R.cgb_mode → g.svbk = R.svbk → g.wram = R.wram →
      wram_index g a = wram_index R a := by
    intro g e1 e2 e3; unfold wram_index; rw [e1, e2, e3]
  split
  · rw [hwi _ rfl rfl rfl]; rfl
  · rw [hwi _ rfl rfl rfl]; rfl

/-- The body of a plain write M-cycle to HRAM on the real console. -/
theorem plain_hram_body (R : Gb P A) (out : Output) (a : UInt16) (v : UInt8) (hq : Steps.Quiet R)
    (hph : R.cpu.phase ≠ .halted) (hph2 : R.cpu.phase ≠ .stopped)
    (hwas : R.hdma.was_halted = false) (hcopy : R.hdma.copying = false) (hstall : R.stall = 0)
    (hhalt : R.halt_cycles = 0) (hreq : R.hdma.request = .None)
    (hpins : R.cpu.next = .write a v) (h1 : 0xFF80 ≤ a.toNat) (h2 : a.toNat < 0xFFFF)
    (hp : Steps.PlainCpu { R with counters := { R.counters with cycles := R.counters.cycles + 1 } } 0xFF) :
    m_cycle_body R out =
      (Gc (Cpu.clock R.cpu 0xFF { pending := R.ie &&& R.iflag &&& 0x1F })
        R.wram (R.hram.set! (a - 0xFF80).toNat v) (R.counters.cycles + 1)
        (if Cpu.at_fetch R.cpu then R.counters.instructions + 1 else R.counters.instructions) R,
       out, true) := by
  rw [Steps.body_running R out hq hph hph2 hwas hcopy hstall hhalt hreq]
  have hbusy : (count_fetch { R with counters := { R.counters with cycles := R.counters.cycles + 1 } }).dma.busy
      = false := by
    have := hp.dma; simp only [count_fetch] at *; split <;> simp [OamDma.busy, this]
  have hw := PlainBus.cpu_write_hram Hdma.hooks _ a v out hbusy h1 h2
  have hx : (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false := by
    rw [Bool.eq_false_iff]; intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le,
      UInt16.reduceToNat] at hc; omega
  rw [Steps.cpu_access_write ({ R with counters := { R.counters with cycles := R.counters.cycles + 1 } })
    out a v hpins hx _ hw (by unfold count_fetch; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hp]
  simp only [Steps.plain_done, count_fetch, Gc]
  split <;> rfl

/-- The body of an idle M-cycle of a running CPU on the real console. -/
theorem plain_idle_body (R : Gb P A) (out : Output) (hq : Steps.Quiet R)
    (hph : R.cpu.phase ≠ .halted) (hph2 : R.cpu.phase ≠ .stopped)
    (hwas : R.hdma.was_halted = false) (hcopy : R.hdma.copying = false) (hstall : R.stall = 0)
    (hhalt : R.halt_cycles = 0) (hreq : R.hdma.request = .None) (hpins : R.cpu.next = .idle)
    (hp : Steps.PlainCpu { R with counters := { R.counters with cycles := R.counters.cycles + 1 } } 0xFF) :
    m_cycle_body R out =
      (Gc (Cpu.clock R.cpu 0xFF { pending := R.ie &&& R.iflag &&& 0x1F }) R.wram R.hram
        (R.counters.cycles + 1)
        (if Cpu.at_fetch R.cpu then R.counters.instructions + 1 else R.counters.instructions) R,
       out, true) := by
  rw [Steps.body_running R out hq hph hph2 hwas hcopy hstall hhalt hreq]
  rw [Steps.cpu_access_idle ({ R with counters := { R.counters with cycles := R.counters.cycles + 1 } })
    out hpins hp]
  simp only [Steps.plain_done, count_fetch, Gc]
  split <;> rfl

end Ratboy.Quick.Equiv
