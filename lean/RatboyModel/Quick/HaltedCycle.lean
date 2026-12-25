/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Steps
/-! # `halted_cycle` against the reference (lib.rt) -/

namespace Ratboy.Quick.Steps

open Ratboy.Gb Ratboy.Gb.Clock

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-- **`halted_cycle`** (lib.rt) is the reference's halted M-cycle without its T-cycles: the body
and the tail of `m_cycle` leave quick's state, at the old tick. -/
theorem halted_cycle_eq (gb : Gb P A) (out : Output) (hq : Quiet gb)
    (hph : gb.cpu.phase = .halted) (hidu : gb.cpu.idu_addr = none)
    (hack : gb.cpu.irq_ack = none) (hcopy : gb.hdma.copying = false) (hstall : gb.stall = 0)
    (hreq : gb.hdma.request = .None) (hpre : gb.hdma.prefetched = false)
    (hrun : gb.dma.running = false) (hpause : gb.switch_pause = 0)
    (g' : Gb P A) (hc : Lib.halted_cycle gb = some g') :
    m_cycle_tail (m_cycle_body gb out).1 =
      { g' with counters := { g'.counters with ticks := gb.counters.ticks } } := by
  unfold Lib.halted_cycle at hc
  simp only at hc
  split at hc
  · cases hc
  · rename_i hcond
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, bne_eq_false_iff_eq] at hcond
    obtain ⟨⟨hnoirq, hdmg⟩, hnext⟩ := hcond
    cases hc
    have hdmg' : gb.config.is_cgb = false → gb.ie &&& gb.iflag &&& 0x1F = 0 := by
      intro h; have := hdmg; simp [h] at this; exact this
    rw [Lib.complete_nocheck _ _ (by show (gb.cpu.phase == .exec && _ && _) = false; rw [hph]; rfl)]
    rw [body_halted_any gb out hq hph hnext hidu hack hcopy hstall hreq hnoirq hpre hrun hpause hdmg']
    by_cases hw : gb.hdma.was_halted = true
    · simp [m_cycle_tail, hw, held]
    · have hw' : gb.hdma.was_halted = false := by simpa using hw
      simp [m_cycle_tail, hw', held]

end Ratboy.Quick.Steps
