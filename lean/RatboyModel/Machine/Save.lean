/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.Run
import RatboyModel.Gb.ConsoleCycle
/-! # Save survival over whole-machine runs

The save theorem (docs/design.md, "Power and hard reset"; docs/semantics-power.md) for
`Machine.run`: a write to battery-backed cartridge RAM survives a power cut iff the M-cycle that
writes it ran before the cut. The work is lean-console's (`Gb/ConsoleTheorems.lean`
`save_survives_iff`, `Gb/ConsoleCycle.lean` `m_cycle_cartSteps`: the M-cycle reaches the cartridge
only through the CPU's write and the crystal ticks); this file states it for the machine's own run
and adds the cut as a whole-machine statement. -/

namespace Ratboy.Machine

open Ratboy.Gb Ratboy.Cart

variable {P A : Type} [MachinePpu P] [MachineApu A]
set_option linter.unusedSectionVars false

/-- Powered inputs with the given buttons. -/
def powered (bs : List UInt8) : List Input := bs.map fun b => { buttons := b, power := true }

theorem run_on_eq (bs : List UInt8) (gb : Gb P A) :
    run_on Clock.m_cycle bs gb = run gb (powered bs) := by
  induction bs generalizing gb with
  | nil => rfl
  | cons b bs ih => exact ih _

/-- A powered run stays powered and keeps the cartridge's battery flag. -/
theorem run_powered (bs : List UInt8) (gb : Gb P A) (hp : gb.powered = true) :
    (run gb (powered bs)).powered = true ∧ (run gb (powered bs)).cart.battery = gb.cart.battery := by
  rw [← run_on_eq]
  obtain ⟨c, p⟩ := run_on_cart Clock.m_cycle cycle_cart_ops m_cycle_cartSteps bs gb hp
  exact ⟨p, by rw [c, run_battery]⟩

/-- **The cut.** Whatever a powered run did, after a power cut of any length the cartridge's
battery RAM is exactly what it held at the cut. -/
theorem cut_keeps_ram (bs : List UInt8) (b : UInt8) (n : Nat) (gb : Gb P A) (hp : gb.powered = true)
    (hb : gb.cart.battery = true) :
    (off_and_on Clock.m_cycle b n (run gb (powered bs))).cart.ram = (run gb (powered bs)).cart.ram := by
  obtain ⟨p, bat⟩ := run_powered bs gb hp
  exact off_and_on_ram Clock.m_cycle b n _ p (bat.trans hb)

/-- **Save survival, whole machine.** A powered run of the machine (`bs`: the buttons of each
M-cycle) in which M-cycle number `before.length` writes `v` to battery RAM cell `j` (through
address `a`), a cell nothing else in the run touches and that held something else. The power is cut
after `k` M-cycles (`(powered bs).take k`), stays off for `n + 1` M-cycles, and returns. The cell
holds `v` iff the writing M-cycle ran before the cut. -/
theorem save_survives_iff (gb : Gb P A) (bs : List UInt8) (before after : List (List Op))
    (pre post : List Op) (a : UInt16) (v : UInt8) (j : Nat) (w : UInt8) (k n : Nat) (b : UInt8)
    (hp : gb.powered = true) (hb : gb.cart.battery = true)
    (hrun : cycle_ops Clock.m_cycle cycle_cart_ops bs gb =
      before ++ (pre ++ .write a v :: post) :: after)
    (ht : target (Ratboy.Cart.run gb.cart (before.flatten ++ pre)) (.write a v) = some (j, w))
    (hj : j < gb.cart.ram.size) (h0 : gb.cart.ram.get! j ≠ w)
    (hpre : Untouched j gb.cart (before.flatten ++ pre))
    (hpost : Untouched j (step (Ratboy.Cart.run gb.cart (before.flatten ++ pre)) (.write a v))
      (post ++ after.flatten)) :
    (off_and_on Clock.m_cycle b n (run gb (powered (bs.take k)))).cart.ram.get! j = w ↔
      before.length < k := by
  rw [← run_on_eq]
  exact machine_save_survives_iff gb bs before after pre post a v j w k n b hp hb hrun ht hj h0
    hpre hpost

end Ratboy.Machine
