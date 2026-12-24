/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Core
/-! Running the CPU over a stream of bus bytes and interrupt lines. The model has no other input:
`run` is the whole interface between the CPU and the console. -/

namespace Ratboy.Cpu

/-- `n` M-cycles: cycle `k` is finished with the byte `ds k` and the lines `irqs k`. -/
def run (cpu : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq) : Nat → Cpu
  | 0 => cpu
  | n + 1 => clock (run cpu ds irqs n) (ds n) (irqs n)

/-- The state after `n` cycles depends only on the start state and the first `n` inputs. -/
theorem run_congr (cpu : Cpu) (ds ds' : Nat → UInt8) (irqs irqs' : Nat → Irq) (n : Nat)
    (hd : ∀ k < n, ds k = ds' k) (hi : ∀ k < n, irqs k = irqs' k) :
    run cpu ds irqs n = run cpu ds' irqs' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run]
    rw [ih (fun k hk => hd k (by omega)) (fun k hk => hi k (by omega)), hd n (by omega),
      hi n (by omega)]

/-- Running `m + n` cycles is running `m`, then `n` on the rest of the inputs. -/
theorem run_add (cpu : Cpu) (ds : Nat → UInt8) (irqs : Nat → Irq) (m n : Nat) :
    run cpu ds irqs (m + n) =
      run (run cpu ds irqs m) (fun k => ds (m + k)) (fun k => irqs (m + k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show clock (run cpu ds irqs (m + n)) (ds (m + n)) (irqs (m + n)) = _
    rw [ih]; rfl

end Ratboy.Cpu
