/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import Lean.Elab.Tactic
/-! `kernel_rfl` closes `a = b` with `Eq.refl a` and leaves the check to the kernel, which computes
`Nat.land` and friends on literals where the elaborator does not. Nothing is trusted: a false goal
is rejected when the theorem is added. -/

open Lean Meta Elab Tactic

elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let type := type.consumeMData
  let type ← if type.isAppOfArity ``Eq 3 then pure type else whnfR type
  unless type.isAppOfArity ``Eq 3 do
    throwError "kernel_rfl: the goal is not an equality"
  let args := type.getAppArgs
  goal.assign (mkApp2 (mkConst ``Eq.refl type.getAppFn.constLevels!) args[0]! args[1]!)
  replaceMainGoal []
