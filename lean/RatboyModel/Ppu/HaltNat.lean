/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.SetNat
/-! `cpu_halted` is read only by `flag_hdma_video` and `Fifo.Line.add_object`: every timing-core
function under `Lcd.update` (the HDMA event aside) commutes with setting it. -/

namespace Ratboy.Ppu

/-- Set the halt flag. -/
def setH (b : Bool) (p : Core) : Core := { p with cpu_halted := b }

set_basics setH

@[simp] theorem setH.cpu_halted' (b : Bool) (p : Core) : (setH b p).cpu_halted = b := rfl
@[simp] theorem setH_setH (a b : Bool) (p : Core) : setH a (setH b p) = setH a p := rfl

open Lean Meta Simp in
/-- Normal form of a `Core` constructor: the halt flag outside. -/
simproc_decl mkHalt (Core.mk ..) := fun e => do
  let n := e.getAppNumArgs
  let some info := (← getEnv).find? ``Core.mk | return .continue
  let .ctorInfo ci := info | return .continue
  unless n == ci.numFields do return .continue
  let args := e.getAppArgs
  let h := args[3]!
  if h.isConstOf ``Bool.false then return .continue
  let inner := mkAppN e.getAppFn (args.set! 3 (mkConst ``Bool.false))
  let e' ← mkAppM ``setH #[h, inner]
  return .visit { expr := e', proof? := some (← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e e')) }

end Ratboy.Ppu
