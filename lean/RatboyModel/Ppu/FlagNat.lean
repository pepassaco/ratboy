/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.SetNat
/-! The two HBlank flags (`hdma_request`, `hblank_edge`) are written but never read by the timing
core. -/

namespace Ratboy.Ppu

/-- Values of the two flags. -/
structure HF where
  r : Bool
  e : Bool

/-- Set both flags. -/
def setF (b : HF) (p : Core) : Core := { p with hdma_request := b.r, hblank_edge := b.e }

set_basics setF

@[simp] theorem setF.hdma_request' (b : HF) (p : Core) : (setF b p).hdma_request = b.r := rfl
@[simp] theorem setF.hblank_edge' (b : HF) (p : Core) : (setF b p).hblank_edge = b.e := rfl
@[simp] theorem setF_setF (a b : HF) (p : Core) : setF a (setF b p) = setF a p := rfl

open Lean Meta Simp in
/-- Normal form of a `Core` constructor: the two flags outside. -/
simproc_decl mkFlags (Core.mk ..) := fun e => do
  let n := e.getAppNumArgs
  let some info := (← getEnv).find? ``Core.mk | return .continue
  let .ctorInfo ci := info | return .continue
  unless n == ci.numFields do return .continue
  let fields := getStructureFields (← getEnv) ``Core
  let some i := fields.findIdx? (· == `hdma_request) | return .continue
  let some j := fields.findIdx? (· == `hblank_edge) | return .continue
  let args := e.getAppArgs
  let r := args[i]!
  let ed := args[j]!
  if r.isConstOf ``Bool.false && ed.isConstOf ``Bool.false then return .continue
  let inner := mkAppN e.getAppFn ((args.set! i (mkConst ``Bool.false)).set! j (mkConst ``Bool.false))
  let e' ← mkAppM ``setF #[← mkAppM ``HF.mk #[r, ed], inner]
  return .visit { expr := e', proof? := some (← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e e')) }

end Ratboy.Ppu
