/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.SetNat
/-! `cpu_halted` is read only by `flag_hdma_video` and `Fifo.Line.add_object`: every timing-core
function under `Lcd.update` (the HDMA event aside) commutes with setting it. -/

namespace Ratboy.Ppu

/-- Set the cached event time. -/
def setE (b : UInt64 × UInt64) (p : Core) : Core := { p with cc := b.1, ev_next := b.2 }

/-- The value `mkEvn` leaves inside. -/
def evz : UInt64 := 0

set_basics setE

@[simp] theorem setE.ev_next' (b : UInt64 × UInt64) (p : Core) : (setE b p).ev_next = b.2 := rfl
@[simp, evn] theorem setE.cc' (b : UInt64 × UInt64) (p : Core) : (setE b p).cc = b.1 := rfl
@[simp] theorem setE_setE (a b : UInt64 × UInt64) (p : Core) : setE a (setE b p) = setE a p := rfl

open Lean Meta Simp in
/-- Normal form of a `Core` constructor: the halt flag outside. -/
simproc_decl mkEvn (Core.mk ..) := fun e => do
  let n := e.getAppNumArgs
  let some info := (← getEnv).find? ``Core.mk | return .continue
  let .ctorInfo ci := info | return .continue
  unless n == ci.numFields do return .continue
  let args := e.getAppArgs
  let h := args[35]!
  let c := args[7]!
  if h.isConstOf ``Ratboy.Ppu.evz && c.isConstOf ``Ratboy.Ppu.evz then return .continue
  let inner := mkAppN e.getAppFn ((args.set! 35 (mkConst ``Ratboy.Ppu.evz)).set! 7 (mkConst ``Ratboy.Ppu.evz))
  let pr ← mkAppM ``Prod.mk #[c, h]
  let e' ← mkAppM ``setE #[pr, inner]
  return .visit { expr := e', proof? := some (← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e e')) }

end Ratboy.Ppu
