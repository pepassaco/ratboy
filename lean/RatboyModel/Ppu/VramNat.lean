/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.SetNat
/-! VRAM is read by the timing core only through `Render.vram_at` (the renderer's tile fetches).
`setV x` replaces VRAM by `x`: every timing-core function that does not fetch (the events, the LY
counter, the predictions, the sprite tables) commutes with it. -/

namespace Ratboy.Ppu

/-- Replace VRAM. -/
def setV (o : ByteArray) (p : Core) : Core := { p with vram := o }

set_basics setV

theorem setV_vram (o : ByteArray) (p : Core) : (setV o p).vram = o := rfl
@[vramk] theorem setV_setV (a b : ByteArray) (p : Core) : setV a (setV b p) = setV a p := by
  rfl

open Lean Meta Simp in
/-- Normal form of a `Core` constructor: `setV` outside. A constructor whose VRAM is
`(setV o q).vram` is `setV o` of the one with `q.vram`. -/
simproc_decl mkVram (Core.mk ..) := fun e => do
  let n := e.getAppNumArgs
  let some info := (← getEnv).find? ``Core.mk | return .continue
  let .ctorInfo ci := info | return .continue
  unless n == ci.numFields do return .continue
  let fields := getStructureFields (← getEnv) ``Core
  let some io := fields.idxOf? `vram | return .continue
  let args := e.getAppArgs
  let a := args[io]!
  unless a.isAppOfArity ``Core.vram 1 do return .continue
  let s := a.appArg!
  unless s.isAppOfArity ``setV 2 do return .continue
  let o := s.getArg! 0
  let q := s.getArg! 1
  let inner := mkAppN e.getAppFn (args.set! io (mkApp (mkConst ``Core.vram) q))
  let e' ← mkAppM ``setV #[o, inner]
  return .visit { expr := e', proof? := some (← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e e')) }

end Ratboy.Ppu
