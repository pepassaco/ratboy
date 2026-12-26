/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.SetNat
/-! OAM is read by the timing core only through `Render.oam_at`, which gives $FF while OAM DMA runs.
`setO o` replaces OAM by `o` when OAM DMA runs (and does nothing otherwise): `oam_at` cannot see it,
and every timing-core function under `Lcd.update` commutes with it. -/

namespace Ratboy.Ppu

/-- Replace OAM by `o` while OAM DMA runs. -/
def setO (o : ByteArray) (p : Core) : Core := { p with oam := if p.oam_dma then o else p.oam }

set_basics setO

theorem setO_oam (o : ByteArray) (p : Core) : (setO o p).oam = if p.oam_dma then o else p.oam := rfl
@[oamk] theorem setO_setO (a b : ByteArray) (p : Core) : setO a (setO b p) = setO a p := by
  unfold setO; dsimp only; cases p.oam_dma <;> rfl

/-- `oam_at` cannot see `setO`. -/
@[oamk] theorem _root_.Ratboy.Ppu.Render.oam_at_setO (a0 : Core) (a1 : Nat) (ho : ByteArray) :
    Render.oam_at (setO ho a0) a1 = Render.oam_at a0 a1 := by
  unfold Render.oam_at
  rw [setO.oam_dma, setO_oam]
  cases a0.oam_dma <;> rfl

open Lean Meta Simp in
/-- Normal form of a `Core` constructor: `setO` outside. A constructor whose OAM is
`(setO o q).oam` and whose OAM DMA flag is `q.oam_dma` is `setO o` of the one with `q.oam`. -/
simproc_decl mkOam (Core.mk ..) := fun e => do
  let n := e.getAppNumArgs
  let some info := (← getEnv).find? ``Core.mk | return .continue
  let .ctorInfo ci := info | return .continue
  unless n == ci.numFields do return .continue
  let fields := getStructureFields (← getEnv) ``Core
  let some io := fields.idxOf? `oam | return .continue
  let some id := fields.idxOf? `oam_dma | return .continue
  let args := e.getAppArgs
  let a := args[io]!
  unless a.isAppOfArity ``Core.oam 1 do return .continue
  let s := a.appArg!
  unless s.isAppOfArity ``setO 2 do return .continue
  let o := s.getArg! 0
  let q := s.getArg! 1
  unless ← isDefEq args[id]! (mkApp (mkConst ``Core.oam_dma) q) do return .continue
  let inner := mkAppN e.getAppFn (args.set! io (mkApp (mkConst ``Core.oam) q))
  let e' ← mkAppM ``setO #[o, inner]
  return .visit { expr := e', proof? := some (← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e e')) }

end Ratboy.Ppu
