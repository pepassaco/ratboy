/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.KeepAttr
import RatboyModel.Ppu.Frame
import RatboyModel.Ppu.Ppu
/-! `keep_nat f`: `f` leaves the field `oam_dma` of its first `Core` argument alone. Only
`Sprites.oam_change_source` (through `Ppu.set_oam_dma`) writes `oam_dma`, so `keep_nat` is not
expected to succeed for it or for its callers. The statement is a projection lemma, not a
commutation (compare `halt_nat`). -/

namespace Ratboy.Ppu

theorem od_ite (c : Prop) [Decidable c] (x y : Core) :
    (if c then x else y).oam_dma = if c then x.oam_dma else y.oam_dma := by split <;> rfl
theorem fst_ite {α : Type} (c : Prop) [Decidable c] (x y : Core × α) :
    (if c then x else y).1 = if c then x.1 else y.1 := by split <;> rfl
theorem kh_ite_self {α : Type} (c : Prop) [Decidable c] (x : α) : (if c then x else x) = x := by
  split <;> rfl

@[kh] theorem Render.update_kh (p : Core) (cc : UInt64) :
    (Render.update p cc).oam_dma = p.oam_dma :=
  congrArg LcdView.oam_dma (Render.update_lcdView p cc)

macro "keep_simp" : tactic =>
  `(tactic| simp only [kh, od_ite, fst_ite, kh_ite_self])

macro "keep_tac" : tactic =>
  `(tactic| ((try keep_simp) <;> (try rfl) <;>
      (repeat' (split <;> (try keep_simp) <;> (try rfl)))))

open Lean Meta Elab Command in
/-- `keep_nat f`: `f .. p ..` has the `oam_dma` of its first `Core` argument `p`.
`keep_nat f by n`: by induction on argument `n`. -/
syntax "keep_nat " ident (" by " num)? : command

open Lean Meta Elab Command in
elab_rules : command
  | `(command| keep_nat $f:ident $[by $indn:num]?) => do
    let ind : Option Ident := indn.map fun n => mkIdent (Name.mkSimple s!"a{n.getNat}")
    let name ← liftCoreM <| realizeGlobalConstNoOverload f
    let (binders, lhs, others) ← liftTermElabM do
      let info ← getConstInfo name
      forallTelescopeReducing info.type fun xs ret => do
        let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
        let mut args : Array Term := #[]
        let mut others : Array Ident := #[]
        let mut st : Option Ident := none
        let mut i := 0
        for x in xs do
          let d ← x.fvarId!.getDecl
          let nm := mkIdent (Name.mkSimple s!"a{i}")
          i := i + 1
          let ty ← PrettyPrinter.delab d.type
          binders := binders.push (← `(bracketedBinder| ($nm : $ty)))
          args := args.push nm
          if some nm.getId != ind.map (·.getId) then others := others.push nm
          if d.type.isConstOf ``Core && st.isNone then st := some nm
        let some s := st | throwError "keep_nat: no Core argument"
        let fid := mkIdent name
        let r0 ← `(@$fid $args*)
        let r ←
          if ret.isConstOf ``Core then pure r0
          else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(($r0).1)
          else throwError "keep_nat: result is not a state"
        let lhs ← `(Core.oam_dma $r = Core.oam_dma $s)
        return (binders, lhs, others)
    let thmRoot := mkIdent (`_root_ ++ name.appendAfter "_kh")
    let fid := mkIdent name
    elabCommand (← match ind with
      | none => `(command| @[kh] theorem $thmRoot $binders* : $lhs := by unfold $fid:ident <;> keep_tac)
      | some n => `(command| @[kh] theorem $thmRoot $binders* : $lhs := by
          revert $others*
          induction $n:ident with
          | zero => intros; simp only [$fid:ident]
          | succ n ih =>
            intros; simp only [$fid:ident]
            ((try simp only [*, od_ite, fst_ite, kh_ite_self, kh]) <;>
              (repeat' (split <;> (try simp only [*, od_ite, fst_ite, kh_ite_self, kh]))) <;> (try rfl))))

end Ratboy.Ppu
