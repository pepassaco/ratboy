/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Ppu
import Lean
import RatboyModel.Ppu.HaltAttr
/-! `cpu_halted` is read only by `flag_hdma_video` and `Fifo.Line.add_object`: every timing-core
function under `Lcd.update` (the HDMA event aside) commutes with setting it. -/

namespace Ratboy.Ppu

/-- Set the halt flag. -/
def setH (b : Bool) (p : Core) : Core := { p with cpu_halted := b }

/-- `setH` on the state part of a result. -/
def setH1 {α : Type} (b : Bool) (r : Core × α) : Core × α := (setH b r.1, r.2)

open Lean Meta Elab Command in
/-- One `simp` lemma per `Core` field but `cpu_halted`. -/
elab "gen_setH_proj" : command => do
  let env ← getEnv
  for f in getStructureFields env ``Core do
    if f != `cpu_halted then
      let proj := mkIdent (``Core ++ f)
      let nm := mkIdent (`setH ++ f)
      elabCommand (← `(command| @[simp, halt] theorem $nm (b : Bool) (p : Core) : $proj (setH b p) = $proj p := rfl))

gen_setH_proj

@[simp] theorem setH.cpu_halted' (b : Bool) (p : Core) : (setH b p).cpu_halted = b := rfl
@[simp] theorem setH_setH (a b : Bool) (p : Core) : setH a (setH b p) = setH a p := rfl
theorem setH_ite (b : Bool) (c : Prop) [Decidable c] (x y : Core) :
    setH b (if c then x else y) = if c then setH b x else setH b y := by split <;> rfl
theorem setH1_ite {α : Type} (b : Bool) (c : Prop) [Decidable c] (x y : Core × α) :
    setH1 b (if c then x else y) = if c then setH1 b x else setH1 b y := by split <;> rfl
@[simp] theorem setH1_mk {α : Type} (b : Bool) (p : Core) (a : α) : setH1 b (p, a) = (setH b p, a) := rfl
@[simp] theorem setH1_fst {α : Type} (b : Bool) (r : Core × α) : (setH1 b r).1 = setH b r.1 := rfl
@[simp] theorem setH1_snd {α : Type} (b : Bool) (r : Core × α) : (setH1 b r).2 = r.2 := rfl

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

theorem ite_rel {β : Type} (M : β → β) {c c' : Prop} [i : Decidable c] [i' : Decidable c'] {x y x' y' : β}
    (hc : c = c') (hx : x = M x') (hy : y = M y') : ite c x y = M (ite c' x' y') := by
  subst hc hx hy
  have : i = i' := Subsingleton.elim _ _
  subst this
  split <;> rfl

theorem let_rel {α : Sort u} {β : Sort v} (L : α → β) {v w' : α} {r : β} (h : v = w') (k : L w' = r) :
    L v = r := by rw [h]; exact k

macro "halt_simp" : tactic =>
  `(tactic| simp only [*, halt, mkHalt, setH_setH, setH.cpu_halted', setH1_mk, setH1_fst, setH1_snd])

macro "halt_leaf" : tactic =>
  `(tactic| ((try halt_simp) <;> (try with_reducible rfl) <;>
      (repeat' (split <;> (try halt_simp) <;> (try simp only [halt] at *) <;> (try omega) <;> (try with_reducible rfl) <;> (try contradiction))) <;> (try rfl)))

open Lean Meta in
/-- Zeta-reduces every `let` whose value is not a state. -/
partial def zetaPure (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    match e with
    | .letE _ T v body _ =>
      let T' ← whnfR T
      if T'.isConstOf ``Core || (T'.isAppOfArity ``Prod 2 && (T'.getArg! 0).isConstOf ``Core) then
        return .continue
      else return .visit (body.instantiate1 v)
    | _ => return .continue)

open Lean Meta Elab Tactic in
/-- Walks `lhs = M rhs` along the common shape of the two sides: `let`s and `if`s. -/
partial def haltGo (hb : Expr) (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "halt_go: not an equation {t}"
  let lhs := lhs.consumeMData.headBeta
  -- the relation on the right
  let (M, rhs) ← do
    let fn := rhs.getAppFn
    if (fn.isConstOf ``setH || fn.isConstOf ``setH1) && rhs.getAppArgs.back? != none then
      let args := rhs.getAppArgs
      pure (some (mkAppN fn args.pop), args.back!.consumeMData.headBeta)
    else pure (none, rhs.consumeMData.headBeta)
  let wrap (e : Expr) : Expr := match M with | some m => mkApp m e | none => e
  if lhs.isLet && rhs.isLet then
    let .letE n T v body _ := lhs | unreachable!
    let .letE _ _ w body' _ := rhs | unreachable!
    let rel : Option Expr ← do
      let T' ← whnfR T
      if T'.isConstOf ``Core then pure (some (mkApp (mkConst ``setH) hb))
      else if T'.isAppOfArity ``Prod 2 && (T'.getArg! 0).isConstOf ``Core then
        pure (some (mkApp2 (mkConst ``setH1) (T'.getArg! 1) hb))
      else pure none
    let relw := match rel with | some r => mkApp r w | none => w
    let hv ← mkFreshExprSyntheticOpaqueMVar (← mkEq v relw)
    let kty ← withLocalDeclD n T fun y => do
      let ry := match rel with | some r => mkApp r y | none => y
      mkForallFVars #[y] (← mkEq (body.instantiate1 ry) (wrap (body'.instantiate1 y)))
    unless ← isTypeCorrect kty do
      let g' ← g.replaceTargetDefEq (← mkEq (body.instantiate1 v) (wrap (body'.instantiate1 w)))
      haltGo hb g'
      return
    let k ← mkFreshExprSyntheticOpaqueMVar kty
    let L := Expr.lam n T body .default
    g.assign (mkAppN (mkConst ``let_rel [← getLevel T, ← getLevel ty]) #[T, ty, L, v, relw, wrap (rhs), hv, mkApp k w])
    haltGo hb hv.mvarId!
    let (_, k') ← k.mvarId!.intro n
    haltGo hb k'
  else if lhs.isAppOfArity ``ite 5 && rhs.isAppOfArity ``ite 5 then
    let a := lhs.getAppArgs
    let b := rhs.getAppArgs
    let M' ← match M with
      | some m => pure m
      | none => withLocalDeclD `z ty fun z => mkLambdaFVars #[z] z
    let hc ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[1]! b[1]!)
    let hx ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[3]! (wrap b[3]!))
    let hy ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[4]! (wrap b[4]!))
    g.assign (mkAppN (mkConst ``ite_rel) #[ty, M', a[1]!, b[1]!, a[2]!, b[2]!, a[3]!, a[4]!, b[3]!, b[4]!, hc, hx, hy])
    leaf hc.mvarId!
    haltGo hb hx.mvarId!
    haltGo hb hy.mvarId!
  else leaf g
where leaf (g : MVarId) : TacticM Unit := do
  let gs ← Tactic.run g (evalTactic (← `(tactic| halt_leaf)))
  unless gs.isEmpty do
    logError m!"halt_go: leaf left {gs}"
    gs.forM fun g => g.admit

open Lean Elab Tactic in
elab "halt_go" : tactic => do
  withMainContext do
    let g ← getMainGoal
    let t ← zetaPure (← instantiateMVars (← g.getType))
    replaceMainGoal [← g.replaceTargetDefEq t]
  let hb ← withMainContext do
    let mut h : Option Expr := none
    for d in ← getLCtx do
      if d.type.isConstOf ``Bool && d.userName.eraseMacroScopes == `hb then h := some d.toExpr
    let some r := h | throwError "halt_go: no flag"
    pure r
  let g ← getMainGoal
  haltGo hb g
  replaceMainGoal []

open Lean Meta Elab Command in
/-- `halt_nat f`: `f` commutes with `setH`. `halt_nat f by n`: by induction on argument `n`. -/
syntax "halt_nat " ident (" by " num)? : command

open Lean Meta Elab Command in
elab_rules : command
  | `(command| halt_nat $f:ident $[by $indn:num]?) => do
    let ind : Option Ident := indn.map fun n => mkIdent (Name.mkSimple s!"a{n.getNat}")
    let name ← liftCoreM <| realizeGlobalConstNoOverload f
    let (binders, lhs, rhs, others) ← liftTermElabM do
      let info ← getConstInfo name
      forallTelescopeReducing info.type fun xs ret => do
        let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
        let mut largs : Array Term := #[]
        let mut rargs : Array Term := #[]
        let mut others : Array Ident := #[]
        let b := mkIdent `hb
        let mut seen := false
        let mut i := 0
        for x in xs do
          let d ← x.fvarId!.getDecl
          let nm := mkIdent (Name.mkSimple s!"a{i}")
          i := i + 1
          let ty ← PrettyPrinter.delab d.type
          binders := binders.push (← `(bracketedBinder| ($nm : $ty)))
          rargs := rargs.push nm
          if d.type.isConstOf ``Core && !seen then
            seen := true
            largs := largs.push (← `(setH $b $nm))
          else
            largs := largs.push nm
          if some nm.getId != ind.map (·.getId) then others := others.push nm
        let fid := mkIdent name
        let lhs ← `(@$fid $largs*)
        let r0 ← `(@$fid $rargs*)
        let rhs ←
          if ret.isConstOf ``Core then `(setH $b $r0)
          else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(setH1 $b $r0)
          else pure r0
        return (binders, lhs, rhs, others)
    let thm := mkIdent (name.appendAfter "_halt")
    let thmRoot := mkIdent (`_root_ ++ name.appendAfter "_halt")
    let fid := mkIdent name
    let hb := mkIdent `hb
    let _ := thm
    let step ← `(tacticSeq|
      unfold $fid:ident
      halt_go)
    let cmd ← match ind with
      | none => `(command| @[halt] theorem $thmRoot $binders* ($hb : Bool) : $lhs = $rhs := by ($step))
      | some n =>
        `(command| @[halt] theorem $thmRoot $binders* ($hb : Bool) : $lhs = $rhs := by
            revert $others* $hb
            induction $n:ident with
            | zero => intros; (try simp only [$fid:ident]) <;> (try rfl)
            | succ n ih => intros; ($step))
    elabCommand cmd

end Ratboy.Ppu
