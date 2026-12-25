/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Ppu
import Lean
import RatboyModel.Ppu.FlagAttr
/-! The two HBlank flags (`hdma_request`, `hblank_edge`) are written but never read by the timing
core: a copy of `HaltNat.lean` for them. -/

namespace Ratboy.Ppu

/-- Values of the two flags. -/
structure HF where
  r : Bool
  e : Bool

/-- Set both flags. -/
def setF (b : HF) (p : Core) : Core := { p with hdma_request := b.r, hblank_edge := b.e }

/-- `setF` on the state part of a result. -/
def setF1 {α : Type} (b : HF) (r : Core × α) : Core × α := (setF b r.1, r.2)

open Lean Meta Elab Command in
/-- One `simp` lemma per `Core` field but `cpu_halted`. -/
local elab "gen_setF_proj" : command => do
  let env ← getEnv
  for f in getStructureFields env ``Core do
    if f != `hdma_request && f != `hblank_edge then
      let proj := mkIdent (``Core ++ f)
      let nm := mkIdent (`setF ++ f)
      elabCommand (← `(command| @[simp, hflag] theorem $nm (b : HF) (p : Core) : $proj (setF b p) = $proj p := rfl))

gen_setF_proj

@[simp] theorem setF.hdma_request' (b : HF) (p : Core) : (setF b p).hdma_request = b.r := rfl
@[simp] theorem setF.hblank_edge' (b : HF) (p : Core) : (setF b p).hblank_edge = b.e := rfl
@[simp] theorem setF_setF (a b : HF) (p : Core) : setF a (setF b p) = setF a p := rfl
theorem setF_ite (b : HF) (c : Prop) [Decidable c] (x y : Core) :
    setF b (if c then x else y) = if c then setF b x else setF b y := by split <;> rfl
theorem setF1_ite {α : Type} (b : HF) (c : Prop) [Decidable c] (x y : Core × α) :
    setF1 b (if c then x else y) = if c then setF1 b x else setF1 b y := by split <;> rfl
@[simp] theorem setF1_mk {α : Type} (b : HF) (p : Core) (a : α) : setF1 b (p, a) = (setF b p, a) := rfl
@[simp] theorem setF1_fst {α : Type} (b : HF) (r : Core × α) : (setF1 b r).1 = setF b r.1 := rfl
@[simp] theorem setF1_snd {α : Type} (b : HF) (r : Core × α) : (setF1 b r).2 = r.2 := rfl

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

theorem ite_relF {β : Type} (M : β → β) {c c' : Prop} [i : Decidable c] [i' : Decidable c'] {x y x' y' : β}
    (hc : c = c') (hx : x = M x') (hy : y = M y') : ite c x y = M (ite c' x' y') := by
  subst hc hx hy
  have : i = i' := Subsingleton.elim _ _
  subst this
  split <;> rfl

theorem let_relF {α : Sort u} {β : Sort v} (L : α → β) {v w' : α} {r : β} (h : v = w') (k : L w' = r) :
    L v = r := by rw [h]; exact k

scoped macro "hf_simp" : tactic =>
  `(tactic| simp only [*, hflag, mkFlags, setF_setF, setF.hdma_request', setF.hblank_edge', setF1_mk, setF1_fst, setF1_snd])

scoped macro "hf_leaf" : tactic =>
  `(tactic| ((try hf_simp) <;> (try with_reducible rfl) <;>
      (repeat' (split <;> (try hf_simp) <;> (try simp only [hflag] at *) <;> (try omega) <;> (try with_reducible rfl) <;> (try contradiction))) <;> (try rfl)))

open Lean Meta in
/-- Zeta-reduces every `let` whose value is not a state. -/
partial def zetaPureF (e : Expr) : MetaM Expr :=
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
partial def hfGo (hb : Expr) (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "hf_go: not an equation {t}"
  let lhs := lhs.consumeMData.headBeta
  -- the relation on the right
  let (M, rhs) ← do
    let fn := rhs.getAppFn
    if (fn.isConstOf ``setF || fn.isConstOf ``setF1) && rhs.getAppArgs.back? != none then
      let args := rhs.getAppArgs
      pure (some (mkAppN fn args.pop), args.back!.consumeMData.headBeta)
    else pure (none, rhs.consumeMData.headBeta)
  let wrap (e : Expr) : Expr := match M with | some m => mkApp m e | none => e
  if lhs.isLet && rhs.isLet then
    let .letE n T v body _ := lhs | unreachable!
    let .letE _ _ w body' _ := rhs | unreachable!
    let rel : Option Expr ← do
      let T' ← whnfR T
      if T'.isConstOf ``Core then pure (some (mkApp (mkConst ``setF) hb))
      else if T'.isAppOfArity ``Prod 2 && (T'.getArg! 0).isConstOf ``Core then
        pure (some (mkApp2 (mkConst ``setF1) (T'.getArg! 1) hb))
      else pure none
    let relw := match rel with | some r => mkApp r w | none => w
    let hv ← mkFreshExprSyntheticOpaqueMVar (← mkEq v relw)
    let kty ← withLocalDeclD n T fun y => do
      let ry := match rel with | some r => mkApp r y | none => y
      mkForallFVars #[y] (← mkEq (body.instantiate1 ry) (wrap (body'.instantiate1 y)))
    unless ← isTypeCorrect kty do
      let g' ← g.replaceTargetDefEq (← mkEq (body.instantiate1 v) (wrap (body'.instantiate1 w)))
      hfGo hb g'
      return
    let k ← mkFreshExprSyntheticOpaqueMVar kty
    let L := Expr.lam n T body .default
    g.assign (mkAppN (mkConst ``let_relF [← getLevel T, ← getLevel ty]) #[T, ty, L, v, relw, wrap (rhs), hv, mkApp k w])
    hfGo hb hv.mvarId!
    let (_, k') ← k.mvarId!.intro n
    hfGo hb k'
  else if lhs.isAppOfArity ``ite 5 && rhs.isAppOfArity ``ite 5 then
    let a := lhs.getAppArgs
    let b := rhs.getAppArgs
    let M' ← match M with
      | some m => pure m
      | none => withLocalDeclD `z ty fun z => mkLambdaFVars #[z] z
    let hc ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[1]! b[1]!)
    let hx ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[3]! (wrap b[3]!))
    let hy ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[4]! (wrap b[4]!))
    g.assign (mkAppN (mkConst ``ite_relF) #[ty, M', a[1]!, b[1]!, a[2]!, b[2]!, a[3]!, a[4]!, b[3]!, b[4]!, hc, hx, hy])
    leaf hc.mvarId!
    hfGo hb hx.mvarId!
    hfGo hb hy.mvarId!
  else leaf g
where leaf (g : MVarId) : TacticM Unit := do
  let gs ← Tactic.run g (evalTactic (← `(tactic| hf_leaf)))
  unless gs.isEmpty do
    logError m!"hf_go: leaf left {gs}"
    gs.forM fun g => g.admit

open Lean Elab Tactic in
scoped elab "hf_go" : tactic => do
  withMainContext do
    let g ← getMainGoal
    let t ← zetaPureF (← instantiateMVars (← g.getType))
    replaceMainGoal [← g.replaceTargetDefEq t]
  let hb ← withMainContext do
    let mut h : Option Expr := none
    for d in ← getLCtx do
      if d.type.isConstOf ``HF && d.userName.eraseMacroScopes == `hb then h := some d.toExpr
    let some r := h | throwError "hf_go: no flag"
    pure r
  let g ← getMainGoal
  hfGo hb g
  replaceMainGoal []

open Lean Meta Elab Command in
/-- `hf_nat f`: `f` commutes with `setF`. `hf_nat f by n`: by induction on argument `n`. -/
scoped syntax "hf_nat " ident (" by " num)? : command

open Lean Meta Elab Command in
elab_rules : command
  | `(command| hf_nat $f:ident $[by $indn:num]?) => do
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
            largs := largs.push (← `(setF $b $nm))
          else
            largs := largs.push nm
          if some nm.getId != ind.map (·.getId) then others := others.push nm
        let fid := mkIdent name
        let lhs ← `(@$fid $largs*)
        let r0 ← `(@$fid $rargs*)
        let rhs ←
          if ret.isConstOf ``Core then `(setF $b $r0)
          else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(setF1 $b $r0)
          else pure r0
        return (binders, lhs, rhs, others)
    let thm := mkIdent (name.appendAfter "_hf")
    let thmRoot := mkIdent (`_root_ ++ name.appendAfter "_hf")
    let fid := mkIdent name
    let hb := mkIdent `hb
    let _ := thm
    let step ← `(tacticSeq|
      unfold $fid:ident
      hf_go)
    let cmd ← match ind with
      | none => `(command| @[hflag] theorem $thmRoot $binders* ($hb : HF) : $lhs = $rhs := by ($step))
      | some n =>
        `(command| @[hflag] theorem $thmRoot $binders* ($hb : HF) : $lhs = $rhs := by
            revert $others* $hb
            induction $n:ident with
            | zero => intros; (try simp only [$fid:ident]) <;> (try rfl)
            | succ n ih => intros; ($step))
    elabCommand cmd

end Ratboy.Ppu
