/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Ppu
import Lean
import RatboyModel.Ppu.VramAttr
/-! VRAM is read by the timing core only through `Render.vram_at` (the renderer's tile fetches).
`setV x` replaces VRAM by `x`: every timing-core function that does not fetch (the events, the LY
counter, the predictions, the sprite tables) commutes with it. A copy of `OamNat.lean`. -/

namespace Ratboy.Ppu

/-- Replace OAM by `o` while OAM DMA runs. -/
def setV (o : ByteArray) (p : Core) : Core := { p with vram := o }

/-- `setV` on the state part of a result. -/
def setV1 {α : Type} (o : ByteArray) (r : Core × α) : Core × α := (setV o r.1, r.2)

open Lean Meta Elab Command in
/-- One `simp` lemma per `Core` field but `vram`. -/
local elab "gen_setV_proj" : command => do
  let env ← getEnv
  for f in getStructureFields env ``Core do
    if f != `vram then
      let proj := mkIdent (``Core ++ f)
      let nm := mkIdent (`setV ++ f)
      elabCommand (← `(command| @[vramk] theorem $nm (o : ByteArray) (p : Core) : $proj (setV o p) = $proj p := rfl))

gen_setV_proj

theorem setV_vram (o : ByteArray) (p : Core) : (setV o p).vram = o := rfl
@[vramk] theorem setV_setV (a b : ByteArray) (p : Core) : setV a (setV b p) = setV a p := by
  rfl
theorem setV_ite (b : ByteArray) (c : Prop) [Decidable c] (x y : Core) :
    setV b (if c then x else y) = if c then setV b x else setV b y := by split <;> rfl
theorem setV1_ite {α : Type} (b : ByteArray) (c : Prop) [Decidable c] (x y : Core × α) :
    setV1 b (if c then x else y) = if c then setV1 b x else setV1 b y := by split <;> rfl
@[vramk] theorem setV1_mk {α : Type} (b : ByteArray) (p : Core) (a : α) : setV1 b (p, a) = (setV b p, a) := rfl
@[vramk] theorem setV1_fst {α : Type} (b : ByteArray) (r : Core × α) : (setV1 b r).1 = setV b r.1 := rfl
@[vramk] theorem setV1_snd {α : Type} (b : ByteArray) (r : Core × α) : (setV1 b r).2 = r.2 := rfl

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

theorem ite_relV {β : Type} (M : β → β) {c c' : Prop} [i : Decidable c] [i' : Decidable c'] {x y x' y' : β}
    (hc : c = c') (hx : x = M x') (hy : y = M y') : ite c x y = M (ite c' x' y') := by
  subst hc hx hy
  have : i = i' := Subsingleton.elim _ _
  subst this
  split <;> rfl

theorem let_relV {α : Sort u} {β : Sort v} (L : α → β) {v w' : α} {r : β} (h : v = w') (k : L w' = r) :
    L v = r := by rw [h]; exact k

scoped macro "vram_simp" : tactic =>
  `(tactic| simp only [*, vramk, mkVram])

scoped macro "vram_leaf" : tactic =>
  `(tactic| ((try vram_simp) <;> (try with_reducible rfl) <;>
      (repeat' (split <;> (try vram_simp) <;> (try simp only [vramk] at *) <;> (try omega) <;> (try with_reducible rfl) <;> (try contradiction))) <;> (try rfl)))

open Lean Meta in
/-- Zeta-reduces every `let` whose value is not a state. -/
partial def zetaPureV (e : Expr) : MetaM Expr :=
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
partial def vramGo (hb : Expr) (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "vram_go: not an equation {t}"
  let lhs := lhs.consumeMData.headBeta
  -- the relation on the right
  let (M, rhs) ← do
    let fn := rhs.getAppFn
    if (fn.isConstOf ``setV || fn.isConstOf ``setV1) && rhs.getAppArgs.back? != none then
      let args := rhs.getAppArgs
      pure (some (mkAppN fn args.pop), args.back!.consumeMData.headBeta)
    else pure (none, rhs.consumeMData.headBeta)
  let wrap (e : Expr) : Expr := match M with | some m => mkApp m e | none => e
  if lhs.isLet && rhs.isLet then
    let .letE n T v body _ := lhs | unreachable!
    let .letE _ _ w body' _ := rhs | unreachable!
    let rel : Option Expr ← do
      let T' ← whnfR T
      if T'.isConstOf ``Core then pure (some (mkApp (mkConst ``setV) hb))
      else if T'.isAppOfArity ``Prod 2 && (T'.getArg! 0).isConstOf ``Core then
        pure (some (mkApp2 (mkConst ``setV1) (T'.getArg! 1) hb))
      else pure none
    let relw := match rel with | some r => mkApp r w | none => w
    let hv ← mkFreshExprSyntheticOpaqueMVar (← mkEq v relw)
    let kty ← withLocalDeclD n T fun y => do
      let ry := match rel with | some r => mkApp r y | none => y
      mkForallFVars #[y] (← mkEq (body.instantiate1 ry) (wrap (body'.instantiate1 y)))
    unless ← isTypeCorrect kty do
      let g' ← g.replaceTargetDefEq (← mkEq (body.instantiate1 v) (wrap (body'.instantiate1 w)))
      vramGo hb g'
      return
    let k ← mkFreshExprSyntheticOpaqueMVar kty
    let L := Expr.lam n T body .default
    g.assign (mkAppN (mkConst ``let_relV [← getLevel T, ← getLevel ty]) #[T, ty, L, v, relw, wrap (rhs), hv, mkApp k w])
    vramGo hb hv.mvarId!
    let (_, k') ← k.mvarId!.intro n
    vramGo hb k'
  else if lhs.isAppOfArity ``ite 5 && rhs.isAppOfArity ``ite 5 then
    let a := lhs.getAppArgs
    let b := rhs.getAppArgs
    let M' ← match M with
      | some m => pure m
      | none => withLocalDeclD `z ty fun z => mkLambdaFVars #[z] z
    let hc ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[1]! b[1]!)
    let hx ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[3]! (wrap b[3]!))
    let hy ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[4]! (wrap b[4]!))
    g.assign (mkAppN (mkConst ``ite_relV) #[ty, M', a[1]!, b[1]!, a[2]!, b[2]!, a[3]!, a[4]!, b[3]!, b[4]!, hc, hx, hy])
    leaf hc.mvarId!
    vramGo hb hx.mvarId!
    vramGo hb hy.mvarId!
  else leaf g
where leaf (g : MVarId) : TacticM Unit := do
  let gs ← Tactic.run g (evalTactic (← `(tactic| vram_leaf)))
  unless gs.isEmpty do
    logError m!"vram_go: leaf left {gs}"
    gs.forM fun g => g.admit

open Lean Elab Tactic in
scoped elab "vram_go" : tactic => do
  withMainContext do
    let g ← getMainGoal
    let t ← zetaPureV (← instantiateMVars (← g.getType))
    replaceMainGoal [← g.replaceTargetDefEq t]
  let hb ← withMainContext do
    let mut h : Option Expr := none
    for d in ← getLCtx do
      if d.type.isConstOf ``ByteArray && d.userName.eraseMacroScopes == `hv then h := some d.toExpr
    let some r := h | throwError "vram_go: no flag"
    pure r
  let g ← getMainGoal
  vramGo hb g
  replaceMainGoal []

open Lean Meta Elab Command in
/-- `vram_nat f`: `f` commutes with `setV`. `vram_nat f by n`: by induction on argument `n`. -/
scoped syntax "vram_nat " ident (" by " num)? : command

open Lean Meta Elab Command in
elab_rules : command
  | `(command| vram_nat $f:ident $[by $indn:num]?) => do
    let ind : Option Ident := indn.map fun n => mkIdent (Name.mkSimple s!"a{n.getNat}")
    let name ← liftCoreM <| realizeGlobalConstNoOverload f
    let (binders, lhs, rhs, others) ← liftTermElabM do
      let info ← getConstInfo name
      forallTelescopeReducing info.type fun xs ret => do
        let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
        let mut largs : Array Term := #[]
        let mut rargs : Array Term := #[]
        let mut others : Array Ident := #[]
        let b := mkIdent `hv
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
            largs := largs.push (← `(setV $b $nm))
          else
            largs := largs.push nm
          if some nm.getId != ind.map (·.getId) then others := others.push nm
        let fid := mkIdent name
        let lhs ← `(@$fid $largs*)
        let r0 ← `(@$fid $rargs*)
        let rhs ←
          if ret.isConstOf ``Core then `(setV $b $r0)
          else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(setV1 $b $r0)
          else pure r0
        return (binders, lhs, rhs, others)
    let thm := mkIdent (name.appendAfter "_setV")
    let thmRoot := mkIdent (`_root_ ++ name.appendAfter "_setV")
    let fid := mkIdent name
    let hb := mkIdent `hv
    let _ := thm
    let step ← `(tacticSeq|
      unfold $fid:ident
      vram_go)
    let cmd ← match ind with
      | none => `(command| @[vramk] theorem $thmRoot $binders* ($hb : ByteArray) : $lhs = $rhs := by ($step))
      | some n =>
        `(command| @[vramk] theorem $thmRoot $binders* ($hb : ByteArray) : $lhs = $rhs := by
            revert $others* $hb
            induction $n:ident with
            | zero => intros; (try simp only [$fid:ident]) <;> (try rfl)
            | succ n ih => intros; ($step))
    elabCommand cmd

end Ratboy.Ppu
