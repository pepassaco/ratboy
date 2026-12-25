/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Ppu
import Lean
import RatboyModel.Ppu.OamAttr
/-! OAM is read by the timing core only through `Render.oam_at`, which gives $FF while OAM DMA runs.
`setO o` replaces OAM by `o` when OAM DMA runs (and does nothing otherwise): `oam_at` cannot see it,
and every timing-core function under `Lcd.update` commutes with it. A copy of `HaltNat.lean`. -/

namespace Ratboy.Ppu

/-- Replace OAM by `o` while OAM DMA runs. -/
def setO (o : ByteArray) (p : Core) : Core := { p with oam := if p.oam_dma then o else p.oam }

/-- `setO` on the state part of a result. -/
def setO1 {α : Type} (o : ByteArray) (r : Core × α) : Core × α := (setO o r.1, r.2)

open Lean Meta Elab Command in
/-- One `simp` lemma per `Core` field but `oam`. -/
local elab "gen_setO_proj" : command => do
  let env ← getEnv
  for f in getStructureFields env ``Core do
    if f != `oam then
      let proj := mkIdent (``Core ++ f)
      let nm := mkIdent (`setO ++ f)
      elabCommand (← `(command| @[oamk] theorem $nm (o : ByteArray) (p : Core) : $proj (setO o p) = $proj p := rfl))

gen_setO_proj

theorem setO_oam (o : ByteArray) (p : Core) : (setO o p).oam = if p.oam_dma then o else p.oam := rfl
@[oamk] theorem setO_setO (a b : ByteArray) (p : Core) : setO a (setO b p) = setO a p := by
  unfold setO; dsimp only; cases p.oam_dma <;> rfl
theorem setO_ite (b : ByteArray) (c : Prop) [Decidable c] (x y : Core) :
    setO b (if c then x else y) = if c then setO b x else setO b y := by split <;> rfl
theorem setO1_ite {α : Type} (b : ByteArray) (c : Prop) [Decidable c] (x y : Core × α) :
    setO1 b (if c then x else y) = if c then setO1 b x else setO1 b y := by split <;> rfl
@[oamk] theorem setO1_mk {α : Type} (b : ByteArray) (p : Core) (a : α) : setO1 b (p, a) = (setO b p, a) := rfl
@[oamk] theorem setO1_fst {α : Type} (b : ByteArray) (r : Core × α) : (setO1 b r).1 = setO b r.1 := rfl
@[oamk] theorem setO1_snd {α : Type} (b : ByteArray) (r : Core × α) : (setO1 b r).2 = r.2 := rfl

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

theorem ite_relO {β : Type} (M : β → β) {c c' : Prop} [i : Decidable c] [i' : Decidable c'] {x y x' y' : β}
    (hc : c = c') (hx : x = M x') (hy : y = M y') : ite c x y = M (ite c' x' y') := by
  subst hc hx hy
  have : i = i' := Subsingleton.elim _ _
  subst this
  split <;> rfl

theorem let_relO {α : Sort u} {β : Sort v} (L : α → β) {v w' : α} {r : β} (h : v = w') (k : L w' = r) :
    L v = r := by rw [h]; exact k

scoped macro "oam_simp" : tactic =>
  `(tactic| simp only [*, oamk, mkOam])

scoped macro "oam_leaf" : tactic =>
  `(tactic| ((try oam_simp) <;> (try with_reducible rfl) <;>
      (repeat' (split <;> (try oam_simp) <;> (try simp only [oamk] at *) <;> (try omega) <;> (try with_reducible rfl) <;> (try contradiction))) <;> (try rfl)))

open Lean Meta in
/-- Zeta-reduces every `let` whose value is not a state. -/
partial def zetaPureO (e : Expr) : MetaM Expr :=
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
partial def oamGo (hb : Expr) (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "oam_go: not an equation {t}"
  let lhs := lhs.consumeMData.headBeta
  -- the relation on the right
  let (M, rhs) ← do
    let fn := rhs.getAppFn
    if (fn.isConstOf ``setO || fn.isConstOf ``setO1) && rhs.getAppArgs.back? != none then
      let args := rhs.getAppArgs
      pure (some (mkAppN fn args.pop), args.back!.consumeMData.headBeta)
    else pure (none, rhs.consumeMData.headBeta)
  let wrap (e : Expr) : Expr := match M with | some m => mkApp m e | none => e
  if lhs.isLet && rhs.isLet then
    let .letE n T v body _ := lhs | unreachable!
    let .letE _ _ w body' _ := rhs | unreachable!
    let rel : Option Expr ← do
      let T' ← whnfR T
      if T'.isConstOf ``Core then pure (some (mkApp (mkConst ``setO) hb))
      else if T'.isAppOfArity ``Prod 2 && (T'.getArg! 0).isConstOf ``Core then
        pure (some (mkApp2 (mkConst ``setO1) (T'.getArg! 1) hb))
      else pure none
    let relw := match rel with | some r => mkApp r w | none => w
    let hv ← mkFreshExprSyntheticOpaqueMVar (← mkEq v relw)
    let kty ← withLocalDeclD n T fun y => do
      let ry := match rel with | some r => mkApp r y | none => y
      mkForallFVars #[y] (← mkEq (body.instantiate1 ry) (wrap (body'.instantiate1 y)))
    unless ← isTypeCorrect kty do
      let g' ← g.replaceTargetDefEq (← mkEq (body.instantiate1 v) (wrap (body'.instantiate1 w)))
      oamGo hb g'
      return
    let k ← mkFreshExprSyntheticOpaqueMVar kty
    let L := Expr.lam n T body .default
    g.assign (mkAppN (mkConst ``let_relO [← getLevel T, ← getLevel ty]) #[T, ty, L, v, relw, wrap (rhs), hv, mkApp k w])
    oamGo hb hv.mvarId!
    let (_, k') ← k.mvarId!.intro n
    oamGo hb k'
  else if lhs.isAppOfArity ``ite 5 && rhs.isAppOfArity ``ite 5 then
    let a := lhs.getAppArgs
    let b := rhs.getAppArgs
    let M' ← match M with
      | some m => pure m
      | none => withLocalDeclD `z ty fun z => mkLambdaFVars #[z] z
    let hc ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[1]! b[1]!)
    let hx ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[3]! (wrap b[3]!))
    let hy ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[4]! (wrap b[4]!))
    g.assign (mkAppN (mkConst ``ite_relO) #[ty, M', a[1]!, b[1]!, a[2]!, b[2]!, a[3]!, a[4]!, b[3]!, b[4]!, hc, hx, hy])
    leaf hc.mvarId!
    oamGo hb hx.mvarId!
    oamGo hb hy.mvarId!
  else leaf g
where leaf (g : MVarId) : TacticM Unit := do
  let gs ← Tactic.run g (evalTactic (← `(tactic| oam_leaf)))
  unless gs.isEmpty do
    logError m!"oam_go: leaf left {gs}"
    gs.forM fun g => g.admit

open Lean Elab Tactic in
scoped elab "oam_go" : tactic => do
  withMainContext do
    let g ← getMainGoal
    let t ← zetaPureO (← instantiateMVars (← g.getType))
    replaceMainGoal [← g.replaceTargetDefEq t]
  let hb ← withMainContext do
    let mut h : Option Expr := none
    for d in ← getLCtx do
      if d.type.isConstOf ``ByteArray && d.userName.eraseMacroScopes == `ho then h := some d.toExpr
    let some r := h | throwError "oam_go: no flag"
    pure r
  let g ← getMainGoal
  oamGo hb g
  replaceMainGoal []

open Lean Meta Elab Command in
/-- `oam_nat f`: `f` commutes with `setO`. `oam_nat f by n`: by induction on argument `n`. -/
scoped syntax "oam_nat " ident (" by " num)? : command

open Lean Meta Elab Command in
elab_rules : command
  | `(command| oam_nat $f:ident $[by $indn:num]?) => do
    let ind : Option Ident := indn.map fun n => mkIdent (Name.mkSimple s!"a{n.getNat}")
    let name ← liftCoreM <| realizeGlobalConstNoOverload f
    let (binders, lhs, rhs, others) ← liftTermElabM do
      let info ← getConstInfo name
      forallTelescopeReducing info.type fun xs ret => do
        let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
        let mut largs : Array Term := #[]
        let mut rargs : Array Term := #[]
        let mut others : Array Ident := #[]
        let b := mkIdent `ho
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
            largs := largs.push (← `(setO $b $nm))
          else
            largs := largs.push nm
          if some nm.getId != ind.map (·.getId) then others := others.push nm
        let fid := mkIdent name
        let lhs ← `(@$fid $largs*)
        let r0 ← `(@$fid $rargs*)
        let rhs ←
          if ret.isConstOf ``Core then `(setO $b $r0)
          else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(setO1 $b $r0)
          else pure r0
        return (binders, lhs, rhs, others)
    let thm := mkIdent (name.appendAfter "_setO")
    let thmRoot := mkIdent (`_root_ ++ name.appendAfter "_setO")
    let fid := mkIdent name
    let hb := mkIdent `ho
    let _ := thm
    let step ← `(tacticSeq|
      unfold $fid:ident
      oam_go)
    let cmd ← match ind with
      | none => `(command| @[oamk] theorem $thmRoot $binders* ($hb : ByteArray) : $lhs = $rhs := by ($step))
      | some n =>
        `(command| @[oamk] theorem $thmRoot $binders* ($hb : ByteArray) : $lhs = $rhs := by
            revert $others* $hb
            induction $n:ident with
            | zero => intros; (try simp only [$fid:ident]) <;> (try rfl)
            | succ n ih => intros; ($step))
    elabCommand cmd

end Ratboy.Ppu
