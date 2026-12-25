/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine
import RatboyModel.Cart.Theorems
import Lean.Elab.Tactic.Basic
import Lean.Meta.CongrTheorems
/-! # Counters blindness: the tactic

`Sim x y` says two machines agree on everything but the host counters (`key x = key y`). The
whole-machine claim "the machine never reads its counters" is that every function of the
M-cycle maps `Sim` states to `Sim` states (and equal outputs). The tactic `blind` proves such goals
for one function by a congruence walk over its unfolded body:

- two records `Gb.mk …`: field by field, the counters field skipped (`key` erases it);
- two `if`s: equal conditions, related branches (`ite_rel`, `dite_rel`);
- two `casesOn`s (a `match`): equal discriminants, related alternatives, by a case split in the
  proof term;
- a projection `x.f` (`f ≠ counters`) of related machines: equal;
- a callee with a lemma in the list given to `blind`: by the lemma; any other function: unfolded;
- pairs `Gb × β`: `Sim` on the machine, `=` on the rest.

A use of `x.counters` outside the counters field makes the walk fail: that would be a place where
the machine reads its counters. Results are cached per pair of terms, so a value used in several
fields is related once. The tactic only builds a proof term; the kernel checks it, so the tactic is
not trusted. -/

namespace Ratboy.Machine

open Ratboy.Gb

/-- Agree on everything but the host counters. -/
def Sim {P A : Type} [MachinePpu P] [MachineApu A] (x y : Gb P A) : Prop := key x = key y

theorem Sim.refl {P A : Type} [MachinePpu P] [MachineApu A] (x : Gb P A) : Sim x x := rfl

theorem ite_rel {α : Sort u} (r : α → α → Prop) {c c' : Prop} [Decidable c] [Decidable c']
    {a b a' b' : α} (hc : c = c') (ha : r a a') (hb : r b b') :
    r (if c then a else b) (if c' then a' else b') := by
  subst hc
  by_cases h : c
  · simp only [if_pos h]; exact ha
  · simp only [if_neg h]; exact hb

theorem dite_rel {α : Sort u} (r : α → α → Prop) {c : Prop} [i1 : Decidable c] [i2 : Decidable c]
    {a a' : c → α} {b b' : ¬c → α} (ha : ∀ h, r (a h) (a' h)) (hb : ∀ h, r (b h) (b' h)) :
    r (dite c a b) (@dite _ c i2 a' b') := by
  cases Subsingleton.elim i1 i2
  by_cases h : c
  · simp only [dif_pos h]; exact ha h
  · simp only [dif_neg h]; exact hb h

theorem decide_congr' {p q : Prop} [Decidable p] [Decidable q] (h : p = q) :
    decide p = decide q := by subst h; congr

theorem ite_congr' {α : Sort u} {c c' : Prop} [Decidable c] [Decidable c'] {a b a' b' : α}
    (hc : c = c') (ha : a = a') (hb : b = b') : (if c then a else b) = (if c' then a' else b') := by
  subst hc ha hb; congr

namespace BlindTac

open Lean Meta Elab Tactic

structure Ctx where
  lemmas : Array Name
  /-- `({} : Counters)` -/
  zero : Expr

structure St where
  cache : Std.HashMap (Expr × Expr) Expr := {}

abbrev M := ReaderT Ctx (StateRefT St MetaM)

def isGb (T : Expr) : MetaM Bool := do
  let T ← whnfR T
  return T.isAppOfArity ``Ratboy.Gb.Gb 2

partial def hasGb (T : Expr) : MetaM Bool := do
  let T ← whnfR T
  if T.isAppOfArity ``Ratboy.Gb.Gb 2 then return true
  if T.isAppOfArity ``Prod 2 then
    return (← hasGb T.appFn!.appArg!) || (← hasGb T.appArg!)
  return false

/-- The relation on a type: `Sim` on machines, componentwise on pairs, `=` elsewhere. -/
partial def relOf (T L R : Expr) : MetaM Expr := do
  let T' ← whnfR T
  if T'.isAppOfArity ``Ratboy.Gb.Gb 2 then return ← mkAppM ``Sim #[L, R]
  if T'.isAppOfArity ``Prod 2 && (← hasGb T') then
    let a ← relOf T'.appFn!.appArg! (← mkAppM ``Prod.fst #[L]) (← mkAppM ``Prod.fst #[R])
    let b ← relOf T'.appArg! (← mkAppM ``Prod.snd #[L]) (← mkAppM ``Prod.snd #[R])
    return mkAnd a b
  mkEq L R

/-- The relation as a function `fun a b => relOf T a b`. -/
def relFn (T : Expr) : MetaM Expr := do
  withLocalDeclD `a T fun a => withLocalDeclD `b T fun b => do
    mkLambdaFVars #[a, b] (← relOf T a b)

partial def reflOf (T L : Expr) : MetaM Expr := do
  let T' ← whnfR T
  if T'.isAppOfArity ``Ratboy.Gb.Gb 2 then return ← mkAppM ``Sim.refl #[L]
  if T'.isAppOfArity ``Prod 2 && (← hasGb T') then
    let a ← reflOf T'.appFn!.appArg! (← mkAppM ``Prod.fst #[L])
    let b ← reflOf T'.appArg! (← mkAppM ``Prod.snd #[L])
    return ← mkAppM ``And.intro #[a, b]
  mkEqRefl L

/-- Unfold the head definition of an application (also matchers). -/
def deltaApp? (e : Expr) : MetaM (Option Expr) := do
  let .const n lvls := e.getAppFn | return none
  match (← getEnv).find? n with
  | some (.defnInfo d) => return some ((d.value.instantiateLevelParams d.levelParams lvls).beta e.getAppArgs)
  | _ => return none

/-- Reduce projections of constructors, beta, `let`/`have`, and `casesOn` of a structure (no
delta, and `if`s are left alone). -/
partial def norm (e : Expr) : MetaM Expr := do
  match e with
  | .mdata _ b => norm b
  | .letE _ _ v b _ => norm (b.instantiate1 v)
  | .proj s i x =>
    let x' ← norm x
    if x'.isApp then
      if let .const c _ := x'.getAppFn then
        if let some ci := (← getEnv).find? c |>.bind (fun i => match i with | .ctorInfo v => some v | _ => none) then
          if ci.induct == s then
            return ← norm (x'.getAppArgs[ci.numParams + i]!)
    return e
  | .app .. =>
    let f := e.getAppFn
    match f with
    | .lam .. => return ← norm e.headBeta
    | .letE _ _ v b _ => return ← norm (mkAppN (b.instantiate1 v) e.getAppArgs)
    | .mdata _ b => return ← norm (mkAppN b e.getAppArgs)
    | .const n _ =>
      if let some info ← getProjectionFnInfo? n then
        let args := e.getAppArgs
        if args.size ≥ info.numParams + 1 then
          let x := args[info.numParams]!
          let mut x' ← norm x
          -- a structure given by a definition (e.g. `Hdma.hooks`): unfold it
          unless x'.isApp && x'.getAppFn.isConstOf info.ctorName do
            if let .const c _ := x'.getAppFn then
              if (← getProjectionFnInfo? c).isNone && !(isCasesOnRecursor (← getEnv) c) then
                if let some x2 ← deltaApp? x' then
                  x' ← norm x2
          if x'.isApp && x'.getAppFn.isConstOf info.ctorName then
            let ctorInfo ← getConstInfoCtor info.ctorName
            let fld := x'.getAppArgs[ctorInfo.numParams + info.i]!
            return ← norm (mkAppN fld (args.extract (info.numParams + 1) args.size))
        return e
      -- `casesOn` of a structure (pairs): the minor premise on the projections (structure eta)
      if isCasesOnRecursor (← getEnv) n then
        let ind ← getConstInfoInduct n.getPrefix
        if ind.ctors.length == 1 && ind.numIndices == 0 && !ind.isRec then
          let args := e.getAppArgs
          let np := ind.numParams
          if args.size ≥ np + 3 then
            let maj := args[np+1]!
            let minor := args[np+2]!
            let ctorInfo ← getConstInfoCtor ind.ctors[0]!
            let mut r := minor
            for k in [0:ctorInfo.numFields] do
              r := mkApp r (.proj ind.name k maj)
            r := mkAppN r (args.extract (np+3) args.size)
            return ← norm r.headBeta
      return e
    | _ => return e
  | _ => return e

def projOf? (e : Expr) : MetaM (Option (Name × Nat × Expr)) := do
  match e with
  | .proj s i x => return some (s, i, x)
  | _ =>
    match e.getAppFn with
    | .const n _ =>
      if let some info ← getProjectionFnInfo? n then
        if e.getAppNumArgs == info.numParams + 1 then
          let ctorInfo ← getConstInfoCtor info.ctorName
          return some (ctorInfo.induct, info.i, e.appArg!)
      return none
    | _ => return none

def countersIdx : MetaM Nat := do
  let fields := getStructureFields (← getEnv) ``Ratboy.Gb.Gb
  match fields.findIdx? (· == `counters) with
  | some i => return i
  | none => throwError "Gb has no counters field"

def fail (msg : MessageData) : M α := throwError msg

mutual

/-- A proof of `relOf T L R`. -/
partial def prove (L R : Expr) : M Expr := do
  if L == R then return ← reflOf (← inferType L) L
  if let some p := (← get).cache.get? (L, R) then return p
  let p ← proveCore L R
  modify fun s => { s with cache := s.cache.insert (L, R) p }
  return p

partial def proveCore (L R : Expr) : M Expr := do
  let T ← inferType L
  unless ← hasGb T do return ← proveEq L R
  -- lemmas first, on the unreduced terms
  if let some p ← tryLemmas L R then return p
  let L' ← norm L
  let R' ← norm R
  if L' != L || R' != R then
    let p ← prove L' R'
    return ← mkExpectedTypeHint p (← relOf T L R)
  if let some p ← tryStruct T L R then return p
  -- unfold the same definition on both sides
  if let (.const n _, .const m _) := (L.getAppFn, R.getAppFn) then
    if n == m && (← getProjectionFnInfo? n).isNone then
      if let some L2 ← deltaApp? L then
        if let some R2 ← deltaApp? R then
          let p ← prove L2 R2
          return ← mkExpectedTypeHint p (← relOf T L R)
  fail m!"blind: cannot relate (head {L.getAppFn}, {L.getAppNumArgs} args){indentExpr L}\nwith{indentExpr R}"

partial def tryLemmas (L R : Expr) : M (Option Expr) := do
  let T ← inferType L
  let goal ← relOf T L R
  for n in (← read).lemmas do
    let saved ← liftMetaM saveState
    let c ← mkConstWithFreshMVarLevels n
    let (mvars, _, concl) ← forallMetaTelescopeReducing (← inferType c)
    -- only a lemma about the same function: compare the heads first
    let headOf (e : Expr) : Name :=
      let e := if e.isAppOfArity ``Sim 6 then e.getArg! 4
        else if e.isAppOfArity ``And 2 then
          (let a := e.getArg! 0; if a.isAppOfArity ``Sim 6 then a.getArg! 4 else a.getArg! 1)
        else if e.isAppOfArity ``Eq 3 then e.getArg! 1 else e
      let e := if e.isAppOfArity ``Prod.fst 3 then e.appArg! else e
      e.getAppFn.constName?.getD .anonymous
    if headOf concl != headOf goal || headOf goal == .anonymous then
      liftMetaM saved.restore
      continue
    if ← withReducible (isDefEq concl goal) then
      let mut ok := true
      for mv in mvars do
        let mid := mv.mvarId!
        unless ← mid.isAssigned do
          let ty ← instantiateMVars (← mid.getType)
          if ty.isAppOfArity ``Sim 6 then
            let pf ← prove (ty.getArg! 4) (ty.getArg! 5)
            mid.assign pf
          else if ty.isAppOfArity ``Eq 3 then
            let pf ← proveEq (ty.getArg! 1) (ty.getArg! 2)
            mid.assign pf
          else if (← isClass? ty).isSome then
            mid.assign (← synthInstance ty)
          else
            ok := false
      if ok then
        return some (← instantiateMVars (mkAppN c mvars))
    liftMetaM saved.restore
  return none

/-- Machines, pairs, `if`s and `match`es. -/
partial def tryStruct (T L R : Expr) : M (Option Expr) := do
  -- if-then-else
  if L.isAppOfArity ``ite 5 && R.isAppOfArity ``ite 5 then
    let hc ← proveEq (L.getArg! 1) (R.getArg! 1)
    let ha ← prove (L.getArg! 3) (R.getArg! 3)
    let hb ← prove (L.getArg! 4) (R.getArg! 4)
    let r ← relFn T
    return some (mkAppN (mkConst ``ite_rel [← getLevel T])
      #[T, r, L.getArg! 1, R.getArg! 1, L.getArg! 2, R.getArg! 2,
        L.getArg! 3, L.getArg! 4, R.getArg! 3, R.getArg! 4, hc, ha, hb])
  if L.isAppOfArity ``dite 5 && R.isAppOfArity ``dite 5 && L.getArg! 1 == R.getArg! 1 then
    let c := L.getArg! 1
    let ha ← withLocalDeclD `h c fun h => do
      mkLambdaFVars #[h] (← prove (mkApp (L.getArg! 3) h).headBeta (mkApp (R.getArg! 3) h).headBeta)
    let hb ← withLocalDeclD `h (mkNot c) fun h => do
      mkLambdaFVars #[h] (← prove (mkApp (L.getArg! 4) h).headBeta (mkApp (R.getArg! 4) h).headBeta)
    let r ← relFn T
    return some (mkAppN (mkConst ``dite_rel [← getLevel T])
      #[T, r, c, L.getArg! 2, R.getArg! 2, L.getArg! 3, R.getArg! 3, L.getArg! 4, R.getArg! 4, ha, hb])
  -- pairs
  if L.isAppOfArity ``Prod.mk 4 && R.isAppOfArity ``Prod.mk 4 then
    let a ← prove (L.getArg! 2) (R.getArg! 2)
    let b ← prove (L.getArg! 3) (R.getArg! 3)
    let p ← mkAppM ``And.intro #[a, b]
    return some (← mkExpectedTypeHint p (← relOf T L R))
  -- a component of a pair
  if let some (s, i, x) ← projOf? L then
    if let some (s', i', y) ← projOf? R then
      if s == ``Prod && s' == ``Prod && i == i' then
        let pq ← prove x y
        let p ← mkAppM (if i == 0 then ``And.left else ``And.right) #[pq]
        return some (← mkExpectedTypeHint p (← relOf T L R))
  -- machines
  if ← isGb T then
    let nf := (getStructureFields (← getEnv) ``Ratboy.Gb.Gb).size
    let isMk (e : Expr) := e.isAppOfArity ``Ratboy.Gb.Gb.mk (2 + nf)
    if isMk L || isMk R then
      let L ← if isMk L then pure L else etaGb L
      let R ← if isMk R then pure R else etaGb R
      return some (← proveMk T L R)
  -- a cast along an equation (`h ▸ m`, from `match`es on literals), maybe applied to more
  -- arguments whose types depend on the equation's sides
  if L.isAppOf ``Eq.rec && R.isAppOf ``Eq.rec && L.getAppNumArgs ≥ 6 &&
      L.getAppNumArgs == R.getAppNumArgs then
    let la := L.getAppArgs
    let ra := R.getAppArgs
    let extra := la.extract 6 la.size
    if la[0]! == ra[0]! && la[1]! == ra[1]! && la[2]! == ra[2]! && la[4]! == ra[4]! &&
        la[5]! == ra[5]! && extra == ra.extract 6 ra.size then
      let lvls := L.getAppFn.constLevels!
      let α := la[0]!
      let a := la[1]!
      let fn := L.getAppFn
      -- motive' b h := ∀ e⃗ : E b h, rel (Eq.rec mL b h e⃗) (Eq.rec mR b h e⃗)
      let motive ← withLocalDeclD `b α fun b => do
        withLocalDeclD `h (← mkEq a b) fun h => do
          let l0 := mkAppN fn #[la[0]!, la[1]!, la[2]!, la[3]!, b, h]
          let r0 := mkAppN fn #[ra[0]!, ra[1]!, ra[2]!, ra[3]!, b, h]
          let ty ← whnf (← inferType l0)
          let body ← forallBoundedTelescope ty extra.size fun es _ => do
            let l := mkAppN l0 es
            let r := mkAppN r0 es
            mkForallFVars es (← relOf (← inferType l) l r)
          mkLambdaFVars #[b, h] body
      -- the minor premise at b := a, h := rfl
      let mty ← whnf (← inferType la[3]!)
      let hm ← forallBoundedTelescope mty extra.size fun es _ => do
        let p ← prove (mkAppN la[3]! es).headBeta (mkAppN ra[3]! es).headBeta
        mkLambdaFVars es p
      let p := mkAppN (mkConst ``Eq.rec (levelZero :: lvls.tail!)) #[α, a, motive, hm, la[4]!, la[5]!]
      let p := mkAppN p extra
      return some (← mkExpectedTypeHint p (← relOf T L R))
  -- casesOn of the same inductive
  if let some p ← tryCases T L R then return some p
  return none

partial def etaGb (e : Expr) : M Expr := do
  let T ← whnfR (← inferType e)
  let fields := getStructureFields (← getEnv) ``Ratboy.Gb.Gb
  let ctor := mkConst ``Ratboy.Gb.Gb.mk T.getAppFn.constLevels!
  let mut args := T.getAppArgs
  for i in [0:fields.size] do
    args := args.push (.proj ``Ratboy.Gb.Gb i e)
  return mkAppN ctor args

/-- Two records: the counters field is erased by `key`. -/
partial def proveMk (T L R : Expr) : M Expr := do
  let ci ← countersIdx
  let la := L.getAppArgs
  let ra := R.getAppArgs
  let fn := L.getAppFn
  -- p : fn la[0..k] = fn ra[0..k] with the counters argument replaced by `{}`
  let mut lhs := mkAppN fn (la.extract 0 2)
  let mut p ← mkEqRefl lhs
  for i in [2:la.size] do
    let k := i - 2
    if k == ci then
      p ← mkCongrFun p (← read).zero
      lhs := mkApp lhs (← read).zero
    else if la[i]! == ra[i]! then
      p ← mkCongrFun p la[i]!
      lhs := mkApp lhs la[i]!
    else
      let h ← proveEq la[i]! ra[i]!
      p ← mkCongr p h
      lhs := mkApp lhs la[i]!
  mkExpectedTypeHint p (← relOf T L R)

/-- `C.casesOn … major minors` on both sides, with the same motive. -/
partial def tryCases (T L R : Expr) : M (Option Expr) := do
  let .const n lvls := L.getAppFn | return none
  unless R.getAppFn.isConstOf n do return none
  unless isCasesOnRecursor (← getEnv) n do return none
  let indName := n.getPrefix
  let ind ← getConstInfoInduct indName
  let la := L.getAppArgs
  let ra := R.getAppArgs
  let np := ind.numParams
  let ni := ind.numIndices
  unless ni == 0 do return none
  let nc := ind.ctors.length
  unless la.size == np + 2 + nc && ra.size == la.size do return none
  for i in [0:np+1] do
    unless la[i]! == ra[i]! do return none
  let majL := la[np+1]!
  let majR := ra[np+1]!
  let motiveTy ← inferType majL
  -- new motive: fun t => rel (casesOn … t minorsL) (casesOn … t minorsR)
  let newMotive ← withLocalDeclD `t motiveTy fun t => do
    let l := mkAppN L.getAppFn ((la.extract 0 (np+1)).push t ++ la.extract (np+2) la.size)
    let r := mkAppN R.getAppFn ((ra.extract 0 (np+1)).push t ++ ra.extract (np+2) ra.size)
    mkLambdaFVars #[t] (← relOf T l r)
  let mut minors := #[]
  for j in [0:nc] do
    let ml := la[np+2+j]!
    let mr := ra[np+2+j]!
    let ctorInfo ← getConstInfoCtor ind.ctors[j]!
    let nf := ctorInfo.numFields
    let mlTy ← inferType ml
    let pf ← forallBoundedTelescope mlTy nf fun xs _ => do
      let p ← prove (mkAppN ml xs).headBeta (mkAppN mr xs).headBeta
      mkLambdaFVars xs p
    minors := minors.push pf
  let lvls' := levelZero :: lvls.tail!
  let base := mkAppN (mkConst n lvls') (((la.extract 0 np).push newMotive |>.push majL) ++ minors)
  if majL == majR then
    return some base
  -- transport the right side's discriminant
  let h ← proveEq majL majR
  let motive2 ← withLocalDeclD `t motiveTy fun t => do
    let r := mkAppN R.getAppFn ((ra.extract 0 (np+1)).push t ++ ra.extract (np+2) ra.size)
    mkLambdaFVars #[t] (← relOf T L r)
  return some (← mkEqNDRec motive2 base h)

/-- A proof of `L = R` for terms whose type has no machine in it. -/
partial def proveEq (L R : Expr) : M Expr := do
  if L == R then return ← mkEqRefl L
  if let some p := (← get).cache.get? (L, R) then return p
  let p ← proveEqCore L R
  modify fun s => { s with cache := s.cache.insert (L, R) p }
  return p

partial def proveEqCore (L R : Expr) : M Expr := do
  if ← hasGb (← inferType L) then
    fail m!"blind: internal: equality asked of machines{indentExpr L}"
  -- a projection of related machines or pairs
  if let some (s, i, x) ← projOf? L then
    if let some (s', i', y) ← projOf? R then
      if s == s' && i == i' then
        let xt ← inferType x
        if ← hasGb xt then
          if s == ``Ratboy.Gb.Gb then
            if i == (← countersIdx) then
              fail m!"blind: the counters are read:{indentExpr L}"
            let h ← prove x y
            -- h : key x = key y; its projection is defeq to x.f = y.f
            let f ← withLocalDeclD `z xt fun z => do mkLambdaFVars #[z] (.proj ``Ratboy.Gb.Gb i z)
            let p ← mkCongrArg f h
            return ← mkExpectedTypeHint p (← mkEq L R)
          if s == ``Prod then
            let h ← prove x y
            let p ← mkAppM (if i == 0 then ``And.left else ``And.right) #[h]
            return ← mkExpectedTypeHint p (← mkEq L R)
        else
          let h ← proveEq x y
          let f ← withLocalDeclD `z xt fun z => do mkLambdaFVars #[z] (.proj s i z)
          let p ← mkCongrArg f h
          return ← mkExpectedTypeHint p (← mkEq L R)
  if L.isAppOfArity ``ite 5 && R.isAppOfArity ``ite 5 then
    let hc ← proveEq (L.getArg! 1) (R.getArg! 1)
    let ha ← proveEq (L.getArg! 3) (R.getArg! 3)
    let hb ← proveEq (L.getArg! 4) (R.getArg! 4)
    return ← mkAppM ``ite_congr' #[hc, ha, hb]
  if L.isAppOfArity ``dite 5 && R.isAppOfArity ``dite 5 && L.getArg! 1 == R.getArg! 1 then
    let T ← inferType L
    let c := L.getArg! 1
    let ha ← withLocalDeclD `h c fun h => do
      mkLambdaFVars #[h] (← proveEq (mkApp (L.getArg! 3) h).headBeta (mkApp (R.getArg! 3) h).headBeta)
    let hb ← withLocalDeclD `h (mkNot c) fun h => do
      mkLambdaFVars #[h] (← proveEq (mkApp (L.getArg! 4) h).headBeta (mkApp (R.getArg! 4) h).headBeta)
    let r ← relFn T
    return mkAppN (mkConst ``dite_rel [← getLevel T])
      #[T, r, c, L.getArg! 2, R.getArg! 2, L.getArg! 3, R.getArg! 3, L.getArg! 4, R.getArg! 4, ha, hb]
  if L.isAppOfArity ``Decidable.decide 2 && R.isAppOfArity ``Decidable.decide 2 then
    let h ← proveEq (L.getArg! 0) (R.getArg! 0)
    return ← mkAppM ``decide_congr' #[h]
  -- proofs are equal
  if ← isProof L then
    return ← mkExpectedTypeHint (← mkEqRefl L) (← mkEq L R)
  -- casesOn with equal results: congruence with funext on the minors
  if let some p ← tryCasesEq L R then return p
  -- lambdas
  if L.isLambda && R.isLambda then
    return ← lambdaTelescope L fun xs bl => do
      let br ← instantiateForall' R xs
      let h ← proveEq bl br
      mkFunExtN xs h
  -- applications with the same head: congruence
  if L.isApp && R.isApp && L.getAppNumArgs == R.getAppNumArgs then
    let fl := L.getAppFn
    if fl == R.getAppFn then
      if let some p ← tryCongr L R then return p
  let L' ← norm L
  let R' ← norm R
  if L' != L || R' != R then
    let p ← proveEq L' R'
    return ← mkExpectedTypeHint p (← mkEq L R)
  if let (.const n _, .const m _) := (L.getAppFn, R.getAppFn) then
    if n == m && (← getProjectionFnInfo? n).isNone then
      if let some L2 ← deltaApp? L then
        if let some R2 ← deltaApp? R then
          let p ← proveEq L2 R2
          return ← mkExpectedTypeHint p (← mkEq L R)
  fail m!"blind: cannot show{indentExpr L}\nequals{indentExpr R}"

partial def instantiateForall' (lam : Expr) (xs : Array Expr) : MetaM Expr := do
  let mut e := lam
  for x in xs do
    e := (mkApp e x).headBeta
  return e

partial def mkFunExtN (xs : Array Expr) (h : Expr) : MetaM Expr := do
  let mut p := h
  for x in xs.reverse do
    p ← mkFunExt (← mkLambdaFVars #[x] p)
  return p

partial def tryCongr (L R : Expr) : M (Option Expr) := do
  let la := L.getAppArgs
  let ra := R.getAppArgs
  let fn := L.getAppFn
  -- a differing argument that holds a machine: no congruence (unfold instead)
  for i in [0:la.size] do
    if la[i]! != ra[i]! then
      if ← hasGb (← inferType la[i]!) then return none
  let mut p ← mkEqRefl fn
  for i in [0:la.size] do
    if la[i]! == ra[i]! then
      p ← mkCongrFun p la[i]!
    else
      let h ← proveEq la[i]! ra[i]!
      let saved ← liftMetaM saveState
      try
        p ← mkCongr p h
      catch _ =>
        liftMetaM saved.restore
        return none
  return some p

partial def tryCasesEq (L R : Expr) : M (Option Expr) := do
  let .const n _ := L.getAppFn | return none
  unless R.getAppFn.isConstOf n do return none
  unless isCasesOnRecursor (← getEnv) n do return none
  let ind ← getConstInfoInduct n.getPrefix
  let la := L.getAppArgs
  let ra := R.getAppArgs
  let np := ind.numParams
  unless ind.numIndices == 0 && la.size == np + 2 + ind.ctors.length && ra.size == la.size do
    return none
  unless la[np]! == ra[np]! && la[np+1]! == ra[np+1]! do return none
  -- same discriminant: congruence on the minors
  let mut p ← mkEqRefl (mkAppN L.getAppFn (la.extract 0 (np+2)))
  for j in [np+2:la.size] do
    if la[j]! == ra[j]! then
      p ← mkCongrFun p la[j]!
    else
      let h ← proveEq la[j]! ra[j]!
      p ← mkCongr p h
  return some p

end

end BlindTac

open Lean Elab Tactic Meta in
/-- `blind [l₁, …]` proves a goal `Sim L R`, `L = R`, or a conjunction of these (`Sim` on the
machine part of a pair), with the lemmas `lᵢ` for callees; the hypotheses `Sim x y` in context
relate the inputs. -/
elab "blind" "[" ls:ident,* "]" : tactic => withMainContext do
  let goal ← getMainGoal
  let lemmas ← ls.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let zero ← Term.elabTerm (← `(({} : Ratboy.Gb.Counters))) none
  let mut cache : Std.HashMap (Expr × Expr) Expr := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isAppOfArity ``Sim 6 then
      cache := cache.insert (ty.getArg! 4, ty.getArg! 5) d.toExpr
  let ty ← whnfR (← instantiateMVars (← goal.getType))
  let (L, R) ← if ty.isAppOfArity ``Sim 6 then pure (ty.getArg! 4, ty.getArg! 5)
    else if ty.isAppOfArity ``And 2 then
      -- a pair relation: recover the pair from `Sim p.1 q.1 ∧ …`
      let a := ty.getArg! 0
      let a ← whnfR a
      let l := if a.isAppOfArity ``Sim 6 then a.getArg! 4 else a.getArg! 1
      let r := if a.isAppOfArity ``Sim 6 then a.getArg! 5 else a.getArg! 2
      unless l.isAppOfArity ``Prod.fst 3 && r.isAppOfArity ``Prod.fst 3 do
        throwError "blind: goal is not a pair relation"
      pure (l.appArg!, r.appArg!)
    else if ty.isAppOfArity ``Eq 3 then pure (ty.getArg! 1, ty.getArg! 2)
    else throwError "blind: goal is not `Sim _ _`, `_ = _` or a pair relation"
  let (p, _) ← ((BlindTac.prove L R).run { lemmas := lemmas, zero := zero }).run { cache := cache }
  let p ← instantiateMVars p
  goal.assign (← mkExpectedTypeHint p (← goal.getType))

/-! # What an M-cycle keeps: the tactic

`Keeps y x`: `y` has the power latch, boot ROM image, power-on data, configuration, cartridge ROM,
battery flag and cartridge RAM size of `x`. The tactic `keeps` proves `Keeps (f x …) x` (or
`Keeps (f x …).1 x`) by a walk like `blind`'s, on one side only. -/

/-- What the cartridge keeps through bus traffic and crystal ticks. -/
structure CartKeeps (c d : Cart.Cart) : Prop where
  rom : c.rom = d.rom
  battery : c.battery = d.battery
  ram_size : c.ram.size = d.ram.size

/-- What every M-cycle keeps. -/
structure Keeps {P A : Type} (y x : Gb P A) : Prop where
  powered : y.powered = x.powered
  boot : y.boot = x.boot
  init : y.init = x.init
  config : y.config = x.config
  cart : CartKeeps y.cart x.cart

theorem CartKeeps.refl (c : Cart.Cart) : CartKeeps c c := ⟨rfl, rfl, rfl⟩
theorem CartKeeps.trans {a b c : Cart.Cart} (h1 : CartKeeps a b) (h2 : CartKeeps b c) : CartKeeps a c :=
  ⟨h1.rom.trans h2.rom, h1.battery.trans h2.battery, h1.ram_size.trans h2.ram_size⟩
theorem Keeps.refl {P A : Type} (x : Gb P A) : Keeps x x := ⟨rfl, rfl, rfl, rfl, .refl _⟩
theorem Keeps.trans {P A : Type} {a b c : Gb P A} (h1 : Keeps a b) (h2 : Keeps b c) : Keeps a c :=
  ⟨h1.powered.trans h2.powered, h1.boot.trans h2.boot, h1.init.trans h2.init,
    h1.config.trans h2.config, h1.cart.trans h2.cart⟩

theorem cart_write_keeps (c : Cart.Cart) (a : UInt16) (v : UInt8) : CartKeeps (c.write a v) c :=
  ⟨Cart.Cart.write_rom c a v, Cart.step_battery c (.write a v), Cart.step_ram_size c (.write a v)⟩
theorem cart_tick_keeps (c : Cart.Cart) : CartKeeps c.tick c :=
  ⟨Cart.Cart.tick_rom c, Cart.step_battery c .tick, Cart.step_ram_size c .tick⟩

theorem ite_unary {α : Sort u} (p : α → Prop) {c : Prop} [Decidable c] {a b : α} (ha : p a) (hb : p b) :
    p (if c then a else b) := by
  by_cases h : c
  · simp only [if_pos h]; exact ha
  · simp only [if_neg h]; exact hb

theorem dite_unary {α : Sort u} (p : α → Prop) {c : Prop} [Decidable c] {a : c → α} {b : ¬c → α}
    (ha : ∀ h, p (a h)) (hb : ∀ h, p (b h)) : p (dite c a b) := by
  by_cases h : c
  · simp only [dif_pos h]; exact ha h
  · simp only [dif_neg h]; exact hb h

namespace KeepTac

open Lean Meta Elab Tactic BlindTac

inductive Kind where
  | gb      -- `Keeps L x0`
  | pair    -- `Keeps L.1 x0` (L : Gb × β)
  | cart    -- `CartKeeps L x0.cart`
  | field (i : Nat)  -- `L = x0.fᵢ`
deriving BEq, Hashable, Inhabited

structure Ctx where
  x0 : Expr
  lemmas : Array Name

abbrev M := ReaderT Ctx (StateRefT (Std.HashMap (Kind × Expr) Expr) MetaM)

def fieldIdx (n : Name) : MetaM Nat := do
  let fields := getStructureFields (← getEnv) ``Ratboy.Gb.Gb
  match fields.findIdx? (· == n) with
  | some i => return i
  | none => throwError "Gb has no field {n}"

def predOf (k : Kind) (L : Expr) : M Expr := do
  let x0 := (← read).x0
  match k with
  | .gb => mkAppM ``Keeps #[L, x0]
  | .pair => mkAppM ``Keeps #[← mkAppM ``Prod.fst #[L], x0]
  | .cart => mkAppM ``CartKeeps #[L, .proj ``Ratboy.Gb.Gb (← fieldIdx `cart) x0]
  | .field i => mkEq L (.proj ``Ratboy.Gb.Gb i x0)

def predFn (k : Kind) (T : Expr) : M Expr := do
  withLocalDeclD `u T fun u => do mkLambdaFVars #[u] (← predOf k u)

def ufail (msg : MessageData) : M α := throwError msg

mutual

partial def proveU (k : Kind) (L : Expr) : M Expr := do
  if let some p := (← get).get? (k, L) then return p
  let p ← proveUCore k L
  modify fun s => s.insert (k, L) p
  return p

partial def proveUCore (k : Kind) (L : Expr) : M Expr := do
  let x0 := (← read).x0
  let goal ← predOf k L
  -- the input itself
  if L == x0 then
    if k == .gb then return ← mkAppM ``Keeps.refl #[x0]
  -- the input's own field / cartridge
  match k with
  | .field i =>
    if let some (s, j, g) ← projOf? L then
      if s == ``Ratboy.Gb.Gb && j == i then
        let h ← proveU .gb g
        let name := (getStructureFields (← getEnv) ``Ratboy.Gb.Gb)[i]!
        return ← mkExpectedTypeHint (mkProj ``Keeps (keepsIdx name) h) goal
  | .cart =>
    if let some (s, j, g) ← projOf? L then
      if s == ``Ratboy.Gb.Gb && j == (← fieldIdx `cart) then
        let h ← proveU .gb g
        return ← mkExpectedTypeHint (mkProj ``Keeps 4 h) goal
    if L.isAppOfArity ``Ratboy.Cart.Cart.write 3 then
      let h ← proveU .cart (L.getArg! 0)
      return ← mkAppM ``CartKeeps.trans #[← mkAppM ``cart_write_keeps #[L.getArg! 0, L.getArg! 1, L.getArg! 2], h]
    if L.isAppOfArity ``Ratboy.Cart.Cart.tick 1 then
      let h ← proveU .cart (L.getArg! 0)
      return ← mkAppM ``CartKeeps.trans #[← mkAppM ``cart_tick_keeps #[L.getArg! 0], h]
  | _ => pure ()
  -- lemmas `Keeps (f g …) g` / `Keeps (f g …).1 g`
  if k == .gb || k == .pair then
    if let some p ← tryLemmasU k L then return p
  let L' ← norm L
  if L' != L then
    return ← mkExpectedTypeHint (← proveU k L') goal
  let T ← inferType L
  -- if-then-else
  if L.isAppOfArity ``ite 5 then
    let ha ← proveU k (L.getArg! 3)
    let hb ← proveU k (L.getArg! 4)
    return mkAppN (mkConst ``ite_unary [← getLevel T])
      #[T, ← predFn k T, L.getArg! 1, L.getArg! 2, L.getArg! 3, L.getArg! 4, ha, hb]
  if L.isAppOfArity ``dite 5 then
    let c := L.getArg! 1
    let ha ← withLocalDeclD `h c fun h => do
      mkLambdaFVars #[h] (← proveU k (mkApp (L.getArg! 3) h).headBeta)
    let hb ← withLocalDeclD `h (mkNot c) fun h => do
      mkLambdaFVars #[h] (← proveU k (mkApp (L.getArg! 4) h).headBeta)
    return mkAppN (mkConst ``dite_unary [← getLevel T])
      #[T, ← predFn k T, c, L.getArg! 2, L.getArg! 3, L.getArg! 4, ha, hb]
  -- pairs
  if k == .pair && L.isAppOfArity ``Prod.mk 4 then
    return ← mkExpectedTypeHint (← proveU .gb (L.getArg! 2)) goal
  if let some (s, i, p) ← projOf? L then
    if s == ``Prod && i == 0 && k == .gb then
      return ← mkExpectedTypeHint (← proveU .pair p) goal
    if s == ``Prod && i == 1 && k == .pair then
      -- `(p.2).1` of a triple `Gb × β × γ`? not a machine: no
      pure ()
  -- records
  if k == .gb then
    let nf := (getStructureFields (← getEnv) ``Ratboy.Gb.Gb).size
    if L.isAppOfArity ``Ratboy.Gb.Gb.mk (2 + nf) then
      let args := L.getAppArgs
      let hp ← proveU (.field (← fieldIdx `powered)) args[2 + (← fieldIdx `powered)]!
      let hb ← proveU (.field (← fieldIdx `boot)) args[2 + (← fieldIdx `boot)]!
      let hi ← proveU (.field (← fieldIdx `init)) args[2 + (← fieldIdx `init)]!
      let hc ← proveU (.field (← fieldIdx `config)) args[2 + (← fieldIdx `config)]!
      let hk ← proveU .cart args[2 + (← fieldIdx `cart)]!
      let p := mkAppN (mkConst ``Keeps.mk) (L.getAppArgs.extract 0 2 ++ #[L, x0, hp, hb, hi, hc, hk])
      return ← mkExpectedTypeHint p goal
  -- casts along equations
  if L.isAppOf ``Eq.rec && L.getAppNumArgs ≥ 6 then
    let la := L.getAppArgs
    let extra := la.extract 6 la.size
    let lvls := L.getAppFn.constLevels!
    let α := la[0]!
    let a := la[1]!
    let fn := L.getAppFn
    let motive ← withLocalDeclD `b α fun b => do
      withLocalDeclD `h (← mkEq a b) fun h => do
        let l0 := mkAppN fn #[la[0]!, la[1]!, la[2]!, la[3]!, b, h]
        let ty ← whnf (← inferType l0)
        let body ← forallBoundedTelescope ty extra.size fun es _ => do
          mkForallFVars es (← predOf k (mkAppN l0 es))
        mkLambdaFVars #[b, h] body
    let mty ← whnf (← inferType la[3]!)
    let hm ← forallBoundedTelescope mty extra.size fun es _ => do
      mkLambdaFVars es (← proveU k (mkAppN la[3]! es).headBeta)
    let p := mkAppN (mkConst ``Eq.rec (levelZero :: lvls.tail!)) #[α, a, motive, hm, la[4]!, la[5]!]
    return ← mkExpectedTypeHint (mkAppN p extra) goal
  -- casesOn
  if let some p ← tryCasesU k L then return p
  -- unfold
  if let .const n _ := L.getAppFn then
    if (← getProjectionFnInfo? n).isNone then
      if let some L2 ← deltaApp? L then
        return ← mkExpectedTypeHint (← proveU k L2) goal
  ufail m!"keeps: cannot show {goal}"

partial def keepsIdx (n : Name) : Nat :=
  match n with
  | `powered => 0 | `boot => 1 | `init => 2 | `config => 3 | _ => 4

partial def tryLemmasU (k : Kind) (L : Expr) : M (Option Expr) := do
  let goalL := if k == .pair then L else L
  let head := goalL.getAppFn.constName?.getD .anonymous
  if head == .anonymous then return none
  for n in (← read).lemmas do
    let saved ← liftMetaM saveState
    let c ← mkConstWithFreshMVarLevels n
    let (mvars, _, concl) ← forallMetaTelescopeReducing (← inferType c)
    -- concl : Keeps (f g …) g  or  Keeps (f g …).1 g
    unless concl.isAppOfArity ``Keeps 4 do
      liftMetaM saved.restore; continue
    let lhs := concl.getArg! 2
    let (lhs, isPair) := if lhs.isAppOfArity ``Prod.fst 3 then (lhs.appArg!, true) else (lhs, false)
    if isPair != (k == .pair) || lhs.getAppFn.constName?.getD .anonymous != head then
      liftMetaM saved.restore; continue
    if ← withReducible (isDefEq lhs L) then
      for mv in mvars do
        let mid := mv.mvarId!
        unless ← mid.isAssigned do
          let ty ← instantiateMVars (← mid.getType)
          if (← isClass? ty).isSome then mid.assign (← synthInstance ty)
      let pf ← instantiateMVars (mkAppN c mvars)
      let g ← instantiateMVars (concl.getArg! 3)
      let hg ← proveU .gb g
      return some (← mkAppM ``Keeps.trans #[pf, hg])
    liftMetaM saved.restore
  return none

partial def tryCasesU (k : Kind) (L : Expr) : M (Option Expr) := do
  let .const n lvls := L.getAppFn | return none
  unless isCasesOnRecursor (← getEnv) n do return none
  let ind ← getConstInfoInduct n.getPrefix
  let la := L.getAppArgs
  let np := ind.numParams
  let nc := ind.ctors.length
  unless ind.numIndices == 0 && la.size == np + 2 + nc do return none
  let maj := la[np+1]!
  let majTy ← inferType maj
  let newMotive ← withLocalDeclD `t majTy fun t => do
    let l := mkAppN L.getAppFn ((la.extract 0 (np+1)).push t ++ la.extract (np+2) la.size)
    mkLambdaFVars #[t] (← predOf k l)
  let mut minors := #[]
  for j in [0:nc] do
    let ml := la[np+2+j]!
    let ctorInfo ← getConstInfoCtor ind.ctors[j]!
    let pf ← forallBoundedTelescope (← inferType ml) ctorInfo.numFields fun xs _ => do
      mkLambdaFVars xs (← proveU k (mkAppN ml xs).headBeta)
    minors := minors.push pf
  return some (mkAppN (mkConst n (levelZero :: lvls.tail!))
    (((la.extract 0 np).push newMotive |>.push maj) ++ minors))

end

end KeepTac

open Lean Elab Tactic Meta in
/-- `keeps [l₁, …]` proves `Keeps (f x …) x` or `Keeps (f x …).1 x`, with lemmas of the same
form for callees. -/
elab "keeps" "[" ls:ident,* "]" : tactic => withMainContext do
  let goal ← getMainGoal
  let lemmas ← ls.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOfArity ``Keeps 4 do throwError "keeps: goal is not `Keeps _ _`"
  let L := ty.getArg! 2
  let x0 := ty.getArg! 3
  let (kind, L) := if L.isAppOfArity ``Prod.fst 3 then (KeepTac.Kind.pair, L.appArg!) else (.gb, L)
  let (p, _) ← ((KeepTac.proveU kind L).run { x0 := x0, lemmas := lemmas }).run {}
  goal.assign (← mkExpectedTypeHint (← instantiateMVars p) ty)

end Ratboy.Machine
