/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import Lean
import RatboyModel.Ppu.Ppu
import RatboyModel.Ppu.SetAttr
/-! The machinery shared by the setter developments (`HaltNat`, `FlagNat`, `EvNat`, `OamNat`,
`VramNat`): each replaces some `Core` fields that the timing core does not (observably) read, and
every timing-core function commutes with it. `set_basics s` states the lemmas about the setter `s`,
`set_nat s f` proves `f` commutes with `s` (by walking the two sides together, `set_go s`), and
`set_nat_all s`, `set_nat_predict s` run it over the renderer and the predictor. -/

namespace Ratboy.Ppu

open Lean Meta Elab Command Tactic

/-- One setter: its name, the suffix of its naturality lemmas, the binder and type of its value, its
simp set, the further lemmas of its simp call, and the `Core` fields it changes. -/
structure SetSpec where
  set : Name
  suffix : String
  binder : Name
  ty : CommandElabM Term
  attr : Name
  lems : List Name
  fields : List Name
  /-- Are the projection lemmas plain `simp` lemmas too? -/
  simpAll : Bool

/-- `setH` -> `setH1` -/
def SetSpec.set1 (s : SetSpec) : Name := s.set.appendAfter "1"

def setSpec (set : Name) : CommandElabM SetSpec := do
  match set with
  | `setH => return ⟨`Ratboy.Ppu.setH, "_halt", `hb, `(Bool), `halt,
      [`mkHalt, `setH_setH, `setH.cpu_halted', `setH1_mk, `setH1_fst, `setH1_snd], [`cpu_halted], true⟩
  | `setF => return ⟨`Ratboy.Ppu.setF, "_hf", `hb, `($(mkIdent `Ratboy.Ppu.HF)), `hflag,
      [`mkFlags, `setF_setF, `setF.hdma_request', `setF.hblank_edge', `setF1_mk, `setF1_fst, `setF1_snd],
      [`hdma_request, `hblank_edge], true⟩
  | `setE => return ⟨`Ratboy.Ppu.setE, "_evn", `hb, `(UInt64 × UInt64), `evn,
      [`mkEvn, `setE_setE, `setE.ev_next', `setE1_mk, `setE1_fst, `setE1_snd], [`ev_next, `cc], true⟩
  | `setO => return ⟨`Ratboy.Ppu.setO, "_setO", `ho, `(ByteArray), `oamk, [`mkOam], [`oam], false⟩
  | `setV => return ⟨`Ratboy.Ppu.setV, "_setV", `hv, `(ByteArray), `vramk, [`mkVram], [`vram], false⟩
  | _ => throwError "unknown setter {set}"

/-- `set_basics s`: `s1`, one projection lemma per `Core` field `s` leaves alone, and the lemmas
about `if` and pairs. -/
scoped syntax "set_basics " ident : command

elab_rules : command
  | `(command| set_basics $i:ident) => do
    let s ← setSpec i.getId
    let T ← s.ty
    let attr := mkIdent s.attr
    let set := mkIdent i.getId
    let set1 := mkIdent (i.getId.appendAfter "1")
    let b := mkIdent `b
    let p := mkIdent `p
    for f in getStructureFields (← getEnv) ``Core do
      unless s.fields.contains f do
        let proj := mkIdent (``Core ++ f)
        let nm := mkIdent (i.getId ++ f)
        let stmt ← `($proj ($set $b $p) = $proj $p)
        elabCommand (← if s.simpAll then
          `(command| @[simp, $attr:ident] theorem $nm ($b : $T) ($p : Core) : $stmt := rfl)
          else `(command| @[$attr:ident] theorem $nm ($b : $T) ($p : Core) : $stmt := rfl))
    elabCommand (← `(command| def $set1 {α : Type} ($b : $T) (r : Core × α) : Core × α := ($set $b r.1, r.2)))
    let thm (suffix : String) := mkIdent (i.getId.appendAfter suffix)
    elabCommand (← `(command| theorem $(thm "_ite") ($b : $T) (c : Prop) [Decidable c] (x y : Core) :
      $set $b (if c then x else y) = if c then $set $b x else $set $b y := by split <;> rfl))
    elabCommand (← `(command| theorem $(thm "1_ite") {α : Type} ($b : $T) (c : Prop) [Decidable c] (x y : Core × α) :
      $set1 $b (if c then x else y) = if c then $set1 $b x else $set1 $b y := by split <;> rfl))
    let a : TSyntax `Lean.Parser.Term.attrInstance ←
      if s.simpAll then `(Lean.Parser.Term.attrInstance| simp) else `(Lean.Parser.Term.attrInstance| $attr:ident)
    elabCommand (← `(command| @[$a] theorem $(thm "1_mk") {α : Type} ($b : $T) ($p : Core) (a : α) :
      $set1 $b ($p, a) = ($set $b $p, a) := rfl))
    elabCommand (← `(command| @[$a] theorem $(thm "1_fst") {α : Type} ($b : $T) (r : Core × α) :
      ($set1 $b r).1 = $set $b r.1 := rfl))
    elabCommand (← `(command| @[$a] theorem $(thm "1_snd") {α : Type} ($b : $T) (r : Core × α) :
      ($set1 $b r).2 = r.2 := rfl))

theorem set_ite_rel {β : Type} (M : β → β) {c c' : Prop} [i : Decidable c] [i' : Decidable c'] {x y x' y' : β}
    (hc : c = c') (hx : x = M x') (hy : y = M y') : ite c x y = M (ite c' x' y') := by
  subst hc hx hy
  have : i = i' := Subsingleton.elim _ _
  subst this
  split <;> rfl

theorem set_let_rel {α : Sort u} {β : Sort v} (L : α → β) {v w' : α} {r : β} (h : v = w') (k : L w' = r) :
    L v = r := by rw [h]; exact k

/-- What closes the leaves of `set_go`: the setter's simp set, splitting `if`s and `match`es. -/
def setLeaf (s : SetSpec) : TacticM Syntax := do
  let lems ← (s.attr :: s.lems).toArray.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkIdent n):term)
  let attr ← `(Lean.Parser.Tactic.simpLemma| $(mkIdent s.attr):term)
  let simp ← `(tactic| simp only [*, $lems,*])
  `(tactic| ((try $simp:tactic) <;> (try with_reducible rfl) <;>
      (repeat' (split <;> (try $simp:tactic) <;> (try simp only [$attr] at *) <;> (try omega) <;> (try with_reducible rfl) <;> (try contradiction))) <;> (try rfl)))

/-- Zeta-reduces every `let` whose value is not a state. -/
partial def setZeta (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    match e with
    | .letE _ T v body _ =>
      let T' ← whnfR T
      if T'.isConstOf ``Core || (T'.isAppOfArity ``Prod 2 && (T'.getArg! 0).isConstOf ``Core) then
        return .continue
      else return .visit (body.instantiate1 v)
    | _ => return .continue)

/-- Walks `lhs = M rhs` along the common shape of the two sides: `let`s and `if`s. -/
partial def setGo (s : SetSpec) (hb : Expr) (g : MVarId) : TacticM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let some (ty, lhs, rhs) := t.eq? | throwError "set_go: not an equation {t}"
  let lhs := lhs.consumeMData.headBeta
  -- the relation on the right
  let (M, rhs) ← do
    let fn := rhs.getAppFn
    if (fn.isConstOf s.set || fn.isConstOf s.set1) && rhs.getAppArgs.back? != none then
      let args := rhs.getAppArgs
      pure (some (mkAppN fn args.pop), args.back!.consumeMData.headBeta)
    else pure (none, rhs.consumeMData.headBeta)
  let wrap (e : Expr) : Expr := match M with | some m => mkApp m e | none => e
  if lhs.isLet && rhs.isLet then
    let .letE n T v body _ := lhs | unreachable!
    let .letE _ _ w body' _ := rhs | unreachable!
    let rel : Option Expr ← do
      let T' ← whnfR T
      if T'.isConstOf ``Core then pure (some (mkApp (mkConst s.set) hb))
      else if T'.isAppOfArity ``Prod 2 && (T'.getArg! 0).isConstOf ``Core then
        pure (some (mkApp2 (mkConst s.set1) (T'.getArg! 1) hb))
      else pure none
    let relw := match rel with | some r => mkApp r w | none => w
    let hv ← mkFreshExprSyntheticOpaqueMVar (← mkEq v relw)
    let kty ← withLocalDeclD n T fun y => do
      let ry := match rel with | some r => mkApp r y | none => y
      mkForallFVars #[y] (← mkEq (body.instantiate1 ry) (wrap (body'.instantiate1 y)))
    unless ← isTypeCorrect kty do
      let g' ← g.replaceTargetDefEq (← mkEq (body.instantiate1 v) (wrap (body'.instantiate1 w)))
      setGo s hb g'
      return
    let k ← mkFreshExprSyntheticOpaqueMVar kty
    let L := Expr.lam n T body .default
    g.assign (mkAppN (mkConst ``set_let_rel [← getLevel T, ← getLevel ty]) #[T, ty, L, v, relw, wrap (rhs), hv, mkApp k w])
    setGo s hb hv.mvarId!
    let (_, k') ← k.mvarId!.intro n
    setGo s hb k'
  else if lhs.isAppOfArity ``ite 5 && rhs.isAppOfArity ``ite 5 then
    let a := lhs.getAppArgs
    let b := rhs.getAppArgs
    let M' ← match M with
      | some m => pure m
      | none => withLocalDeclD `z ty fun z => mkLambdaFVars #[z] z
    let hc ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[1]! b[1]!)
    let hx ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[3]! (wrap b[3]!))
    let hy ← mkFreshExprSyntheticOpaqueMVar (← mkEq a[4]! (wrap b[4]!))
    g.assign (mkAppN (mkConst ``set_ite_rel) #[ty, M', a[1]!, b[1]!, a[2]!, b[2]!, a[3]!, a[4]!, b[3]!, b[4]!, hc, hx, hy])
    leaf hc.mvarId!
    setGo s hb hx.mvarId!
    setGo s hb hy.mvarId!
  else leaf g
where leaf (g : MVarId) : TacticM Unit := do
  let gs ← Tactic.run g (do evalTactic (← setLeaf s))
  unless gs.isEmpty do
    logError m!"set_go: leaf left {gs}"
    gs.forM fun g => g.admit

scoped syntax "set_go " ident : tactic

elab_rules : tactic
  | `(tactic| set_go $i:ident) => do
    let s ← liftCommandElabM (setSpec i.getId)
    withMainContext do
      let g ← getMainGoal
      let t ← setZeta (← instantiateMVars (← g.getType))
      replaceMainGoal [← g.replaceTargetDefEq t]
    let hb ← withMainContext do
      let mut h : Option Expr := none
      for d in ← getLCtx do
        if d.userName.eraseMacroScopes == s.binder then h := some d.toExpr
      let some r := h | throwError "set_go: no value"
      pure r
    let g ← getMainGoal
    setGo s hb g
    replaceMainGoal []

/-- `set_nat s f`: `f` commutes with `s`. `set_nat s f by n`: by induction on argument `n`. -/
scoped syntax "set_nat " ident ident (" by " num)? : command

elab_rules : command
  | `(command| set_nat $i:ident $f:ident $[by $indn:num]?) => do
    let s ← setSpec i.getId
    let vty ← s.ty
    let attr := mkIdent s.attr
    let ind : Option Ident := indn.map fun n => mkIdent (Name.mkSimple s!"a{n.getNat}")
    let name ← liftCoreM <| realizeGlobalConstNoOverload f
    let (binders, lhs, rhs, others) ← liftTermElabM do
      let info ← getConstInfo name
      forallTelescopeReducing info.type fun xs ret => do
        let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
        let mut largs : Array Term := #[]
        let mut rargs : Array Term := #[]
        let mut others : Array Ident := #[]
        let b := mkIdent s.binder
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
            largs := largs.push (← `($(mkIdent s.set) $b $nm))
          else
            largs := largs.push nm
          if some nm.getId != ind.map (·.getId) then others := others.push nm
        let fid := mkIdent name
        let lhs ← `(@$fid $largs*)
        let r0 ← `(@$fid $rargs*)
        let rhs ←
          if ret.isConstOf ``Core then `($(mkIdent s.set) $b $r0)
          else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `($(mkIdent s.set1) $b $r0)
          else pure r0
        return (binders, lhs, rhs, others)
    let thmRoot := mkIdent (`_root_ ++ name.appendAfter s.suffix)
    let fid := mkIdent name
    let hb := mkIdent s.binder
    let step ← `(tacticSeq|
      unfold $fid:ident
      set_go $i)
    let cmd ← match ind with
      | none => `(command| @[$attr:ident] theorem $thmRoot $binders* ($hb : $vty) : $lhs = $rhs := by ($step))
      | some n =>
        `(command| @[$attr:ident] theorem $thmRoot $binders* ($hb : $vty) : $lhs = $rhs := by
            revert $others* $hb
            induction $n:ident with
            | zero => intros; (try simp only [$fid:ident]) <;> (try rfl)
            | succ n ih => intros; ($step))
    elabCommand cmd

/-- The functions under the events and `Render.update` that fetch nothing. -/
def setNatEvents : Array (Name × Option Nat) := #[(`Core.push_pixel, none), (`Render.m3_start_line_cycle, none), (`Render.we_master_check_ly0, none),
  (`Render.next_call, none), (`Render.win_en, none), (`Render.obj_en, none), (`Render.vram_at, none),
  (`Render.oam_at, none), (`Render.shl_ds, none), (`Render.tile_addr, none), (`Render.tile_byte, none),
  (`Render.bg_map_row, none), (`Render.win_map_row, none), (`Render.fetch_map, none),
  (`Render.x0_sprite_wait, none), (`Lycnt.line_time, none), (`Lycnt.line_cycles, none),
  (`Lycnt.frame_cycles, none), (`Lycnt.next_line_cycle, none), (`Lycnt.next_frame_cycle, none),
  (`Lycnt.reset, none), (`Lycnt.ly_event, none), (`Render.next_m2_time, none), (`Render.xpos_end, none),
  (`Render.win_start_req, none), (`Render.wx0_extra, none), (`Render.skip_loop, some 2),
  (`Render.skip_pixels, none), (`Palette.cgb_sp_color, none), (`Sprites.to_pos_cycles, none),
  (`Sprites.oam_src, none), (`Sprites.copy_scanned_loop, some 0), (`Sprites.copy_scanned, none),
  (`Sprites.reader_update, none), (`Sprites.change, none), (`Sprites.enable_display, none),
  (`Sprites.inactive_after_enable, none), (`Sprites.schedule, none), (`Sprites.map_lines, some 0),
  (`Sprites.map_entries, some 0), (`Sprites.map_sprites, none), (`Sprites.sort_shift, some 2),
  (`Sprites.sort_loop, some 2), (`Sprites.ensure_sorted, none), (`Sprites.num_sprites, none),
  (`Sprites.do_event, none)]

/-- The rest of the renderer below `Render.tile_f5_loop`. -/
def setNatRender : Array (Name × Option Nat) := #[(`Render.cur, none), (`Render.sprite_row_addr, none), (`Fast.run_length, none), (`Fast.map_addr, none),
  (`Fast.map_attrib, none), (`Fast.whole_tiles, none), (`Fast.sprite_load, none), (`Fast.tile_steps, none),
]

/-- From `Render.m2_ly0` to `Render.tile_f4`, after `Fast.tile_state`. -/
def setNatModes : Array (Name × Option Nat) := #[(`Render.m2_ly0, none), (`Render.m2_lynon0_f0, none), (`Render.m2_lynon0_f1, none),
  (`Render.m3_start_f0, none), (`Render.m3_start_f1_loop, some 0), (`Render.load_sprite_list_loop, some 2),
  (`Render.load_sprite_list, none), (`Render.m3_start_f1, none), (`Render.mix_loop, some 1),
  (`Render.mix_sprites, none), (`Render.shift_loop, some 1), (`Render.shift_sprites, none),
  (`Render.plot_pixel, none), (`Render.skip_sprites_at_x, some 0), (`Render.plot_pixel_if_no_sprite, none),
  (`Render.check_win, none), (`Render.end_of_tile, none), (`Render.tile_inc, none), (`Render.plot_n, some 0),
  (`Render.whole_tile, none), (`Render.tile_f0, none), (`Render.tile_simple, none), (`Render.tile_f2, none),
  (`Render.tile_f4, none)]

/-- `Render.tile_f5_loop` to `Render.update`. -/
def setNatRender2 : Array (Name × Option Nat) := #[(`Render.dispatch, none), (`Render.run_loop, some 0), (`Render.run, none), (`Render.update, none)]

/-- `set_nat s` on each function of a list. -/
def setNatList (i : Ident) (l : Array (Name × Option Nat)) : CommandElabM Unit := do
  for (f, ind) in l do
    let f' := mkIdent f
    let cmd ← match ind with
      | some n => `(command| set_nat $i $f' by $(Syntax.mkNumLit (toString n)))
      | none => `(command| set_nat $i $f')
    elabCommand cmd

/-- The idents the hand-written proofs below are built from. -/
structure SetIdents where
  set : Ident
  set1 : Ident
  b : Ident
  T : Term
  attr : Ident
  /-- `setH "_ite"` is `setH_ite` -/
  x : String → Ident
  /-- `setH.ly` -/
  fld : Name → Ident
  /-- `Render.run` is `Render.run_halt` -/
  lem : Name → Ident
  /-- the same, to declare it -/
  root : Name → Ident

def setIdents (i : Ident) : CommandElabM (SetSpec × SetIdents) := do
  let s ← setSpec i.getId
  let T ← s.ty
  let ids : SetIdents := {
    set := i
    set1 := mkIdent (i.getId.appendAfter "1")
    b := mkIdent s.binder
    T := T
    attr := mkIdent s.attr
    x := fun x => mkIdent (i.getId.appendAfter x)
    fld := fun f => mkIdent (i.getId ++ f)
    lem := fun f => mkIdent (f.appendAfter s.suffix)
    root := fun f => mkIdent (`_root_.Ratboy.Ppu ++ f.appendAfter s.suffix) }
  return (s, ids)

/-- Naturality of every function under `Render.update` and the events (for `setV`: of those that
fetch nothing). -/
scoped syntax "set_nat_all " ident : command

set_option hygiene false in
elab_rules : command
  | `(command| set_nat_all $i:ident) => do
    let (s, ⟨set, set1, b, T, attr, x, fld, lem, root⟩) ← setIdents i
    if i.getId == `setV then
      setNatList i (setNatEvents.filter fun (f, _) => !([`Render.vram_at, `Render.tile_addr, `Render.tile_byte,
        `Render.bg_map_row, `Render.win_map_row, `Render.fetch_map].contains f))
      return
    -- `oam_at` cannot see `setO`, which is its own lemma
    setNatList i (setNatEvents.filter fun (f, _) => !(i.getId == `setO && f == `Render.oam_at))
    setNatList i setNatRender
    -- only calls below it, and `set_go`'s walk of it takes minutes
    elabCommand (← `(command|
      @[$attr:ident] theorem $(root `Fast.tile_state):ident (p : Core) ($b : $T) :
          Fast.tile_state ($set $b p) = $set1 $b (Fast.tile_state p) := by
        unfold Fast.tile_state
        simp only [$(fld `state):term, $(fld `win_draw_state):term, $(lem `Fast.sprite_load):term,
          $(lem `Fast.whole_tiles):term, $(lem `Fast.tile_steps):term,
          ← $(x "1_mk"):term, ← $(x "1_ite"):term, $(x "1_snd"):term]
        cases p.state <;> simp only [← $(x "1_mk"):term, ← $(x "1_ite"):term, $(x "1_snd"):term]))
    setNatList i setNatModes
    let tail := mkIdent (`tail ++ Name.mkSimple s.suffix)
    elabCommand (← `(command|
      private theorem $tail (p : Core) ($b : $T) (endx : UInt8) (n : Nat)
          (ih : ∀ q, Render.tile_f5_loop endx n ($set $b q) = $set $b (Render.tile_f5_loop endx n q)) :
          (if ($set $b p).xpos == endx then
              if endx.toUInt32 < Render.XPOS_END then Render.next_call ($set $b p) 1 PState.Tile0
              else Render.xpos_end ($set $b p)
            else
              let q := { $set $b p with cycles := ($set $b p).cycles - 1 }
              if q.cycles < 0 then q else Render.tile_f5_loop endx n q) =
          $set $b (if p.xpos == endx then
              if endx.toUInt32 < Render.XPOS_END then Render.next_call p 1 PState.Tile0
              else Render.xpos_end p
            else
              let q := { p with cycles := p.cycles - 1 }
              if q.cycles < 0 then q else Render.tile_f5_loop endx n q) := by
        simp only [$(fld `xpos):term, $(x "_ite"):term, $(lem `Render.next_call):term, $(lem `Render.xpos_end):term]
        refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
        exact ite_congr rfl (fun _ => rfl) (fun _ => ih { p with cycles := p.cycles - 1 })))
    elabCommand (← `(command|
      @[$attr:ident] theorem $(root `Render.tile_f5_loop):ident (endx : UInt8) (n : Nat) (p : Core) ($b : $T) :
          Render.tile_f5_loop endx n ($set $b p) = $set $b (Render.tile_f5_loop endx n p) := by
        induction n generalizing p with
        | zero => rfl
        | succ n ih =>
          unfold Render.tile_f5_loop
          simp only [$(lem `Render.check_win):term, $(x "1_fst"):term, $(x "1_snd"):term]
          rw [$(x "_ite"):term]
          refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
          generalize (Render.check_win p).1 = q
          simp only [$(fld `sp_x):term, $(fld `next_sprite):term, $(fld `xpos):term, $(fld `cgb):term, $(lem `Render.obj_en):term]
          rw [$(x "_ite"):term]
          refine ite_congr rfl (fun _ => rfl) (fun _ => ?_)
          have e : (if (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true then
                Render.skip_sprites_at_x 11 ($set $b q) else $set $b q) =
              $set $b (if (q.sp_x.get! q.next_sprite.toNat == q.xpos) = true then
                Render.skip_sprites_at_x 11 q else q) := by
            rw [$(x "_ite"):term, $(lem `Render.skip_sprites_at_x):term]
          rw [e, $(lem `Render.plot_pixel):term]
          exact $tail _ $b endx n ih))
    setNatList i #[(`Render.tile_f5, none)]
    setNatList i #[(`Render.load_inc, none), (`Render.load_f0, none), (`Render.load_f1, none), (`Render.load_byte, none), (`Render.load_f3, none), (`Render.load_f5, none), (`Render.win_inc, none), (`Render.win_f0, none), (`Render.win_f2, none), (`Render.win_f4, none)]
    elabCommand (← `(command|
      @[$attr:ident] theorem $(root `Render.dispatch_state):ident (p : Core) ($b : $T) :
          Render.dispatch_state ($set $b p) = $set $b (Render.dispatch_state p) := by
        unfold Render.dispatch_state
        simp only [$(fld `state):term]
        cases p.state <;> simp only [$attr:term]))
    setNatList i setNatRender2

/-- Naturality of the predictor, then of the events each setter passes through. -/
scoped syntax "set_nat_predict " ident : command

set_option hygiene false in
elab_rules : command
  | `(command| set_nat_predict $i:ident) => do
    let (s, ⟨set, set1, b, T, attr, x, fld, lem, root⟩) ← setIdents i
    setNatList i #[(`Predict.win_en, none), (`Predict.obj_en, none), (`Predict.add_loop, some 5),
  (`Predict.add_sprite_cycles, none), (`Predict.tile_sprites, none)]
    elabCommand (← `(command|
      theorem $(root `Predict.mutual):ident (n : Nat) :
          (∀ p $b pos tx c, Predict.tile n ($set $b p) pos tx c = $set1 $b (Predict.tile n p pos tx c)) ∧
          (∀ p $b pos tx c, Predict.win n ($set $b p) pos tx c = $set1 $b (Predict.win n p pos tx c)) ∧
          (∀ p $b w tx, Predict.next_line n ($set $b p) w tx = $set1 $b (Predict.next_line n p w tx)) ∧
          (∀ p $b a b c d e f, Predict.m3_start_f1 n ($set $b p) a b c d e f = $set1 $b (Predict.m3_start_f1 n p a b c d e f)) ∧
          (∀ p $b a b c d e, Predict.m3_start_f0 n ($set $b p) a b c d e = $set1 $b (Predict.m3_start_f0 n p a b c d e)) ∧
          (∀ p $b a b c, Predict.m2_ly0 n ($set $b p) a b c = $set1 $b (Predict.m2_ly0 n p a b c)) ∧
          (∀ p $b a b c d, Predict.m2_lynon0_f1 n ($set $b p) a b c d = $set1 $b (Predict.m2_lynon0_f1 n p a b c d)) ∧
          (∀ p $b a b c, Predict.m2_lynon0_f0 n ($set $b p) a b c = $set1 $b (Predict.m2_lynon0_f0 n p a b c)) := by
        induction n with
        | zero =>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;>
            simp only [Predict.tile, Predict.win, Predict.next_line, Predict.m3_start_f1, Predict.m3_start_f0,
              Predict.m2_ly0, Predict.m2_lynon0_f1, Predict.m2_lynon0_f0, $(x "1_mk"):term]
        | succ n ih =>
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro p $b pos tx c; unfold Predict.tile; set_go $i
          · intro p $b pos tx c; unfold Predict.win; set_go $i
          · intro p $b w tx; unfold Predict.next_line; set_go $i
          · intro p $b a b c d e f; unfold Predict.m3_start_f1; set_go $i
          · intro p $b a b c d e; unfold Predict.m3_start_f0; set_go $i
          · intro p $b a b c; unfold Predict.m2_ly0; set_go $i
          · intro p $b a b c d; unfold Predict.m2_lynon0_f1; set_go $i
          · intro p $b a b c; unfold Predict.m2_lynon0_f0; set_go $i))
    elabCommand (← `(command|
      @[$attr:ident] theorem $(root `Predict.tile):ident (n p $b pos tx c) :
          Predict.tile n ($set $b p) pos tx c = $set1 $b (Predict.tile n p pos tx c) :=
        ($(lem `Predict.mutual):term n).1 p $b pos tx c))
    elabCommand (← `(command|
      @[$attr:ident] theorem $(root `Predict.win):ident (n p $b pos tx c) :
          Predict.win n ($set $b p) pos tx c = $set1 $b (Predict.win n p pos tx c) :=
        ($(lem `Predict.mutual):term n).2.1 p $b pos tx c))
    elabCommand (← `(command|
      @[$attr:ident] theorem $(root `Predict.m3_start_f1):ident (n p $b a b c d e f) :
          Predict.m3_start_f1 n ($set $b p) a b c d e f = $set1 $b (Predict.m3_start_f1 n p a b c d e f) :=
        ($(lem `Predict.mutual):term n).2.2.2.1 p $b a b c d e f))
    elabCommand (← `(command|
      @[$attr:ident] theorem $(root `Predict.m3_start_f0):ident (n p $b a b c d e) :
          Predict.m3_start_f0 n ($set $b p) a b c d e = $set1 $b (Predict.m3_start_f0 n p a b c d e) :=
        ($(lem `Predict.mutual):term n).2.2.2.2.1 p $b a b c d e))
    elabCommand (← `(command|
      @[$attr:ident] theorem $(root `Predict.m2_ly0):ident (n p $b a b c) :
          Predict.m2_ly0 n ($set $b p) a b c = $set1 $b (Predict.m2_ly0 n p a b c) :=
        ($(lem `Predict.mutual):term n).2.2.2.2.2.1 p $b a b c))
    elabCommand (← `(command|
      @[$attr:ident] theorem $(root `Predict.m2_lynon0_f1):ident (n p $b a b c d) :
          Predict.m2_lynon0_f1 n ($set $b p) a b c d = $set1 $b (Predict.m2_lynon0_f1 n p a b c d) :=
        ($(lem `Predict.mutual):term n).2.2.2.2.2.2.1 p $b a b c d))
    elabCommand (← `(command|
      @[$attr:ident] theorem $(root `Predict.m2_lynon0_f0):ident (n p $b a b c) :
          Predict.m2_lynon0_f0 n ($set $b p) a b c = $set1 $b (Predict.m2_lynon0_f0 n p a b c) :=
        ($(lem `Predict.mutual):term n).2.2.2.2.2.2.2 p $b a b c))
    setNatList i #[(`Predict.tile_cur, none), (`Predict.win_cur, none), (`Predict.load, none)]
    elabCommand (← `(command|
      @[$attr:ident] theorem $(root `Predict.from_state):ident (p : Core) (tx : Int32) (c : UInt32) ($b : $T) :
          Predict.from_state ($set $b p) tx c = $set1 $b (Predict.from_state p tx c) := by
        unfold Predict.from_state
        simp only [$(fld `state):term, $(fld `win_draw_state):term, $(fld `we_master):term, $(fld `ly_time):term, $(fld `now):term, $(fld `ly):term, $(fld `xpos):term,
          $(fld `endx):term]
        cases p.state <;> simp only [$attr:term]))
    setNatList i #[(`Predict.predicted_next_xpos_time, none), (`Lcd.set_ev, none), (`Lcd.flag_irq, none), (`Lcd.inc_ly, none),
  (`Irqs.schedule, none), (`Irqs.lyc_do_event, none), (`Irqs.ms_do_m0, none), (`Irqs.ms_do_m1, none),
  (`Irqs.ms_do_m2, none), (`Core.evAt, none), (`Lcd.mode3_cycles_change, none), (`Lcd.mode2_irq_event, none),
  (`Lcd.next_mem_event_go, some 1), (`Lcd.next_mem_event, none)]
    -- `mem_event` reads the halt flag and the HBlank flags in the HDMA event only
    let flags := i.getId == `setH || i.getId == `setF
    if !flags then setNatList i #[(`Lcd.flag_hdma_video, none)]
    let h := mkIdent `h
    elabCommand (← if flags then
      `(command| theorem $(root `Lcd.mem_event):ident (p : Core) (idx : Nat) (t : UInt64) ($b : $T) ($h : idx ≠ 5) :
          Lcd.mem_event ($set $b p) idx t = $set $b (Lcd.mem_event p idx t) := by
          unfold Lcd.mem_event
          split <;> first | exact absurd rfl $h | set_go $i)
      else if i.getId == `setE then
      `(command| theorem $(root `Lcd.mem_event):ident (p : Core) (idx : Nat) (t : UInt64) ($b : $T) :
          Lcd.mem_event ($set $b p) idx t = $set $b (Lcd.mem_event p idx t) := by
          unfold Lcd.mem_event
          split <;> set_go $i)
      else
      `(command| @[$attr:ident] theorem $(root `Lcd.mem_event):ident (p : Core) (idx : Nat) (t : UInt64) ($b : $T) :
          Lcd.mem_event ($set $b p) idx t = $set $b (Lcd.mem_event p idx t) := by
          unfold Lcd.mem_event
          split <;> set_go $i))
    if i.getId == `setE then return
    if i.getId == `setO then setNatList i #[(`Lcd.update_loop, some 0), (`Lcd.update, none)]
    setNatList i #[(`Ppu.flush_go, some 0), (`Ppu.flush, none), (`Ppu.refresh_ev_next_go, some 1),
      (`Ppu.refresh_ev_next, none)]
    if i.getId == `setO then setNatList i #[(`Ppu.dot_core, none)]

end Ratboy.Ppu
