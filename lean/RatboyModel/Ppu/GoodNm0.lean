/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodFields
/-! The mode-3 predictor does not write `next_m0_time`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Ratboy.Ppu

open Lean Meta Elab Command in
/-- `nm0_keep f`: `f` leaves `next_m0_time`, by unfolding and the lemmas before. -/
elab "nm0_keep " f:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload f
  let (binders, stmt) ← liftTermElabM do
    let info ← getConstInfo name
    forallTelescopeReducing info.type fun xs ret => do
      let mut binders : Array (TSyntax ``Lean.Parser.Term.bracketedBinder) := #[]
      let mut args : Array Term := #[]
      let mut core : Option Term := none
      let mut i := 0
      for x in xs do
        let d ← x.fvarId!.getDecl
        let nm := mkIdent (Name.mkSimple s!"a{i}")
        i := i + 1
        let ty ← PrettyPrinter.delab d.type
        binders := binders.push (← `(bracketedBinder| ($nm : $ty)))
        args := args.push nm
        if d.type.isConstOf ``Core && core.isNone then core := some nm
      let some c := core | throwError "nm0_keep: no state argument"
      let fid := mkIdent name
      let call ← `(@$fid $args*)
      let lhs ← if ret.isConstOf ``Core then `(($call).next_m0_time)
        else if ret.isAppOfArity ``Prod 2 && (ret.getArg! 0).isConstOf ``Core then `(($call).1.next_m0_time)
        else throwError "nm0_keep: unsupported result"
      return (binders, ← `($lhs = Core.next_m0_time $c))
  let thm := mkIdent (`_root_ ++ name.appendAfter "_nm0")
  let fid := mkIdent name
  elabCommand (← `(command| @[simp] theorem $thm $binders* : $stmt := by
    unfold $fid:ident
    all_goals (repeat' split)
    all_goals (first | (simp [apply_ite Prod.fst, apply_ite Core.next_m0_time]; done) | (simp [*, apply_ite Prod.fst, apply_ite Core.next_m0_time]; done) | rfl)))

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

@[simp] theorem Sprites.copy_scanned_loop_nm0 (n : Nat) (pos : UInt32) (p : Core) : (Sprites.copy_scanned_loop n pos p).next_m0_time = p.next_m0_time := by
  induction n generalizing pos p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.copy_scanned_loop
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.map_lines_nm0 (n i ly e : Nat) (p : Core) : (Sprites.map_lines n i ly e p).next_m0_time = p.next_m0_time := by
  induction n generalizing ly p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_lines
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.map_entries_nm0 (n i : Nat) (p : Core) : (Sprites.map_entries n i p).next_m0_time = p.next_m0_time := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.map_entries
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih, Sprites.map_lines_nm0]; done))

@[simp] theorem Sprites.sort_shift_loop_nm0 (ly : Nat) (ex : UInt8) (n b : Nat) (p : Core) : (Sprites.sort_shift ly ex n b p).1.next_m0_time = p.next_m0_time := by
  induction n generalizing b p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.sort_shift
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl))

@[simp] theorem Sprites.sort_loop_nm0 (ly m n a : Nat) (p : Core) : (Sprites.sort_loop ly m n a p).next_m0_time = p.next_m0_time := by
  induction n generalizing a p with
  | zero => rfl
  | succ n ih =>
    unfold Sprites.sort_loop
    dsimp only
    repeat' split
    all_goals (first | rfl | (simp only [ih]; done) | (simp only [ih]; (repeat' split); all_goals rfl) | (simp only [ih]; exact Sprites.sort_shift_loop_nm0 _ _ _ _ _))

nm0_keep Sprites.copy_scanned
nm0_keep Sprites.reader_update
nm0_keep Sprites.change
nm0_keep Sprites.oam_change_source
nm0_keep Sprites.enable_display
nm0_keep Sprites.sort_shift
nm0_keep Sprites.ensure_sorted
nm0_keep Predict.tile_sprites

theorem Predict.mutual_nm0 (n : Nat) :
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), (Predict.tile n p pos tx c).1.next_m0_time = p.next_m0_time) ∧
    (∀ (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32), (Predict.win n p pos tx c).1.next_m0_time = p.next_m0_time) ∧
    (∀ (p : Core) (w : UInt8) (tx : Int32), (Predict.next_line n p w tx).1.next_m0_time = p.next_m0_time) ∧
    (∀ (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32), (Predict.m3_start_f1 n p a b c d e f).1.next_m0_time = p.next_m0_time) ∧
    (∀ (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32), (Predict.m3_start_f0 n p a b c d e).1.next_m0_time = p.next_m0_time) ∧
    (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), (Predict.m2_ly0 n p a b c).1.next_m0_time = p.next_m0_time) ∧
    (∀ (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32), (Predict.m2_lynon0_f1 n p a b c d).1.next_m0_time = p.next_m0_time) ∧
    (∀ (p : Core) (a : UInt8) (b : Int32) (c : UInt32), (Predict.m2_lynon0_f0 n p a b c).1.next_m0_time = p.next_m0_time) := by
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> rfl
  | succ n ih =>
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := ih
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros
    · unfold Predict.tile
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_nm0, Sprites.ensure_sorted_nm0]; done))
    · unfold Predict.win
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_nm0, Sprites.ensure_sorted_nm0]; done))
    · unfold Predict.next_line
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_nm0, Sprites.ensure_sorted_nm0]; done))
    · unfold Predict.m3_start_f1
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_nm0, Sprites.ensure_sorted_nm0]; done))
    · unfold Predict.m3_start_f0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_nm0, Sprites.ensure_sorted_nm0]; done))
    · unfold Predict.m2_ly0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_nm0, Sprites.ensure_sorted_nm0]; done))
    · unfold Predict.m2_lynon0_f1
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_nm0, Sprites.ensure_sorted_nm0]; done))
    · unfold Predict.m2_lynon0_f0
      dsimp only
      repeat' split
      all_goals (first | rfl | (simp only [h1, h2, h3, h4, h5, h6, h7, h8, Predict.tile_sprites_nm0, Sprites.ensure_sorted_nm0]; done))

@[simp] theorem Predict.tile_nm0 (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : (Predict.tile n p pos tx c).1.next_m0_time = p.next_m0_time :=
  (Predict.mutual_nm0 n).1 p pos tx c

@[simp] theorem Predict.win_nm0 (n : Nat) (p : Core) (pos : Predict.Pos) (tx : Int32) (c : UInt32) : (Predict.win n p pos tx c).1.next_m0_time = p.next_m0_time :=
  (Predict.mutual_nm0 n).2.1 p pos tx c

@[simp] theorem Predict.next_line_nm0 (n : Nat) (p : Core) (w : UInt8) (tx : Int32) : (Predict.next_line n p w tx).1.next_m0_time = p.next_m0_time :=
  (Predict.mutual_nm0 n).2.2.1 p w tx

@[simp] theorem Predict.m3_start_f1_nm0 (n : Nat) (p : Core) (a : UInt32) (b : UInt8) (c : Bool) (d : UInt8) (e : Int32) (f : UInt32) : (Predict.m3_start_f1 n p a b c d e f).1.next_m0_time = p.next_m0_time :=
  (Predict.mutual_nm0 n).2.2.2.1 p a b c d e f

@[simp] theorem Predict.m3_start_f0_nm0 (n : Nat) (p : Core) (a : UInt8) (b : Bool) (c : UInt8) (d : Int32) (e : UInt32) : (Predict.m3_start_f0 n p a b c d e).1.next_m0_time = p.next_m0_time :=
  (Predict.mutual_nm0 n).2.2.2.2.1 p a b c d e

@[simp] theorem Predict.m2_ly0_nm0 (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : (Predict.m2_ly0 n p a b c).1.next_m0_time = p.next_m0_time :=
  (Predict.mutual_nm0 n).2.2.2.2.2.1 p a b c

@[simp] theorem Predict.m2_lynon0_f1_nm0 (n : Nat) (p : Core) (a : Bool) (b : UInt8) (c : Int32) (d : UInt32) : (Predict.m2_lynon0_f1 n p a b c d).1.next_m0_time = p.next_m0_time :=
  (Predict.mutual_nm0 n).2.2.2.2.2.2.1 p a b c d

@[simp] theorem Predict.m2_lynon0_f0_nm0 (n : Nat) (p : Core) (a : UInt8) (b : Int32) (c : UInt32) : (Predict.m2_lynon0_f0 n p a b c).1.next_m0_time = p.next_m0_time :=
  (Predict.mutual_nm0 n).2.2.2.2.2.2.2 p a b c

nm0_keep Predict.tile_cur
nm0_keep Predict.win_cur
nm0_keep Predict.load
nm0_keep Predict.from_state
nm0_keep Predict.predicted_next_xpos_time

end Ratboy.Ppu
