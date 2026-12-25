/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.Frame
import RatboyModel.Ppu.Port
/-! # The machine never reads its picture

The concrete display unit `Ppu.Unit` is the PPU's timing core (`Ppu.Core`), the render switch
(`render`), the pixel pipeline (`fifo`) and the picture (`video`). `PicRel u v`: the two units
have the same timing core, so they differ at most in the render switch, the pipeline and the
picture. `SamePic g h`: the machines are equal except for those three parts of their display
units (`forget g = forget h`, `forget` keeps of the display unit only its timing core).

Every operation the console calls on the display unit maps `PicRel` units to `PicRel` units, with
equal results (`Ppu` section). Every function of the M-cycle then maps `SamePic` machines to
`SamePic` machines with equal outputs: the walk of `Machine/Blind.lean`'s `blind`, with `SamePic`
on machines and `PicRel` on display units (the tactic `samepic`, local to this file). So
`Machine.run` from the headless console (`set_render false` after power-on) is `Machine.run` from
`Machine.power_on` (which draws) except for the picture, and the outputs are equal
(`headless_run_same`). -/

namespace Ratboy.Machine.RenderFree

open Ratboy.Gb Ratboy.Ppu

/-- Two display units with the same timing core: they differ at most in the render switch, the
pixel pipeline and the picture. -/
def PicRel (u v : Ppu.Unit) : Prop := u.ppu.toCore = v.ppu.toCore

/-- The machine without the render-only parts of its display unit. -/
def forget {A : Type} (g : Gb Ppu.Unit A) : Gb Ppu.Core A := { g with ppu := g.ppu.ppu.toCore }

/-- Equal except for the render switch, the pixel pipeline and the picture. -/
def SamePic {A : Type} (g h : Gb Ppu.Unit A) : Prop := forget g = forget h

theorem PicRel.refl (u : Ppu.Unit) : PicRel u u := rfl
theorem SamePic.refl {A : Type} (g : Gb Ppu.Unit A) : SamePic g g := rfl
theorem SamePic.symm {A : Type} {g h : Gb Ppu.Unit A} (e : SamePic g h) : SamePic h g := Eq.symm e
theorem SamePic.trans {A : Type} {g h k : Gb Ppu.Unit A} (a : SamePic g h) (b : SamePic h k) :
    SamePic g k := Eq.trans a b

theorem pic_elim {u v : Ppu.Unit} (h : PicRel u v) :
    ∃ c r f w r' f' w', u = ⟨⟨c, r, f⟩, w⟩ ∧ v = ⟨⟨c, r', f'⟩, w'⟩ := by
  obtain ⟨⟨c, r, f⟩, w⟩ := u
  obtain ⟨⟨c', r', f'⟩, w'⟩ := v
  have e : c = c' := h
  subst e
  exact ⟨c, r, f, w, r', f', w', rfl, rfl⟩

/-! ## The display unit: the timing core never reads the render switch, the pipeline or the
picture -/

section Ppu

theorem flush_go_fst (n i : Nat) (p : Core) (w w' : Video) :
    (Ppu.flush_go n i p w).1 = (Ppu.flush_go n i p w').1 := by
  induction n generalizing i p w w' with
  | zero => rfl
  | succ n ih =>
    unfold Ppu.flush_go
    split
    · exact ih _ _ _ _
    · rfl

theorem flush_fst (p : Core) (w w' : Video) : (Ppu.flush p w).1 = (Ppu.flush p w').1 := by
  unfold Ppu.flush
  dsimp only
  rw [flush_go_fst 256 0 p w w']

theorem ite_fst {α β : Type} {c : Prop} [inst : Decidable c] (a b : α) (w w' : β) :
    (if c then (a, w) else (b, w)).1 = (if c then (a, w') else (b, w')).1 := by
  cases inst <;> rfl

theorem dot_core_fst (p : Core) (w w' : Video) : (Ppu.dot_core p w).1 = (Ppu.dot_core p w').1 := by
  unfold Ppu.dot_core
  dsimp only
  split
  · exact ite_fst _ _ _ _
  · exact flush_fst _ _ _

theorem dot_toCore (p : Ppu) (w : Video) : (Ppu.dot p w).1.toCore = (Ppu.dot_core p.toCore w).1 := by
  unfold Ppu.dot
  dsimp only
  split <;> rfl

theorem set_render_toCore (p : Ppu) (on : Bool) : (Ppu.set_render p on).toCore = p.toCore := by
  unfold Ppu.set_render
  dsimp only
  split <;> rfl

theorem write_toCore (p : Ppu) (a : UInt16) (x : UInt8) :
    (Ppu.write p a x).toCore = Ppu.refresh_ev_next (Lcd.cpu_write p.toCore a x) := by
  unfold Ppu.write
  dsimp only
  split <;> rfl

theorem dots_toCore (n : Nat) (p q : Ppu) (w w' : Video) (h : p.toCore = q.toCore) :
    (Unit.dots n p w).toCore = (Unit.dots n q w').toCore := by
  induction n generalizing p q w w' with
  | zero => exact h
  | succ n ih =>
    unfold Unit.dots
    apply ih
    rw [dot_toCore, dot_toCore, h, dot_core_fst q.toCore w w']

theorem irq_take_toCore (p q : Ppu) (h : p.toCore = q.toCore) :
    (Ppu.take_hdma_request (Ppu.irq_lines p).1).1.toCore =
      (Ppu.take_hdma_request (Ppu.irq_lines q).1).1.toCore := by
  obtain ⟨c, r, f⟩ := p
  obtain ⟨c', r', f'⟩ := q
  have e : c = c' := h
  subst e
  rfl

theorem load_extra_go_toCore (b : ByteArray) (n i : Nat) (p q : Ppu) (h : p.toCore = q.toCore) :
    (Ppu.load_extra_oam_go b n i p).toCore = (Ppu.load_extra_oam_go b n i q).toCore := by
  induction n generalizing i p q with
  | zero => exact h
  | succ n ih =>
    obtain ⟨c, r, f⟩ := p
    obtain ⟨c', r', f'⟩ := q
    have e : c = c' := h
    subst e
    unfold Ppu.load_extra_oam_go
    split
    · exact ih _ _ _ rfl
    · rfl

theorem load_palettes_go_toCore (bg obj : ByteArray) (n i : Nat) (p q : Ppu)
    (h : p.toCore = q.toCore) :
    (Ppu.load_palettes_go bg obj n i p).toCore = (Ppu.load_palettes_go bg obj n i q).toCore := by
  induction n generalizing i p q with
  | zero => exact h
  | succ n ih =>
    obtain ⟨c, r, f⟩ := p
    obtain ⟨c', r', f'⟩ := q
    have e : c = c' := h
    subst e
    unfold Ppu.load_palettes_go
    dsimp only
    apply ih
    split
    · split <;> rfl
    · split <;> rfl

open Ratboy.Machine

variable {u v : Ppu.Unit}

theorem read_pic (h : PicRel u v) (a : UInt16) :
    PicRel (PpuPort.read u a).1 (PpuPort.read v a).1 ∧ (PpuPort.read u a).2 = (PpuPort.read v a).2 := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  exact ⟨rfl, rfl⟩

theorem peek_pic (h : PicRel u v) (a : UInt16) : PpuPort.peek u a = PpuPort.peek v a := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem write_pic (h : PicRel u v) (a : UInt16) (x : UInt8) :
    PicRel (PpuPort.write u a x) (PpuPort.write v a x) := by
  show (Ppu.write u.ppu a x).toCore = (Ppu.write v.ppu a x).toCore
  rw [write_toCore, write_toCore, h]

theorem oam_read_blocked_pic (h : PicRel u v) :
    PicRel (PpuPort.oam_read_blocked u).1 (PpuPort.oam_read_blocked v).1 ∧
      (PpuPort.oam_read_blocked u).2 = (PpuPort.oam_read_blocked v).2 := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  exact ⟨rfl, rfl⟩

theorem oam_write_blocked_pic (h : PicRel u v) :
    PicRel (PpuPort.oam_write_blocked u).1 (PpuPort.oam_write_blocked v).1 ∧
      (PpuPort.oam_write_blocked u).2 = (PpuPort.oam_write_blocked v).2 := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  exact ⟨rfl, rfl⟩

theorem vram_pic (h : PicRel u v) : PpuPort.vram u = PpuPort.vram v := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem set_vram_pic (h : PicRel u v) (b : ByteArray) :
    PicRel (PpuPort.set_vram u b) (PpuPort.set_vram v b) := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem oam_pic (h : PicRel u v) : PpuPort.oam u = PpuPort.oam v := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem set_oam_pic (h : PicRel u v) (b : ByteArray) :
    PicRel (PpuPort.set_oam u b) (PpuPort.set_oam v b) := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem load_extra_oam_pic (h : PicRel u v) (b : ByteArray) :
    PicRel (PpuPort.load_extra_oam u b) (PpuPort.load_extra_oam v b) :=
  load_extra_go_toCore b 96 0 u.ppu v.ppu h

theorem load_palettes_pic (h : PicRel u v) (bg obj : ByteArray) :
    PicRel (PpuPort.load_palettes u bg obj) (PpuPort.load_palettes v bg obj) := by
  show Palette.refresh_palettes (Ppu.load_palettes_go bg obj 64 0 u.ppu).toCore =
    Palette.refresh_palettes (Ppu.load_palettes_go bg obj 64 0 v.ppu).toCore
  rw [load_palettes_go_toCore bg obj 64 0 u.ppu v.ppu h]

theorem set_compat_pic (h : PicRel u v) (on : Bool) :
    PicRel (PpuPort.set_compat u on) (PpuPort.set_compat v on) := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  show (Ppu.set_compat ⟨c, r, f⟩ on).toCore = (Ppu.set_compat ⟨c, r', f'⟩ on).toCore
  unfold Ppu.set_compat
  split <;> rfl

theorem boot_lcd_pic (h : PicRel u v) (n : Nat) :
    PicRel (PpuPort.boot_lcd u n) (PpuPort.boot_lcd v n) := by
  show (Ppu.set_render _ true).toCore = (Ppu.set_render _ true).toCore
  rw [set_render_toCore, set_render_toCore]
  apply irq_take_toCore
  apply dots_toCore
  rw [write_toCore, write_toCore, set_render_toCore, set_render_toCore, h]

theorem sync_ahead_pic (h : PicRel u v) (n : UInt8) :
    PicRel (PpuPort.sync_ahead u n) (PpuPort.sync_ahead v n) := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  exact flush_fst _ w w'

theorem carry_output_pic (h : PicRel u v) (o o' : Ppu.Unit) :
    PicRel (PpuPort.carry_output u o) (PpuPort.carry_output v o') := h

theorem take_hdma_request_pic (h : PicRel u v) :
    PicRel (DmaPpu.take_hdma_request u).1 (DmaPpu.take_hdma_request v).1 ∧
      (DmaPpu.take_hdma_request u).2 = (DmaPpu.take_hdma_request v).2 := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  exact ⟨rfl, rfl⟩

theorem enable_hdma_pic (h : PicRel u v) : PicRel (DmaPpu.enable_hdma u) (DmaPpu.enable_hdma v) := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem disable_hdma_pic (h : PicRel u v) : PicRel (DmaPpu.disable_hdma u) (DmaPpu.disable_hdma v) := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem hdma_enabled_pic (h : PicRel u v) : DmaPpu.hdma_enabled u = DmaPpu.hdma_enabled v := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem hdma_period_pic (h : PicRel u v) :
    PicRel (DmaPpu.hdma_period u).1 (DmaPpu.hdma_period v).1 ∧
      (DmaPpu.hdma_period u).2 = (DmaPpu.hdma_period v).2 := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  exact ⟨rfl, rfl⟩

theorem lcd_on_pic (h : PicRel u v) : DmaPpu.lcd_on u = DmaPpu.lcd_on v := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem set_oam_dma_pic (h : PicRel u v) (on : Bool) :
    PicRel (DmaPpu.set_oam_dma u on) (DmaPpu.set_oam_dma v on) := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem dma_write_pic (h : PicRel u v) (i x : UInt8) :
    PicRel (DmaPpu.dma_write u i x) (DmaPpu.dma_write v i x) := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  show (Ppu.dma_write ⟨c, r, f⟩ i x).toCore = (Ppu.dma_write ⟨c, r', f'⟩ i x).toCore
  unfold Ppu.dma_write
  split <;> rfl

theorem vram_bank_pic (h : PicRel u v) : DmaPpu.vram_bank u = DmaPpu.vram_bank v := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem set_hdma_in_progress_pic (h : PicRel u v) (on : Bool) :
    PicRel (DmaPpu.set_hdma_in_progress u on) (DmaPpu.set_hdma_in_progress v on) := h

theorem set_halted_pic (h : PicRel u v) (on : Bool) :
    PicRel (DmaPpu.set_halted u on) (DmaPpu.set_halted v on) := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem set_stopped_pic (h : PicRel u v) (on : Bool) :
    PicRel (DmaPpu.set_stopped u on) (DmaPpu.set_stopped v on) := h

theorem set_double_speed_pic (h : PicRel u v) (on : Bool) :
    PicRel (DmaPpu.set_double_speed u on) (DmaPpu.set_double_speed v on) := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  show (Ppu.set_double_speed ⟨c, r, f⟩ on).toCore = (Ppu.set_double_speed ⟨c, r', f'⟩ on).toCore
  unfold Ppu.set_double_speed
  split <;> rfl

theorem oam_bug_pic (h : PicRel u v) (a : UInt16) (k : UInt8) :
    PicRel (DmaPpu.oam_bug u a k) (DmaPpu.oam_bug v a k) := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem dot_pic (h : PicRel u v) : PicRel (DmaPpu.dot u) (DmaPpu.dot v) := by
  show (Ppu.dot u.ppu u.video).1.toCore = (Ppu.dot v.ppu v.video).1.toCore
  rw [dot_toCore, dot_toCore, h, dot_core_fst v.ppu.toCore u.video v.video]

theorem vblank_started_pic (h : PicRel u v) : DmaPpu.vblank_started u = DmaPpu.vblank_started v := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem paint_pic (h : PicRel u v) (x : UInt16) : PicRel (DmaPpu.paint u x) (DmaPpu.paint v x) := h

theorem cc_pic (h : PicRel u v) : DmaPpu.cc u = DmaPpu.cc v := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem irq_cc_pic (h : PicRel u v) : DmaPpu.irq_cc u = DmaPpu.irq_cc v := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem irq_lines_pic (h : PicRel u v) :
    PicRel (DmaPpu.irq_lines u).1 (DmaPpu.irq_lines v).1 ∧
      (DmaPpu.irq_lines u).2 = (DmaPpu.irq_lines v).2 := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  exact ⟨rfl, rfl⟩

theorem bg_pal_pic (h : PicRel u v) : MachinePpu.bg_pal u = MachinePpu.bg_pal v := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

theorem obj_pal_pic (h : PicRel u v) : MachinePpu.obj_pal u = MachinePpu.obj_pal v := by
  obtain ⟨c, r, f, w, r', f', w', rfl, rfl⟩ := pic_elim h
  rfl

end Ppu

/-! ## The tactic `samepic`

The walk of `blind` (`Machine/Blind.lean`, whose helpers `norm`, `deltaApp?`, `projOf?` it
reuses), with two related types: machines (`SamePic`) and display units (`PicRel`), and pairs of
them with anything (componentwise, `=` on the rest). A record `Gb.mk …` is related field by field,
its display unit by `PicRel`; the display unit `x.ppu` of related machines is related; an
operation on display units is related by its lemma above; any other application whose differing
arguments hold no machine or display unit is equal by congruence. A use of the display unit's
render switch, pipeline or picture anywhere but in its lemmas makes the walk fail. -/

theorem SamePic.of_eq {A : Type} {g h : Gb Ppu.Unit A} (e : g = h) : SamePic g h := e ▸ rfl

namespace PicTac

open Lean Meta Elab Tactic
open Ratboy.Machine.BlindTac (norm deltaApp? projOf? instantiateForall' mkFunExtN)

structure St where
  cache : Std.HashMap (Expr × Expr) Expr := {}

abbrev M := ReaderT (Array Name) (StateRefT St MetaM)

def isGb (T : Expr) : MetaM Bool := do
  return (← whnfR T).isAppOfArity ``Ratboy.Gb.Gb 2

partial def hasRel (T : Expr) : MetaM Bool := do
  let T ← whnfR T
  if T.isAppOfArity ``Ratboy.Gb.Gb 2 || T.isConstOf ``Ratboy.Ppu.Unit then return true
  if T.isAppOfArity ``Prod 2 then
    return (← hasRel T.appFn!.appArg!) || (← hasRel T.appArg!)
  return false

/-- `SamePic L R` / `PicRel L R`: the two sides. -/
def relArgs? (e : Expr) : Option (Expr × Expr) :=
  if e.isAppOfArity ``SamePic 3 then some (e.getArg! 1, e.getArg! 2)
  else if e.isAppOfArity ``PicRel 2 then some (e.getArg! 0, e.getArg! 1)
  else none

partial def relOf (T L R : Expr) : MetaM Expr := do
  let T' ← whnfR T
  if T'.isAppOfArity ``Ratboy.Gb.Gb 2 then return ← mkAppM ``SamePic #[L, R]
  if T'.isConstOf ``Ratboy.Ppu.Unit then return ← mkAppM ``PicRel #[L, R]
  if T'.isAppOfArity ``Prod 2 && (← hasRel T') then
    let a ← relOf T'.appFn!.appArg! (← mkAppM ``Prod.fst #[L]) (← mkAppM ``Prod.fst #[R])
    let b ← relOf T'.appArg! (← mkAppM ``Prod.snd #[L]) (← mkAppM ``Prod.snd #[R])
    return mkAnd a b
  mkEq L R

def relFn (T : Expr) : MetaM Expr := do
  withLocalDeclD `a T fun a => withLocalDeclD `b T fun b => do
    mkLambdaFVars #[a, b] (← relOf T a b)

partial def reflOf (T L : Expr) : MetaM Expr := do
  let T' ← whnfR T
  if T'.isAppOfArity ``Ratboy.Gb.Gb 2 then return ← mkAppM ``SamePic.refl #[L]
  if T'.isConstOf ``Ratboy.Ppu.Unit then return ← mkAppM ``PicRel.refl #[L]
  if T'.isAppOfArity ``Prod 2 && (← hasRel T') then
    let a ← reflOf T'.appFn!.appArg! (← mkAppM ``Prod.fst #[L])
    let b ← reflOf T'.appArg! (← mkAppM ``Prod.snd #[L])
    return ← mkAppM ``And.intro #[a, b]
  mkEqRefl L

def fieldIdx (n : Name) : MetaM Nat := do
  let fields := getStructureFields (← getEnv) ``Ratboy.Gb.Gb
  match fields.findIdx? (· == n) with
  | some i => return i
  | none => throwError "Gb has no field {n}"

/-- `Gb Ppu.Core A` for a machine type `Gb Ppu.Unit A`. -/
def coreGb (xt : Expr) : MetaM Expr := do
  let xt ← whnfR xt
  return mkAppN (mkConst ``Ratboy.Gb.Gb) #[mkConst ``Ratboy.Ppu.Core, xt.appArg!]

/-- `u.ppu.toCore`. -/
def coreOf (u : Expr) : MetaM Expr := do
  mkAppM ``Ratboy.Ppu.Ppu.toCore #[← mkAppM ``Ratboy.Ppu.Unit.ppu #[u]]

def fail (msg : MessageData) : M α := throwError msg

mutual

partial def prove (L R : Expr) : M Expr := do
  if L == R then return ← reflOf (← inferType L) L
  if let some p := (← get).cache.get? (L, R) then return p
  let p ← proveCore L R
  modify fun s => { s with cache := s.cache.insert (L, R) p }
  return p

partial def proveCore (L R : Expr) : M Expr := do
  let T ← inferType L
  unless ← hasRel T do return ← proveEq L R
  if let some p ← tryLemmas L R then return p
  if let some p ← tryAlign L R then return p
  if let some p ← tryEqApp T L R then return p
  if let some p ← tryProj T L R then return p
  let L' ← norm L
  let R' ← norm R
  if L' != L || R' != R then
    let p ← prove L' R'
    return ← mkExpectedTypeHint p (← relOf T L R)
  if let some p ← tryStruct T L R then return p
  if let (.const n _, .const m _) := (L.getAppFn, R.getAppFn) then
    if n == m && (← getProjectionFnInfo? n).isNone then
      if let some L2 ← deltaApp? L then
        if let some R2 ← deltaApp? R then
          let p ← prove L2 R2
          return ← mkExpectedTypeHint p (← relOf T L R)
  fail m!"samepic: cannot relate (head {L.getAppFn}, {L.getAppNumArgs} args){indentExpr L}\nwith{indentExpr R}"

/-- The same function applied to arguments that hold no machine or display unit, equal: the
results are equal, so related. -/
partial def tryEqApp (T L R : Expr) : M (Option Expr) := do
  unless L.isApp && R.isApp && L.getAppNumArgs == R.getAppNumArgs && L.getAppFn == R.getAppFn do
    return none
  unless L.getAppFn.isConst do return none
  let la := L.getAppArgs
  let ra := R.getAppArgs
  for i in [0:la.size] do
    if la[i]! != ra[i]! then
      if ← hasRel (← inferType la[i]!) then return none
  let st ← get
  let ms ← liftMetaM saveState
  try
    let some e ← tryCongr L R | return none
    let motive ← withLocalDeclD `z T fun z => do mkLambdaFVars #[z] (← relOf T L z)
    return some (← mkEqNDRec motive (← reflOf T L) e)
  catch _ =>
    set st
    liftMetaM ms.restore
    return none

/-- An operation on display units (a class method) whose other arguments differ but are equal:
relate `L` with the right side on the left side's other arguments, then rewrite. -/
partial def tryAlign (L R : Expr) : M (Option Expr) := do
  unless L.isApp && R.isApp && L.getAppNumArgs == R.getAppNumArgs && L.getAppFn == R.getAppFn do
    return none
  let .const n _ := L.getAppFn | return none
  if (← getProjectionFnInfo? n).isNone then return none
  let la := L.getAppArgs
  let ra := R.getAppArgs
  let mut changed := false
  let mut relArg := false
  let mut args := #[]
  for i in [0:la.size] do
    let r ← hasRel (← inferType la[i]!)
    if r then relArg := true
    if la[i]! != ra[i]! && !r then
      changed := true
      args := args.push la[i]!
    else
      args := args.push ra[i]!
  unless changed && relArg do return none
  let R' := mkAppN L.getAppFn args
  let st ← get
  let ms ← liftMetaM saveState
  let e? ← try tryCongr R' R catch _ => pure none
  let some e := e? | do set st; liftMetaM ms.restore; return none
  let T ← inferType L
  let p ← prove L R'
  let motive ← withLocalDeclD `z T fun z => do mkLambdaFVars #[z] (← relOf T L z)
  return some (← mkEqNDRec motive p e)

partial def tryLemmas (L R : Expr) : M (Option Expr) := do
  let T ← inferType L
  let goal ← relOf T L R
  let headOf (e : Expr) : Name :=
    let e := match relArgs? e with
      | some (l, _) => l
      | none =>
        if e.isAppOfArity ``And 2 then
          (let a := e.getArg! 0
           match relArgs? a with
           | some (l, _) => l
           | none => if a.isAppOfArity ``Eq 3 then a.getArg! 1 else a)
        else if e.isAppOfArity ``Eq 3 then e.getArg! 1 else e
    let e := if e.isAppOfArity ``Prod.fst 3 then e.appArg! else e
    e.getAppFn.constName?.getD .anonymous
  let hg := headOf goal
  if hg == .anonymous then return none
  for n in (← read) do
    let saved ← liftMetaM saveState
    let c ← mkConstWithFreshMVarLevels n
    let (mvars, _, concl) ← forallMetaTelescopeReducing (← inferType c)
    if headOf concl != hg then
      liftMetaM saved.restore
      continue
    if ← withReducible (isDefEq concl goal) then
      let mut ok := true
      for mv in mvars do
        let mid := mv.mvarId!
        unless ← mid.isAssigned do
          let ty ← instantiateMVars (← mid.getType)
          if let some (a, b) := relArgs? ty then
            mid.assign (← prove a b)
          else if ty.isAppOfArity ``Eq 3 then
            mid.assign (← proveEq (ty.getArg! 1) (ty.getArg! 2))
          else if (← isClass? ty).isSome then
            mid.assign (← synthInstance ty)
          else
            ok := false
      if ok then
        return some (← instantiateMVars (mkAppN c mvars))
    liftMetaM saved.restore
  return none

partial def tryStruct (T L R : Expr) : M (Option Expr) := do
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
  if L.isAppOfArity ``Prod.mk 4 && R.isAppOfArity ``Prod.mk 4 then
    let a ← prove (L.getArg! 2) (R.getArg! 2)
    let b ← prove (L.getArg! 3) (R.getArg! 3)
    let p ← mkAppM ``And.intro #[a, b]
    return some (← mkExpectedTypeHint p (← relOf T L R))
  if let some p ← tryProj T L R then return some p
  if ← isGb T then
    let nf := (getStructureFields (← getEnv) ``Ratboy.Gb.Gb).size
    let isMk (e : Expr) := e.isAppOfArity ``Ratboy.Gb.Gb.mk (2 + nf)
    if isMk L || isMk R then
      let L ← if isMk L then pure L else etaGb L
      let R ← if isMk R then pure R else etaGb R
      return some (← proveMk T L R)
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
      let mty ← whnf (← inferType la[3]!)
      let hm ← forallBoundedTelescope mty extra.size fun es _ => do
        let p ← prove (mkAppN la[3]! es).headBeta (mkAppN ra[3]! es).headBeta
        mkLambdaFVars es p
      let p := mkAppN (mkConst ``Eq.rec (levelZero :: lvls.tail!)) #[α, a, motive, hm, la[4]!, la[5]!]
      let p := mkAppN p extra
      return some (← mkExpectedTypeHint p (← relOf T L R))
  if let some p ← tryCases T L R then return some p
  return none

/-- A component of related pairs; the display unit of related machines. Tried before `norm`,
which would unfold an operation on display units in `(op u).1`. -/
partial def tryProj (T L R : Expr) : M (Option Expr) := do
  if let some (s, i, x) ← projOf? L then
    if let some (s', i', y) ← projOf? R then
      if s == ``Prod && s' == ``Prod && i == i' then
        let pq ← prove x y
        let p ← mkAppM (if i == 0 then ``And.left else ``And.right) #[pq]
        return some (← mkExpectedTypeHint p (← relOf T L R))
      if s == ``Ratboy.Gb.Gb && s' == ``Ratboy.Gb.Gb && i == i' && i == (← fieldIdx `ppu) then
        let h ← prove x y
        let ct ← coreGb (← inferType x)
        let f ← withLocalDeclD `z ct fun z => do mkLambdaFVars #[z] (.proj ``Ratboy.Gb.Gb i z)
        let p ← mkCongrArg f h
        return some (← mkExpectedTypeHint p (← relOf T L R))
  return none

partial def etaGb (e : Expr) : M Expr := do
  let T ← whnfR (← inferType e)
  let fields := getStructureFields (← getEnv) ``Ratboy.Gb.Gb
  let ctor := mkConst ``Ratboy.Gb.Gb.mk T.getAppFn.constLevels!
  let mut args := T.getAppArgs
  for i in [0:fields.size] do
    args := args.push (.proj ``Ratboy.Gb.Gb i e)
  return mkAppN ctor args

/-- Two records: `forget` of each is the record with the display unit's timing core. -/
partial def proveMk (T L R : Expr) : M Expr := do
  let pi ← fieldIdx `ppu
  let la := L.getAppArgs
  let ra := R.getAppArgs
  let fn := L.getAppFn
  let mut lhs := mkAppN fn #[mkConst ``Ratboy.Ppu.Core, la[1]!]
  let mut p ← mkEqRefl lhs
  for i in [2:la.size] do
    let k := i - 2
    if k == pi then
      let cl ← coreOf la[i]!
      if la[i]! == ra[i]! then
        p ← mkCongrFun p cl
      else
        let cr ← coreOf ra[i]!
        let h ← prove la[i]! ra[i]!
        let h ← mkExpectedTypeHint h (← mkEq cl cr)
        p ← mkCongr p h
      lhs := mkApp lhs cl
    else if la[i]! == ra[i]! then
      p ← mkCongrFun p la[i]!
      lhs := mkApp lhs la[i]!
    else
      let h ← proveEq la[i]! ra[i]!
      p ← mkCongr p h
      lhs := mkApp lhs la[i]!
  mkExpectedTypeHint p (← relOf T L R)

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
  let h ← proveEq majL majR
  let motive2 ← withLocalDeclD `t motiveTy fun t => do
    let r := mkAppN R.getAppFn ((ra.extract 0 (np+1)).push t ++ ra.extract (np+2) ra.size)
    mkLambdaFVars #[t] (← relOf T L r)
  return some (← mkEqNDRec motive2 base h)

partial def proveEq (L R : Expr) : M Expr := do
  if L == R then return ← mkEqRefl L
  if let some p := (← get).cache.get? (L, R) then return p
  let p ← proveEqCore L R
  modify fun s => { s with cache := s.cache.insert (L, R) p }
  return p

partial def proveEqCore (L R : Expr) : M Expr := do
  if ← hasRel (← inferType L) then
    fail m!"samepic: internal: equality asked of machines or display units{indentExpr L}"
  -- an operation on display units with a lemma
  if L.isApp then
    let mut relArg := false
    for a in L.getAppArgs do
      if ← hasRel (← inferType a) then relArg := true
    if relArg then
      if let some p ← tryLemmas L R then return p
      if let some p ← tryAlign L R then return p
  if let some (s, i, x) ← projOf? L then
    if let some (s', i', y) ← projOf? R then
      if s == s' && i == i' then
        let xt ← inferType x
        if ← hasRel xt then
          if s == ``Ratboy.Gb.Gb then
            let h ← prove x y
            let ct ← coreGb xt
            let f ← withLocalDeclD `z ct fun z => do mkLambdaFVars #[z] (.proj ``Ratboy.Gb.Gb i z)
            let p ← mkCongrArg f h
            return ← mkExpectedTypeHint p (← mkEq L R)
          if s == ``Prod then
            let h ← prove x y
            let p ← mkAppM (if i == 0 then ``And.left else ``And.right) #[h]
            return ← mkExpectedTypeHint p (← mkEq L R)
          if s == ``Ratboy.Ppu.Unit then
            fail m!"samepic: the display unit is read outside its operations:{indentExpr L}"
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
  if ← isProof L then
    return ← mkExpectedTypeHint (← mkEqRefl L) (← mkEq L R)
  if let some p ← tryCasesEq L R then return p
  if L.isLambda && R.isLambda then
    return ← lambdaTelescope L fun xs bl => do
      let br ← instantiateForall' R xs
      let h ← proveEq bl br
      mkFunExtN xs h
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
  fail m!"samepic: cannot show{indentExpr L}\nequals{indentExpr R}"

partial def tryCongr (L R : Expr) : M (Option Expr) := do
  let la := L.getAppArgs
  let ra := R.getAppArgs
  let fn := L.getAppFn
  for i in [0:la.size] do
    if la[i]! != ra[i]! then
      if ← hasRel (← inferType la[i]!) then return none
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
  let mut p ← mkEqRefl (mkAppN L.getAppFn (la.extract 0 (np+2)))
  for j in [np+2:la.size] do
    if la[j]! == ra[j]! then
      p ← mkCongrFun p la[j]!
    else
      let h ← proveEq la[j]! ra[j]!
      p ← mkCongr p h
  return some p

end

end PicTac

/-- The display unit's operations: every `samepic` walk uses them. -/
def ppuLemmas : Array Lean.Name :=
  #[``read_pic, ``peek_pic, ``write_pic, ``oam_read_blocked_pic, ``oam_write_blocked_pic, ``vram_pic,
    ``set_vram_pic, ``oam_pic, ``set_oam_pic, ``load_extra_oam_pic, ``load_palettes_pic,
    ``set_compat_pic, ``boot_lcd_pic, ``sync_ahead_pic, ``carry_output_pic, ``take_hdma_request_pic,
    ``enable_hdma_pic, ``disable_hdma_pic, ``hdma_enabled_pic, ``hdma_period_pic, ``lcd_on_pic,
    ``set_oam_dma_pic, ``dma_write_pic, ``vram_bank_pic, ``set_hdma_in_progress_pic,
    ``set_halted_pic, ``set_stopped_pic, ``set_double_speed_pic, ``oam_bug_pic, ``dot_pic,
    ``vblank_started_pic, ``paint_pic, ``cc_pic, ``irq_cc_pic, ``irq_lines_pic, ``bg_pal_pic,
    ``obj_pal_pic]

open Lean Elab Tactic Meta in
/-- `samepic [l₁, …]` proves a goal `SamePic L R`, `PicRel L R`, `L = R`, or a pair relation, with
the lemmas `lᵢ` for callees; the hypotheses `SamePic x y` / `PicRel x y` in context relate the
inputs. Local to this file. -/
local elab "samepic" "[" ls:ident,* "]" : tactic => withMainContext do
  let goal ← getMainGoal
  let lemmas ← ls.getElems.mapM fun i => realizeGlobalConstNoOverloadWithInfo i
  let lemmas := lemmas ++ ppuLemmas
  let mut cache : Std.HashMap (Expr × Expr) Expr := {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if let some (a, b) := PicTac.relArgs? ty then
      cache := cache.insert (a, b) d.toExpr
  let ty ← whnfR (← instantiateMVars (← goal.getType))
  let (L, R) ← match PicTac.relArgs? ty with
    | some lr => pure lr
    | none =>
      if ty.isAppOfArity ``And 2 then
        let a ← whnfR (ty.getArg! 0)
        let (l, r) := match PicTac.relArgs? a with
          | some lr => lr
          | none => (a.getArg! 1, a.getArg! 2)
        unless l.isAppOfArity ``Prod.fst 3 && r.isAppOfArity ``Prod.fst 3 do
          throwError "samepic: goal is not a pair relation"
        pure (l.appArg!, r.appArg!)
      else if ty.isAppOfArity ``Eq 3 then pure (ty.getArg! 1, ty.getArg! 2)
      else throwError "samepic: goal is not `SamePic _ _`, `PicRel _ _`, `_ = _` or a pair relation"
  let (p, _) ← ((PicTac.prove L R).run lemmas).run { cache := cache }
  let p ← instantiateMVars p
  goal.assign (← mkExpectedTypeHint p (← goal.getType))

/-! ## The machine: every function of the M-cycle -/

section Machine

open Ratboy.Machine

variable {A : Type} [MachineApu A]
set_option linter.unusedSectionVars false

theorem take_ppu_irqs_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (Clock.take_ppu_irqs x) (Clock.take_ppu_irqs y) := by
  samepic []

theorem dot_same (x y : Gb Ppu.Unit A) (h : SamePic x y) : SamePic (Clock.dot x) (Clock.dot y) := by
  samepic [take_ppu_irqs_same]

theorem tick_same (x y : Gb Ppu.Unit A) (h : SamePic x y) : SamePic (Clock.tick x) (Clock.tick y) := by
  samepic [dot_same]

theorem ticks_n_same (n n' : Nat) (x y : Gb Ppu.Unit A) (hn : n = n') (h : SamePic x y) :
    SamePic (Clock.ticks_n n x) (Clock.ticks_n n' y) := by
  subst hn
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih _ _ (tick_same x y h)

theorem counter_t_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (Clock.counter_t x) (Clock.counter_t y) := by samepic []

theorem t_cycle_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (Clock.t_cycle x) (Clock.t_cycle y) := by
  samepic [ticks_n_same, counter_t_same]

theorem run_t_same (n n' : Nat) (x y : Gb Ppu.Unit A) (hn : n = n') (h : SamePic x y) :
    SamePic (Clock.run_t n x) (Clock.run_t n' y) := by
  subst hn
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih _ _ (t_cycle_same x y h)

theorem dma_begin_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (Dma.begin x) (Dma.begin y) := by samepic []

theorem cpu_read_same (x y : Gb Ppu.Unit A) (h : SamePic x y) (a : UInt16) :
    SamePic (cpu_read Hdma.hooks x a).1 (cpu_read Hdma.hooks y a).1 ∧
      (cpu_read Hdma.hooks x a).2 = (cpu_read Hdma.hooks y a).2 := by
  samepic [take_ppu_irqs_same, dma_begin_same]

theorem cpu_write_same (x y : Gb Ppu.Unit A) (h : SamePic x y) (a : UInt16) (v : UInt8)
    (o : Ratboy.Gb.Output) :
    SamePic (cpu_write Hdma.hooks x a v o).1 (cpu_write Hdma.hooks y a v o).1 ∧
      (cpu_write Hdma.hooks x a v o).2 = (cpu_write Hdma.hooks y a v o).2 := by
  samepic [take_ppu_irqs_same, dma_begin_same]

theorem track_halt_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (Hdma.track_halt x) (Hdma.track_halt y) := by samepic []

theorem hdma_start_same (x y : Gb Ppu.Unit A) (h : SamePic x y) (d : UInt8) :
    SamePic (Hdma.start x d) (Hdma.start y d) := by samepic []

theorem copy_cycle_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (Hdma.copy_cycle x).1 (Hdma.copy_cycle y).1 ∧
      (Hdma.copy_cycle x).2 = (Hdma.copy_cycle y).2 := by
  samepic [run_t_same, dma_begin_same]

theorem hdma_finish_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (Hdma.finish x) (Hdma.finish y) := by samepic []

theorem after_clock_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (Speed.after_clock x) (Speed.after_clock y) := by samepic []

theorem stop_wake_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (Speed.stop_wake x) (Speed.stop_wake y) := by samepic []

theorem prologue_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (Clock.prologue x) (Clock.prologue y) := by
  samepic [stop_wake_same, track_halt_same]

theorem complete_cpu_same (x y : Gb Ppu.Unit A) (h : SamePic x y) (d : UInt8) :
    SamePic (Clock.complete_cpu x d) (Clock.complete_cpu y d) := by
  samepic [take_ppu_irqs_same, after_clock_same]

theorem cpu_access_same (x y : Gb Ppu.Unit A) (h : SamePic x y) (o : Ratboy.Gb.Output) :
    SamePic (Clock.cpu_access x o).1 (Clock.cpu_access y o).1 ∧
      (Clock.cpu_access x o).2 = (Clock.cpu_access y o).2 := by
  samepic [dma_begin_same, cpu_read_same, cpu_write_same, complete_cpu_same]

theorem m_cycle_body_same (x y : Gb Ppu.Unit A) (h : SamePic x y) (o : Ratboy.Gb.Output) :
    SamePic (Clock.m_cycle_body x o).1 (Clock.m_cycle_body y o).1 ∧
      (Clock.m_cycle_body x o).2 = (Clock.m_cycle_body y o).2 := by
  samepic [prologue_same, dma_begin_same, cpu_access_same]

theorem m_cycle_hdma_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (Clock.m_cycle_hdma x) (Clock.m_cycle_hdma y) := by
  samepic [run_t_same, dma_begin_same, complete_cpu_same, copy_cycle_same, hdma_finish_same,
    hdma_start_same, cpu_read_same]

/-- **The M-cycle never reads the picture, the render switch or the pixel pipeline.** -/
theorem m_cycle_same (x y : Gb Ppu.Unit A) (h : SamePic x y) (o : Ratboy.Gb.Output) :
    SamePic (Clock.m_cycle x o).1 (Clock.m_cycle y o).1 ∧
      (Clock.m_cycle x o).2 = (Clock.m_cycle y o).2 := by
  samepic [m_cycle_body_same, run_t_same, m_cycle_hdma_same]

theorem off_ticks_same (n n' : Nat) (x y : Gb Ppu.Unit A) (hn : n = n') (h : SamePic x y) :
    SamePic (off_ticks n x) (off_ticks n' y) := by
  subst hn
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih _ _ (by samepic [])

theorem off_cycle_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (off_cycle x) (off_cycle y) := by
  samepic [off_ticks_same]

theorem power_up_same (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (power_up x) (power_up y) := by
  samepic []

theorem settle_same (x y : Gb Ppu.Unit A) (h : SamePic x y) (pw : Bool) :
    SamePic (settle x pw).1 (settle y pw).1 ∧ (settle x pw).2 = (settle y pw).2 := by
  samepic [power_up_same]

/-- **The step never reads the picture, the render switch or the pixel pipeline**: machines equal
but for those step to machines equal but for those, with the same output. -/
theorem cycle_same (x y : Gb Ppu.Unit A) (h : SamePic x y) (i : Input) :
    SamePic (Machine.cycle x i).1 (Machine.cycle y i).1 ∧
      (Machine.cycle x i).2 = (Machine.cycle y i).2 := by
  samepic [m_cycle_same, settle_same, off_cycle_same]

/-- Over a whole input sequence: `SamePic` final machines, equal outputs. -/
theorem run_same (x y : Gb Ppu.Unit A) (h : SamePic x y) (is : List Input) :
    SamePic (Machine.run x is) (Machine.run y is) ∧ Machine.outputs x is = Machine.outputs y is := by
  induction is generalizing x y with
  | nil => exact ⟨h, rfl⟩
  | cons i is ih =>
    obtain ⟨h1, h2⟩ := cycle_same x y h i
    obtain ⟨k1, k2⟩ := ih _ _ h1
    refine ⟨k1, ?_⟩
    simp only [Machine.outputs, h2, k2]

theorem steps_same (inputs : Nat → Input) (n : Nat) (x y : Gb Ppu.Unit A) (h : SamePic x y) :
    SamePic (Machine.steps inputs n x) (Machine.steps inputs n y) := by
  induction n generalizing inputs x y with
  | zero => exact h
  | succ n ih => exact ih _ _ _ (cycle_same x y h (inputs 0)).1

/-! ## Headless from power-on -/

/-- The headless console: the machine at power-on with rendering switched to `r` (`set_render`),
as the host does for `r = false`. -/
def headless (r : Bool) (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    Gb Ppu.Unit A :=
  let g : Gb Ppu.Unit A := Gb.power_on cart boot init config
  { g with ppu := g.ppu.map (Ppu.set_render · r) }

theorem set_render_same (g : Gb Ppu.Unit A) (r : Bool) :
    SamePic { g with ppu := g.ppu.map (Ppu.set_render · r) } g := by
  have e : (g.ppu.map (Ppu.set_render · r)).ppu.toCore = g.ppu.ppu.toCore :=
    set_render_toCore g.ppu.ppu r
  unfold SamePic forget
  dsimp only
  rw [e]

theorem power_on_same (r : Bool) (cart : Cart.Cart) (boot : ByteArray) (init : InitData)
    (config : PowerOn) :
    SamePic (headless (A := A) r cart boot init config) (Machine.power_on cart boot init config) :=
  set_render_same _ r

/-- **Render independence of the whole machine.** From power-on, the headless console (rendering
off, or any setting `r`) and the console as `Machine.power_on` builds it (rendering on) run every
input sequence to machines that are equal except for the display unit's render switch, pixel
pipeline and picture, with equal outputs (serial bytes and DAC levels) at every step. -/
theorem headless_run_same (r : Bool) (cart : Cart.Cart) (boot : ByteArray) (init : InitData)
    (config : PowerOn) (is : List Input) :
    SamePic (Machine.run (headless (A := A) r cart boot init config) is)
        (Machine.run (Machine.power_on cart boot init config : Gb Ppu.Unit A) is) ∧
      Machine.outputs (headless (A := A) r cart boot init config) is =
        Machine.outputs (Machine.power_on cart boot init config : Gb Ppu.Unit A) is :=
  run_same _ _ (power_on_same r cart boot init config) is

/-- So every observation of the machine that does not look at the render switch, the pixel
pipeline or the picture (one that factors through `forget`) is the same headless. -/
theorem headless_observe {β : Type} (obs : Gb Ppu.Core A → β) (r : Bool) (cart : Cart.Cart)
    (boot : ByteArray) (init : InitData) (config : PowerOn) (is : List Input) :
    obs (forget (Machine.run (headless (A := A) r cart boot init config) is)) =
      obs (forget (Machine.run (Machine.power_on cart boot init config : Gb Ppu.Unit A) is)) :=
  congrArg obs (headless_run_same r cart boot init config is).1

end Machine

end Ratboy.Machine.RenderFree

#print axioms Ratboy.Machine.RenderFree.cycle_same
#print axioms Ratboy.Machine.RenderFree.headless_run_same
#print axioms Ratboy.Machine.RenderFree.headless_observe
