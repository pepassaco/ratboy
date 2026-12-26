/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkPpuBase
/-! # The machine walk with the display unit plugged in, once for all its instances

`Gb::cycle` with the model's display unit is the specification's, walked function by function
from the console's top down to the dot (`cycle_link`). The walk is the same whatever the
specification's display state is, so it is done here once, over `Side`: the invariant's last part
(`Tail`: the clock, and for some instances the render switch), the specification's display state
and dictionaries, and the few facts that do depend on them (the dictionaries agree with the
model's on `S c`, the dot, the speed switch). Instances: `LinkPpuReal.lean` (rendering),
`LinkPpuAny.lean` (either render setting), `LinkVideo.lean` (the display state with its picture). -/

namespace Ratboy.Machine.Link.Walk

open RatboyModel.Spec RatboyModel.Spec.GbMachine
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.GoodPpu Ratboy.Ppu.PortLink
open Ratboy.Quick.Behind (ROOM)
open Ratboy.Machine.Link.Real (toPpu blank portS coreS Exact Laws Grade g4 g8 g_exact good_dot1 Room Mode
  mQuiet mLoud mNear coreBOf coreB coreM coreQuiet GM PA CA oA Resumes Ready atClock_nat body_after_ds
  body_after_real body_runs_real toPpu_mk toPpu_core bytes_toBytes u8_toNat u16_toNat irr_atClock
  irr_resume_step irr_service2 irr_sent2 irr_complete irr_body_after)

/-! ## The invariant -/

/-- The invariant's last part, besides `Good` and the grade: it gives the clock, and every operation
that keeps the render switch keeps it at the clock it moves to. -/
class Tail where
  T : Nat → Ppu.Unit → Prop
  cc : ∀ {c : Nat} {u : Ppu.Unit}, T c u → u.ppu.cc.toNat = c
  keep : ∀ {c c' : Nat} {u v : Ppu.Unit}, T c u → v.ppu.render = u.ppu.render → v.ppu.cc.toNat = c' → T c' v

section Layer

variable [τ : Tail] [γ : Grade]

/-- `Good`, the LY event near, and the tail at clock `c`. -/
def Inv (c : Nat) (u : Ppu.Unit) : Prop :=
  Good u ∧ GoodLy.G γ.j u ∧ τ.T c u


abbrev S (c : Nat) (m : Mode c) := { u : Ppu.Unit // Inv c u ∧ m.Q u }

variable {c : Nat} {m : Mode c}

private theorem lcdOk (r : Room c) (u : S c m) : LinkLcdOk.LcdOk u.1.ppu.toCore :=
  good_lcdOk u.1 u.2.1.1 (by have := r.hi; have := (Tail.cc u.2.1.2.2); omega)

private theorem hi_of (r : Room c) (u : S c m) : u.1.ppu.cc.toNat + 8 < ROOM := by
  have := r.hi; have := (Tail.cc u.2.1.2.2); omega

/-- An operation that keeps `Good` keeps the invariant: the clock and the switch are kept by all. -/
private def lift (u : S c m) (v : Ppu.Unit) (g : Good v) (gg : GoodLy.G γ.j v)
    (hc : DmaPpu.cc v = DmaPpu.cc u.1)
    (hr : v.ppu.render = u.1.ppu.render) (q : m.Q v) : S c m :=
  ⟨v, ⟨g, gg, Tail.keep u.2.1.2.2 hr ((congrArg UInt64.toNat hc).trans (Tail.cc u.2.1.2.2))⟩, q⟩

private theorem near (r : Room c) (u : S c m) {v : Ppu.Unit} (e : Exact u.1 v) : m.Q v :=
  m.keep _ _ u.2.1.1 (hi_of r u) u.2.2 e

private theorem ex (r : Room c) (u : S c m) {v : Ppu.Unit} (e : Exact u.1 v) : GoodLy.G γ.j v :=
  g_exact u.1 v u.2.1.1 (hi_of r u) u.2.1.2.1 e

private theorem k : Reach.CcLaws Ppu.Unit := Reach.unit_cc
private theorem o : Reach.ObsLaws (P := Ppu.Unit) (fun u => u.ppu.render) := Reach.unit_render

/-! ## The model's operations on `S c` -/

variable (L : Laws) (r : Room c) (m)

def portA : GbPpuPort (S c m) :=
  { cc := fun p => (portOf Ppu.Unit).cc p.1
    irq_cc := fun p => (portOf Ppu.Unit).irq_cc p.1
    irq_lines := fun p => lift p ((portOf Ppu.Unit).irq_lines p.1) (good_irq_lines _ p.2.1.1)
      (ex r p (.irq_lines ..)) (k.irq_lines _) (o.irq_lines _) (near r p (.irq_lines ..))
    irq_lines_result := fun p => (portOf Ppu.Unit).irq_lines_result p.1
    take_hdma := fun p => lift p ((portOf Ppu.Unit).take_hdma p.1) (good_take_hdma_request _ p.2.1.1)
      (ex r p (.take_hdma ..)) (k.take_hdma _) (o.take_hdma _) (near r p (.take_hdma ..))
    take_hdma_result := fun p => (portOf Ppu.Unit).take_hdma_result p.1
    vblank_started := fun p => (portOf Ppu.Unit).vblank_started p.1
    lcd_on := fun p => (portOf Ppu.Unit).lcd_on p.1
    hdma_enabled := fun p => (portOf Ppu.Unit).hdma_enabled p.1
    dma_write := fun p i v => lift p ((portOf Ppu.Unit).dma_write p.1 i v)
      (good_dma_write _ _ _ p.2.1.1) (ex r p (.dma_write ..)) (k.dma_write _ _ _) (o.dma_write _ _ _) (near r p (.dma_write ..))
    set_compat := fun p on => lift p ((portOf Ppu.Unit).set_compat p.1 on)
      (good_set_compat _ _ p.2.1.1) (ex r p (.set_compat ..)) (k.set_compat _ _) (o.set_compat _ _) (near r p (.set_compat ..))
    set_halted := fun p on => lift p ((portOf Ppu.Unit).set_halted p.1 on)
      (good_set_halted _ _ p.2.1.1) (ex r p (.set_halted ..)) (k.set_halted _ _) (o.set_halted _ _) (near r p (.set_halted ..))
    set_stopped := fun p on => lift p ((portOf Ppu.Unit).set_stopped p.1 on)
      (good_set_stopped _ _ p.2.1.1) (ex r p (.set_stopped ..)) (k.set_stopped _ _) (o.set_stopped _ _) (near r p (.set_stopped ..))
    set_hdma_in_progress := fun p on => lift p ((portOf Ppu.Unit).set_hdma_in_progress p.1 on)
      (good_set_hdma_in_progress _ _ p.2.1.1) (ex r p (.set_hdma_in_progress ..)) (k.set_hdma_in_progress _ _)
      (o.set_hdma_in_progress _ _) (near r p (.set_hdma_in_progress ..))
    disable_hdma := fun p => lift p ((portOf Ppu.Unit).disable_hdma p.1)
      (good_disable_hdma _ p.2.1.1 (hi_of r p)) (ex r p (.disable_hdma ..)) (k.disable_hdma _) (o.disable_hdma _) (near r p (.disable_hdma ..))
    load_palettes := fun p bg obj => lift p ((portOf Ppu.Unit).load_palettes p.1 bg obj)
      (good_load_palettes _ _ _ p.2.1.1) (ex r p (.load_palettes ..)) (k.load_palettes _ _ _) (o.load_palettes _ _ _) (near r p (.load_palettes ..))
    load_extra_oam := fun p b => lift p ((portOf Ppu.Unit).load_extra_oam p.1 b)
      (good_load_extra_oam _ _ p.2.1.1) (ex r p (.load_extra_oam ..)) (k.load_extra_oam _ _) (o.load_extra_oam _ _) (near r p (.load_extra_oam ..))
    render := fun p => (portOf Ppu.Unit).render p.1
    vram := fun p => (portOf Ppu.Unit).vram p.1
    set_vram := fun p v => lift p ((portOf Ppu.Unit).set_vram p.1 v) (good_set_vram _ _ p.2.1.1)
      (ex r p (.set_vram ..)) (k.set_vram _ _) (o.set_vram _ _) (near r p (.set_vram ..))
    vram_bank := fun p => (portOf Ppu.Unit).vram_bank p.1
    oam := fun p => (portOf Ppu.Unit).oam p.1
    set_oam := fun p v => lift p ((portOf Ppu.Unit).set_oam p.1 v) (good_set_oam _ _ p.2.1.1)
      (ex r p (.set_oam ..)) (k.set_oam _ _) (o.set_oam _ _) (near r p (.set_oam ..))
    paint := fun p x => lift p ((portOf Ppu.Unit).paint p.1 x) (good_ppu rfl p.2.1.1)
      (ex r p (.paint ..)) (k.paint _ _) (o.paint _ _) (near r p (.paint ..)) }

/-- The timing core without the dot, the render switch and the speed switch: no function carried by
naturality uses the first two, and the third is done by hand. -/
def coreA : GbPpuCore (S c m) :=
  { dot := fun p => p
    sync_ahead := fun p n =>
      if h : n % 256 ≤ 2 ∧ m.quiet = false then
        lift p ((coreOf Ppu.Unit).sync_ahead p.1 n)
          (good_sync_ahead _ _ p.2.1.1 (hi_of r p) (by simpa [UInt8.toNat_ofNat'] using h.1))
          ((Nat.max_eq_left γ.two) ▸ GoodLy.G_sync_ahead _ _ p.2.1.1 (hi_of r p)
          (by simpa [UInt8.toNat_ofNat'] using h.1) p.2.1.2.1) (k.sync_ahead _ _) (o.sync_ahead _ _) (m.loud h.2 _)
      else p
    read := fun p a => lift p ((coreOf Ppu.Unit).read p.1 a) (good_read _ _ p.2.1.1 (hi_of r p))
      (ex r p (.read ..)) (k.read _ _) (o.read _ _) (near r p (.read ..))
    read_result := fun p a => (coreOf Ppu.Unit).read_result p.1 a
    peek := fun p a => (coreOf Ppu.Unit).peek p.1 a
    write := fun p a v =>
      if h : m.quiet = false then
        lift p ((coreOf Ppu.Unit).write p.1 a v)
          (L.write _ _ _ p.2.1.1 (hi_of r p) (by have := m.two h; have := (Tail.cc p.2.1.2.2); omega)
            (p.2.1.2.1.mono (m.four h)))
          ((Nat.max_eq_left γ.two) ▸ GoodLy.G_write _ _ _ p.2.1.1 (hi_of r p) p.2.1.2.1) (k.write _ _ _) (o.write _ _ _) (m.loud h _)
      else p
    oam_bug := fun p a x => lift p ((coreOf Ppu.Unit).oam_bug p.1 a x)
      (good_oam_bug _ _ _ p.2.1.1 (hi_of r p)) (ex r p (.oam_bug ..)) (k.oam_bug _ _ _) (o.oam_bug _ _ _) (near r p (.oam_bug ..))
    hdma_period := fun p => lift p ((coreOf Ppu.Unit).hdma_period p.1)
      (good_hdma_period _ p.2.1.1 (hi_of r p)) (ex r p (.hdma_period ..)) (k.hdma_period _) (o.hdma_period _) (near r p (.hdma_period ..))
    hdma_period_result := fun p => (coreOf Ppu.Unit).hdma_period_result p.1
    enable_hdma := fun p => lift p ((coreOf Ppu.Unit).enable_hdma p.1)
      (L.enable_hdma _ p.2.1.1 (hi_of r p)) (ex r p (.enable_hdma ..)) (k.enable_hdma _) (o.enable_hdma _) (near r p (.enable_hdma ..))
    set_oam_dma := fun p on => lift p ((coreOf Ppu.Unit).set_oam_dma p.1 on)
      (L.set_oam_dma _ _ p.2.1.1 (hi_of r p)) (ex r p (.set_oam_dma ..)) (k.set_oam_dma _ _) (o.set_oam_dma _ _) (near r p (.set_oam_dma ..))
    set_double_speed := fun p _ => p
    set_render := fun p _ => p
    oam_read_blocked := fun p => lift p ((coreOf Ppu.Unit).oam_read_blocked p.1)
      (good_oam_read_blocked _ p.2.1.1 (hi_of r p)) (ex r p (.oam_read_blocked ..)) (k.oam_read_blocked _) (o.oam_read_blocked _) (near r p (.oam_read_blocked ..))
    oam_read_blocked_result := fun p => (coreOf Ppu.Unit).oam_read_blocked_result p.1
    oam_write_blocked := fun p => lift p ((coreOf Ppu.Unit).oam_write_blocked p.1)
      (good_oam_write_blocked _ p.2.1.1 (hi_of r p)) (ex r p (.oam_write_blocked ..)) (k.oam_write_blocked _) (o.oam_write_blocked _) (near r p (.oam_write_blocked ..))
    oam_write_blocked_result := fun p => (coreOf Ppu.Unit).oam_write_blocked_result p.1 }

/-! ## They agree with the model's operations -/

theorem valPort : Nat.PortAgrees (Subtype.val : S c m → Ppu.Unit) (portA m r) (portOf Ppu.Unit) := by
  constructor <;> intros <;> rfl

theorem valCore :
    Nat.CoreAgrees (Subtype.val : S c m → Ppu.Unit) (coreA m L r) (coreM m.quiet) := by
  constructor
  case sync_ahead =>
    intro a n h
    have h' : n % 256 ≤ 2 := by omega
    show ((coreM m.quiet).sync_ahead a.1 n) = ((coreA m L r).sync_ahead a n).1
    simp only [coreA, coreM]
    split
    · next k => simp only [k.2, cond_false]; rfl
    · next k =>
      have t : m.quiet = true := (Bool.not_eq_false _).mp (fun f => k ⟨h', f⟩)
      simp only [t, cond_true]
  case write =>
    intro a x v
    show ((coreM m.quiet).write a.1 x v) = ((coreA m L r).write a x v).1
    simp only [coreA, coreM]
    split
    · next k => simp only [k, cond_false]; rfl
    · next k =>
      have t : m.quiet = true := (Bool.not_eq_false _).mp k
      simp only [t, cond_true]
  all_goals intros <;> rfl

/-! ## They agree with the specification's -/

/-- The model's port on `S c` is the specification's, the render switch read by `ρ`, which reads
it as on there (the model's port does). -/
theorem specPortG (ρ : PpuState.PpuState → Bool) (hρ : ∀ (c : Nat) (u : Ppu.Unit), τ.T c u → ρ (toPpu u) = true) :
    Nat.PortAgrees (fun p : S c m => toPpu p.1) (portA m r) { portS with render := ρ } := by
  constructor
  case cc => intros; rfl
  case irq_cc => intros; rfl
  case irq_lines =>
    intro a
    exact (toPpu_core a.1 ((portA m r).irq_lines a).1 _ (PortLink.irq_lines_abs a.1.ppu).2 rfl rfl).symm
  case irq_lines_result => intros; rfl
  case take_hdma =>
    intro a
    exact (toPpu_core a.1 ((portA m r).take_hdma a).1 _ (PortLink.take_hdma_request_abs a.1.ppu).2
      rfl rfl).symm
  case take_hdma_result => intros; rfl
  case vblank_started => intros; rfl
  case lcd_on => intro a; exact (PortLink.lcd_on_abs a.1.ppu).symm
  case hdma_enabled => intro a; exact (PortLink.hdma_enabled_abs a.1.ppu).symm
  case dma_write =>
    intro a i v
    have h := PortLink.dma_write_abs a.1.ppu i.toUInt8 v.toUInt8
    rw [u8_toNat, u8_toNat] at h
    have e := dma_write_same a.1.ppu i.toUInt8 v.toUInt8
    exact (toPpu_core a.1 ((portA m r).dma_write a i v).1 _ h e.2.2 e.2.1).symm
  case set_compat =>
    intro a on
    have e := set_compat_same a.1.ppu on
    exact (toPpu_core a.1 ((portA m r).set_compat a on).1 _ (PortLink.set_compat_link a.1.ppu on)
      e.2.2 e.2.1).symm
  case set_halted =>
    intro a on
    exact (toPpu_core a.1 ((portA m r).set_halted a on).1 _ (PortLink.set_halted_abs a.1.ppu on)
      rfl rfl).symm
  case set_stopped => intros; rfl
  case set_hdma_in_progress => intros; rfl
  case disable_hdma =>
    intro a
    exact (toPpu_core a.1 ((portA m r).disable_hdma a).1 _ (PortLink.disable_hdma_link a.1.ppu)
      rfl rfl).symm
  case load_palettes =>
    intro a bg obj
    have h := PortLink.load_palettes_link a.1.ppu (toBytes bg) (toBytes obj)
    have b : ∀ l, PortLink.bytes (toBytes l) = l.map (fun x => x % 256) := bytes_toBytes
    rw [b, b] at h
    have e := load_palettes_same a.1.ppu (toBytes bg) (toBytes obj)
    exact (toPpu_core a.1 ((portA m r).load_palettes a bg obj).1 _ h e.2.2 e.2.1).symm
  case load_extra_oam =>
    intro a b
    have h := PortLink.load_extra_oam_link a.1.ppu (toBytes b)
    have b' : PortLink.bytes (toBytes b) = b.map (fun x => x % 256) := bytes_toBytes b
    rw [b'] at h
    have e := load_extra_oam_go_same (toBytes b) 96 0 a.1.ppu
    exact (toPpu_core a.1 ((portA m r).load_extra_oam a b).1 _ h e.2.2 e.2.1).symm
  case render => intro a; exact hρ c a.1 a.2.1.2.2
  case vram => intros; rfl
  case set_vram =>
    intro a v
    refine (toPpu_core a.1 ((portA m r).set_vram a v).1 _ ?_ rfl rfl).symm
    show absCore { a.1.ppu.toCore with vram := toBytes v } = _
    rw [← bytes_toBytes]; rfl
  case vram_bank => intros; rfl
  case oam => intros; rfl
  case set_oam =>
    intro a v
    refine (toPpu_core a.1 ((portA m r).set_oam a v).1 _ ?_ rfl rfl).symm
    show absCore { a.1.ppu.toCore with oam := toBytes v } = _
    rw [← bytes_toBytes]; rfl
  case paint => intros; rfl

theorem specCoreG : Nat.CoreAgrees (fun p : S c m => toPpu p.1) (coreA m L r) (coreB m.quiet) := by
  constructor
  case dot => intros; rfl
  case set_render => intros; rfl
  case sync_ahead =>
    intro a n h
    have h' : n % 256 ≤ 2 := by omega
    have k := (LinkLcdOk.sync_ahead_ok a.1.ppu n.toUInt8 a.1.video (lcdOk r a)).1
    rw [u8_toNat] at k
    show ((coreB m.quiet).sync_ahead (toPpu a.1) n) = toPpu ((coreA m L r).sync_ahead a n).1
    simp only [coreA, coreB]
    split
    · next j =>
      simp only [j.2, cond_false]
      exact (toPpu_core a.1 (PpuPort.sync_ahead a.1 n.toUInt8) _ k rfl rfl).symm
    · next j =>
      have t : m.quiet = true := (Bool.not_eq_false _).mp (fun f => j ⟨h', f⟩)
      simp only [t, cond_true]
  case read =>
    intro a x
    have k := LinkLcdOk.read_ok a.1.ppu x.toUInt16 (lcdOk r a)
    rw [u16_toNat] at k
    exact (toPpu_core a.1 ((coreA m L r).read a x).1 _ (congrArg Prod.fst k) rfl rfl).symm
  case read_result =>
    intro a x
    have k := LinkLcdOk.read_ok a.1.ppu x.toUInt16 (lcdOk r a)
    rw [u16_toNat] at k
    exact (congrArg Prod.snd k).symm
  case peek =>
    intro a x
    have k := LinkLcdOk.peek_ok a.1.ppu x.toUInt16 (lcdOk r a)
    rw [u16_toNat] at k
    exact k.symm
  case write =>
    intro a x v
    have k := LinkLcdOk.write_ok a.1.ppu x.toUInt16 v.toUInt8 (lcdOk r a)
      (by have := hi_of r a; have : ROOM = 2 ^ 60 := rfl; omega)
    rw [u16_toNat, u8_toNat] at k
    show ((coreB m.quiet).write (toPpu a.1) x v) = toPpu ((coreA m L r).write a x v).1
    simp only [coreA, coreB]
    split
    · next j =>
      simp only [j, cond_false]
      exact (toPpu_mk a.1 (PpuPort.write a.1 x.toUInt16 v.toUInt8) _ _ k.1 k.2.1 k.2.2).symm
    · next j =>
      have t : m.quiet = true := (Bool.not_eq_false _).mp j
      simp only [t, cond_true]
  case oam_bug =>
    intro a x y
    have k := LinkLcdOk.oam_bug_ok a.1.ppu x.toUInt16 y.toUInt8 (lcdOk r a)
    rw [u16_toNat, u8_toNat] at k
    refine (toPpu_core a.1 ((coreA m L r).oam_bug a x y).1 _ k ?_ ?_).symm <;> rfl
  case hdma_period =>
    intro a
    have k := LinkLcdOk.hdma_period_ok a.1.ppu (lcdOk r a)
    exact (toPpu_core a.1 ((coreA m L r).hdma_period a).1 _ (congrArg Prod.fst k) rfl rfl).symm
  case hdma_period_result =>
    intro a
    exact (congrArg Prod.snd (LinkLcdOk.hdma_period_ok a.1.ppu (lcdOk r a))).symm
  case enable_hdma =>
    intro a
    exact (toPpu_core a.1 ((coreA m L r).enable_hdma a).1 _
      (LinkLcdOk.enable_hdma_ok a.1.ppu (lcdOk r a)) rfl rfl).symm
  case set_oam_dma =>
    intro a on
    have k := LinkLcdOk.set_oam_dma_ok a.1.ppu on (lcdOk r a)
    exact (toPpu_mk a.1 ((coreA m L r).set_oam_dma a on).1 _ _ k.1 k.2.1 k.2.2).symm
  case set_double_speed => intros; rfl
  case oam_read_blocked =>
    intro a
    have k := LinkLcdOk.oam_read_blocked_ok a.1.ppu (lcdOk r a)
    exact (toPpu_core a.1 ((coreA m L r).oam_read_blocked a).1 _ (congrArg Prod.fst k) rfl rfl).symm
  case oam_read_blocked_result =>
    intro a
    exact (congrArg Prod.snd (LinkLcdOk.oam_read_blocked_ok a.1.ppu (lcdOk r a))).symm
  case oam_write_blocked =>
    intro a
    have k := LinkLcdOk.oam_write_blocked_ok a.1.ppu (lcdOk r a)
    exact (toPpu_core a.1 ((coreA m L r).oam_write_blocked a).1 _ (congrArg Prod.fst k) rfl rfl).symm
  case oam_write_blocked_result =>
    intro a
    exact (congrArg Prod.snd (LinkLcdOk.oam_write_blocked_ok a.1.ppu (lcdOk r a))).symm


end Layer

/-! ## An instance of the walk -/

/-- The specification's display state and dictionaries, and how they meet the model's: on `S c`
(`specPort`, `specCore`), at the dot (`dot`) and at the speed switch (`flip`). -/
class Side extends Tail where
  Q : Type
  toQ : Ppu.Unit → Q
  port : GbPpuPort Q
  core : GbPpuCore Q
  specPort : ∀ [Grade] {c : Nat} (m : Mode c) (r : Room c),
    Nat.PortAgrees (fun p : S (τ := toTail) c m => toQ p.1) (portA (τ := toTail) m r) port
  specCore : ∀ [Grade] {c : Nat} (m : Mode c) (L : Laws) (r : Room c),
    Nat.CoreAgrees (fun p : S (τ := toTail) c m => toQ p.1) (coreA (τ := toTail) m L r) (coreBOf core m.quiet)
  dot : ∀ u : Ppu.Unit, LinkLcdOk.LcdOk u.ppu.toCore → core.dot (toQ u) = toQ (DmaPpu.dot u)
  flip : ∀ (g : GM) (d : Bool), Good g.ppu → g.ppu.ppu.cc.toNat + 8 < ROOM → 2 ≤ g.ppu.ppu.cc.toNat →
    GoodLy.G 0 g.ppu → Flip.patch core d (Nat.mapC toQ id g) = Nat.mapC toQ id (Flip.patch CA d g)

/-! ## Console functions that run no dot: naturality twice -/

section Console
open RatboyModel.Spec.ApuState (ApuCore)
open Ratboy.Apu (absApu)

variable [X : Side] [γ : Grade] {c : Nat} {m : Mode c} (L : Laws)

/-- The console on the specification's states. -/
abbrev GQ [X : Side] := GbCore X.Q ApuCore

/-- The console with its display state as the specification's. -/
def M (g : GM) : GQ := Nat.mapC X.toQ id g

private instance sameApu {X : Type} (o : GbApuOps X) : Nat.Agrees (id : X → X) o o := by
  constructor <;> intros <;> rfl

/-- The console at `S c m`. -/
private def at_ (m : Mode c) (g : GM) (h : Inv c g.ppu) (q : m.Q g.ppu) :
    GbCore (S c m) ApuCore :=
  Nat.mapC (fun _ => ⟨g.ppu, h, q⟩) id g

/-- A function of the console that commutes with both changes of the display state. -/
private theorem carry (m : Mode c) (fA : GM → GM) (fS : GQ → GQ)
    (fX : GbCore (S c m) ApuCore → GbCore (S c m) ApuCore)
    (hA : ∀ x, fA (Nat.mapC Subtype.val id x) = Nat.mapC Subtype.val id (fX x))
    (hS : ∀ x, fS (Nat.mapC (fun p => Side.toQ p.1) id x) = Nat.mapC (fun p => Side.toQ p.1) id (fX x))
    (g : GM) (h : Inv c g.ppu) (q : m.Q g.ppu) :
    fS (M g) = M (fA g) ∧ Inv c (fA g).ppu ∧ m.Q (fA g).ppu := by
  have a : fA g = Nat.mapC Subtype.val id (fX (at_ m g h q)) := hA (at_ m g h q)
  have b : fS (M g) = Nat.mapC (fun p => Side.toQ p.1) id (fX (at_ m g h q)) := hS (at_ m g h q)
  refine ⟨?_, ?_⟩
  · rw [b, a]; rfl
  · rw [a]; exact (fX (at_ m g h q)).ppu.2

/-- The same for a value read off the console. -/
private theorem carry_value {α : Type} (m : Mode c) (fA : GM → α) (fS : GQ → α)
    (fX : GbCore (S c m) ApuCore → α)
    (hA : ∀ x, fA (Nat.mapC Subtype.val id x) = fX x)
    (hS : ∀ x, fS (Nat.mapC (fun p => Side.toQ p.1) id x) = fX x)
    (g : GM) (h : Inv c g.ppu) (q : m.Q g.ppu) : fS (M g) = fA g :=
  (hS (at_ m g h q)).trans (hA (at_ m g h q)).symm

/-! ## Simulation with the clock budget -/

/-- `fS` follows `fA` from the states at any clock with room, and moves the clock by at most `K`. -/
def Sim (K : Nat) (fA : GM → GM) (fS : GQ → GQ) : Prop :=
  ∀ (c : Nat) (g : GM), Inv c g.ppu → c + K + 8 < ROOM →
    fS (M g) = M (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

theorem Sim.comp {a b : Nat} {f f' : GM → GM} {s s' : GQ → GQ} (x : Sim a f s) (y : Sim b f' s') :
    Sim (a + b) (fun g => f' (f g)) (fun g => s' (s g)) := by
  intro c g h hi
  obtain ⟨e1, c1, l1, u1, h1⟩ := x c g h (by omega)
  obtain ⟨e2, c2, l2, u2, h2⟩ := y c1 (f g) h1 (by omega)
  refine ⟨?_, c2, by omega, by omega, h2⟩
  show s' (s (M g)) = _
  rw [e1, e2]

theorem Sim.mono {a b : Nat} {f : GM → GM} {s : GQ → GQ} (x : Sim a f s) (le : a ≤ b) :
    Sim b f s := by
  intro c g h hi
  obtain ⟨e, c', l, u, h'⟩ := x c g h (by omega)
  exact ⟨e, c', l, by omega, h'⟩

theorem Sim.id : Sim 0 (fun g => g) (fun g => g) :=
  fun c _ h _ => ⟨rfl, c, Nat.le_refl _, Nat.le_refl _, h⟩

/-- A branch or a number read off the state, the same on both sides. -/
theorem Sim.dep {α : Type} {K : Nat} (dA : GM → α) (dS : GQ → α) (f : α → GM → GM)
    (s : α → GQ → GQ) (x : ∀ v, (∃ g, dA g = v) → Sim K (f v) (s v))
    (d : ∀ (c : Nat) (g : GM), Inv c g.ppu → c + K + 8 < ROOM → dS (M g) = dA g) :
    Sim K (fun g => f (dA g) g) (fun g => s (dS g) g) := by
  intro c g h hi
  have e := d c g h hi
  obtain ⟨k, r⟩ := x (dA g) ⟨g, rfl⟩ c g h hi
  refine ⟨?_, r⟩
  show s (dS (M g)) (M g) = _
  rw [e, k]

/-- `Sim` from clock 2 on: what HDMA's copy needs, which writes VRAM. -/
def Sim2 (K : Nat) (fA : GM → GM) (fS : GQ → GQ) : Prop :=
  ∀ (c : Nat) (g : GM), Inv c g.ppu → 2 ≤ c → c + K + 8 < ROOM →
    fS (M g) = M (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

theorem Sim.two {K : Nat} {f : GM → GM} {s : GQ → GQ} (x : Sim K f s) : Sim2 K f s :=
  fun c g h _ hi => x c g h hi

theorem Sim2.comp {a b : Nat} {f f' : GM → GM} {s s' : GQ → GQ} (x : Sim2 a f s)
    (y : Sim2 b f' s') : Sim2 (a + b) (fun g => f' (f g)) (fun g => s' (s g)) := by
  intro c g h two hi
  obtain ⟨e1, c1, l1, u1, h1⟩ := x c g h two (by omega)
  obtain ⟨e2, c2, l2, u2, h2⟩ := y c1 (f g) h1 (by omega) (by omega)
  refine ⟨?_, c2, by omega, by omega, h2⟩
  show s' (s (M g)) = _
  rw [e1, e2]

theorem Sim2.dep {α : Type} {K : Nat} (dA : GM → α) (dS : GQ → α) (f : α → GM → GM)
    (s : α → GQ → GQ) (x : ∀ v, (∃ g, dA g = v) → Sim2 K (f v) (s v))
    (d : ∀ (c : Nat) (g : GM), Inv c g.ppu → 2 ≤ c → c + K + 8 < ROOM → dS (M g) = dA g) :
    Sim2 K (fun g => f (dA g) g) (fun g => s (dS g) g) := by
  intro c g h two hi
  have e := d c g h two hi
  obtain ⟨k, r⟩ := x (dA g) ⟨g, rfl⟩ c g h two hi
  refine ⟨?_, r⟩
  show s (dS (M g)) (M g) = _
  rw [e, k]

theorem Sim2.ite {K : Nat} {a b : GM → GM} {a' b' : GQ → GQ} (q : GM → Bool) (q' : GQ → Bool)
    (e : ∀ g, q' (M g) = q g) (x : Sim2 K a a') (y : Sim2 K b b') :
    Sim2 K (fun g => match q g with | true => a g | false => b g)
      (fun g => match q' g with | true => a' g | false => b' g) := by
  refine Sim2.dep q q' (fun v g => match v with | true => a g | false => b g)
    (fun v g => match v with | true => a' g | false => b' g) (fun v _ => ?_)
    (fun _ g _ _ _ => e g)
  cases v
  · exact y
  · exact x

include L in
theorem dot_step (u : Ppu.Unit) (h : Inv c u) (hi : c + 2 + 8 < ROOM) :
    Side.core.dot (Side.toQ u) = Side.toQ (DmaPpu.dot u) ∧
      ∃ c', c ≤ c' ∧ c' ≤ c + 2 ∧ Inv c' (DmaPpu.dot u) := by
  have r : Room c := ⟨by omega⟩
  refine ⟨Side.dot u (lcdOk r (⟨u, h, trivial⟩ : S c (mQuiet c))), ?_⟩
  obtain ⟨n, le, cc⟩ := k.dot u
  have hc : u.ppu.cc.toNat = c := Tail.cc h.2.2
  have hr : ROOM = 2 ^ 60 := rfl
  have cc' : (DmaPpu.dot u).ppu.cc = u.ppu.cc + n.toUInt64 := cc
  have nn : n.toUInt64.toNat = n := by
    show (UInt64.ofNat n).toNat = n
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have val : (DmaPpu.dot u).ppu.cc.toNat = c + n := by
    rw [cc', UInt64.toNat_add, nn, hc, Nat.mod_eq_of_lt (by omega)]
  exact ⟨c + n, by omega, by omega,
    good_dot1 u h.1 (by omega), (GoodLy.G_dot u h.1 (by omega) h.2.1).mono (by omega),
    Tail.keep h.2.2 (o.dot u) val⟩

/-! ### The functions below the dot -/

theorem Sim.still {fA : GM → GM} {fS : GQ → GQ}
    (h : ∀ c, Room c → ∃ fX : GbCore (S c (mQuiet c)) ApuCore → GbCore (S c (mQuiet c)) ApuCore,
      (∀ x, fA (Nat.mapC Subtype.val _root_.id x) = Nat.mapC Subtype.val _root_.id (fX x)) ∧
      (∀ x, fS (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) =
        Nat.mapC (fun p => Side.toQ p.1) _root_.id (fX x))) : Sim 0 fA fS := by
  intro c g hi room
  obtain ⟨fX, a, b⟩ := h c ⟨by omega⟩
  have k := carry (mQuiet c) fA fS fX a b g hi trivial
  exact ⟨k.1, c, Nat.le_refl _, Nat.le_refl _, k.2.1⟩

open RatboyModel.Spec.GbClock RatboyModel.Spec.GbDmaMachine RatboyModel.Spec.GbBusMachine
  RatboyModel.Spec.GbCycle

include L in
theorem sim_post : Sim 0 (fun g => apu_dot oA (frame_dot PA (take_ppu_irqs PA g))) (fun g => apu_dot oA (frame_dot Side.port (take_ppu_irqs Side.port g))) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
    refine ⟨fun g => apu_dot oA (frame_dot (portA (mQuiet c) r) (take_ppu_irqs (portA (mQuiet c) r) g)), fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => apu_dot oA (frame_dot PA (take_ppu_irqs PA g))) (Nat.mapC Subtype.val _root_.id x) = _
      exact (congrArg _ ((congrArg _ (Nat.GbClock_take_ppu_irqs _)).trans (Nat.GbClock_frame_dot _))).trans (Nat.GbClock_apu_dot _)
    · show (fun g : GQ => apu_dot oA (frame_dot Side.port (take_ppu_irqs Side.port g))) (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) = _
      exact (congrArg _ ((congrArg _ (Nat.GbClock_take_ppu_irqs _)).trans (Nat.GbClock_frame_dot _))).trans (Nat.GbClock_apu_dot _)

include L in
theorem sim_ticked : Sim 0 (fun g => GbClock.ticked g) (fun g => GbClock.ticked g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
    refine ⟨fun g => GbClock.ticked g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => GbClock.ticked g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbClock_ticked _
    · show (fun g : GQ => GbClock.ticked g) (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) = _
      exact Nat.GbClock_ticked _

include L in
theorem sim_crystal : Sim 0 (fun g => crystal g) (fun g => crystal g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
    refine ⟨fun g => crystal g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => crystal g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbClock_crystal _
    · show (fun g : GQ => crystal g) (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) = _
      exact Nat.GbClock_crystal _

include L in
theorem sim_counter_t : Sim 0 (fun g => counter_t g) (fun g => counter_t g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
    refine ⟨fun g => counter_t g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => counter_t g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbClock_counter_t _
    · show (fun g : GQ => counter_t g) (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) = _
      exact Nat.GbClock_counter_t _

include L in
theorem sim_copy_if (h4 : γ.j ≤ 4) (b : Bool) : Sim2 0 (fun g => copy_if PA CA (reads CA oA) g b) (fun g => copy_if Side.port Side.core (reads Side.core oA) g b) := by
  intro c g hi two room
  have r : Room c := ⟨by omega⟩
  haveI := valPort (mLoud c two h4) r; haveI := valCore (mLoud c two h4) L r
  haveI := Side.specPort (mLoud c two h4) r; haveI := Side.specCore (mLoud c two h4) L r
  have k := carry (mLoud c two h4) (fun g => copy_if PA CA (reads CA oA) g b)
    (fun g => copy_if Side.port Side.core (reads Side.core oA) g b)
    (fun g => copy_if (portA (mLoud c two h4) r) (coreA (mLoud c two h4) L r)
      (reads (coreA (mLoud c two h4) L r) oA) g b)
    (fun x => by
      show copy_if PA (coreM false) (reads (coreM false) oA) (Nat.mapC Subtype.val _root_.id x) b = _
      exact Nat.GbDmaMachine_copy_if _ _)
    (fun x => by
      show copy_if Side.port ((coreBOf Side.core) false) (reads ((coreBOf Side.core) false) oA)
        (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) b = _
      exact Nat.GbDmaMachine_copy_if _ _) g hi trivial
  exact ⟨k.1, c, Nat.le_refl _, Nat.le_refl _, k.2.1⟩

include L in
theorem sim_window_done (b : Bool) : Sim 0 (fun g => window_done PA b g) (fun g => window_done Side.port b g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
    refine ⟨fun g => window_done (portA (mQuiet c) r) b g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => window_done PA b g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_window_done _ _
    · show (fun g : GQ => window_done Side.port b g) (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) = _
      exact Nat.GbCycle_window_done _ _

include L in
theorem sim_tail_resumed : Sim 0 (fun g => tail_resumed (hdma_finish PA g)) (fun g => tail_resumed (hdma_finish Side.port g)) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
    refine ⟨fun g => tail_resumed (hdma_finish (portA (mQuiet c) r) g), fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => tail_resumed (hdma_finish PA g)) (Nat.mapC Subtype.val _root_.id x) = _
      exact (congrArg _ (Nat.GbDmaMachine_hdma_finish _)).trans (Nat.GbCycle_tail_resumed _)
    · show (fun g : GQ => tail_resumed (hdma_finish Side.port g)) (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) = _
      exact (congrArg _ (Nat.GbDmaMachine_hdma_finish _)).trans (Nat.GbCycle_tail_resumed _)

include L in
theorem sim_resume_step : Sim 0 (fun g => resume_step PA CA g) (fun g => resume_step Side.port Side.core g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
    refine ⟨fun g => resume_step (portA (mQuiet c) r) (coreA (mQuiet c) L r) g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => resume_step PA (coreM true) g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_resume_step _
    · show (fun g : GQ => resume_step Side.port ((coreBOf Side.core) true) g) (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) = _
      exact Nat.GbCycle_resume_step _

include L in
theorem sim_service : Sim 0 (fun g => service_start PA CA oA (dma_stepped PA CA g)) (fun g => service_start Side.port Side.core oA (dma_stepped Side.port Side.core g)) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
    haveI : Nat.CoreAgrees (Subtype.val : S c (mQuiet c) → Ppu.Unit) (coreA (mQuiet c) L r) (coreQuiet CA) :=
      valCore (mQuiet c) L r
    haveI : Nat.CoreAgrees (fun p : S c (mQuiet c) => Side.toQ p.1) (coreA (mQuiet c) L r) (coreQuiet Side.core) :=
      Side.specCore (mQuiet c) L r
    refine ⟨fun g => service_start (portA (mQuiet c) r) (coreA (mQuiet c) L r) oA (dma_stepped (portA (mQuiet c) r) (coreA (mQuiet c) L r) g), fun x => ?_, fun x => ?_⟩
    · show _ = _
      rw [← irr_service2 PA CA oA]
      exact (congrArg _ (Nat.GbCycle_dma_stepped _)).trans (Nat.GbCycle_service_start _)
    · show _ = _
      rw [← irr_service2 Side.port Side.core oA]
      exact (congrArg _ (Nat.GbCycle_dma_stepped _)).trans (Nat.GbCycle_service_start _)

include L in
theorem sim_m_tail : Sim 0 (fun g => m_cycle_tail PA g) (fun g => m_cycle_tail Side.port g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
    refine ⟨fun g => m_cycle_tail (portA (mQuiet c) r) g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => m_cycle_tail PA g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbClock_m_cycle_tail _
    · show (fun g : GQ => m_cycle_tail Side.port g) (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) = _
      exact Nat.GbClock_m_cycle_tail _

include L in
theorem sim_buttons (b : Nat) : Sim 0 (fun g => buttons_set g b) (fun g => buttons_set g b) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
    refine ⟨fun g => buttons_set g b, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => buttons_set g b) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_buttons_set _ _
    · show (fun g : GQ => buttons_set g b) (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) = _
      exact Nat.GbCycle_buttons_set _ _

include L in
theorem sim_cut : Sim 0 (fun g => cut g) (fun g => cut g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
    refine ⟨fun g => cut g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => cut g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_cut _
    · show (fun g : GQ => cut g) (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) = _
      exact Nat.GbCycle_cut _

include L in
theorem sim_off : Sim 0 (fun g => off_cycle g) (fun g => off_cycle g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
    refine ⟨fun g => off_cycle g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => off_cycle g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_off_cycle _
    · show (fun g : GQ => off_cycle g) (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) = _
      exact Nat.GbCycle_off_cycle _

open RatboyModel.Spec.GbDma (ticks_per_t)
open RatboyModel.Spec.Step (is_stopped)

/-! ### The dot chain -/

theorem Sim.ite {K : Nat} {a b : GM → GM} {a' b' : GQ → GQ} (q : GM → Bool) (q' : GQ → Bool)
    (e : ∀ g, q' (M g) = q g) (x : Sim K a a') (y : Sim K b b') :
    Sim K (fun g => match q g with | true => a g | false => b g)
      (fun g => match q' g with | true => a' g | false => b' g) := by
  refine Sim.dep q q' (fun v g => match v with | true => a g | false => b g)
    (fun v g => match v with | true => a' g | false => b' g) (fun v _ => ?_)
    (fun _ g _ _ => e g)
  cases v
  · exact y
  · exact x

include L in
theorem sim_dotStep : Sim 2 (fun g => { g with ppu := CA.dot g.ppu })
    (fun g => { g with ppu := Side.core.dot g.ppu }) := by
  intro c g h hi
  obtain ⟨e, r⟩ := dot_step L g.ppu h hi
  refine ⟨?_, r⟩
  show { M g with ppu := Side.core.dot (Side.toQ g.ppu) } = M { g with ppu := DmaPpu.dot g.ppu }
  rw [e]; rfl

include L in
theorem sim_dot : Sim 2 (dot PA CA oA) (dot Side.port Side.core oA) :=
  (sim_dotStep L).comp (sim_post L)

include L in
theorem sim_dot_on_even : Sim 2 (dot_on_even PA CA oA) (dot_on_even Side.port Side.core oA) :=
  Sim.ite (fun g => Nat.beq (Nat.land g.tick_phase 1) 0)
    (fun g => Nat.beq (Nat.land g.tick_phase 1) 0) (fun _ => rfl) (sim_dot L)
    (Sim.id.mono (Nat.zero_le _))

include L in
theorem sim_tick : Sim 2 (tick PA CA oA) (tick Side.port Side.core oA) :=
  ((sim_ticked L).comp (sim_dot_on_even L)).comp (sim_crystal L)

include L in
theorem sim_ticks_n : ∀ n, Sim (2 * n) (ticks_n n PA CA oA) (ticks_n n Side.port Side.core oA)
  | 0 => Sim.id
  | n + 1 => (sim_ticks_n n).comp (sim_tick L)

include L in
theorem sim_t_cycle : Sim 4 (t_cycle PA CA oA) (t_cycle Side.port Side.core oA) := by
  have x : Sim 4 (fun g => ticks_n (ticks_per_t g.double_speed) PA CA oA g)
      (fun g => ticks_n (ticks_per_t g.double_speed) Side.port Side.core oA g) :=
    Sim.dep (fun g => g.double_speed) (fun g => g.double_speed)
      (fun v g => ticks_n (ticks_per_t v) PA CA oA g)
      (fun v g => ticks_n (ticks_per_t v) Side.port Side.core oA g)
      (fun v _ => (sim_ticks_n L _).mono (by cases v <;> decide)) (fun _ _ _ _ => rfl)
  exact (sim_counter_t L).comp x

include L in
theorem sim_run_t : ∀ n, Sim (4 * n) (run_t n PA CA oA) (run_t n Side.port Side.core oA)
  | 0 => Sim.id
  | n + 1 => (sim_run_t n).comp (sim_t_cycle L)

include L in
theorem sim_window_double (h4 : γ.j ≤ 4) :
    Sim2 16 (fun g => window_double PA CA oA (reads CA oA) g)
      (fun g => window_double Side.port Side.core oA (reads Side.core oA) g) :=
  (sim_run_t L 4).two.comp (sim_copy_if L h4 true)

include L in
theorem sim_window_single (h4 : γ.j ≤ 4) :
    Sim2 16 (fun g => window_single PA CA oA (reads CA oA) g)
      (fun g => window_single Side.port Side.core oA (reads Side.core oA) g) :=
  (((sim_run_t L 2).two.comp (sim_copy_if L h4 false)).comp (sim_run_t L 2).two).comp (sim_copy_if L h4 true)

include L in
theorem sim_copy_cycle (h4 : γ.j ≤ 4) :
    Sim2 16 (copy_cycle PA CA oA (reads CA oA)) (copy_cycle Side.port Side.core oA (reads Side.core oA)) :=
  Sim2.ite (fun g => g.double_speed) (fun g => g.double_speed) (fun _ => rfl)
    (sim_window_double L h4) (sim_window_single L h4)

include L in
theorem sim_window (h4 : γ.j ≤ 4) : Sim2 16 (window PA CA oA) (window Side.port Side.core oA) :=
  Sim2.dep (copy_cycle_result PA CA oA (reads CA oA))
    (copy_cycle_result Side.port Side.core oA (reads Side.core oA))
    (fun v g => window_done PA v (copy_cycle PA CA oA (reads CA oA) g))
    (fun v g => window_done Side.port v (copy_cycle Side.port Side.core oA (reads Side.core oA) g))
    (fun v _ => (sim_copy_cycle L h4).comp (sim_window_done L v).two)
    (fun c g h two hi => by
      have k := (sim_copy_cycle L h4 c g h two hi).1
      show Nat.beq (copy_cycle Side.port Side.core oA (reads Side.core oA) (M g)).hdma.bytes_left 0 = _
      rw [k]; rfl)

include L in
theorem sim_tail_cycle : Sim 16 (tail_cycle PA CA oA) (tail_cycle Side.port Side.core oA) :=
  (sim_run_t L 4).comp (sim_tail_resumed L)

include L in
theorem body_runs_eq (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 8 < ROOM) :
    body_runs Side.port Side.core (M g) = body_runs PA CA g := by
  have r : Room c := ⟨hi⟩
  haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r
  haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
  exact carry_value (mQuiet c) (body_runs PA CA) (body_runs Side.port Side.core)
    (body_runs (portA (mQuiet c) r) (coreA (mQuiet c) L r))
    (fun x => by
      show body_runs PA (coreM true) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_body_runs _)
    (fun x => by
      show body_runs Side.port ((coreBOf Side.core) true) (Nat.mapC (fun p => Side.toQ p.1) _root_.id x) = _
      exact Nat.GbCycle_body_runs _) g h trivial

/-! ### One state at a time: the speed switch and the resumed CPU -/

/-- `Sim K` at one state. -/
def At (K c : Nat) (g : GM) (fA : GM → GM) (fS : GQ → GQ) : Prop :=
  fS (M g) = M (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

theorem Sim.at_ {K : Nat} {f : GM → GM} {s : GQ → GQ} (x : Sim K f s) (c : Nat) (g : GM)
    (h : Inv c g.ppu) (hi : c + K + 8 < ROOM) : At K c g f s := x c g h hi

theorem At.andThen {a b c : Nat} {g : GM} {f f' : GM → GM} {s s' : GQ → GQ} (x : At a c g f s)
    (y : Sim b f' s') (hi : c + a + b + 8 < ROOM) :
    At (a + b) c g (fun g => f' (f g)) (fun g => s' (s g)) := by
  obtain ⟨e1, c1, l1, u1, h1⟩ := x
  obtain ⟨e2, c2, l2, u2, h2⟩ := y c1 (f g) h1 (by omega)
  refine ⟨?_, c2, by omega, by omega, h2⟩
  show s' (s (M g)) = _
  rw [e1, e2]

theorem At.mono {a b c : Nat} {g : GM} {f : GM → GM} {s : GQ → GQ} (x : At a c g f s) (le : a ≤ b) :
    At b c g f s := by
  obtain ⟨e, c', l, u, h⟩ := x
  exact ⟨e, c', l, by omega, h⟩

include L in
/-- A CPU that cannot reach STOP is clocked, at clock 2 or later. -/
theorem at_complete (h4 : γ.j ≤ 4) (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 8 < ROOM) (two : 2 ≤ c)
    (cm : Ratboy.Cpu.Cpu) (hc : g.cpu = Ratboy.Cpu.abs cm) (cap : ¬ Flip.Capable cm) (v : Nat)
    (hv : v < 256) :
    At 0 c g (fun g => complete_cpu PA CA oA g v) (fun g => complete_cpu Side.port Side.core oA g v) := by
  have r : Room c := ⟨hi⟩
  let m := mLoud c two h4
  haveI := valPort m r; haveI := valCore m L r; haveI := Side.specPort m r; haveI := Side.specCore m L r
  have a : complete_cpu PA CA oA g v = complete_cpu PA (coreM false) oA g v :=
    (Flip.complete_noflip PA CA oA g v (Flip.clock_running PA CA g v cm hc cap hv)).trans
      (irr_complete PA (Flip.noSpeed CA) oA (fun p => p) (fun p _ => p) g v).symm
  have b : complete_cpu Side.port Side.core oA (M g) v = complete_cpu Side.port ((coreBOf Side.core) false) oA (M g) v :=
    (Flip.complete_noflip Side.port Side.core oA (M g) v
      (Flip.clock_running Side.port Side.core (M g) v cm hc cap hv)).trans
      (irr_complete Side.port (Flip.noSpeed Side.core) oA (fun p => p) (fun p _ => p) (M g) v).symm
  have k := carry m (fun g => complete_cpu PA (coreM false) oA g v)
    (fun g => complete_cpu Side.port ((coreBOf Side.core) false) oA g v)
    (fun g => complete_cpu (portA m r) (coreA m L r) oA g v)
    (fun x => Nat.GbCycle_complete_cpu _ _) (fun x => Nat.GbCycle_complete_cpu _ _) g h trivial
  refine ⟨?_, c, Nat.le_refl _, Nat.le_refl _, ?_⟩
  · show complete_cpu Side.port Side.core oA (M g) v = M (complete_cpu PA CA oA g v)
    rw [a, b]
    exact k.1
  · show Inv c (complete_cpu PA CA oA g v).ppu
    rw [a]
    exact k.2.1

include L in
theorem at_resume_run (h4 : γ.j ≤ 4) (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 16 + 8 < ROOM)
    (x : is_stopped g.cpu.phase = false → 2 ≤ c ∧ g.hdma.fetched < 256 ∧
      ∃ cm, g.cpu = Ratboy.Cpu.abs cm ∧ ¬ Flip.Capable cm) :
    At 16 c g (resume_run PA CA oA) (resume_run Side.port Side.core oA) := by
  have eA : ∀ g : GM, resume_run PA CA oA g =
      (match is_stopped g.cpu.phase with
        | true => g
        | false => run_t 4 PA CA oA (complete_cpu PA CA oA g g.hdma.fetched)) := fun _ => rfl
  have eS : ∀ g : GQ, resume_run Side.port Side.core oA g =
      (match is_stopped g.cpu.phase with
        | true => g
        | false => run_t 4 Side.port Side.core oA (complete_cpu Side.port Side.core oA g g.hdma.fetched)) :=
    fun _ => rfl
  have pc : (M g).cpu = g.cpu := rfl
  have pf : (M g).hdma = g.hdma := rfl
  unfold At
  rw [eA, eS, pc, pf]
  cases q : is_stopped g.cpu.phase
  · obtain ⟨two, hv, cm, hc, cap⟩ := x q
    exact (at_complete L h4 c g h (by omega) two cm hc cap _ hv).andThen (sim_run_t L 4) (by omega)
  · exact ⟨rfl, c, Nat.le_refl _, Nat.le_add_right _ _, h⟩

include L in
theorem at_m_cycle_hdma (h4 : γ.j ≤ 4) (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 16 + 8 < ROOM)
    (two : 2 ≤ c) (x : Resumes c g) :
    At 16 c g (m_cycle_hdma PA CA oA) (m_cycle_hdma Side.port Side.core oA) := by
  have eA : ∀ g : GM, m_cycle_hdma PA CA oA g =
      (match g.hdma.copying with
        | true => (match g.hdma.resume with
          | true => resume_run PA CA oA (resume_step PA CA g)
          | false => (match g.hdma.tail with
            | true => tail_cycle PA CA oA g
            | false => window PA CA oA g))
        | false => window PA CA oA (service_start PA CA oA (dma_stepped PA CA g))) := fun _ => rfl
  have eS : ∀ g : GQ, m_cycle_hdma Side.port Side.core oA g =
      (match g.hdma.copying with
        | true => (match g.hdma.resume with
          | true => resume_run Side.port Side.core oA (resume_step Side.port Side.core g)
          | false => (match g.hdma.tail with
            | true => tail_cycle Side.port Side.core oA g
            | false => window Side.port Side.core oA g))
        | false => window Side.port Side.core oA (service_start Side.port Side.core oA (dma_stepped Side.port Side.core g))) :=
    fun _ => rfl
  have pf : (M g).hdma = g.hdma := rfl
  unfold At
  rw [eA, eS, pf]
  cases q : g.hdma.copying
  · obtain ⟨e, c1, l, u, h1⟩ := (sim_service L).at_ c g h (by omega)
    obtain ⟨e2, c2, l2, u2, h2⟩ := sim_window L h4 c1 _ h1 (by omega) (by omega)
    refine ⟨?_, c2, by omega, by omega, h2⟩
    show window Side.port Side.core oA (service_start Side.port Side.core oA (dma_stepped Side.port Side.core (M g))) = _
    have e' : service_start Side.port Side.core oA (dma_stepped Side.port Side.core (M g)) =
        M (service_start PA CA oA (dma_stepped PA CA g)) := e
    rw [e']
    exact e2
  · show At 16 c g
      (fun g' => match g.hdma.resume with
        | true => resume_run PA CA oA (resume_step PA CA g')
        | false => match g.hdma.tail with
          | true => tail_cycle PA CA oA g'
          | false => window PA CA oA g')
      (fun g' => match g.hdma.resume with
        | true => resume_run Side.port Side.core oA (resume_step Side.port Side.core g')
        | false => match g.hdma.tail with
          | true => tail_cycle Side.port Side.core oA g'
          | false => window Side.port Side.core oA g')
    cases q' : g.hdma.resume
    · cases g.hdma.tail
      · exact sim_window L h4 c g h two (by omega)
      · exact (sim_tail_cycle L).at_ c g h (by omega)
    · obtain ⟨e, c1, l, u, h1⟩ := (sim_resume_step L).at_ c g h (by omega)
      have cc : c1 = c := by omega
      subst cc
      have k := at_resume_run L h4 c1 _ h1 (by omega) (x q q')
      refine ⟨?_, k.2⟩
      show resume_run Side.port Side.core oA (resume_step Side.port Side.core (M g)) = _
      have e' : resume_step Side.port Side.core (M g) = M (resume_step PA CA g) := e
      rw [e']
      exact k.1

/-- What the walk `m` gives of the cycle's body. -/
structure Walked (m : Mode c) (g : GM) : Prop where
  woken : woken_cycle Side.port ((coreBOf Side.core) m.quiet) (M g) = M (woken_cycle PA (coreM m.quiet) g)
  atClock : Flip.atClock Side.port ((coreBOf Side.core) m.quiet) oA (M (woken_cycle PA (coreM m.quiet) g)) =
    M (Flip.atClock PA (coreM m.quiet) oA (woken_cycle PA (coreM m.quiet) g))
  byte : Flip.byte Side.port ((coreBOf Side.core) m.quiet) oA (M (woken_cycle PA (coreM m.quiet) g)) =
    Flip.byte PA (coreM m.quiet) oA (woken_cycle PA (coreM m.quiet) g)
  body : body_after Side.port ((coreBOf Side.core) m.quiet) oA (M g) = M (body_after PA (coreM m.quiet) oA g)
  inv : Inv c (body_after PA (coreM m.quiet) oA g).ppu
  kept : m.Q (body_after PA (coreM m.quiet) oA g).ppu

include L in
theorem walked (r : Room c) (m : Mode c) (g : GM) (h : Inv c g.ppu) (q : m.Q g.ppu) :
    Walked m g := by
  haveI := valPort m r; haveI := valCore m L r; haveI := Side.specPort m r; haveI := Side.specCore m L r
  have w := carry m (woken_cycle PA (coreM m.quiet)) (woken_cycle Side.port ((coreBOf Side.core) m.quiet))
    (woken_cycle (portA m r) (coreA m L r))
    (fun x => Nat.GbCycle_woken_cycle _) (fun x => Nat.GbCycle_woken_cycle _) g h q
  have b := carry m (body_after PA (coreM m.quiet) oA) (body_after Side.port ((coreBOf Side.core) m.quiet) oA)
    (body_after (portA m r) (coreA m L r) oA)
    (fun x => Nat.GbCycle_body_after _) (fun x => Nat.GbCycle_body_after _) g h q
  let x := at_ m (woken_cycle PA (coreM m.quiet) g) w.2.1 w.2.2
  have a := atClock_nat (f := Subtype.val) (h := _root_.id) (oX := oA) (oY := oA)
    (xA := portA m r) (xB := PA) (cA := coreA m L r) (cB := coreM m.quiet) x
  have s := atClock_nat (f := fun p : S c m => Side.toQ p.1) (h := _root_.id) (oX := oA) (oY := oA)
    (xA := portA m r) (xB := Side.port) (cA := coreA m L r) (cB := (coreBOf Side.core) m.quiet) x
  have ex : Nat.mapC Subtype.val _root_.id x = woken_cycle PA (coreM m.quiet) g := rfl
  have es : Nat.mapC (fun p : S c m => Side.toQ p.1) _root_.id x =
      M (woken_cycle PA (coreM m.quiet) g) := rfl
  rw [ex] at a
  rw [es] at s
  refine ⟨w.1, ?_, s.2.trans a.2.symm, b.1, b.2.1, b.2.2⟩
  rw [s.1, a.1]
  rfl

include L in
/-- The display unit's speed switch after the walk, on both sides. -/
theorem flip_step (c : Nat) (r : GM) (h : Inv c r.ppu) (hi : c + 8 < ROOM) (two : 2 ≤ c)
    (n : GoodLy.G 0 r.ppu) (d : Bool) :
    Flip.patch Side.core d (M r) = M (Flip.patch CA d r) ∧ @Inv _ g8 c (Flip.patch CA d r).ppu := by
  have cc : r.ppu.ppu.cc.toNat = c := Tail.cc h.2.2
  refine ⟨Side.flip r d h.1 (by omega) (by omega) n, ?_⟩
  unfold Flip.patch
  cases r.double_speed == d
  · have g := h.1
    have room : r.ppu.ppu.cc.toNat + 8 < ROOM := by omega
    have two' : 2 ≤ r.ppu.ppu.cc.toNat := by omega
    exact ⟨L.set_double_speed _ _ g room two' n,
      GoodLy.G_switch _ _ g room,
      Tail.keep h.2.2 (o.set_double_speed _ _) ((congrArg UInt64.toNat (k.set_double_speed _ _)).trans cc)⟩
  · exact ⟨h.1, h.2.1.mono (Nat.le_trans γ.eight (by decide)), h.2.2⟩

set_option maxHeartbeats 2000000 in
omit γ in
include L in
theorem at_body (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv _ g4 c zm.ppu)
    (hi : c + 8 < ROOM) (rd : Ready zm) :
    ∃ γ' : Grade, ((body_after PA CA oA (absGA zm)).double_speed = zm.double_speed → γ' = g4) ∧
      @At _ γ' 0 c (absGA zm) (body_after PA CA oA) (body_after Side.port Side.core oA) := by
  letI : Grade := g4
  have r : Room c := ⟨hi⟩
  have cc : zm.ppu.ppu.cc.toNat = c := (Tail.cc h.2.2)
  generalize hz : absGA zm = z
  have zp : z.ppu = zm.ppu := by rw [← hz]; rfl
  have hz' : Inv c z.ppu := zp ▸ h
  have dzm : z.double_speed = zm.double_speed := by rw [← hz]; rfl
  generalize hw : Clock.dmg_early_wake (Clock.prologue zm) = wm
  have inv : Reach.Inv wm := by
    rw [← hw]
    exact Reach.early_keeps _ (Reach.prologue_keeps _ rd.reach)
  have woke : woken_cycle PA CA z = absGA wm := by
    have a : absG wm = woken_cycle PA CA (absG zm) := by
      rw [← hw, dmg_early_wake_link, prologue_link]
      rfl
    rw [← hz]
    show woken_cycle PA CA (Nat.mapC _root_.id absApu (absG zm)) = Nat.mapC _root_.id absApu (absG wm)
    rw [a]
    exact Nat.GbCycle_woken_cycle (f := _root_.id) (h := absApu) _
  have fa : Flip.Facts PA CA oA (woken_cycle PA CA z) wm.cpu := by
    rw [woke]
    have s := Flip.access_state wm
    dsimp only at s
    exact ⟨s.1, s.2.1, s.2.2⟩
  have nx : (woken_cycle PA CA z).cpu = Ratboy.Cpu.abs wm.cpu := by rw [woke]; rfl
  have nxs : (woken_cycle Side.port Side.core (M z)).cpu = (woken_cycle PA CA z).cpu →
      (woken_cycle Side.port Side.core (M z)).cpu.next = Ratboy.Cpu.absAccess wm.cpu.next := fun e => by
    rw [e, nx]; rfl
  have nxa : (woken_cycle PA CA z).cpu.next = Ratboy.Cpu.absAccess wm.cpu.next := by rw [nx]; rfl
  have dz : (woken_cycle PA CA z).double_speed = z.double_speed := Flip.woken_ds _ _ _
  have dzs : (woken_cycle Side.port Side.core (M z)).double_speed = (M z).double_speed :=
    Flip.woken_ds _ _ _
  by_cases cap : Flip.Capable wm.cpu
  · -- the CPU may switch speed: the silent walk, then the switch by hand
    have calm := Flip.capable_calm wm.cpu inv.step inv.ack cap
    have wk := walked L r (mQuiet c) z hz' trivial
    have eA : body_after PA (coreM true) oA z = body_after PA (Flip.silent CA) oA z :=
      irr_body_after PA (Flip.silent CA) oA (fun p => p) (fun p _ => p) z
    have eS : body_after Side.port ((coreBOf Side.core) true) oA (M z) = body_after Side.port (Flip.silent Side.core) oA (M z) :=
      irr_body_after Side.port (Flip.silent Side.core) oA (fun p => p) (fun p _ => p) (M z)
    have ws : woken_cycle Side.port Side.core (M z) = M (woken_cycle PA CA z) := wk.woken
    have nwa := Flip.read_of_calm (woken_cycle PA CA z) wm.cpu nxa calm
    have nws := Flip.read_of_calm (woken_cycle Side.port Side.core (M z)) wm.cpu
      (nxs (by rw [ws]; rfl)) calm
    have qa := Flip.silent_access PA CA oA (woken_cycle PA CA z) nwa
    have fq : Flip.Facts PA (Flip.silent CA) oA (woken_cycle PA CA z) wm.cpu :=
      ⟨qa.1 ▸ fa.cpu, qa.1 ▸ fa.ds, qa.2 ▸ fa.byte⟩
    have fs : Flip.Facts Side.port (Flip.silent Side.core) oA (woken_cycle Side.port Side.core (M z)) wm.cpu := by
      have x1 : Flip.atClock Side.port (Flip.silent Side.core) oA (woken_cycle Side.port Side.core (M z)) =
          M (Flip.atClock PA (Flip.silent CA) oA (woken_cycle PA CA z)) := by
        have k := wk.atClock
        rw [ws]
        rw [(irr_atClock PA _ oA (fun p => p) (fun p _ => p) _).1.symm,
          (irr_atClock Side.port _ oA (fun p => p) (fun p _ => p) _).1.symm]
        exact k
      have x2 : Flip.byte Side.port (Flip.silent Side.core) oA (woken_cycle Side.port Side.core (M z)) =
          Flip.byte PA (Flip.silent CA) oA (woken_cycle PA CA z) := by
        have k := wk.byte
        rw [ws]
        rw [(irr_atClock PA _ oA (fun p => p) (fun p _ => p) _).2.symm,
          (irr_atClock Side.port _ oA (fun p => p) (fun p _ => p) _).2.symm]
        exact k
      refine ⟨?_, ?_, ?_⟩
      · rw [x1]; exact fq.cpu
      · rw [x1, ws]; exact fq.ds
      · rw [x2]; exact fq.byte
    have sa := Flip.access_calm PA CA oA _ wm.cpu calm nwa fq
    have ss := Flip.access_calm Side.port Side.core oA _ wm.cpu calm nws fs
    rw [dz] at sa
    rw [dzs] at ss
    have ba : body_after PA CA oA z =
        Flip.patch CA z.double_speed (body_after PA (Flip.silent CA) oA z) :=
      Flip.body_split PA CA oA (Flip.silent CA) z rfl rfl rfl (Flip.patch CA z.double_speed)
        (fun x e => Flip.patch_same _ _ _ e) sa
    have bs : body_after Side.port Side.core oA (M z) =
        Flip.patch Side.core z.double_speed (body_after Side.port (Flip.silent Side.core) oA (M z)) :=
      Flip.body_split Side.port Side.core oA (Flip.silent Side.core) (M z) rfl rfl rfl
        (Flip.patch Side.core z.double_speed) (fun x e => Flip.patch_same _ _ _ e) ss
    have walk : body_after Side.port (Flip.silent Side.core) oA (M z) =
        M (body_after PA (Flip.silent CA) oA z) := by
      rw [← eS, ← eA]
      exact wk.body
    have pds : ∀ x : GM, (Flip.patch CA z.double_speed x).double_speed = x.double_speed :=
      fun x => by unfold Flip.patch; split <;> rfl
    by_cases e : (body_after PA (Flip.silent CA) oA z).double_speed = z.double_speed
    · have pa := Flip.patch_same CA z.double_speed (body_after PA (Flip.silent CA) oA z) e
      have ps := Flip.patch_same Side.core z.double_speed (M (body_after PA (Flip.silent CA) oA z)) e
      refine ⟨g4, fun _ => rfl, ?_, c, Nat.le_refl _, Nat.le_refl _, ?_⟩
      · rw [ba, bs, walk, pa, ps]
      · rw [ba, pa, ← eA]; exact wk.inv
    · have chg : (body_after PA CA oA (absGA zm)).double_speed ≠ zm.double_speed := by
        rw [hz, ← dzm, ba, pds]; exact e
      obtain ⟨n, two⟩ := rd.near chg
      rw [cc] at two
      have wk2 := walked L r (mNear c) z hz' (by show GoodLy.G 0 z.ppu; rw [zp]; exact n)
      have f := flip_step L c (body_after PA (Flip.silent CA) oA z) (eA ▸ wk.inv) hi two
        (eA ▸ wk2.kept) z.double_speed
      refine ⟨g8, fun k => absurd ?_ e, ?_, c, Nat.le_refl _, Nat.le_refl _, ?_⟩
      · rw [← dzm, ba, pds] at k; exact k
      · rw [ba, bs, walk]; exact f.1
      · rw [ba]; exact f.2
  · by_cases young : c < 2
    · -- before clock 2: quiet
      have calm := hw ▸ rd.young (by omega)
      have wk := walked L r (mQuiet c) z hz' trivial
      have eA : body_after PA (coreM true) oA z = body_after PA (Flip.silent CA) oA z :=
        irr_body_after PA (Flip.silent CA) oA (fun p => p) (fun p _ => p) z
      have eS : body_after Side.port ((coreBOf Side.core) true) oA (M z) =
          body_after Side.port (Flip.silent Side.core) oA (M z) :=
        irr_body_after Side.port (Flip.silent Side.core) oA (fun p => p) (fun p _ => p) (M z)
      have ws : woken_cycle Side.port Side.core (M z) = M (woken_cycle PA CA z) := wk.woken
      have nwa := Flip.read_of_calm (woken_cycle PA CA z) wm.cpu nxa calm
      have nws := Flip.read_of_calm (woken_cycle Side.port Side.core (M z)) wm.cpu
        (nxs (by rw [ws]; rfl)) calm
      have qa := Flip.silent_access PA CA oA (woken_cycle PA CA z) nwa
      have fq : Flip.Facts PA (Flip.silent CA) oA (woken_cycle PA CA z) wm.cpu :=
        ⟨qa.1 ▸ fa.cpu, qa.1 ▸ fa.ds, qa.2 ▸ fa.byte⟩
      have fs : Flip.Facts Side.port (Flip.silent Side.core) oA (woken_cycle Side.port Side.core (M z)) wm.cpu := by
        have x1 : Flip.atClock Side.port (Flip.silent Side.core) oA (woken_cycle Side.port Side.core (M z)) =
            M (Flip.atClock PA (Flip.silent CA) oA (woken_cycle PA CA z)) := by
          have k := wk.atClock
          rw [ws]
          rw [(irr_atClock PA _ oA (fun p => p) (fun p _ => p) _).1.symm,
            (irr_atClock Side.port _ oA (fun p => p) (fun p _ => p) _).1.symm]
          exact k
        have x2 : Flip.byte Side.port (Flip.silent Side.core) oA (woken_cycle Side.port Side.core (M z)) =
            Flip.byte PA (Flip.silent CA) oA (woken_cycle PA CA z) := by
          have k := wk.byte
          rw [ws]
          rw [(irr_atClock PA _ oA (fun p => p) (fun p _ => p) _).2.symm,
            (irr_atClock Side.port _ oA (fun p => p) (fun p _ => p) _).2.symm]
          exact k
        refine ⟨?_, ?_, ?_⟩
        · rw [x1]; exact fq.cpu
        · rw [x1, ws]; exact fq.ds
        · rw [x2]; exact fq.byte
      have fsl : Flip.Facts Side.port Side.core oA (woken_cycle Side.port Side.core (M z)) wm.cpu := by
        have q := Flip.silent_access Side.port Side.core oA _ nws
        exact ⟨q.1 ▸ fs.cpu, q.1 ▸ fs.ds, q.2 ▸ fs.byte⟩
      have sa := Flip.access_young PA CA oA _ wm.cpu calm cap nwa fa fq
      have ss := Flip.access_young Side.port Side.core oA _ wm.cpu calm cap nws fsl fs
      have ba : body_after PA CA oA z = body_after PA (Flip.silent CA) oA z :=
        Flip.body_split PA CA oA (Flip.silent CA) z rfl rfl rfl (fun x => x) (fun _ _ => rfl) sa
      have bs : body_after Side.port Side.core oA (M z) = body_after Side.port (Flip.silent Side.core) oA (M z) :=
        Flip.body_split Side.port Side.core oA (Flip.silent Side.core) (M z) rfl rfl rfl (fun x => x)
          (fun _ _ => rfl) ss
      refine ⟨g4, fun _ => rfl, ?_, c, Nat.le_refl _, Nat.le_refl _, ?_⟩
      · rw [ba, bs, ← eS, ← eA]; exact wk.body
      · rw [ba, ← eA]; exact wk.inv
    · -- no speed switch in this cycle
      have two : 2 ≤ c := by omega
      have wk := walked L r (mLoud c two (by decide)) z hz' trivial
      have eA : body_after PA (coreM false) oA z = body_after PA (Flip.noSpeed CA) oA z :=
        irr_body_after PA (Flip.noSpeed CA) oA (fun p => p) (fun p _ => p) z
      have eS : body_after Side.port ((coreBOf Side.core) false) oA (M z) =
          body_after Side.port (Flip.noSpeed Side.core) oA (M z) :=
        irr_body_after Side.port (Flip.noSpeed Side.core) oA (fun p => p) (fun p _ => p) (M z)
      have ws : woken_cycle Side.port Side.core (M z) = M (woken_cycle PA CA z) := wk.woken
      have fs : Flip.Facts Side.port Side.core oA (woken_cycle Side.port Side.core (M z)) wm.cpu := by
        have ea : ∀ w : GM, Flip.atClock PA (coreM false) oA w = Flip.atClock PA CA oA w ∧
            Flip.byte PA (coreM false) oA w = Flip.byte PA CA oA w := fun w => by
          have a := irr_atClock PA (Flip.noSpeed CA) oA (fun p => p) (fun p _ => p) w
          have b := Flip.noSpeed_atClock PA CA oA w
          exact ⟨a.1.trans b.1, a.2.trans b.2⟩
        have es : ∀ w : GQ, Flip.atClock Side.port ((coreBOf Side.core) false) oA w = Flip.atClock Side.port Side.core oA w ∧
            Flip.byte Side.port ((coreBOf Side.core) false) oA w = Flip.byte Side.port Side.core oA w := fun w => by
          have a := irr_atClock Side.port (Flip.noSpeed Side.core) oA (fun p => p) (fun p _ => p) w
          have b := Flip.noSpeed_atClock Side.port Side.core oA w
          exact ⟨a.1.trans b.1, a.2.trans b.2⟩
        have x1 : Flip.atClock Side.port Side.core oA (woken_cycle Side.port Side.core (M z)) =
            M (Flip.atClock PA CA oA (woken_cycle PA CA z)) := by
          have k : Flip.atClock Side.port ((coreBOf Side.core) false) oA (M (woken_cycle PA CA z)) =
              M (Flip.atClock PA (coreM false) oA (woken_cycle PA CA z)) := wk.atClock
          rw [ws, ← (es _).1, ← (ea _).1]
          exact k
        have x2 : Flip.byte Side.port Side.core oA (woken_cycle Side.port Side.core (M z)) =
            Flip.byte PA CA oA (woken_cycle PA CA z) := by
          have k : Flip.byte Side.port ((coreBOf Side.core) false) oA (M (woken_cycle PA CA z)) =
              Flip.byte PA (coreM false) oA (woken_cycle PA CA z) := wk.byte
          rw [ws, ← (es _).2, ← (ea _).2]
          exact k
        refine ⟨?_, ?_, ?_⟩
        · rw [x1]; exact fa.cpu
        · rw [x1, ws]; exact fa.ds
        · rw [x2]; exact fa.byte
      have sa := Flip.access_noflip PA CA oA _ wm.cpu cap fa
      have ss := Flip.access_noflip Side.port Side.core oA _ wm.cpu cap fs
      have ba : body_after PA CA oA z = body_after PA (Flip.noSpeed CA) oA z :=
        Flip.body_split PA CA oA (Flip.noSpeed CA) z rfl rfl rfl (fun x => x) (fun _ _ => rfl) sa
      have bs : body_after Side.port Side.core oA (M z) = body_after Side.port (Flip.noSpeed Side.core) oA (M z) :=
        Flip.body_split Side.port Side.core oA (Flip.noSpeed Side.core) (M z) rfl rfl rfl (fun x => x)
          (fun _ _ => rfl) ss
      refine ⟨g4, fun _ => rfl, ?_, c, Nat.le_refl _, Nat.le_refl _, ?_⟩
      · rw [ba, bs, ← eS, ← eA]; exact wk.body
      · rw [ba, ← eA]; exact wk.inv

omit γ in
include L in
/-- A cycle's body that switches no speed leaves the LY event at grade 4, on the model's states. -/
theorem body_G4 (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv _ g4 c zm.ppu)
    (hi : c + 8 < ROOM) (rd : Ready zm)
    (ds : (body_after PA CA oA (absGA zm)).double_speed = zm.double_speed) :
    @Inv _ g4 c (Clock.m_cycle_body zm {}).1.ppu := by
  obtain ⟨γ', hγ, b⟩ := at_body L c zm h hi rd
  have g' : γ' = g4 := hγ ds
  subst g'
  obtain ⟨_, c0, l0, u0, inv0⟩ := b
  have c0c : c0 = c := by omega
  subst c0c
  rw [body_after_real] at inv0
  exact inv0

omit γ in
include L in
theorem at_m_cycle (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv _ g4 c zm.ppu)
    (hi : c + 16 + 8 < ROOM) (rd : Ready zm) :
    @At _ g4 16 c (absGA zm) (m_cycle PA CA oA) (m_cycle Side.port Side.core oA) := by
  letI : Grade := g4
  have cc : zm.ppu.ppu.cc.toNat = c := (Tail.cc h.2.2)
  have hz : Inv c (absGA zm).ppu := h
  have v := body_runs_eq L c (absGA zm) hz (by omega)
  obtain ⟨γ', hγ, b⟩ := at_body L c zm h (by omega) rd
  have run : @At _ g4 16 c (absGA zm)
      (fun g => m_cycle_run PA CA oA (body_after PA CA oA g) (body_runs PA CA (absGA zm)))
      (fun g => m_cycle_run Side.port Side.core oA (body_after Side.port Side.core oA g) (body_runs PA CA (absGA zm))) := by
    cases hb : body_runs PA CA (absGA zm)
    · have g' : γ' = g4 := hγ (body_after_ds (absGA zm) hb)
      subst g'
      obtain ⟨e, c1, l, u, h1⟩ := b
      have c1c : c1 = c := by omega
      subst c1c
      have res : Resumes c1 (body_after PA CA oA (absGA zm)) := cc ▸ rd.resume
      have two : 2 ≤ c1 := cc ▸ rd.hdma hb
      have k := at_m_cycle_hdma L (γ := g4) (by decide) c1 _ h1 (by omega) two res
      refine ⟨?_, k.2⟩
      show m_cycle_hdma Side.port Side.core oA (body_after Side.port Side.core oA (M (absGA zm))) = _
      rw [e]
      exact k.1
    · have t := (At.andThen (γ := γ') b (sim_run_t (γ := γ') L 4) (by omega))
      obtain ⟨e, c', l, u, inv⟩ := t
      -- the T-cycles bring the grade back to 4, seen on the model's states
      let mb := (Clock.m_cycle_body zm {}).1
      have eb : body_after PA CA oA (absGA zm) = absGA mb := by
        have a : absG mb = body_after PA CA (apuOf Ratboy.Apu.Apu) (absG zm) := (body_link zm {}).1
        show body_after PA CA oA (Nat.mapC _root_.id absApu (absG zm)) =
          Nat.mapC _root_.id absApu (absG mb)
        rw [a]
        exact Nat.GbCycle_body_after (f := _root_.id) (h := absApu) _
      obtain ⟨_, c0, l0, u0, inv0⟩ := b
      have inv0' : @Inv _ γ' c0 mb.ppu := by
        have q := inv0
        rw [eb] at q
        exact q
      have c0c : c0 = c := by omega
      have low := ReachG.run_low mb inv0'.1 (by have := (Tail.cc inv0'.2.2); omega)
      have er : (run_t 4 PA CA oA (body_after PA CA oA (absGA zm))).ppu = (Clock.run_t 4 mb).ppu := by
        have sb : SerialBound mb.serial := body_bounded zm {} rd.serial
        have a : absG (Clock.run_t 4 mb) =
            run_t 4 PA CA (apuOf Ratboy.Apu.Apu) (absG mb) := run_t_link 4 mb sb
        have z : absGA (Clock.run_t 4 mb) = run_t 4 PA CA oA (absGA mb) := by
          show Nat.mapC _root_.id absApu (absG (Clock.run_t 4 mb)) =
            run_t 4 PA CA oA (Nat.mapC _root_.id absApu (absG mb))
          rw [a]
          exact (Nat.GbClock_run_t (f := _root_.id) (h := absApu) 4 _).symm
        rw [eb, ← z]
        rfl
      have g4' : GoodLy.G 4 (run_t 4 PA CA oA (body_after PA CA oA (absGA zm))).ppu := by
        rw [er]
        exact low.2.1 8 (inv0'.2.1.mono γ'.eight)
      exact ⟨e, c', l, by omega, inv.1, g4', inv.2.2⟩
  have t := At.andThen (γ := g4) run (sim_m_tail (γ := g4) L) (by omega)
  have eA : ∀ g : GM, m_cycle PA CA oA g =
      m_cycle_tail PA (m_cycle_run PA CA oA (body_after PA CA oA g) (body_runs PA CA g)) :=
    fun _ => rfl
  have eS : ∀ g : GQ, m_cycle Side.port Side.core oA g =
      m_cycle_tail Side.port (m_cycle_run Side.port Side.core oA (body_after Side.port Side.core oA g)
        (body_runs Side.port Side.core g)) := fun _ => rfl
  refine ⟨?_, ?_⟩
  · rw [eS, v, eA]; exact t.1
  · rw [eA]; exact t.2

/-! ### `Gb::cycle` -/

omit γ in
theorem sent_eq (L : Laws) (c : Nat) (g : GM) (h : @Inv _ g4 c g.ppu) (hi : c + 8 < ROOM) :
    m_cycle_sent Side.port Side.core (M g) = m_cycle_sent PA CA g := by
  letI : Grade := g4
  have r : Room c := ⟨hi⟩
  haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r
  haveI := Side.specPort (mQuiet c) r; haveI := Side.specCore (mQuiet c) L r
  haveI : Nat.CoreAgrees (Subtype.val : S c (mQuiet c) → Ppu.Unit) (coreA (mQuiet c) L r) (coreQuiet CA) :=
    valCore (mQuiet c) L r
  haveI : Nat.CoreAgrees (fun p : S c (mQuiet c) => Side.toQ p.1) (coreA (mQuiet c) L r) (coreQuiet Side.core) :=
    Side.specCore (mQuiet c) L r
  exact carry_value (mQuiet c) (m_cycle_sent PA CA) (m_cycle_sent Side.port Side.core)
    (m_cycle_sent (portA (mQuiet c) r) (coreA (mQuiet c) L r))
    (fun x => by
      rw [← irr_sent2 PA CA]
      exact Nat.GbCycle_m_cycle_sent _)
    (fun x => by
      rw [← irr_sent2 Side.port Side.core]
      exact Nat.GbCycle_m_cycle_sent _) g h trivial

/-- The console with both chips as their specifications state them. -/
def absGQ (g : Gb Ppu.Unit Ratboy.Apu.Apu) : GQ := M (absGA g)

/-- Powering up, on the specifications' states. -/
def upQ (g : Gb Ppu.Unit Ratboy.Apu.Apu) (s : GQ) : GQ :=
  GbPower.power_up s (Side.toQ (Ratboy.Gb.power_up g).ppu) (absApu (Ratboy.Gb.power_up g).apu)

omit γ in
/-- **`Gb::cycle` with the real display and sound units is the specification.** `g` is at clock
`c` with room; on the M-cycle where power comes back, the fresh display unit is at `c0`. `Ready` is
asked of the state the M-cycle starts from. The clock moves by at most 16. -/
theorem cycle_link (L : Laws) (g : Gb Ppu.Unit Ratboy.Apu.Apu) (i : Input) (c c0 : Nat)
    (h : @Inv _ g4 c g.ppu) (hi : c + 24 < ROOM) (serial : SerialBound g.serial)
    (up : g.powered = false → i.power = true →
      @Inv _ g4 c0 (Ratboy.Gb.power_up (pressed g i)).ppu ∧ c0 + 24 < ROOM)
    (rd : i.power = true → Ready (Ratboy.Gb.settle (pressed g i) i.power).1) :
    absGQ (Machine.cycle g i).1 =
        GbCycle.cycle Side.port Side.core apuRustOps (upQ (pressed g i)) (absGQ g) i.buttons.toNat i.power ∧
      (Machine.cycle g i).2.serial.map UInt8.toNat =
        (GbCycle.cycle_sent Side.port Side.core (upQ (pressed g i)) (absGQ g)
          i.buttons.toNat i.power).toList ∧
      ∃ c', c' ≤ max c c0 + 16 ∧ @Inv _ g4 c' (Machine.cycle g i).1.ppu := by
  letI : Grade := g4
  obtain ⟨k1, k2⟩ := cycle_link_apu g i serial
  -- the state the M-cycle starts from, on the model side and on the specification's
  let y : GM := buttons_set (absGA g) i.buttons.toNat
  let z : GM := settled (upReal (pressed g i)) y i.power
  have zs : ∃ c1, c1 ≤ max c c0 ∧ c1 + 24 < ROOM ∧ Inv c1 z.ppu ∧
      M z = settled (upQ (pressed g i)) (buttons_set (absGQ g) i.buttons.toNat) i.power := by
    have yp : y.powered = g.powered := rfl
    have e : ∀ {P X : Type} (u : GbCore P X → GbCore P X) (t : GbCore P X),
        settled u t i.power = (match t.powered with
          | true => (match i.power with | true => t | false => cut t)
          | false => (match i.power with | true => u t | false => t)) := fun _ _ => rfl
    have my : M y = buttons_set (absGQ g) i.buttons.toNat := rfl
    have mp : (M y).powered = g.powered := rfl
    rw [← my]
    show ∃ c1, _ ∧ _ ∧ Inv c1 (settled (upReal (pressed g i)) y i.power).ppu ∧
      M (settled (upReal (pressed g i)) y i.power) = settled (upQ (pressed g i)) (M y) i.power
    rw [e, e, yp, mp]
    cases hp : g.powered <;> cases hq : i.power
    · exact ⟨c, Nat.le_max_left _ _, hi, h, rfl⟩
    · obtain ⟨u, room⟩ := up hp hq
      refine ⟨c0, Nat.le_max_right _ _, room, u, ?_⟩
      exact (Nat.GbPower_power_up (f := Side.toQ) (h := _root_.id) y
        (Ratboy.Gb.power_up (pressed g i)).ppu
        (absApu (Ratboy.Gb.power_up (pressed g i)).apu)).symm
    · exact ⟨c, Nat.le_max_left _ _, hi, h, rfl⟩
    · exact ⟨c, Nat.le_max_left _ _, hi, h, rfl⟩
  obtain ⟨c1, le, room, inv, mz⟩ := zs
  have run : At 16 c1 z (powered_cycle PA CA oA i.power) (powered_cycle Side.port Side.core oA i.power) := by
    cases hq : i.power
    · exact ((sim_off L).mono (Nat.zero_le _)).at_ c1 z inv (by omega)
    · have zz : absGA (Ratboy.Gb.settle (pressed g i) i.power).1 = z := by
        show _ = settled (upReal (pressed g i)) y i.power
        have e : ∀ {P X : Type} (u : GbCore P X → GbCore P X) (t : GbCore P X),
            settled u t true = (match t.powered with
              | true => t
              | false => u t) := fun u t => by
          show (match t.powered with | true => t | false => u t) = _
          rfl
        have yp : y.powered = (pressed g i).powered := rfl
        rw [hq, e, yp]
        unfold Ratboy.Gb.settle
        cases (pressed g i).powered
        · show absGA (Ratboy.Gb.power_up (pressed g i)) = upReal (pressed g i) y
          have a : absGA (Ratboy.Gb.power_up (pressed g i)) = Nat.mapC _root_.id absApu
              (GbPower.power_up (absG (pressed g i)) (Ratboy.Gb.power_up (pressed g i)).ppu
                (Ratboy.Gb.power_up (pressed g i)).apu) :=
            congrArg (Nat.mapC _root_.id absApu) (power_up_link (pressed g i))
          rw [a]
          exact (Nat.GbPower_power_up (f := _root_.id) (h := absApu) _ _ _).symm
        · rfl
      have ready := rd hq
      have pz : z.ppu = (Ratboy.Gb.settle (pressed g i) i.power).1.ppu := by rw [← zz]; rfl
      have k := at_m_cycle L c1 _ (pz ▸ inv) (by omega) ready
      rw [zz] at k
      exact k
  have cyc : ∀ {P X : Type} (x : GbPpuPort P) (cr : GbPpuCore P) (o : GbApuOps X)
      (u : GbCore P X → GbCore P X) (t : GbCore P X) (b : Nat),
      GbCycle.cycle x cr o u t b i.power =
        powered_cycle x cr o i.power (settled u (buttons_set t b) i.power) :=
    fun _ _ _ _ _ _ => rfl
  have next : absGA (Machine.cycle g i).1 = powered_cycle PA CA oA i.power z := by
    rw [k1, cyc]
  refine ⟨?_, ?_, ?_⟩
  · show M (absGA (Machine.cycle g i).1) = _
    rw [next, cyc, ← mz]
    exact run.1.symm
  · rw [k2]
    have s : ∀ {P X : Type} (x : GbPpuPort P) (cr : GbPpuCore P) (u : GbCore P X → GbCore P X)
        (t : GbCore P X) (b : Nat), GbCycle.cycle_sent x cr u t b i.power =
          (match i.power with
            | true => m_cycle_sent x cr (settled u (buttons_set t b) i.power)
            | false => Option.none) := fun _ _ _ _ _ => rfl
    rw [s, s, ← mz]
    show (match i.power with | true => m_cycle_sent PA CA z | false => Option.none).toList = _
    cases i.power
    · rfl
    · exact congrArg Option.toList (sent_eq L c1 z inv (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide : 8 ≤ 24) c1) room)).symm
  · obtain ⟨c', l, u, iv⟩ := run.2
    have e : (Machine.cycle g i).1.ppu = (powered_cycle PA CA oA i.power z).ppu :=
      congrArg (fun t : GM => t.ppu) next
    exact ⟨c', Nat.le_trans u (Nat.add_le_add_right le 16), e ▸ iv⟩

end Console

end Ratboy.Machine.Link.Walk
