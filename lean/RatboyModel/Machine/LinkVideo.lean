/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkPpuReal
import RatboyModel.Machine.VideoPair
import RatboyModel.Ppu.AbsVideo
/-! **The picture through the machine link.** `Machine.cycle` with the display unit carries the
picture it draws (`Ppu.Unit.video`, the console's `Output::video`). Here the display state of the
specification is paired with the picture (`toPpuV`), the specification's port and timing core
draw into it (`portV`, `coreV`: `Video.pairPort` and `Video.pairCore` of `portS`, `coreS` and the
picture operations `picS`, the Lean twin of `GbMachineAbs.antt`'s `picture`), and the walk of
`LinkPpuReal.lean` is done again on the paired states (`cycle_link_video`).

`VideoPair.lean` then turns the paired run into `GbCycle.cycle_picture`. -/

namespace Ratboy.Machine.Link.Video

open RatboyModel.Spec RatboyModel.Spec.GbMachine
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.GoodPpu Ratboy.Ppu.PortLink
open Ratboy.Machine.Link.Real (Inv S Mode mQuiet mLoud mNear Room Laws portA coreA valPort valCore
  coreM coreB PA CA oA GM GS Grade g4 g8 toPpu portS coreS specPort specCore Ready Resumes
  irr_atClock irr_resume_step irr_service2 coreQuiet atClock_nat body_after_ds body_after_real
  body_runs_real absGS upS Exact)
open Ratboy.Machine.Link (absG absGA upReal pressed apuOf toBytes portOf coreOf)
open Ratboy.Quick.Behind (ROOM)

/-! ## The picture operations and the paired display state -/

/-- `GbMachineAbs.antt`'s `picture`, arguments cut to the width the code passes. -/
def picS : GbPpuPicture PpuState.PpuState PpuVideo.PpuVideo :=
  { dot := fun p v => PpuPortLcd.dot_picture p.core p.render p.fifo v
    sync_ahead := fun p n v => PpuPort.flush_result (PpuPortLcd.synced p.core (n % 256)) v
    fill := fun v c => { v with frame := List.replicate v.frame.length (c % 65536) } }

/-- The display state with its picture. -/
def toPpuV (u : Ppu.Unit) : PpuState.PpuState × PpuVideo.PpuVideo := (toPpu u, absVideo u.video)

/-- The specification's port, drawing (the console asks for the picture). -/
abbrev portV : GbPpuPort (PpuState.PpuState × PpuVideo.PpuVideo) := pairPort portS picS true

/-- The specification's timing core, drawing. -/
abbrev coreV : GbPpuCore (PpuState.PpuState × PpuVideo.PpuVideo) := pairCore coreS picS

/-- `coreB` with the picture. -/
abbrev coreBV (q : Bool) : GbPpuCore (PpuState.PpuState × PpuVideo.PpuVideo) :=
  { coreV with dot := fun p => p, set_render := fun p _ => p, set_double_speed := fun p _ => p,
               write := bif q then (fun p _ _ => p) else coreV.write,
               sync_ahead := bif q then (fun p _ => p) else coreV.sync_ahead }

theorem paint_video (u : Ppu.Unit) (c : Nat) :
    absVideo (Ppu.Unit.paint u c.toUInt16).video = picS.fill (absVideo u.video) c := by
  have e : c.toUInt16.toNat = c % 65536 := by
    show (UInt16.ofNat c).toNat = _
    simp [UInt16.toNat_ofNat']
  unfold Ppu.Unit.paint absVideo picS
  simp only [Array.toList_replicate, List.map_replicate, List.length_map, Array.length_toList, e]

variable [γ : Grade] {c : Nat} {m : Mode c}

private theorem lcdOk (r : Room c) (u : S c m) : LinkLcdOk.LcdOk u.1.ppu.toCore :=
  good_lcdOk u.1 u.2.1.1 (by have := r.hi; have := u.2.1.2.2.2; omega)

private theorem u8_toNat (x : Nat) : x.toUInt8.toNat = x % 256 := by
  show (UInt8.ofNat x).toNat = _
  simp [UInt8.toNat_ofNat']

variable (L : Laws) (r : Room c) (m)

theorem specPortV :
    Nat.PortAgrees (fun p : S c m => toPpuV p.1) (portA m r) portV := by
  have sp := specPort m r
  constructor
  case cc => intro a; exact sp.cc a
  case irq_cc => intro a; exact sp.irq_cc a
  case irq_lines => intro a; exact Prod.ext (sp.irq_lines a) rfl
  case irq_lines_result => intro a; exact sp.irq_lines_result a
  case take_hdma => intro a; exact Prod.ext (sp.take_hdma a) rfl
  case take_hdma_result => intro a; exact sp.take_hdma_result a
  case vblank_started => intro a; exact sp.vblank_started a
  case lcd_on => intro a; exact sp.lcd_on a
  case hdma_enabled => intro a; exact sp.hdma_enabled a
  case dma_write => intro a i v; exact Prod.ext (sp.dma_write a i v) rfl
  case set_compat => intro a on; exact Prod.ext (sp.set_compat a on) rfl
  case set_halted => intro a on; exact Prod.ext (sp.set_halted a on) rfl
  case set_stopped => intro a on; exact Prod.ext (sp.set_stopped a on) rfl
  case set_hdma_in_progress => intro a on; exact Prod.ext (sp.set_hdma_in_progress a on) rfl
  case disable_hdma => intro a; exact Prod.ext (sp.disable_hdma a) rfl
  case load_palettes => intro a bg obj; exact Prod.ext (sp.load_palettes a bg obj) rfl
  case load_extra_oam => intro a b; exact Prod.ext (sp.load_extra_oam a b) rfl
  case render => intro a; exact sp.render a
  case vram => intro a; exact sp.vram a
  case set_vram => intro a v; exact Prod.ext (sp.set_vram a v) rfl
  case vram_bank => intro a; exact sp.vram_bank a
  case oam => intro a; exact sp.oam a
  case set_oam => intro a v; exact Prod.ext (sp.set_oam a v) rfl
  case paint => intro a x; exact Prod.ext (sp.paint a x) (paint_video a.1 x).symm

theorem coreBV_fst_sync (q : Bool) (x : PpuState.PpuState × PpuVideo.PpuVideo) (n : Nat) :
    ((coreBV q).sync_ahead x n).1 = (coreB q).sync_ahead x.1 n := by
  cases q <;> rfl

theorem coreBV_fst_write (q : Bool) (x : PpuState.PpuState × PpuVideo.PpuVideo) (a v : Nat) :
    ((coreBV q).write x a v).1 = (coreB q).write x.1 a v := by
  cases q <;> rfl

theorem specCoreV :
    Nat.CoreAgrees (fun p : S c m => toPpuV p.1) (coreA m L r) (coreBV m.quiet) := by
  have sc := specCore m L r
  constructor
  case dot => intros; rfl
  case set_render => intros; rfl
  case set_double_speed => intros; rfl
  case sync_ahead =>
    intro a n h
    have h' : n % 256 ≤ 2 := by omega
    have k := (LinkLcdOk.sync_ahead_ok a.1.ppu n.toUInt8 a.1.video (lcdOk r a)).2
    rw [u8_toNat] at k
    refine Prod.ext ((coreBV_fst_sync m.quiet _ n).trans (sc.sync_ahead a n h)) ?_
    show ((coreBV m.quiet).sync_ahead (toPpuV a.1) n).2 = absVideo ((coreA m L r).sync_ahead a n).1.video
    simp only [coreA, coreBV]
    split
    · next j =>
      simp only [j.2, cond_false]
      exact k.symm
    · next j =>
      have t : m.quiet = true := (Bool.not_eq_false _).mp (fun f => j ⟨h', f⟩)
      simp only [t, cond_true]
      rfl
  case write =>
    intro a x v
    refine Prod.ext ((coreBV_fst_write m.quiet _ x v).trans (sc.write a x v)) ?_
    show ((coreBV m.quiet).write (toPpuV a.1) x v).2 = absVideo ((coreA m L r).write a x v).1.video
    simp only [coreA, coreBV]
    split
    · next j => simp only [j, cond_false]; rfl
    · next j =>
      have t : m.quiet = true := (Bool.not_eq_false _).mp j
      simp only [t, cond_true]
      rfl
  case read => intro a x; exact Prod.ext (sc.read a x) rfl
  case read_result => intro a x; exact sc.read_result a x
  case peek => intro a x; exact sc.peek a x
  case oam_bug => intro a x y; exact Prod.ext (sc.oam_bug a x y) rfl
  case hdma_period => intro a; exact Prod.ext (sc.hdma_period a) rfl
  case hdma_period_result => intro a; exact sc.hdma_period_result a
  case enable_hdma => intro a; exact Prod.ext (sc.enable_hdma a) rfl
  case set_oam_dma => intro a on; exact Prod.ext (sc.set_oam_dma a on) rfl
  case oam_read_blocked => intro a; exact Prod.ext (sc.oam_read_blocked a) rfl
  case oam_read_blocked_result => intro a; exact sc.oam_read_blocked_result a
  case oam_write_blocked => intro a; exact Prod.ext (sc.oam_write_blocked a) rfl
  case oam_write_blocked_result => intro a; exact sc.oam_write_blocked_result a


private theorem hi_of (r : Room c) (u : S c m) : u.1.ppu.cc.toNat + 8 < ROOM := by
  have := r.hi; have := u.2.1.2.2.2; omega

private theorem k : Reach.CcLaws Ppu.Unit := Reach.unit_cc
private theorem o : Reach.ObsLaws (P := Ppu.Unit) (fun u => u.ppu.render) := Reach.unit_render

/-! ### The dot and the render switch are not used off the dot chain

Stated by cases where a match takes the dictionaries (a stuck match does not unfold). -/

section Irr
open RatboyModel.Spec.GbDmaMachine RatboyModel.Spec.GbBusMachine RatboyModel.Spec.GbCycle
  RatboyModel.Spec.GbClock

variable {P B : Type} (port : GbPpuPort P) (core : GbPpuCore P) (apu : GbApuOps B)
  (d : P → P) (s : P → Bool → P)

theorem irr_ack_if (g : GbCore P B) (x : Option Nat) :
    ack_if port { core with dot := d, set_render := s } g x = ack_if port core g x := by
  cases x <;> rfl

theorem irr_complete (g : GbCore P B) (v : Nat) :
    complete_cpu port { core with dot := d, set_render := s } apu g v =
      complete_cpu port core apu g v := by
  have e : ∀ x : GbCore P B, clock_cpu port { core with dot := d, set_render := s } x v =
      clock_cpu port core x v := fun _ => rfl
  have e2 : ∀ x : GbCore P B, after_clock port { core with dot := d, set_render := s } apu
      (reads { core with dot := d, set_render := s } apu) x =
      after_clock port core apu (reads core apu) x := fun _ => rfl
  simp only [complete_cpu, acknowledge, irr_ack_if, e, e2]

theorem irr_service_read (a : RatboyModel.Spec.State.Access) (g : GbCore P B) :
    service_read port { core with dot := d, set_render := s } a g = service_read port core a g := by
  cases a <;> rfl

theorem irr_service_data (a : RatboyModel.Spec.State.Access) (g : GbCore P B) :
    service_data port { core with dot := d, set_render := s } apu a g =
      service_data port core apu a g := by
  cases a <;> rfl

theorem irr_service (g : GbCore P B) :
    service_start port { core with dot := d, set_render := s } apu
        (dma_stepped port { core with dot := d, set_render := s } g) =
      service_start port core apu (dma_stepped port core g) := by
  have e : dma_stepped port { core with dot := d, set_render := s } g =
      dma_stepped port core g := rfl
  rw [e]
  simp only [service_start, service_fetch, service_byte, irr_service_read, irr_service_data]

theorem irr_accessed (a : RatboyModel.Spec.State.Access) (b : Bool) (g : GbCore P B) :
    accessed port { core with dot := d, set_render := s } apu a b g =
      accessed port core apu a b g := by
  cases a <;> rfl

theorem irr_access_data (a : RatboyModel.Spec.State.Access) (b : Bool) (g : GbCore P B) :
    access_data port { core with dot := d, set_render := s } apu a b g =
      access_data port core apu a b g := by
  cases a <;> rfl

theorem irr_bug_access (a : RatboyModel.Spec.State.Access) (g : GbCore P B) :
    bug_of_access { core with dot := d, set_render := s } a g = bug_of_access core a g := by
  cases a <;> rfl

theorem irr_bug_idu (x : Option Nat) (g : GbCore P B) :
    bug_of_idu { core with dot := d, set_render := s } x g = bug_of_idu core x g := by
  cases x <;> rfl

theorem irr_bug (a : RatboyModel.Spec.State.Access) (g : GbCore P B) :
    dmg_oam_bug { core with dot := d, set_render := s } a g = dmg_oam_bug core a g := by
  unfold dmg_oam_bug oam_bug_access
  simp only [irr_bug_access, irr_bug_idu]

theorem irr_cpu_access (g : GbCore P B) :
    cpu_access port { core with dot := d, set_render := s } apu g = cpu_access port core apu g := by
  have e : before_access port { core with dot := d, set_render := s } g =
      before_access port core g := rfl
  have e' : dma_stepped port { core with dot := d, set_render := s } g =
      dma_stepped port core g := rfl
  simp only [cpu_access, cpu_access_with, e, e', irr_complete, irr_accessed, irr_access_data, irr_bug]

theorem irr_body_after (g : GbCore P B) :
    body_after port { core with dot := d, set_render := s } apu g = body_after port core apu g := by
  have e : prologue port { core with dot := d, set_render := s } g = prologue port core g := rfl
  have e1 : stall_step port { core with dot := d, set_render := s } (prologue port core g) =
      stall_step port core (prologue port core g) := rfl
  have e2 : woken_cycle port { core with dot := d, set_render := s } g =
      woken_cycle port core g := rfl
  simp only [body_after, body_cpu, e, e1, e2, irr_cpu_access]

theorem irr_sent (g : GbCore P B) :
    m_cycle_sent port { core with dot := d, set_render := s } g = m_cycle_sent port core g := by
  have e : prologue port { core with dot := d, set_render := s } g = prologue port core g := rfl
  have e2 : woken_cycle port { core with dot := d, set_render := s } g =
      woken_cycle port core g := rfl
  have e3 : ∀ x : GbCore P B, RatboyModel.Spec.GbCycle.cpu_access_sent port { core with dot := d, set_render := s } x =
      RatboyModel.Spec.GbCycle.cpu_access_sent port core x := fun x => by
    have a : before_access port { core with dot := d, set_render := s } x =
        before_access port core x := rfl
    simp only [RatboyModel.Spec.GbCycle.cpu_access_sent, a]
  simp only [m_cycle_sent, body_sent, e, e2, e3]

theorem irr_atClock (w : GbCore P B) :
    Flip.atClock port { core with dot := d, set_render := s } apu w = Flip.atClock port core apu w ∧
      Flip.byte port { core with dot := d, set_render := s } apu w = Flip.byte port core apu w := by
  have e : before_access port { core with dot := d, set_render := s } w =
      before_access port core w := rfl
  have e' : dma_stepped port { core with dot := d, set_render := s } w =
      dma_stepped port core w := rfl
  unfold Flip.atClock Flip.byte
  rw [e, e', irr_accessed, irr_access_data, irr_bug]
  exact ⟨rfl, rfl⟩

end Irr

/-! ### Nor the speed switch, the write and the catch-up off the CPU's access -/

section Irr2
open RatboyModel.Spec.GbDmaMachine RatboyModel.Spec.GbBusMachine RatboyModel.Spec.GbCycle

variable {P B : Type} (port : GbPpuPort P) (core : GbPpuCore P) (apu : GbApuOps B)

theorem irr_resume_step (g : GbCore P B) :
    resume_step port (coreQuiet core) g = resume_step port core g := rfl

theorem irr_service2 (g : GbCore P B) :
    service_start port (coreQuiet core) apu (dma_stepped port (coreQuiet core) g) =
      service_start port core apu (dma_stepped port core g) := by
  have e : dma_stepped port (coreQuiet core) g = dma_stepped port core g := rfl
  have r : ∀ (a : RatboyModel.Spec.State.Access) (x : GbCore P B),
      service_read port (coreQuiet core) a x = service_read port core a x := fun a x => by
    cases a <;> rfl
  have d : ∀ (a : RatboyModel.Spec.State.Access) (x : GbCore P B),
      service_data port (coreQuiet core) apu a x = service_data port core apu a x := fun a x => by
    cases a <;> rfl
  rw [e]
  simp only [service_start, service_fetch, service_byte, r, d]

theorem irr_sent2 (g : GbCore P B) :
    m_cycle_sent port (coreQuiet core) g = m_cycle_sent port core g := by
  have e : prologue port (coreQuiet core) g = prologue port core g := rfl
  have e2 : woken_cycle port (coreQuiet core) g = woken_cycle port core g := rfl
  have e3 : ∀ x : GbCore P B, RatboyModel.Spec.GbCycle.cpu_access_sent port (coreQuiet core) x = RatboyModel.Spec.GbCycle.cpu_access_sent port core x :=
    fun x => by
      have a : before_access port (coreQuiet core) x = before_access port core x := rfl
      simp only [RatboyModel.Spec.GbCycle.cpu_access_sent, a]
  simp only [m_cycle_sent, body_sent, e, e2, e3]

end Irr2

/-! ## Console functions that run no dot: naturality twice -/

section Console
open RatboyModel.Spec.ApuState (ApuCore)
open Ratboy.Apu (absApu)

abbrev GV := GbCore (PpuState.PpuState × PpuVideo.PpuVideo) ApuCore

/-- The console with its display state as the specification's. -/
def MV (g : GM) : GV := Nat.mapC toPpuV id g

private instance sameApu {X : Type} (o : GbApuOps X) : Nat.Agrees (id : X → X) o o := by
  constructor <;> intros <;> rfl

/-- The console at `S c m`. -/
private def at_ (m : Mode c) (g : GM) (h : Inv c g.ppu) (q : m.Q g.ppu) :
    GbCore (S c m) ApuCore :=
  Nat.mapC (fun _ => ⟨g.ppu, h, q⟩) id g

/-- A function of the console that commutes with both changes of the display state. -/
private theorem carry (m : Mode c) (fA : GM → GM) (fS : GV → GV)
    (fX : GbCore (S c m) ApuCore → GbCore (S c m) ApuCore)
    (hA : ∀ x, fA (Nat.mapC Subtype.val id x) = Nat.mapC Subtype.val id (fX x))
    (hS : ∀ x, fS (Nat.mapC (fun p => toPpuV p.1) id x) = Nat.mapC (fun p => toPpuV p.1) id (fX x))
    (g : GM) (h : Inv c g.ppu) (q : m.Q g.ppu) :
    fS (MV g) = MV (fA g) ∧ Inv c (fA g).ppu ∧ m.Q (fA g).ppu := by
  have a : fA g = Nat.mapC Subtype.val id (fX (at_ m g h q)) := hA (at_ m g h q)
  have b : fS (MV g) = Nat.mapC (fun p => toPpuV p.1) id (fX (at_ m g h q)) := hS (at_ m g h q)
  refine ⟨?_, ?_⟩
  · rw [b, a]; rfl
  · rw [a]; exact (fX (at_ m g h q)).ppu.2

/-- The same for a value read off the console. -/
private theorem carry_value {α : Type} (m : Mode c) (fA : GM → α) (fS : GV → α)
    (fX : GbCore (S c m) ApuCore → α)
    (hA : ∀ x, fA (Nat.mapC Subtype.val id x) = fX x)
    (hS : ∀ x, fS (Nat.mapC (fun p => toPpuV p.1) id x) = fX x)
    (g : GM) (h : Inv c g.ppu) (q : m.Q g.ppu) : fS (MV g) = fA g :=
  (hS (at_ m g h q)).trans (hA (at_ m g h q)).symm

/-! ## Simulation with the clock budget -/

/-- `fS` follows `fA` from the states at any clock with room, and moves the clock by at most `K`. -/
def Sim (K : Nat) (fA : GM → GM) (fS : GV → GV) : Prop :=
  ∀ (c : Nat) (g : GM), Inv c g.ppu → c + K + 8 < ROOM →
    fS (MV g) = MV (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

theorem Sim.comp {a b : Nat} {f f' : GM → GM} {s s' : GV → GV} (x : Sim a f s) (y : Sim b f' s') :
    Sim (a + b) (fun g => f' (f g)) (fun g => s' (s g)) := by
  intro c g h hi
  obtain ⟨e1, c1, l1, u1, h1⟩ := x c g h (by omega)
  obtain ⟨e2, c2, l2, u2, h2⟩ := y c1 (f g) h1 (by omega)
  refine ⟨?_, c2, by omega, by omega, h2⟩
  show s' (s (MV g)) = _
  rw [e1, e2]

theorem Sim.mono {a b : Nat} {f : GM → GM} {s : GV → GV} (x : Sim a f s) (le : a ≤ b) :
    Sim b f s := by
  intro c g h hi
  obtain ⟨e, c', l, u, h'⟩ := x c g h (by omega)
  exact ⟨e, c', l, by omega, h'⟩

theorem Sim.id : Sim 0 (fun g => g) (fun g => g) :=
  fun c _ h _ => ⟨rfl, c, Nat.le_refl _, Nat.le_refl _, h⟩

/-- A branch or a number read off the state, the same on both sides. -/
theorem Sim.dep {α : Type} {K : Nat} (dA : GM → α) (dS : GV → α) (f : α → GM → GM)
    (s : α → GV → GV) (x : ∀ v, (∃ g, dA g = v) → Sim K (f v) (s v))
    (d : ∀ (c : Nat) (g : GM), Inv c g.ppu → c + K + 8 < ROOM → dS (MV g) = dA g) :
    Sim K (fun g => f (dA g) g) (fun g => s (dS g) g) := by
  intro c g h hi
  have e := d c g h hi
  obtain ⟨k, r⟩ := x (dA g) ⟨g, rfl⟩ c g h hi
  refine ⟨?_, r⟩
  show s (dS (MV g)) (MV g) = _
  rw [e, k]

/-- `Sim` from clock 2 on: what HDMA's copy needs, which writes VRAM. -/
def Sim2 (K : Nat) (fA : GM → GM) (fS : GV → GV) : Prop :=
  ∀ (c : Nat) (g : GM), Inv c g.ppu → 2 ≤ c → c + K + 8 < ROOM →
    fS (MV g) = MV (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

theorem Sim.two {K : Nat} {f : GM → GM} {s : GV → GV} (x : Sim K f s) : Sim2 K f s :=
  fun c g h _ hi => x c g h hi

theorem Sim2.comp {a b : Nat} {f f' : GM → GM} {s s' : GV → GV} (x : Sim2 a f s)
    (y : Sim2 b f' s') : Sim2 (a + b) (fun g => f' (f g)) (fun g => s' (s g)) := by
  intro c g h two hi
  obtain ⟨e1, c1, l1, u1, h1⟩ := x c g h two (by omega)
  obtain ⟨e2, c2, l2, u2, h2⟩ := y c1 (f g) h1 (by omega) (by omega)
  refine ⟨?_, c2, by omega, by omega, h2⟩
  show s' (s (MV g)) = _
  rw [e1, e2]

theorem Sim2.dep {α : Type} {K : Nat} (dA : GM → α) (dS : GV → α) (f : α → GM → GM)
    (s : α → GV → GV) (x : ∀ v, (∃ g, dA g = v) → Sim2 K (f v) (s v))
    (d : ∀ (c : Nat) (g : GM), Inv c g.ppu → 2 ≤ c → c + K + 8 < ROOM → dS (MV g) = dA g) :
    Sim2 K (fun g => f (dA g) g) (fun g => s (dS g) g) := by
  intro c g h two hi
  have e := d c g h two hi
  obtain ⟨k, r⟩ := x (dA g) ⟨g, rfl⟩ c g h two hi
  refine ⟨?_, r⟩
  show s (dS (MV g)) (MV g) = _
  rw [e, k]

theorem Sim2.ite {K : Nat} {a b : GM → GM} {a' b' : GV → GV} (q : GM → Bool) (q' : GV → Bool)
    (e : ∀ g, q' (MV g) = q g) (x : Sim2 K a a') (y : Sim2 K b b') :
    Sim2 K (fun g => match q g with | true => a g | false => b g)
      (fun g => match q' g with | true => a' g | false => b' g) := by
  refine Sim2.dep q q' (fun v g => match v with | true => a g | false => b g)
    (fun v g => match v with | true => a' g | false => b' g) (fun v _ => ?_)
    (fun _ g _ _ _ => e g)
  cases v
  · exact y
  · exact x

/-! ### The dot -/

include L in
theorem dot_step (u : Ppu.Unit) (h : Inv c u) (hi : c + 2 + 8 < ROOM) :
    coreV.dot (toPpuV u) = toPpuV (DmaPpu.dot u) ∧
      ∃ c', c ≤ c' ∧ c' ≤ c + 2 ∧ Inv c' (DmaPpu.dot u) := by
  have rm : Room c := ⟨Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.le_add_right c 2) 8) hi⟩
  obtain ⟨e, r⟩ := Real.dot_step L u h hi
  refine ⟨Prod.ext e ?_, r⟩
  have ok : LinkLcdOk.LcdOk u.ppu.toCore := lcdOk rm (⟨u, h, trivial⟩ : S c (mQuiet c))
  exact (LinkLcdOk.dot_ok u.ppu u.video ok).2.2.1.symm

/-! ### The functions below the dot -/

theorem Sim.still {fA : GM → GM} {fS : GV → GV}
    (h : ∀ c, Room c → ∃ fX : GbCore (S c (mQuiet c)) ApuCore → GbCore (S c (mQuiet c)) ApuCore,
      (∀ x, fA (Nat.mapC Subtype.val _root_.id x) = Nat.mapC Subtype.val _root_.id (fX x)) ∧
      (∀ x, fS (Nat.mapC (fun p => toPpuV p.1) _root_.id x) =
        Nat.mapC (fun p => toPpuV p.1) _root_.id (fX x))) : Sim 0 fA fS := by
  intro c g hi room
  obtain ⟨fX, a, b⟩ := h c ⟨by omega⟩
  have k := carry (mQuiet c) fA fS fX a b g hi trivial
  exact ⟨k.1, c, Nat.le_refl _, Nat.le_refl _, k.2.1⟩

abbrev PA : GbPpuPort Ppu.Unit := portOf Ppu.Unit
abbrev CA : GbPpuCore Ppu.Unit := coreOf Ppu.Unit
abbrev oA : GbApuOps ApuCore := apuRustOps

open RatboyModel.Spec.GbClock RatboyModel.Spec.GbDmaMachine RatboyModel.Spec.GbBusMachine
  RatboyModel.Spec.GbCycle

include L in
theorem sim_post : Sim 0 (fun g => apu_dot oA (frame_dot PA (take_ppu_irqs PA g))) (fun g => apu_dot oA (frame_dot portV (take_ppu_irqs portV g))) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
    refine ⟨fun g => apu_dot oA (frame_dot (portA (mQuiet c) r) (take_ppu_irqs (portA (mQuiet c) r) g)), fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => apu_dot oA (frame_dot PA (take_ppu_irqs PA g))) (Nat.mapC Subtype.val _root_.id x) = _
      exact (congrArg _ ((congrArg _ (Nat.GbClock_take_ppu_irqs _)).trans (Nat.GbClock_frame_dot _))).trans (Nat.GbClock_apu_dot _)
    · show (fun g : GV => apu_dot oA (frame_dot portV (take_ppu_irqs portV g))) (Nat.mapC (fun p => toPpuV p.1) _root_.id x) = _
      exact (congrArg _ ((congrArg _ (Nat.GbClock_take_ppu_irqs _)).trans (Nat.GbClock_frame_dot _))).trans (Nat.GbClock_apu_dot _)

include L in
theorem sim_ticked : Sim 0 (fun g => GbClock.ticked g) (fun g => GbClock.ticked g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
    refine ⟨fun g => GbClock.ticked g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => GbClock.ticked g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbClock_ticked _
    · show (fun g : GV => GbClock.ticked g) (Nat.mapC (fun p => toPpuV p.1) _root_.id x) = _
      exact Nat.GbClock_ticked _

include L in
theorem sim_crystal : Sim 0 (fun g => crystal g) (fun g => crystal g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
    refine ⟨fun g => crystal g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => crystal g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbClock_crystal _
    · show (fun g : GV => crystal g) (Nat.mapC (fun p => toPpuV p.1) _root_.id x) = _
      exact Nat.GbClock_crystal _

include L in
theorem sim_counter_t : Sim 0 (fun g => counter_t g) (fun g => counter_t g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
    refine ⟨fun g => counter_t g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => counter_t g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbClock_counter_t _
    · show (fun g : GV => counter_t g) (Nat.mapC (fun p => toPpuV p.1) _root_.id x) = _
      exact Nat.GbClock_counter_t _

include L in
theorem sim_copy_if (h4 : γ.j ≤ 4) (b : Bool) : Sim2 0 (fun g => copy_if PA CA (reads CA oA) g b) (fun g => copy_if portV coreV (reads coreV oA) g b) := by
  intro c g hi two room
  have r : Room c := ⟨by omega⟩
  haveI := valPort (mLoud c two h4) r; haveI := valCore (mLoud c two h4) L r
  haveI := specPortV (mLoud c two h4) r; haveI := specCoreV (mLoud c two h4) L r
  have k := carry (mLoud c two h4) (fun g => copy_if PA CA (reads CA oA) g b)
    (fun g => copy_if portV coreV (reads coreV oA) g b)
    (fun g => copy_if (portA (mLoud c two h4) r) (coreA (mLoud c two h4) L r)
      (reads (coreA (mLoud c two h4) L r) oA) g b)
    (fun x => by
      show copy_if PA (coreM false) (reads (coreM false) oA) (Nat.mapC Subtype.val _root_.id x) b = _
      exact Nat.GbDmaMachine_copy_if _ _)
    (fun x => by
      show copy_if portV (coreBV false) (reads (coreBV false) oA)
        (Nat.mapC (fun p => toPpuV p.1) _root_.id x) b = _
      exact Nat.GbDmaMachine_copy_if _ _) g hi trivial
  exact ⟨k.1, c, Nat.le_refl _, Nat.le_refl _, k.2.1⟩

include L in
theorem sim_window_done (b : Bool) : Sim 0 (fun g => window_done PA b g) (fun g => window_done portV b g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
    refine ⟨fun g => window_done (portA (mQuiet c) r) b g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => window_done PA b g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_window_done _ _
    · show (fun g : GV => window_done portV b g) (Nat.mapC (fun p => toPpuV p.1) _root_.id x) = _
      exact Nat.GbCycle_window_done _ _

include L in
theorem sim_tail_resumed : Sim 0 (fun g => tail_resumed (hdma_finish PA g)) (fun g => tail_resumed (hdma_finish portV g)) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
    refine ⟨fun g => tail_resumed (hdma_finish (portA (mQuiet c) r) g), fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => tail_resumed (hdma_finish PA g)) (Nat.mapC Subtype.val _root_.id x) = _
      exact (congrArg _ (Nat.GbDmaMachine_hdma_finish _)).trans (Nat.GbCycle_tail_resumed _)
    · show (fun g : GV => tail_resumed (hdma_finish portV g)) (Nat.mapC (fun p => toPpuV p.1) _root_.id x) = _
      exact (congrArg _ (Nat.GbDmaMachine_hdma_finish _)).trans (Nat.GbCycle_tail_resumed _)

include L in
theorem sim_resume_step : Sim 0 (fun g => resume_step PA CA g) (fun g => resume_step portV coreV g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
    refine ⟨fun g => resume_step (portA (mQuiet c) r) (coreA (mQuiet c) L r) g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => resume_step PA (coreM true) g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_resume_step _
    · show (fun g : GV => resume_step portV (coreBV true) g) (Nat.mapC (fun p => toPpuV p.1) _root_.id x) = _
      exact Nat.GbCycle_resume_step _

include L in
theorem sim_service : Sim 0 (fun g => service_start PA CA oA (dma_stepped PA CA g)) (fun g => service_start portV coreV oA (dma_stepped portV coreV g)) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
    haveI : Nat.CoreAgrees (Subtype.val : S c (mQuiet c) → Ppu.Unit) (coreA (mQuiet c) L r) (coreQuiet CA) :=
      valCore (mQuiet c) L r
    haveI : Nat.CoreAgrees (fun p : S c (mQuiet c) => toPpuV p.1) (coreA (mQuiet c) L r) (coreQuiet coreV) :=
      specCoreV (mQuiet c) L r
    refine ⟨fun g => service_start (portA (mQuiet c) r) (coreA (mQuiet c) L r) oA (dma_stepped (portA (mQuiet c) r) (coreA (mQuiet c) L r) g), fun x => ?_, fun x => ?_⟩
    · show _ = _
      rw [← irr_service2 PA CA oA]
      exact (congrArg _ (Nat.GbCycle_dma_stepped _)).trans (Nat.GbCycle_service_start _)
    · show _ = _
      rw [← irr_service2 portV coreV oA]
      exact (congrArg _ (Nat.GbCycle_dma_stepped _)).trans (Nat.GbCycle_service_start _)

include L in
theorem sim_m_tail : Sim 0 (fun g => m_cycle_tail PA g) (fun g => m_cycle_tail portV g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
    refine ⟨fun g => m_cycle_tail (portA (mQuiet c) r) g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => m_cycle_tail PA g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbClock_m_cycle_tail _
    · show (fun g : GV => m_cycle_tail portV g) (Nat.mapC (fun p => toPpuV p.1) _root_.id x) = _
      exact Nat.GbClock_m_cycle_tail _

include L in
theorem sim_buttons (b : Nat) : Sim 0 (fun g => buttons_set g b) (fun g => buttons_set g b) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
    refine ⟨fun g => buttons_set g b, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => buttons_set g b) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_buttons_set _ _
    · show (fun g : GV => buttons_set g b) (Nat.mapC (fun p => toPpuV p.1) _root_.id x) = _
      exact Nat.GbCycle_buttons_set _ _

include L in
theorem sim_cut : Sim 0 (fun g => cut g) (fun g => cut g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
    refine ⟨fun g => cut g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => cut g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_cut _
    · show (fun g : GV => cut g) (Nat.mapC (fun p => toPpuV p.1) _root_.id x) = _
      exact Nat.GbCycle_cut _

include L in
theorem sim_off : Sim 0 (fun g => off_cycle g) (fun g => off_cycle g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
    refine ⟨fun g => off_cycle g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => off_cycle g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_off_cycle _
    · show (fun g : GV => off_cycle g) (Nat.mapC (fun p => toPpuV p.1) _root_.id x) = _
      exact Nat.GbCycle_off_cycle _

open RatboyModel.Spec.GbDma (ticks_per_t)
open RatboyModel.Spec.Step (is_stopped)

/-! ### The dot chain -/

theorem Sim.ite {K : Nat} {a b : GM → GM} {a' b' : GV → GV} (q : GM → Bool) (q' : GV → Bool)
    (e : ∀ g, q' (MV g) = q g) (x : Sim K a a') (y : Sim K b b') :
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
    (fun g => { g with ppu := coreV.dot g.ppu }) := by
  intro c g h hi
  obtain ⟨e, r⟩ := dot_step L g.ppu h hi
  refine ⟨?_, r⟩
  show { MV g with ppu := coreV.dot (toPpuV g.ppu) } = MV { g with ppu := DmaPpu.dot g.ppu }
  rw [e]; rfl

include L in
theorem sim_dot : Sim 2 (dot PA CA oA) (dot portV coreV oA) :=
  (sim_dotStep L).comp (sim_post L)

include L in
theorem sim_dot_on_even : Sim 2 (dot_on_even PA CA oA) (dot_on_even portV coreV oA) :=
  Sim.ite (fun g => Nat.beq (Nat.land g.tick_phase 1) 0)
    (fun g => Nat.beq (Nat.land g.tick_phase 1) 0) (fun _ => rfl) (sim_dot L)
    (Sim.id.mono (Nat.zero_le _))

include L in
theorem sim_tick : Sim 2 (tick PA CA oA) (tick portV coreV oA) :=
  ((sim_ticked L).comp (sim_dot_on_even L)).comp (sim_crystal L)

include L in
theorem sim_ticks_n : ∀ n, Sim (2 * n) (ticks_n n PA CA oA) (ticks_n n portV coreV oA)
  | 0 => Sim.id
  | n + 1 => (sim_ticks_n n).comp (sim_tick L)

include L in
theorem sim_t_cycle : Sim 4 (t_cycle PA CA oA) (t_cycle portV coreV oA) := by
  have x : Sim 4 (fun g => ticks_n (ticks_per_t g.double_speed) PA CA oA g)
      (fun g => ticks_n (ticks_per_t g.double_speed) portV coreV oA g) :=
    Sim.dep (fun g => g.double_speed) (fun g => g.double_speed)
      (fun v g => ticks_n (ticks_per_t v) PA CA oA g)
      (fun v g => ticks_n (ticks_per_t v) portV coreV oA g)
      (fun v _ => (sim_ticks_n L _).mono (by cases v <;> decide)) (fun _ _ _ _ => rfl)
  exact (sim_counter_t L).comp x

include L in
theorem sim_run_t : ∀ n, Sim (4 * n) (run_t n PA CA oA) (run_t n portV coreV oA)
  | 0 => Sim.id
  | n + 1 => (sim_run_t n).comp (sim_t_cycle L)

include L in
theorem sim_window_double (h4 : γ.j ≤ 4) :
    Sim2 16 (fun g => window_double PA CA oA (reads CA oA) g)
      (fun g => window_double portV coreV oA (reads coreV oA) g) :=
  (sim_run_t L 4).two.comp (sim_copy_if L h4 true)

include L in
theorem sim_window_single (h4 : γ.j ≤ 4) :
    Sim2 16 (fun g => window_single PA CA oA (reads CA oA) g)
      (fun g => window_single portV coreV oA (reads coreV oA) g) :=
  (((sim_run_t L 2).two.comp (sim_copy_if L h4 false)).comp (sim_run_t L 2).two).comp (sim_copy_if L h4 true)

include L in
theorem sim_copy_cycle (h4 : γ.j ≤ 4) :
    Sim2 16 (copy_cycle PA CA oA (reads CA oA)) (copy_cycle portV coreV oA (reads coreV oA)) :=
  Sim2.ite (fun g => g.double_speed) (fun g => g.double_speed) (fun _ => rfl)
    (sim_window_double L h4) (sim_window_single L h4)

include L in
theorem sim_window (h4 : γ.j ≤ 4) : Sim2 16 (window PA CA oA) (window portV coreV oA) :=
  Sim2.dep (copy_cycle_result PA CA oA (reads CA oA))
    (copy_cycle_result portV coreV oA (reads coreV oA))
    (fun v g => window_done PA v (copy_cycle PA CA oA (reads CA oA) g))
    (fun v g => window_done portV v (copy_cycle portV coreV oA (reads coreV oA) g))
    (fun v _ => (sim_copy_cycle L h4).comp (sim_window_done L v).two)
    (fun c g h two hi => by
      have k := (sim_copy_cycle L h4 c g h two hi).1
      show Nat.beq (copy_cycle portV coreV oA (reads coreV oA) (MV g)).hdma.bytes_left 0 = _
      rw [k]; rfl)

include L in
theorem sim_tail_cycle : Sim 16 (tail_cycle PA CA oA) (tail_cycle portV coreV oA) :=
  (sim_run_t L 4).comp (sim_tail_resumed L)

include L in
theorem body_runs_eq (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 8 < ROOM) :
    body_runs portV coreV (MV g) = body_runs PA CA g := by
  have r : Room c := ⟨hi⟩
  haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r
  haveI := specPortV (mQuiet c) r; haveI := specCoreV (mQuiet c) L r
  exact carry_value (mQuiet c) (body_runs PA CA) (body_runs portV coreV)
    (body_runs (portA (mQuiet c) r) (coreA (mQuiet c) L r))
    (fun x => by
      show body_runs PA (coreM true) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_body_runs _)
    (fun x => by
      show body_runs portV (coreBV true) (Nat.mapC (fun p => toPpuV p.1) _root_.id x) = _
      exact Nat.GbCycle_body_runs _) g h trivial

/-! ### One state at a time: the speed switch and the resumed CPU -/

/-- `Sim K` at one state. -/
def At (K c : Nat) (g : GM) (fA : GM → GM) (fS : GV → GV) : Prop :=
  fS (MV g) = MV (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

theorem Sim.at_ {K : Nat} {f : GM → GM} {s : GV → GV} (x : Sim K f s) (c : Nat) (g : GM)
    (h : Inv c g.ppu) (hi : c + K + 8 < ROOM) : At K c g f s := x c g h hi

theorem At.andThen {a b c : Nat} {g : GM} {f f' : GM → GM} {s s' : GV → GV} (x : At a c g f s)
    (y : Sim b f' s') (hi : c + a + b + 8 < ROOM) :
    At (a + b) c g (fun g => f' (f g)) (fun g => s' (s g)) := by
  obtain ⟨e1, c1, l1, u1, h1⟩ := x
  obtain ⟨e2, c2, l2, u2, h2⟩ := y c1 (f g) h1 (by omega)
  refine ⟨?_, c2, by omega, by omega, h2⟩
  show s' (s (MV g)) = _
  rw [e1, e2]

theorem At.mono {a b c : Nat} {g : GM} {f : GM → GM} {s : GV → GV} (x : At a c g f s) (le : a ≤ b) :
    At b c g f s := by
  obtain ⟨e, c', l, u, h⟩ := x
  exact ⟨e, c', l, by omega, h⟩

include L in
/-- A CPU that cannot reach STOP is clocked, at clock 2 or later. -/
theorem at_complete (h4 : γ.j ≤ 4) (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 8 < ROOM) (two : 2 ≤ c)
    (cm : Ratboy.Cpu.Cpu) (hc : g.cpu = Ratboy.Cpu.abs cm) (cap : ¬ Flip.Capable cm) (v : Nat)
    (hv : v < 256) :
    At 0 c g (fun g => complete_cpu PA CA oA g v) (fun g => complete_cpu portV coreV oA g v) := by
  have r : Room c := ⟨hi⟩
  let m := mLoud c two h4
  haveI := valPort m r; haveI := valCore m L r; haveI := specPortV m r; haveI := specCoreV m L r
  have a : complete_cpu PA CA oA g v = complete_cpu PA (coreM false) oA g v :=
    (Flip.complete_noflip PA CA oA g v (Flip.clock_running PA CA g v cm hc cap hv)).trans
      (irr_complete PA (Flip.noSpeed CA) oA (fun p => p) (fun p _ => p) g v).symm
  have b : complete_cpu portV coreV oA (MV g) v = complete_cpu portV (coreBV false) oA (MV g) v :=
    (Flip.complete_noflip portV coreV oA (MV g) v
      (Flip.clock_running portV coreV (MV g) v cm hc cap hv)).trans
      (irr_complete portV (Flip.noSpeed coreV) oA (fun p => p) (fun p _ => p) (MV g) v).symm
  have k := carry m (fun g => complete_cpu PA (coreM false) oA g v)
    (fun g => complete_cpu portV (coreBV false) oA g v)
    (fun g => complete_cpu (portA m r) (coreA m L r) oA g v)
    (fun x => Nat.GbCycle_complete_cpu _ _) (fun x => Nat.GbCycle_complete_cpu _ _) g h trivial
  refine ⟨?_, c, Nat.le_refl _, Nat.le_refl _, ?_⟩
  · show complete_cpu portV coreV oA (MV g) v = MV (complete_cpu PA CA oA g v)
    rw [a, b]
    exact k.1
  · show Inv c (complete_cpu PA CA oA g v).ppu
    rw [a]
    exact k.2.1

include L in
theorem at_resume_run (h4 : γ.j ≤ 4) (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 16 + 8 < ROOM)
    (x : is_stopped g.cpu.phase = false → 2 ≤ c ∧ g.hdma.fetched < 256 ∧
      ∃ cm, g.cpu = Ratboy.Cpu.abs cm ∧ ¬ Flip.Capable cm) :
    At 16 c g (resume_run PA CA oA) (resume_run portV coreV oA) := by
  have eA : ∀ g : GM, resume_run PA CA oA g =
      (match is_stopped g.cpu.phase with
        | true => g
        | false => run_t 4 PA CA oA (complete_cpu PA CA oA g g.hdma.fetched)) := fun _ => rfl
  have eS : ∀ g : GV, resume_run portV coreV oA g =
      (match is_stopped g.cpu.phase with
        | true => g
        | false => run_t 4 portV coreV oA (complete_cpu portV coreV oA g g.hdma.fetched)) :=
    fun _ => rfl
  have pc : (MV g).cpu = g.cpu := rfl
  have pf : (MV g).hdma = g.hdma := rfl
  unfold At
  rw [eA, eS, pc, pf]
  cases q : is_stopped g.cpu.phase
  · obtain ⟨two, hv, cm, hc, cap⟩ := x q
    exact (at_complete L h4 c g h (by omega) two cm hc cap _ hv).andThen (sim_run_t L 4) (by omega)
  · exact ⟨rfl, c, Nat.le_refl _, Nat.le_add_right _ _, h⟩

include L in
theorem at_m_cycle_hdma (h4 : γ.j ≤ 4) (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 16 + 8 < ROOM)
    (two : 2 ≤ c) (x : Resumes c g) :
    At 16 c g (m_cycle_hdma PA CA oA) (m_cycle_hdma portV coreV oA) := by
  have eA : ∀ g : GM, m_cycle_hdma PA CA oA g =
      (match g.hdma.copying with
        | true => (match g.hdma.resume with
          | true => resume_run PA CA oA (resume_step PA CA g)
          | false => (match g.hdma.tail with
            | true => tail_cycle PA CA oA g
            | false => window PA CA oA g))
        | false => window PA CA oA (service_start PA CA oA (dma_stepped PA CA g))) := fun _ => rfl
  have eS : ∀ g : GV, m_cycle_hdma portV coreV oA g =
      (match g.hdma.copying with
        | true => (match g.hdma.resume with
          | true => resume_run portV coreV oA (resume_step portV coreV g)
          | false => (match g.hdma.tail with
            | true => tail_cycle portV coreV oA g
            | false => window portV coreV oA g))
        | false => window portV coreV oA (service_start portV coreV oA (dma_stepped portV coreV g))) :=
    fun _ => rfl
  have pf : (MV g).hdma = g.hdma := rfl
  unfold At
  rw [eA, eS, pf]
  cases q : g.hdma.copying
  · obtain ⟨e, c1, l, u, h1⟩ := (sim_service L).at_ c g h (by omega)
    obtain ⟨e2, c2, l2, u2, h2⟩ := sim_window L h4 c1 _ h1 (by omega) (by omega)
    refine ⟨?_, c2, by omega, by omega, h2⟩
    show window portV coreV oA (service_start portV coreV oA (dma_stepped portV coreV (MV g))) = _
    have e' : service_start portV coreV oA (dma_stepped portV coreV (MV g)) =
        MV (service_start PA CA oA (dma_stepped PA CA g)) := e
    rw [e']
    exact e2
  · show At 16 c g
      (fun g' => match g.hdma.resume with
        | true => resume_run PA CA oA (resume_step PA CA g')
        | false => match g.hdma.tail with
          | true => tail_cycle PA CA oA g'
          | false => window PA CA oA g')
      (fun g' => match g.hdma.resume with
        | true => resume_run portV coreV oA (resume_step portV coreV g')
        | false => match g.hdma.tail with
          | true => tail_cycle portV coreV oA g'
          | false => window portV coreV oA g')
    cases q' : g.hdma.resume
    · cases g.hdma.tail
      · exact sim_window L h4 c g h two (by omega)
      · exact (sim_tail_cycle L).at_ c g h (by omega)
    · obtain ⟨e, c1, l, u, h1⟩ := (sim_resume_step L).at_ c g h (by omega)
      have cc : c1 = c := by omega
      subst cc
      have k := at_resume_run L h4 c1 _ h1 (by omega) (x q q')
      refine ⟨?_, k.2⟩
      show resume_run portV coreV oA (resume_step portV coreV (MV g)) = _
      have e' : resume_step portV coreV (MV g) = MV (resume_step PA CA g) := e
      rw [e']
      exact k.1

structure Walked (m : Mode c) (g : GM) : Prop where
  woken : woken_cycle portV (coreBV m.quiet) (MV g) = MV (woken_cycle PA (coreM m.quiet) g)
  atClock : Flip.atClock portV (coreBV m.quiet) oA (MV (woken_cycle PA (coreM m.quiet) g)) =
    MV (Flip.atClock PA (coreM m.quiet) oA (woken_cycle PA (coreM m.quiet) g))
  byte : Flip.byte portV (coreBV m.quiet) oA (MV (woken_cycle PA (coreM m.quiet) g)) =
    Flip.byte PA (coreM m.quiet) oA (woken_cycle PA (coreM m.quiet) g)
  body : body_after portV (coreBV m.quiet) oA (MV g) = MV (body_after PA (coreM m.quiet) oA g)
  inv : Inv c (body_after PA (coreM m.quiet) oA g).ppu
  kept : m.Q (body_after PA (coreM m.quiet) oA g).ppu

include L in
theorem walked (r : Room c) (m : Mode c) (g : GM) (h : Inv c g.ppu) (q : m.Q g.ppu) :
    Walked m g := by
  haveI := valPort m r; haveI := valCore m L r; haveI := specPortV m r; haveI := specCoreV m L r
  have w := carry m (woken_cycle PA (coreM m.quiet)) (woken_cycle portV (coreBV m.quiet))
    (woken_cycle (portA m r) (coreA m L r))
    (fun x => Nat.GbCycle_woken_cycle _) (fun x => Nat.GbCycle_woken_cycle _) g h q
  have b := carry m (body_after PA (coreM m.quiet) oA) (body_after portV (coreBV m.quiet) oA)
    (body_after (portA m r) (coreA m L r) oA)
    (fun x => Nat.GbCycle_body_after _) (fun x => Nat.GbCycle_body_after _) g h q
  let x := at_ m (woken_cycle PA (coreM m.quiet) g) w.2.1 w.2.2
  have a := atClock_nat (f := Subtype.val) (h := _root_.id) (oX := oA) (oY := oA)
    (xA := portA m r) (xB := PA) (cA := coreA m L r) (cB := coreM m.quiet) x
  have s := atClock_nat (f := fun p : S c m => toPpuV p.1) (h := _root_.id) (oX := oA) (oY := oA)
    (xA := portA m r) (xB := portV) (cA := coreA m L r) (cB := coreBV m.quiet) x
  have ex : Nat.mapC Subtype.val _root_.id x = woken_cycle PA (coreM m.quiet) g := rfl
  have es : Nat.mapC (fun p : S c m => toPpuV p.1) _root_.id x =
      MV (woken_cycle PA (coreM m.quiet) g) := rfl
  rw [ex] at a
  rw [es] at s
  refine ⟨w.1, ?_, s.2.trans a.2.symm, b.1, b.2.1, b.2.2⟩
  rw [s.1, a.1]
  rfl

include L in
/-- The display unit's speed switch after the walk, on both sides. -/
theorem flip_step (c : Nat) (r : GM) (h : Inv c r.ppu) (hi : c + 8 < ROOM) (two : 2 ≤ c)
    (n : GoodLy.G 0 r.ppu) (d : Bool) :
    Flip.patch coreV d (MV r) = MV (Flip.patch CA d r) ∧ @Inv g8 c (Flip.patch CA d r).ppu := by
  obtain ⟨e, i⟩ := Real.flip_step L c r h hi two n d
  refine ⟨?_, i⟩
  have pv : ∀ (x : GM), Flip.patch coreV d (MV x) =
      Video.lift (Flip.patch coreS d (Real.M x)) (absVideo x.ppu.video) := fun x => by
    unfold Flip.patch
    have e1 : ((MV x).double_speed == d) = (x.double_speed == d) := rfl
    have e2 : ((Real.M x).double_speed == d) = (x.double_speed == d) := rfl
    rw [e1, e2]
    cases x.double_speed == d <;> rfl
  have pm : ∀ (x : GM), MV (Flip.patch CA d x) =
      Video.lift (Real.M (Flip.patch CA d x)) (absVideo x.ppu.video) := fun x => by
    unfold Flip.patch
    cases x.double_speed == d <;> rfl
  rw [pv, pm, e]

set_option maxHeartbeats 2000000 in
omit γ in
include L in
theorem at_body (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv g4 c zm.ppu)
    (hi : c + 8 < ROOM) (rd : Ready zm) :
    ∃ γ' : Grade, ((body_after PA CA oA (absGA zm)).double_speed = zm.double_speed → γ' = g4) ∧
      @At γ' 0 c (absGA zm) (body_after PA CA oA) (body_after portV coreV oA) := by
  letI : Grade := g4
  have r : Room c := ⟨hi⟩
  have cc : zm.ppu.ppu.cc.toNat = c := h.2.2.2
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
  have nxs : (woken_cycle portV coreV (MV z)).cpu = (woken_cycle PA CA z).cpu →
      (woken_cycle portV coreV (MV z)).cpu.next = Ratboy.Cpu.absAccess wm.cpu.next := fun e => by
    rw [e, nx]; rfl
  have nxa : (woken_cycle PA CA z).cpu.next = Ratboy.Cpu.absAccess wm.cpu.next := by rw [nx]; rfl
  have dz : (woken_cycle PA CA z).double_speed = z.double_speed := Flip.woken_ds _ _ _
  have dzs : (woken_cycle portV coreV (MV z)).double_speed = (MV z).double_speed :=
    Flip.woken_ds _ _ _
  by_cases cap : Flip.Capable wm.cpu
  · -- the CPU may switch speed: the silent walk, then the switch by hand
    have calm := Flip.capable_calm wm.cpu inv.step inv.ack cap
    have wk := walked L r (mQuiet c) z hz' trivial
    have eA : body_after PA (coreM true) oA z = body_after PA (Flip.silent CA) oA z :=
      irr_body_after PA (Flip.silent CA) oA (fun p => p) (fun p _ => p) z
    have eS : body_after portV (coreBV true) oA (MV z) = body_after portV (Flip.silent coreV) oA (MV z) :=
      irr_body_after portV (Flip.silent coreV) oA (fun p => p) (fun p _ => p) (MV z)
    have ws : woken_cycle portV coreV (MV z) = MV (woken_cycle PA CA z) := wk.woken
    have nwa := Flip.read_of_calm (woken_cycle PA CA z) wm.cpu nxa calm
    have nws := Flip.read_of_calm (woken_cycle portV coreV (MV z)) wm.cpu
      (nxs (by rw [ws]; rfl)) calm
    have qa := Flip.silent_access PA CA oA (woken_cycle PA CA z) nwa
    have fq : Flip.Facts PA (Flip.silent CA) oA (woken_cycle PA CA z) wm.cpu :=
      ⟨qa.1 ▸ fa.cpu, qa.1 ▸ fa.ds, qa.2 ▸ fa.byte⟩
    have fs : Flip.Facts portV (Flip.silent coreV) oA (woken_cycle portV coreV (MV z)) wm.cpu := by
      have x1 : Flip.atClock portV (Flip.silent coreV) oA (woken_cycle portV coreV (MV z)) =
          MV (Flip.atClock PA (Flip.silent CA) oA (woken_cycle PA CA z)) := by
        have k := wk.atClock
        rw [ws]
        rw [(irr_atClock PA _ oA (fun p => p) (fun p _ => p) _).1.symm,
          (irr_atClock portV _ oA (fun p => p) (fun p _ => p) _).1.symm]
        exact k
      have x2 : Flip.byte portV (Flip.silent coreV) oA (woken_cycle portV coreV (MV z)) =
          Flip.byte PA (Flip.silent CA) oA (woken_cycle PA CA z) := by
        have k := wk.byte
        rw [ws]
        rw [(irr_atClock PA _ oA (fun p => p) (fun p _ => p) _).2.symm,
          (irr_atClock portV _ oA (fun p => p) (fun p _ => p) _).2.symm]
        exact k
      refine ⟨?_, ?_, ?_⟩
      · rw [x1]; exact fq.cpu
      · rw [x1, ws]; exact fq.ds
      · rw [x2]; exact fq.byte
    have sa := Flip.access_calm PA CA oA _ wm.cpu calm nwa fq
    have ss := Flip.access_calm portV coreV oA _ wm.cpu calm nws fs
    rw [dz] at sa
    rw [dzs] at ss
    have ba : body_after PA CA oA z =
        Flip.patch CA z.double_speed (body_after PA (Flip.silent CA) oA z) :=
      Flip.body_split PA CA oA (Flip.silent CA) z rfl rfl rfl (Flip.patch CA z.double_speed)
        (fun x e => Flip.patch_same _ _ _ e) sa
    have bs : body_after portV coreV oA (MV z) =
        Flip.patch coreV z.double_speed (body_after portV (Flip.silent coreV) oA (MV z)) :=
      Flip.body_split portV coreV oA (Flip.silent coreV) (MV z) rfl rfl rfl
        (Flip.patch coreV z.double_speed) (fun x e => Flip.patch_same _ _ _ e) ss
    have walk : body_after portV (Flip.silent coreV) oA (MV z) =
        MV (body_after PA (Flip.silent CA) oA z) := by
      rw [← eS, ← eA]
      exact wk.body
    have pds : ∀ x : GM, (Flip.patch CA z.double_speed x).double_speed = x.double_speed :=
      fun x => by unfold Flip.patch; split <;> rfl
    by_cases e : (body_after PA (Flip.silent CA) oA z).double_speed = z.double_speed
    · have pa := Flip.patch_same CA z.double_speed (body_after PA (Flip.silent CA) oA z) e
      have ps := Flip.patch_same coreV z.double_speed (MV (body_after PA (Flip.silent CA) oA z)) e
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
      have eS : body_after portV (coreBV true) oA (MV z) =
          body_after portV (Flip.silent coreV) oA (MV z) :=
        irr_body_after portV (Flip.silent coreV) oA (fun p => p) (fun p _ => p) (MV z)
      have ws : woken_cycle portV coreV (MV z) = MV (woken_cycle PA CA z) := wk.woken
      have nwa := Flip.read_of_calm (woken_cycle PA CA z) wm.cpu nxa calm
      have nws := Flip.read_of_calm (woken_cycle portV coreV (MV z)) wm.cpu
        (nxs (by rw [ws]; rfl)) calm
      have qa := Flip.silent_access PA CA oA (woken_cycle PA CA z) nwa
      have fq : Flip.Facts PA (Flip.silent CA) oA (woken_cycle PA CA z) wm.cpu :=
        ⟨qa.1 ▸ fa.cpu, qa.1 ▸ fa.ds, qa.2 ▸ fa.byte⟩
      have fs : Flip.Facts portV (Flip.silent coreV) oA (woken_cycle portV coreV (MV z)) wm.cpu := by
        have x1 : Flip.atClock portV (Flip.silent coreV) oA (woken_cycle portV coreV (MV z)) =
            MV (Flip.atClock PA (Flip.silent CA) oA (woken_cycle PA CA z)) := by
          have k := wk.atClock
          rw [ws]
          rw [(irr_atClock PA _ oA (fun p => p) (fun p _ => p) _).1.symm,
            (irr_atClock portV _ oA (fun p => p) (fun p _ => p) _).1.symm]
          exact k
        have x2 : Flip.byte portV (Flip.silent coreV) oA (woken_cycle portV coreV (MV z)) =
            Flip.byte PA (Flip.silent CA) oA (woken_cycle PA CA z) := by
          have k := wk.byte
          rw [ws]
          rw [(irr_atClock PA _ oA (fun p => p) (fun p _ => p) _).2.symm,
            (irr_atClock portV _ oA (fun p => p) (fun p _ => p) _).2.symm]
          exact k
        refine ⟨?_, ?_, ?_⟩
        · rw [x1]; exact fq.cpu
        · rw [x1, ws]; exact fq.ds
        · rw [x2]; exact fq.byte
      have fsl : Flip.Facts portV coreV oA (woken_cycle portV coreV (MV z)) wm.cpu := by
        have q := Flip.silent_access portV coreV oA _ nws
        exact ⟨q.1 ▸ fs.cpu, q.1 ▸ fs.ds, q.2 ▸ fs.byte⟩
      have sa := Flip.access_young PA CA oA _ wm.cpu calm cap nwa fa fq
      have ss := Flip.access_young portV coreV oA _ wm.cpu calm cap nws fsl fs
      have ba : body_after PA CA oA z = body_after PA (Flip.silent CA) oA z :=
        Flip.body_split PA CA oA (Flip.silent CA) z rfl rfl rfl (fun x => x) (fun _ _ => rfl) sa
      have bs : body_after portV coreV oA (MV z) = body_after portV (Flip.silent coreV) oA (MV z) :=
        Flip.body_split portV coreV oA (Flip.silent coreV) (MV z) rfl rfl rfl (fun x => x)
          (fun _ _ => rfl) ss
      refine ⟨g4, fun _ => rfl, ?_, c, Nat.le_refl _, Nat.le_refl _, ?_⟩
      · rw [ba, bs, ← eS, ← eA]; exact wk.body
      · rw [ba, ← eA]; exact wk.inv
    · -- no speed switch in this cycle
      have two : 2 ≤ c := by omega
      have wk := walked L r (mLoud c two (by decide)) z hz' trivial
      have eA : body_after PA (coreM false) oA z = body_after PA (Flip.noSpeed CA) oA z :=
        irr_body_after PA (Flip.noSpeed CA) oA (fun p => p) (fun p _ => p) z
      have eS : body_after portV (coreBV false) oA (MV z) =
          body_after portV (Flip.noSpeed coreV) oA (MV z) :=
        irr_body_after portV (Flip.noSpeed coreV) oA (fun p => p) (fun p _ => p) (MV z)
      have ws : woken_cycle portV coreV (MV z) = MV (woken_cycle PA CA z) := wk.woken
      have fs : Flip.Facts portV coreV oA (woken_cycle portV coreV (MV z)) wm.cpu := by
        have ea : ∀ w : GM, Flip.atClock PA (coreM false) oA w = Flip.atClock PA CA oA w ∧
            Flip.byte PA (coreM false) oA w = Flip.byte PA CA oA w := fun w => by
          have a := irr_atClock PA (Flip.noSpeed CA) oA (fun p => p) (fun p _ => p) w
          have b := Flip.noSpeed_atClock PA CA oA w
          exact ⟨a.1.trans b.1, a.2.trans b.2⟩
        have es : ∀ w : GV, Flip.atClock portV (coreBV false) oA w = Flip.atClock portV coreV oA w ∧
            Flip.byte portV (coreBV false) oA w = Flip.byte portV coreV oA w := fun w => by
          have a := irr_atClock portV (Flip.noSpeed coreV) oA (fun p => p) (fun p _ => p) w
          have b := Flip.noSpeed_atClock portV coreV oA w
          exact ⟨a.1.trans b.1, a.2.trans b.2⟩
        have x1 : Flip.atClock portV coreV oA (woken_cycle portV coreV (MV z)) =
            MV (Flip.atClock PA CA oA (woken_cycle PA CA z)) := by
          have k : Flip.atClock portV (coreBV false) oA (MV (woken_cycle PA CA z)) =
              MV (Flip.atClock PA (coreM false) oA (woken_cycle PA CA z)) := wk.atClock
          rw [ws, ← (es _).1, ← (ea _).1]
          exact k
        have x2 : Flip.byte portV coreV oA (woken_cycle portV coreV (MV z)) =
            Flip.byte PA CA oA (woken_cycle PA CA z) := by
          have k : Flip.byte portV (coreBV false) oA (MV (woken_cycle PA CA z)) =
              Flip.byte PA (coreM false) oA (woken_cycle PA CA z) := wk.byte
          rw [ws, ← (es _).2, ← (ea _).2]
          exact k
        refine ⟨?_, ?_, ?_⟩
        · rw [x1]; exact fa.cpu
        · rw [x1, ws]; exact fa.ds
        · rw [x2]; exact fa.byte
      have sa := Flip.access_noflip PA CA oA _ wm.cpu cap fa
      have ss := Flip.access_noflip portV coreV oA _ wm.cpu cap fs
      have ba : body_after PA CA oA z = body_after PA (Flip.noSpeed CA) oA z :=
        Flip.body_split PA CA oA (Flip.noSpeed CA) z rfl rfl rfl (fun x => x) (fun _ _ => rfl) sa
      have bs : body_after portV coreV oA (MV z) = body_after portV (Flip.noSpeed coreV) oA (MV z) :=
        Flip.body_split portV coreV oA (Flip.noSpeed coreV) (MV z) rfl rfl rfl (fun x => x)
          (fun _ _ => rfl) ss
      refine ⟨g4, fun _ => rfl, ?_, c, Nat.le_refl _, Nat.le_refl _, ?_⟩
      · rw [ba, bs, ← eS, ← eA]; exact wk.body
      · rw [ba, ← eA]; exact wk.inv

omit γ in
include L in
theorem at_m_cycle (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv g4 c zm.ppu)
    (hi : c + 16 + 8 < ROOM) (rd : Ready zm) :
    @At g4 16 c (absGA zm) (m_cycle PA CA oA) (m_cycle portV coreV oA) := by
  letI : Grade := g4
  have cc : zm.ppu.ppu.cc.toNat = c := h.2.2.2
  have hz : Inv c (absGA zm).ppu := h
  have v := body_runs_eq L c (absGA zm) hz (by omega)
  obtain ⟨γ', hγ, b⟩ := at_body L c zm h (by omega) rd
  have run : @At g4 16 c (absGA zm)
      (fun g => m_cycle_run PA CA oA (body_after PA CA oA g) (body_runs PA CA (absGA zm)))
      (fun g => m_cycle_run portV coreV oA (body_after portV coreV oA g) (body_runs PA CA (absGA zm))) := by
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
      show m_cycle_hdma portV coreV oA (body_after portV coreV oA (MV (absGA zm))) = _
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
      have inv0' : @Inv γ' c0 mb.ppu := by
        have q := inv0
        rw [eb] at q
        exact q
      have c0c : c0 = c := by omega
      have low := ReachG.run_low mb inv0'.1 (by have := inv0'.2.2.2; omega)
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
  have eS : ∀ g : GV, m_cycle portV coreV oA g =
      m_cycle_tail portV (m_cycle_run portV coreV oA (body_after portV coreV oA g)
        (body_runs portV coreV g)) := fun _ => rfl
  refine ⟨?_, ?_⟩
  · rw [eS, v, eA]; exact t.1
  · rw [eA]; exact t.2


/-! ### `Gb::cycle` -/

omit γ in
/-- **`Gb::cycle` with the real display and sound units, picture included, is the specification
drawing on the paired states.** The hypotheses are `cycle_link_real`'s. -/
theorem cycle_link_video (L : Laws) (g : Gb Ppu.Unit Ratboy.Apu.Apu) (i : Input) (c c0 : Nat)
    (h : @Inv g4 c g.ppu) (hi : c + 24 < ROOM) (serial : SerialBound g.serial)
    (up : g.powered = false → i.power = true →
      @Inv g4 c0 (Ratboy.Gb.power_up (pressed g i)).ppu ∧ c0 + 24 < ROOM)
    (rd : i.power = true → Ready (Ratboy.Gb.settle (pressed g i) i.power).1) :
    MV (absGA (Machine.cycle g i).1) =
      GbCycle.cycle_video portV coreV apuRustOps (liftUp (upS (pressed g i))) (MV (absGA g))
        i.buttons.toNat i.power true := by
  letI : Grade := g4
  obtain ⟨k1, _⟩ := cycle_link_apu g i serial
  let y : GM := buttons_set (absGA g) i.buttons.toNat
  let z : GM := settled (upReal (pressed g i)) y i.power
  have zs : ∃ c1, c1 ≤ max c c0 ∧ c1 + 24 < ROOM ∧ Inv c1 z.ppu ∧
      MV z = settled (liftUp (upS (pressed g i))) (buttons_set (MV (absGA g)) i.buttons.toNat)
        i.power := by
    have yp : y.powered = g.powered := rfl
    have e : ∀ {P X : Type} (u : GbCore P X → GbCore P X) (t : GbCore P X),
        settled u t i.power = (match t.powered with
          | true => (match i.power with | true => t | false => cut t)
          | false => (match i.power with | true => u t | false => t)) := fun _ _ => rfl
    have my : MV y = buttons_set (MV (absGA g)) i.buttons.toNat := rfl
    have mp : (MV y).powered = g.powered := rfl
    rw [← my]
    show ∃ c1, _ ∧ _ ∧ Inv c1 (settled (upReal (pressed g i)) y i.power).ppu ∧
      MV (settled (upReal (pressed g i)) y i.power) = settled (liftUp (upS (pressed g i))) (MV y) i.power
    rw [e, e, yp, mp]
    cases hp : g.powered <;> cases hq : i.power
    · exact ⟨c, Nat.le_max_left _ _, hi, h, rfl⟩
    · obtain ⟨u, room⟩ := up hp hq
      refine ⟨c0, Nat.le_max_right _ _, room, u, ?_⟩
      have nv : (Ratboy.Gb.power_up (pressed g i)).ppu.video = y.ppu.video := rfl
      have a := Nat.GbPower_power_up (f := toPpuV) (h := _root_.id) y
        (Ratboy.Gb.power_up (pressed g i)).ppu (absApu (Ratboy.Gb.power_up (pressed g i)).apu)
      have b := NatW.GbPower_power_up (f := fun p => (p, absVideo y.ppu.video)) (h := _root_.id)
        (Real.M y) (toPpu (Ratboy.Gb.power_up (pressed g i)).ppu)
        (absApu (Ratboy.Gb.power_up (pressed g i)).apu)
      have t : toPpuV (Ratboy.Gb.power_up (pressed g i)).ppu =
          (toPpu (Ratboy.Gb.power_up (pressed g i)).ppu, absVideo y.ppu.video) := by
        unfold toPpuV; rw [nv]
      rw [t] at a
      exact a.symm.trans b
    · exact ⟨c, Nat.le_max_left _ _, hi, h, rfl⟩
    · exact ⟨c, Nat.le_max_left _ _, hi, h, rfl⟩
  obtain ⟨c1, le, room, inv, mz⟩ := zs
  have run : At 16 c1 z (powered_cycle PA CA oA i.power) (powered_cycle portV coreV oA i.power) := by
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
      GbCycle.cycle_video x cr o u t b i.power true =
        powered_cycle x cr o i.power (switched x cr (settled u (buttons_set t b) i.power) i.power true) :=
    fun _ _ _ _ _ _ => rfl
  have cyc' : ∀ {P X : Type} (x : GbPpuPort P) (cr : GbPpuCore P) (o : GbApuOps X)
      (u : GbCore P X → GbCore P X) (t : GbCore P X) (b : Nat),
      GbCycle.cycle x cr o u t b i.power =
        powered_cycle x cr o i.power (settled u (buttons_set t b) i.power) :=
    fun _ _ _ _ _ _ => rfl
  have next : absGA (Machine.cycle g i).1 = powered_cycle PA CA oA i.power z := by
    rw [k1, cyc']
  have sw : switched portV coreV (MV z) i.power true = MV z := by
    cases i.power
    · rfl
    · have rr : portV.render (MV z).ppu = true := inv.2.2.1
      show rendered portV coreV (MV z) true = MV z
      simp [rendered, rr]
  rw [next, cyc, ← mz, sw]
  exact run.1.symm

end Console

end Ratboy.Machine.Link.Video
