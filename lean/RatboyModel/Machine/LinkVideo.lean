/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkPpuReal
import RatboyModel.Machine.VideoPair
import RatboyModel.Ppu.AbsVideo
/-! **The picture through the machine link.** `Machine.cycle` with the display unit carries the
picture it draws (`Ppu.Unit.video`, the console's `Output::video`). Here the display state of the
specification is paired with the picture (`toPpuV`), the specification's port and timing core
draw into it (`portV`, `coreV`: `Video.pairPort` and `Video.pairCore` of `portS`, `coreS` and the
picture operations `picS`, the Lean twin of `GbMachineAbs.antt`'s `picture`), and the walk of
`LinkWalk.lean` is done on the paired states (`videoSide`, `cycle_link_video`).

`VideoPair.lean` then turns the paired run into `GbCycle.cycle_picture`. -/

namespace Ratboy.Machine.Link.Video

open RatboyModel.Spec RatboyModel.Spec.GbMachine
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.GoodPpu Ratboy.Ppu.PortLink
open Ratboy.Machine.Link.Real (Inv S Mode Room Laws portA coreA coreB GM Grade g4 toPpu
  portS coreS specPort specCore Ready Resumes absGS upS realTail dot_eq flip_eq u8_toNat)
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
    simp only [coreA, Walk.coreA, coreBV]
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
    simp only [coreA, Walk.coreA, coreBV]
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


section Console
open RatboyModel.Spec.ApuState (ApuCore)
open Ratboy.Apu (absApu)

abbrev PA : GbPpuPort Ppu.Unit := portOf Ppu.Unit
abbrev CA : GbPpuCore Ppu.Unit := coreOf Ppu.Unit
abbrev oA : GbApuOps ApuCore := apuRustOps

abbrev GV := GbCore (PpuState.PpuState × PpuVideo.PpuVideo) ApuCore

/-- The console with its display state as the specification's. -/
def MV (g : GM) : GV := Nat.mapC toPpuV id g


omit γ in
/-- The speed switch, on both paired display states. -/
theorem flip_eqV (g : GM) (d : Bool) (good : Good g.ppu) (room : g.ppu.ppu.cc.toNat + 8 < ROOM)
    (two : 2 ≤ g.ppu.ppu.cc.toNat) (n : GoodLy.G 0 g.ppu) :
    Flip.patch coreV d (MV g) = MV (Flip.patch CA d g) := by
  have e := flip_eq g d good room two n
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

omit γ in
/-- The walk's instance: rendering, the display state paired with its picture. -/
def videoSide : Walk.Side :=
  { realTail with
    Q := PpuState.PpuState × PpuVideo.PpuVideo, toQ := toPpuV, port := portV, core := coreV
    specPort := fun m r => specPortV m r
    specCore := fun m L r => specCoreV m L r
    dot := fun u ok => Prod.ext (dot_eq u ok) (LinkLcdOk.dot_ok u.ppu u.video ok).2.2.1.symm
    flip := flip_eqV }

open RatboyModel.Spec.GbClock RatboyModel.Spec.GbDmaMachine RatboyModel.Spec.GbBusMachine
  RatboyModel.Spec.GbCycle

/-! ## Simulation with the clock budget -/

/-- `fS` follows `fA` from the states at any clock with room, and moves the clock by at most `K`. -/
def Sim (K : Nat) (fA : GM → GM) (fS : GV → GV) : Prop :=
  ∀ (c : Nat) (g : GM), Inv c g.ppu → c + K + 8 < ROOM →
    fS (MV g) = MV (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu


/-- `Sim K` at one state. -/
def At (K c : Nat) (g : GM) (fA : GM → GM) (fS : GV → GV) : Prop :=
  fS (MV g) = MV (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu


include L in
theorem body_runs_eq (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 8 < ROOM) :
    body_runs portV coreV (MV g) = body_runs PA CA g :=
  Walk.body_runs_eq (X := videoSide) L c g h hi

include L in
theorem at_m_cycle_hdma (h4 : γ.j ≤ 4) (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 16 + 8 < ROOM)
    (two : 2 ≤ c) (x : Resumes c g) :
    At 16 c g (m_cycle_hdma PA CA oA) (m_cycle_hdma portV coreV oA) :=
  Walk.at_m_cycle_hdma (X := videoSide) L h4 c g h hi two x

omit γ in
include L in
theorem at_body (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv g4 c zm.ppu)
    (hi : c + 8 < ROOM) (rd : Ready zm) :
    ∃ γ' : Grade, ((body_after PA CA oA (absGA zm)).double_speed = zm.double_speed → γ' = g4) ∧
      @At γ' 0 c (absGA zm) (body_after PA CA oA) (body_after portV coreV oA) :=
  Walk.at_body (X := videoSide) L c zm h hi rd

omit γ in
include L in
theorem at_m_cycle (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv g4 c zm.ppu)
    (hi : c + 16 + 8 < ROOM) (rd : Ready zm) :
    @At g4 16 c (absGA zm) (m_cycle PA CA oA) (m_cycle portV coreV oA) :=
  Walk.at_m_cycle (X := videoSide) L c zm h hi rd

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
    · exact Walk.Sim.at_ (X := videoSide) (Walk.Sim.mono (X := videoSide) (Walk.sim_off (X := videoSide) L) (Nat.zero_le _)) c1 z inv (by omega)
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

