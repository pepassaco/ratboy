/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkWalk
/-! Plugging the display unit's specification into the machine link, for a console that renders:
the walk of `LinkWalk.lean` with `Inv` asking for the render switch on, and the specification's
display state and dictionaries of `GbMachineAbs.antt` (`toPpu`, `portS`, `coreS`). -/

namespace Ratboy.Machine.Link.Real

open RatboyModel.Spec RatboyModel.Spec.GbMachine
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.GoodPpu Ratboy.Ppu.PortLink
open Ratboy.Quick.Behind (ROOM)
open RatboyModel.Spec.GbClock RatboyModel.Spec.GbDmaMachine RatboyModel.Spec.GbBusMachine
  RatboyModel.Spec.GbCycle

/-- `Inv`'s last part: rendering, at clock `c`. -/
def realTail : Walk.Tail where
  T c u := u.ppu.render = true ∧ u.ppu.cc.toNat = c
  cc h := h.2
  keep h r e := ⟨r.trans h.1, e⟩

section Spec

variable [γ : Grade]

abbrev S (c : Nat) (m : Mode c) := { u : Ppu.Unit // Inv c u ∧ m.Q u }

variable {c : Nat} (m : Mode c) (L : Laws) (r : Room c)

abbrev portA : GbPpuPort (S c m) := Walk.portA (τ := realTail) (m := m) (r := r)
abbrev coreA : GbPpuCore (S c m) := Walk.coreA (τ := realTail) (m := m) (L := L) (r := r)

theorem specPort :
    Nat.PortAgrees (fun p : S c m => toPpu p.1) (portA m r) portS :=
  Walk.specPortG (τ := realTail) (m := m) (r := r) (fun p => p.render) (fun _ _ h => h.1)

theorem specCore : Nat.CoreAgrees (fun p : S c m => toPpu p.1) (coreA m L r) (coreB m.quiet) :=
  Walk.specCoreG (τ := realTail) (m := m) (L := L) (r := r)

end Spec

/-- The dot, on both display states. -/
theorem dot_eq (u : Ppu.Unit) (ok : LinkLcdOk.LcdOk u.ppu.toCore) :
    coreS.dot (toPpu u) = toPpu (DmaPpu.dot u) := by
  have e : (DmaPpu.dot u).ppu = (Ratboy.Ppu.Ppu.dot u.ppu noVideo).1 :=
    FifoVideo.ppu_dot_fifo u.video noVideo u.ppu
  obtain ⟨a, b, _, d⟩ := LinkLcdOk.dot_ok u.ppu noVideo ok
  have av : absVideo noVideo = blank := rfl
  rw [av] at b
  have t : toPpu (DmaPpu.dot u) =
      { core := PpuPortLcd.dot_core (absCore u.ppu.toCore), render := u.ppu.render,
        fifo := PpuPortLcd.dot_fifo (absCore u.ppu.toCore) u.ppu.render (absFifo u.ppu.fifo) blank } :=
    toPpu_mk u (DmaPpu.dot u) _ _ (by rw [e]; exact a) (by rw [e]; exact b) (by rw [e]; exact d)
  exact t.symm

/-- The speed switch, on both display states. -/
theorem flip_eq (g : GM) (d : Bool) (good : Good g.ppu) (room : g.ppu.ppu.cc.toNat + 8 < ROOM)
    (two : 2 ≤ g.ppu.ppu.cc.toNat) (n : GoodLy.G 0 g.ppu) :
    Flip.patch coreS d (M g) = M (Flip.patch CA d g) := by
  unfold Flip.patch
  have e : (M g).double_speed = g.double_speed := rfl
  rw [e]
  cases g.double_speed == d
  · have l := GoodSpeed.set_double_speed_good g.ppu g.double_speed good room two n
    have t : toPpu (DmaPpu.set_double_speed g.ppu g.double_speed) =
        { core := PpuPortLcd.set_double_speed (absCore g.ppu.ppu.toCore) g.double_speed,
          render := g.ppu.ppu.render,
          fifo := PpuPortLcd.set_double_speed_fifo (absCore g.ppu.ppu.toCore) g.double_speed
            (absFifo g.ppu.ppu.fifo) } :=
      toPpu_mk g.ppu (DmaPpu.set_double_speed g.ppu g.double_speed) _ _ l.1 l.2.1 l.2.2
    show { M g with ppu := coreS.set_double_speed (toPpu g.ppu) g.double_speed } =
      M { g with ppu := DmaPpu.set_double_speed g.ppu g.double_speed }
    have t' : coreS.set_double_speed (toPpu g.ppu) g.double_speed =
        toPpu (DmaPpu.set_double_speed g.ppu g.double_speed) := t.symm
    rw [t']
    rfl
  · rfl

/-- The walk's instance: rendering, the specification's display state. -/
def realSide : Walk.Side :=
  { realTail with
    Q := PpuState.PpuState, toQ := toPpu, port := portS, core := coreS
    specPort := fun m r => specPort m r
    specCore := fun m L r => specCore m L r
    dot := dot_eq
    flip := flip_eq }

/-! ## The walk at this instance -/

section Console
variable [γ : Grade] (L : Laws)
open RatboyModel.Spec.ApuState (ApuCore)
open Ratboy.Apu (absApu)
open RatboyModel.Spec.GbDma (ticks_per_t)
open RatboyModel.Spec.Step (is_stopped)

/-- `fS` follows `fA` from the states at any clock with room, and moves the clock by at most `K`. -/
def Sim (K : Nat) (fA : GM → GM) (fS : GS → GS) : Prop :=
  ∀ (c : Nat) (g : GM), Inv c g.ppu → c + K + 8 < ROOM →
    fS (M g) = M (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

/-- `Sim K` at one state. -/
def At (K c : Nat) (g : GM) (fA : GM → GM) (fS : GS → GS) : Prop :=
  fS (M g) = M (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

theorem Sim.at_ {K : Nat} {f : GM → GM} {s : GS → GS} (x : Sim K f s) (c : Nat) (g : GM)
    (h : Inv c g.ppu) (hi : c + K + 8 < ROOM) : At K c g f s := x c g h hi

include L in
theorem body_runs_eq (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 8 < ROOM) :
    body_runs portS coreS (M g) = body_runs PA CA g :=
  Walk.body_runs_eq (X := realSide) L c g h hi

include L in
theorem sim_resume_step : Sim 0 (fun g => resume_step PA CA g) (fun g => resume_step portS coreS g) :=
  Walk.sim_resume_step (X := realSide) L

include L in
/-- A CPU that cannot reach STOP is clocked, at clock 2 or later. -/
theorem at_complete (h4 : γ.j ≤ 4) (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 8 < ROOM) (two : 2 ≤ c)
    (cm : Ratboy.Cpu.Cpu) (hc : g.cpu = Ratboy.Cpu.abs cm) (cap : ¬ Flip.Capable cm) (v : Nat)
    (hv : v < 256) :
    At 0 c g (fun g => complete_cpu PA CA oA g v) (fun g => complete_cpu portS coreS oA g v) :=
  Walk.at_complete (X := realSide) L h4 c g h hi two cm hc cap v hv

include L in
theorem at_m_cycle_hdma (h4 : γ.j ≤ 4) (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 16 + 8 < ROOM)
    (two : 2 ≤ c) (x : Resumes c g) :
    At 16 c g (m_cycle_hdma PA CA oA) (m_cycle_hdma portS coreS oA) :=
  Walk.at_m_cycle_hdma (X := realSide) L h4 c g h hi two x

omit γ in
include L in
theorem at_body (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv g4 c zm.ppu)
    (hi : c + 8 < ROOM) (rd : Ready zm) :
    ∃ γ' : Grade, ((body_after PA CA oA (absGA zm)).double_speed = zm.double_speed → γ' = g4) ∧
      @At γ' 0 c (absGA zm) (body_after PA CA oA) (body_after portS coreS oA) :=
  Walk.at_body (X := realSide) L c zm h hi rd

omit γ in
include L in
/-- A cycle's body that switches no speed leaves the LY event at grade 4, on the model's states. -/
theorem body_G4 (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv g4 c zm.ppu)
    (hi : c + 8 < ROOM) (rd : Ready zm)
    (ds : (body_after PA CA oA (absGA zm)).double_speed = zm.double_speed) :
    @Inv g4 c (Clock.m_cycle_body zm {}).1.ppu :=
  Walk.body_G4 (X := realSide) L c zm h hi rd ds

omit γ in
theorem sent_eq (L : Laws) (c : Nat) (g : GM) (h : @Inv g4 c g.ppu) (hi : c + 8 < ROOM) :
    m_cycle_sent portS coreS (M g) = m_cycle_sent PA CA g :=
  Walk.sent_eq (X := realSide) L c g h hi

omit γ in
/-- **`Gb::cycle` with the real display and sound units is the specification.** `g` is at clock
`c` with room; on the M-cycle where power comes back, the fresh display unit is at `c0`. `Ready` is
asked of the state the M-cycle starts from. The clock moves by at most 16. -/
theorem cycle_link_real (L : Laws) (g : Gb Ppu.Unit Ratboy.Apu.Apu) (i : Input) (c c0 : Nat)
    (h : @Inv g4 c g.ppu) (hi : c + 24 < ROOM) (serial : SerialBound g.serial)
    (up : g.powered = false → i.power = true →
      @Inv g4 c0 (Ratboy.Gb.power_up (pressed g i)).ppu ∧ c0 + 24 < ROOM)
    (rd : i.power = true → Ready (Ratboy.Gb.settle (pressed g i) i.power).1) :
    absGS (Machine.cycle g i).1 =
        GbCycle.cycle portS coreS apuRustOps (upS (pressed g i)) (absGS g) i.buttons.toNat i.power ∧
      (Machine.cycle g i).2.serial.map UInt8.toNat =
        (GbCycle.cycle_sent portS coreS (upS (pressed g i)) (absGS g)
          i.buttons.toNat i.power).toList ∧
      ∃ c', c' ≤ max c c0 + 16 ∧ @Inv g4 c' (Machine.cycle g i).1.ppu :=
  Walk.cycle_link (X := realSide) L g i c c0 h hi serial up rd

end Console

#print axioms cycle_link_real

end Ratboy.Machine.Link.Real
