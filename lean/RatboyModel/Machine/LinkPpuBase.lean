/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkRealApu
import RatboyModel.Machine.LinkPowerUp
import RatboyModel.Machine.FlipLink
import RatboyModel.Machine.Reach
import RatboyModel.Machine.ReachUnit
import RatboyModel.Machine.ReachRender
import RatboyModel.Ppu.GoodOps
import RatboyModel.Ppu.GoodLink
import RatboyModel.Ppu.FifoVideo
import RatboyModel.Ppu.LinkPortLcd
import RatboyModel.Spec.PpuPortLcd
import RatboyModel.Ppu.GoodRead
import RatboyModel.Ppu.GoodLyOps
import RatboyModel.Ppu.GoodLyWrite
import RatboyModel.Ppu.GoodLySwitch
import RatboyModel.Ppu.LoopEnds
import RatboyModel.Machine.ReachG
/-! The display unit's side of the machine link, shared by its three instances (`LinkPpuReal.lean`,
`LinkPpuAny.lean`, `LinkVideo.lean`): the specification's display state and dictionaries, the
invariant's pieces, the dictionary facts that do not depend on the instance, and what the M-cycle
asks of the model state. The walk itself is `LinkWalk.lean`.

The display links hold on the states of `Good` below the clock room, not on every state, so the
console's specification is not moved there by one naturality over `Ppu.Unit`. Instead:

- `S c`: the display states that are `Good` and whose clock is `c` (and, for some instances,
  that render). Every operation but the dot keeps it, so the generated naturality theorems
  (`ChipNat.lean`) apply twice from `S c`, to the model (`Subtype.val`) and to the specification,
  for every console function that does not run a dot.
- the speed switch keeps none of it: it is taken out of the CPU's access (`FlipLink.lean`) and
  done by hand after the cycle's body.
- the few functions that do (`dot` up to `cycle`) are carried by hand, with the clock budget. -/

namespace Ratboy.Machine.Link.Real

open RatboyModel.Spec RatboyModel.Spec.GbMachine
open Ratboy.Gb Ratboy.Ppu Ratboy.Ppu.GoodPpu Ratboy.Ppu.PortLink
open Ratboy.Quick.Behind (ROOM)

/-! ## The display state and its operations, as the specification's (`GbMachineAbs.antt`) -/

def toPpu (u : Ppu.Unit) : PpuState.PpuState :=
  { core := absCore u.ppu.toCore, render := u.ppu.render, fifo := absFifo u.ppu.fifo }

/-- `blank_video` of `GbMachineAbs.antt`. -/
def blank : PpuVideo.PpuVideo := { frame := [], pixels := 0 }

/-- The port dictionary of `GbMachineAbs.antt`, arguments cut to the width the code passes. -/
def portS : GbPpuPort PpuState.PpuState :=
  { cc := fun p => p.core.cc
    irq_cc := fun p => p.core.irq_time
    irq_lines := fun p => { p with core := PpuPort.ppu_irq_lines p.core }
    irq_lines_result := fun p => p.core.irq
    take_hdma := fun p => { p with core := PpuPort.ppu_take_hdma p.core }
    take_hdma_result := fun p => p.core.hdma_request
    vblank_started := fun p => p.core.vblank_edge
    lcd_on := fun p => PpuPort.ppu_lcd_on p.core
    hdma_enabled := fun p => PpuPort.ppu_hdma_enabled p.core
    dma_write := fun p i v => { p with core := PpuPort.ppu_dma_write p.core (i % 256) (v % 256) }
    set_compat := fun p on => { p with core := PpuPort.set_compat p.core on }
    set_halted := fun p on => { p with core := PpuPort.ppu_set_halted p.core on }
    set_stopped := fun p _ => p
    set_hdma_in_progress := fun p _ => p
    disable_hdma := fun p => { p with core := PpuPort.disable_hdma p.core }
    load_palettes := fun p bg obj =>
      { p with core := (PpuPort.load_palettes p.core (bg.map (fun x => x % 256)) (obj.map (fun x => x % 256))) }
    load_extra_oam := fun p b =>
      { p with core := (PpuPort.load_extra_oam p.core (b.map (fun x => x % 256))) }
    render := fun p => p.render
    vram := fun p => p.core.vram
    set_vram := fun p v => { p with core := { p.core with vram := v.map (· % 256) } }
    vram_bank := fun p => p.core.vram_bank
    oam := fun p => p.core.oam
    set_oam := fun p v => { p with core := { p.core with oam := v.map (· % 256) } }
    paint := fun p _ => p }

/-- The timing-core dictionary of `GbMachineAbs.antt`, arguments cut likewise. -/
def coreS : GbPpuCore PpuState.PpuState :=
  { dot := fun p => { p with
      core := PpuPortLcd.dot_core p.core
      fifo := PpuPortLcd.dot_fifo p.core p.render p.fifo blank }
    sync_ahead := fun p n => { p with
      core := PpuPort.flush (PpuPortLcd.synced p.core (n % 256)) }
    read := fun p a => { p with core := (PpuPortLcd.read p.core (a % 65536)).1 }
    read_result := fun p a => (PpuPortLcd.read p.core (a % 65536)).2
    peek := fun p a => (PpuPortLcd.read p.core (a % 65536)).2
    write := fun p a v => { p with
      core := PpuPortLcd.write p.core (a % 65536) (v % 256)
      fifo := PpuPortLcd.write_fifo (PpuPortLcd.write p.core (a % 65536) (v % 256)) p.render p.fifo
        (a % 65536) (v % 256) }
    oam_bug := fun p a k => { p with core := PpuPortLcd.oam_bug p.core (a % 65536) (k % 256) }
    hdma_period := fun p => { p with core := (PpuPortLcd.hdma_period p.core).1 }
    hdma_period_result := fun p => (PpuPortLcd.hdma_period p.core).2
    enable_hdma := fun p => { p with core := PpuPortLcd.enable_hdma_port p.core }
    set_oam_dma := fun p on => { p with
      core := PpuPortLcd.set_oam_dma p.core on
      fifo := PpuPortLcd.oam_dma_fifo p.core p.fifo on }
    set_double_speed := fun p on => { p with
      core := PpuPortLcd.set_double_speed p.core on
      fifo := PpuPortLcd.set_double_speed_fifo p.core on p.fifo }
    set_render := fun p on => { p with
      render := on
      fifo := PpuPortLcd.set_render_fifo p.core p.render on p.fifo }
    oam_read_blocked := fun p => { p with core := (PpuPortLcd.oam_read_blocked p.core).1 }
    oam_read_blocked_result := fun p => (PpuPortLcd.oam_read_blocked p.core).2
    oam_write_blocked := fun p => { p with core := (PpuPortLcd.oam_write_blocked p.core).1 }
    oam_write_blocked_result := fun p => (PpuPortLcd.oam_write_blocked p.core).2 }

/-! ## What the invariant's owners supply -/

/-- The display operations of a quiet access: those that catch up no further than the clock. -/
inductive Exact : Ppu.Unit → Ppu.Unit → Prop where
  | irq_lines (u) : Exact u ((portOf Ppu.Unit).irq_lines u)
  | take_hdma (u) : Exact u ((portOf Ppu.Unit).take_hdma u)
  | dma_write (u i v) : Exact u ((portOf Ppu.Unit).dma_write u i v)
  | set_compat (u on) : Exact u ((portOf Ppu.Unit).set_compat u on)
  | set_halted (u on) : Exact u ((portOf Ppu.Unit).set_halted u on)
  | set_stopped (u on) : Exact u ((portOf Ppu.Unit).set_stopped u on)
  | set_hdma_in_progress (u on) : Exact u ((portOf Ppu.Unit).set_hdma_in_progress u on)
  | disable_hdma (u) : Exact u ((portOf Ppu.Unit).disable_hdma u)
  | load_palettes (u bg obj) : Exact u ((portOf Ppu.Unit).load_palettes u bg obj)
  | load_extra_oam (u b) : Exact u ((portOf Ppu.Unit).load_extra_oam u b)
  | set_vram (u v) : Exact u ((portOf Ppu.Unit).set_vram u v)
  | set_oam (u v) : Exact u ((portOf Ppu.Unit).set_oam u v)
  | paint (u x) : Exact u ((portOf Ppu.Unit).paint u x)
  | read (u a) : Exact u ((coreOf Ppu.Unit).read u a)
  | oam_bug (u a k) : Exact u ((coreOf Ppu.Unit).oam_bug u a k)
  | hdma_period (u) : Exact u ((coreOf Ppu.Unit).hdma_period u)
  | enable_hdma (u) : Exact u ((coreOf Ppu.Unit).enable_hdma u)
  | set_oam_dma (u on) : Exact u ((coreOf Ppu.Unit).set_oam_dma u on)
  | oam_read_blocked (u) : Exact u ((coreOf Ppu.Unit).oam_read_blocked u)
  | oam_write_blocked (u) : Exact u ((coreOf Ppu.Unit).oam_write_blocked u)

/-- The facts about `Good` not yet proved in `Ppu/Good*.lean`: the four operations that change the
LCD's registers or switches. -/
structure Laws where
  write : ∀ (u : Ppu.Unit) (a : UInt16) (v : UInt8), Good u → u.ppu.cc.toNat + 8 < ROOM →
    2 ≤ u.ppu.cc.toNat → GoodLy.G 4 u → Good (PpuPort.write u a v)
  enable_hdma : ∀ (u : Ppu.Unit), Good u → u.ppu.cc.toNat + 8 < ROOM → Good (DmaPpu.enable_hdma u)
  set_oam_dma : ∀ (u : Ppu.Unit) (on : Bool), Good u → u.ppu.cc.toNat + 8 < ROOM →
    Good (DmaPpu.set_oam_dma u on)
  set_double_speed : ∀ (u : Ppu.Unit) (on : Bool), Good u → u.ppu.cc.toNat + 8 < ROOM →
    2 ≤ u.ppu.cc.toNat → GoodLy.G 0 u → Good (DmaPpu.set_double_speed u on)

/-! ## The invariant at a clock -/

/-- How far past `912` dots the LY event may be at double speed (`GoodLy.G`): 4 at the start of a
cycle, 8 just after a speed switch. -/
class Grade where
  j : Nat
  two : 2 ≤ j
  eight : j ≤ 8

@[reducible] def g4 : Grade := ⟨4, by decide, by decide⟩
@[reducible] def g8 : Grade := ⟨8, by decide, by decide⟩

/-- `Good`, the LY event near, rendering, at clock `c`. -/
def Inv [γ : Grade] (c : Nat) (u : Ppu.Unit) : Prop :=
  Good u ∧ GoodLy.G γ.j u ∧ u.ppu.render = true ∧ u.ppu.cc.toNat = c

/-- **A quiet operation keeps the grade.** -/
theorem g_exact {k : Nat} (u v : Ppu.Unit) (g : Good u) (room : u.ppu.cc.toNat + 8 < ROOM)
    (h : GoodLy.G k u) (e : Exact u v) : GoodLy.G k v := by
  cases e
  case irq_lines => exact GoodLy.G_irq_lines _ h
  case take_hdma => exact GoodLy.G_take_hdma_request _ h
  case dma_write i v => exact GoodLy.G_dma_write _ _ _ h
  case set_compat on => exact GoodLy.G_set_compat _ _ h
  case set_halted on => exact GoodLy.G_set_halted _ _ h
  case set_stopped on => exact GoodLy.G_set_stopped _ _ h
  case set_hdma_in_progress on => exact GoodLy.G_set_hdma_in_progress _ _ h
  case disable_hdma => exact GoodLy.G_disable_hdma _ h
  case load_palettes bg obj => exact GoodLy.G_load_palettes _ _ _ h
  case load_extra_oam b => exact GoodLy.G_load_extra_oam _ _ h
  case set_vram v => exact GoodLy.G_set_vram _ _ h
  case set_oam v => exact GoodLy.G_set_oam _ _ h
  case paint x => exact GoodLy.G_paint _ _ h
  case read a => exact GoodLy.G_read _ _ g room h
  case oam_bug a k' => exact GoodLy.G_oam_bug _ _ _ g room h
  case hdma_period => exact GoodLy.G_hdma_period _ g room h
  case enable_hdma => exact GoodLy.G_enable_hdma _ g room h
  case set_oam_dma on => exact GoodLy.G_set_oam_dma _ _ g room h
  case oam_read_blocked => exact GoodLy.G_oam_read_blocked _ g room h
  case oam_write_blocked => exact GoodLy.G_oam_write_blocked _ g room h

/-- A dot keeps `Good`, its interrupt requests not yet taken. -/
theorem good_dot1 (u : Ppu.Unit) (g : Good u) (room : u.ppu.cc.toNat + 2 < ROOM) :
    Good (DmaPpu.dot u) := by
  have a := (LoopEnds.good_afterDot' u g room).1
  have ik : (DmaPpu.dot u).ppu.irq = 0 → (DmaPpu.dot u).ppu.irq_time = DISABLED := by
    have h : (DmaPpu.dot u).ppu.toCore = (Ppu.dot_core u.ppu.toCore u.video).1 :=
      Ratboy.Ppu.dot_toCore u.ppu u.video
    have k := GoodIrq.ik_dot_core (p := u.ppu.toCore) g.1.irq u.video
    rw [← h] at k
    exact k
  obtain ⟨U, C⟩ := a
  refine ⟨⟨U.r717, U.pend, U.ly, U.evly, Refreshed.of_eq U.refreshed rfl rfl rfl,
      U.bnd.congr rfl rfl rfl rfl rfl rfl rfl, ik⟩,
    fun r => let k := C r; ⟨fun l => (k.tm l).congr rfl rfl rfl rfl rfl rfl rfl,
      M1Near.congr k.m1 rfl rfl rfl, PipeOk.congr k.pipe rfl rfl rfl rfl, k.dsc,
      Fal.congr k.fal rfl rfl rfl rfl⟩⟩

/-- The clock `c` leaves the room every link needs. -/
structure Room (c : Nat) : Prop where
  hi : c + 8 < ROOM

/-- What a walk over the console's functions keeps besides `Inv`, and whether `write` and
`sync_ahead` are left out. -/
structure Mode [Grade] (c : Nat) where
  quiet : Bool
  Q : Ppu.Unit → Prop
  two : quiet = false → 2 ≤ c
  four : quiet = false → Grade.j ≤ 4
  keep : ∀ u v, Good u → u.ppu.cc.toNat + 8 < ROOM → Q u → Exact u v → Q v
  loud : quiet = false → ∀ u, Q u

/-- Quiet, keeping nothing more. -/
@[reducible] def mQuiet [Grade] (c : Nat) : Mode c :=
  { quiet := true, Q := fun _ => True, two := fun h => (nomatch h), four := fun h => (nomatch h),
    keep := fun _ _ _ _ _ _ => trivial, loud := fun h => (nomatch h) }

/-- With the bus write and the acknowledge: at clock 2 or later. -/
@[reducible] def mLoud [Grade] (c : Nat) (h : 2 ≤ c) (h4 : Grade.j ≤ 4) : Mode c :=
  { quiet := false, Q := fun _ => True, two := fun _ => h, four := fun _ => h4,
    keep := fun _ _ _ _ _ _ => trivial, loud := fun _ _ => trivial }

/-- Quiet, keeping the LY event near: what the speed switch needs. -/
@[reducible] def mNear [Grade] (c : Nat) : Mode c :=
  { quiet := true, Q := GoodLy.G 0, two := fun h => (nomatch h), four := fun h => (nomatch h),
    keep := fun u v g r q e => g_exact u v g r q e, loud := fun h => (nomatch h) }

/-! ## Small facts about the abstraction -/

theorem bytes_toBytes (l : List Nat) : Cart.bytes (toBytes l) = l.map (fun x => x % 256) := by
  unfold Cart.bytes toBytes
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  show (UInt8.ofNat x).toNat = x % 256
  simp [UInt8.toNat_ofNat']

theorem u8_toNat (x : Nat) : x.toUInt8.toNat = x % 256 := by
  show (UInt8.ofNat x).toNat = _
  simp [UInt8.toNat_ofNat']

theorem u16_toNat (x : Nat) : x.toUInt16.toNat = x % 65536 := by
  show (UInt16.ofNat x).toNat = _
  simp [UInt16.toNat_ofNat']

theorem toPpu_mk (u v : Ppu.Unit) (x : PpuState.PpuCore) (y : PpuState.PpuFifo)
    (hc : absCore v.ppu.toCore = x) (hf : absFifo v.ppu.fifo = y) (hr : v.ppu.render = u.ppu.render) :
    toPpu v = { core := x, render := u.ppu.render, fifo := y } := by
  unfold toPpu; rw [hc, hf, hr]

theorem toPpu_core (u v : Ppu.Unit) (x : PpuState.PpuCore)
    (hc : absCore v.ppu.toCore = x) (hf : v.ppu.fifo = u.ppu.fifo) (hr : v.ppu.render = u.ppu.render) :
    toPpu v = { toPpu u with core := x } := by
  unfold toPpu; rw [hc, hf, hr]


/-- A timing core without the dot, the render switch and the speed switch; `q` leaves out the bus
write and the catch-up too. -/
abbrev coreBOf {P : Type} (core : GbPpuCore P) (q : Bool) : GbPpuCore P :=
  { core with dot := fun p => p, set_render := fun p _ => p, set_double_speed := fun p _ => p,
              write := bif q then (fun p _ _ => p) else core.write,
              sync_ahead := bif q then (fun p _ => p) else core.sync_ahead }

/-- The specification's and the model's timing cores without the dot, the render switch and the
speed switch; `q` leaves out the bus write and the catch-up too. -/
abbrev coreB (q : Bool) : GbPpuCore PpuState.PpuState := coreBOf coreS q

abbrev coreM (q : Bool) : GbPpuCore Ppu.Unit :=
  { coreOf Ppu.Unit with
    dot := fun p => p, set_render := fun p _ => p, set_double_speed := fun p _ => p,
    write := bif q then (fun p _ _ => p) else (coreOf Ppu.Unit).write,
    sync_ahead := bif q then (fun p _ => p) else (coreOf Ppu.Unit).sync_ahead }

/-- A dictionary without the dot, the render and speed switches, the bus write and the catch-up. -/
def coreQuiet {P : Type} (core : GbPpuCore P) : GbPpuCore P :=
  { core with dot := fun p => p, set_render := fun p _ => p, set_double_speed := fun p _ => p,
              write := fun p _ _ => p, sync_ahead := fun p _ => p }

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


/-! ## The console on the model side, and what an M-cycle asks of it -/

section Console
open RatboyModel.Spec.ApuState (ApuCore)
open Ratboy.Apu (absApu)

abbrev GM := GbCore Ppu.Unit ApuCore
abbrev GS := GbCore PpuState.PpuState ApuCore

/-- The console with its display state as the specification's. -/
def M (g : GM) : GS := Nat.mapC toPpu id g

def noVideo : Ppu.Video := { frame := #[], pixels := 0 }


abbrev PA : GbPpuPort Ppu.Unit := portOf Ppu.Unit
abbrev CA : GbPpuCore Ppu.Unit := coreOf Ppu.Unit
abbrev oA : GbApuOps ApuCore := apuRustOps

open RatboyModel.Spec.GbClock RatboyModel.Spec.GbDmaMachine RatboyModel.Spec.GbBusMachine
  RatboyModel.Spec.GbCycle

open RatboyModel.Spec.GbDma (ticks_per_t)
open RatboyModel.Spec.Step (is_stopped)

/-- What a transfer that resumes the CPU's instruction needs of the state: the CPU cannot reach
STOP, and the clock is 2 or later. -/
def Resumes (c : Nat) (g : GM) : Prop :=
  g.hdma.copying = true → g.hdma.resume = true →
    is_stopped (resume_step PA CA g).cpu.phase = false →
      2 ≤ c ∧ (resume_step PA CA g).hdma.fetched < 256 ∧
        ∃ cm, (resume_step PA CA g).cpu = Ratboy.Cpu.abs cm ∧ ¬ Flip.Capable cm

/-! ### The cycle's body and the speed switch -/

/-- The access's values, on both changes of the display state. -/
theorem atClock_nat {P Q X Y : Type} {f : P → Q} {h : X → Y} {oX : GbApuOps X} {oY : GbApuOps Y}
    {xA : GbPpuPort P} {xB : GbPpuPort Q} {cA : GbPpuCore P} {cB : GbPpuCore Q}
    [Nat.Agrees h oX oY] [Nat.PortAgrees f xA xB] [Nat.CoreAgrees f cA cB] (w : GbCore P X) :
    Flip.atClock xB cB oY (Nat.mapC f h w) = Nat.mapC f h (Flip.atClock xA cA oX w) ∧
      Flip.byte xB cB oY (Nat.mapC f h w) = Flip.byte xA cA oX w := by
  have d : dma_stepped xB cB (Nat.mapC f h w) = Nat.mapC f h (dma_stepped xA cA w) :=
    Nat.GbCycle_dma_stepped _
  have b : before_access xB cB (Nat.mapC f h w) = Nat.mapC f h (before_access xA cA w) :=
    Nat.GbCycle_before_access _
  have p : prefetch_waits (dma_stepped xB cB (Nat.mapC f h w)) =
      prefetch_waits (dma_stepped xA cA w) := congrArg prefetch_waits d
  have a : (Nat.mapC f h w).cpu.next = w.cpu.next := rfl
  refine ⟨?_, ?_⟩
  · unfold Flip.atClock
    rw [a, p, b]
    exact (congrArg _ (Nat.GbCycle_accessed _ _ _)).trans (Nat.GbCycle_dmg_oam_bug _ _)
  · unfold Flip.byte
    rw [a, p, b]
    exact Nat.GbCycle_access_data _ _ _

/-- What the M-cycle from the model state `zm` needs of it, besides `Inv`. -/
structure Ready (zm : Gb Ppu.Unit Ratboy.Apu.Apu) : Prop where
  reach : Reach.Inv zm
  serial : SerialBound zm.serial
  /-- Where the speed switches, the LY event is near and the clock is past the power-up. -/
  near : (body_after PA CA oA (absGA zm)).double_speed ≠ zm.double_speed →
    GoodLy.G 0 zm.ppu ∧ 2 ≤ zm.ppu.ppu.cc.toNat
  /-- Before clock 2 the CPU neither writes nor acknowledges. -/
  young : zm.ppu.ppu.cc.toNat < 2 → Flip.Calm (Clock.dmg_early_wake (Clock.prologue zm)).cpu
  /-- No HDMA service before clock 2. -/
  hdma : body_runs PA CA (absGA zm) = false → 2 ≤ zm.ppu.ppu.cc.toNat
  resume : Resumes zm.ppu.ppu.cc.toNat (body_after PA CA oA (absGA zm))

/-- A cycle the CPU does not run switches no speed. -/
theorem body_after_ds (z : GM) (h : body_runs PA CA z = false) :
    (body_after PA CA oA z).double_speed = z.double_speed := by
  have eA : body_after PA CA oA z =
      (match (GbCycle.prologue PA CA z).hdma.copying with
        | true => GbCycle.prologue PA CA z
        | false => (match Nat.blt 0 (GbCycle.prologue PA CA z).stall with
          | true => stall_step PA CA (GbCycle.prologue PA CA z)
          | false => body_cpu PA CA oA (woken_cycle PA CA z))) := rfl
  have eR : body_runs PA CA z =
      (match (GbCycle.prologue PA CA z).hdma.copying with
        | true => false
        | false => (match Nat.blt 0 (GbCycle.prologue PA CA z).stall with
          | true => true
          | false => Bool.not (serves (woken_cycle PA CA z)))) := rfl
  rw [eR] at h
  rw [eA]
  cases c : (GbCycle.prologue PA CA z).hdma.copying
  · rw [c] at h
    cases st : Nat.blt 0 (GbCycle.prologue PA CA z).stall
    · rw [st] at h
      have sv : serves (woken_cycle PA CA z) = true := by
        simpa using h
      show (body_cpu PA CA oA (woken_cycle PA CA z)).double_speed = z.double_speed
      have e : body_cpu PA CA oA (woken_cycle PA CA z) = woken_cycle PA CA z := by
        show (match serves (woken_cycle PA CA z) with
          | true => woken_cycle PA CA z
          | false => cpu_access PA CA oA (woken_cycle PA CA z)) = _
        rw [sv]
      rw [e]
      exact Flip.woken_ds _ _ _
    · rw [st] at h; exact absurd h (by simp)
  · exact Flip.prologue_ds _ _ _

/-! The body on the model's states (`body_link`, the sound unit swapped by naturality). -/

theorem body_after_real (zm : Gb Ppu.Unit Ratboy.Apu.Apu) :
    body_after PA CA oA (absGA zm) = absGA (Clock.m_cycle_body zm {}).1 := by
  have a : absG (Clock.m_cycle_body zm {}).1 =
      body_after PA CA (apuOf Ratboy.Apu.Apu) (absG zm) := (body_link zm {}).1
  show body_after PA CA oA (Nat.mapC _root_.id absApu (absG zm)) =
    Nat.mapC _root_.id absApu (absG (Clock.m_cycle_body zm {}).1)
  rw [a]
  exact Nat.GbCycle_body_after (f := _root_.id) (h := absApu) _

theorem body_ds_real (zm : Gb Ppu.Unit Ratboy.Apu.Apu) :
    (body_after PA CA oA (absGA zm)).double_speed = (Clock.m_cycle_body zm {}).1.double_speed := by
  rw [body_after_real]
  rfl

theorem body_runs_real (zm : Gb Ppu.Unit Ratboy.Apu.Apu) :
    body_runs PA CA (absGA zm) = (Clock.m_cycle_body zm {}).2.2 := by
  have a : (Clock.m_cycle_body zm {}).2.2 = body_runs PA CA (absG zm) := (body_link zm {}).2
  rw [a]
  exact Nat.GbCycle_body_runs (f := _root_.id) (h := absApu) _

/-- The console with both chips as their specifications state them. -/
def absGS (g : Gb Ppu.Unit Ratboy.Apu.Apu) : GS := M (absGA g)

/-- Powering up, on the specifications' states. -/
def upS (g : Gb Ppu.Unit Ratboy.Apu.Apu) (s : GS) : GS :=
  GbPower.power_up s (toPpu (Ratboy.Gb.power_up g).ppu) (absApu (Ratboy.Gb.power_up g).apu)


end Console

end Ratboy.Machine.Link.Real
