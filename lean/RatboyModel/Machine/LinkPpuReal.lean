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
/-! Plugging the display unit's specification into the machine link.

The display links hold on the states of `Good` below the clock room, not on every state, so the
console's specification is not moved there by one naturality over `Ppu.Unit`. Instead:

- `S c`: the display states that are `Good`, render, and whose clock is `c`. Every operation but the
  dot keeps it, so the generated naturality theorems (`ChipNat.lean`) apply twice from `S c`, to the
  model (`Subtype.val`) and to the specification (`toPpu ∘ Subtype.val`), for every console function
  that does not run a dot.
- the speed switch keeps none of it: it is taken out of the CPU's access (`FlipLink.lean`) and
  done by hand after the cycle's body (`body_step`).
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

variable [γ : Grade]

abbrev S (c : Nat) (m : Mode c) := { u : Ppu.Unit // Inv c u ∧ m.Q u }

variable {c : Nat} {m : Mode c}

private theorem lcdOk (r : Room c) (u : S c m) : LinkLcdOk.LcdOk u.1.ppu.toCore :=
  good_lcdOk u.1 u.2.1.1 (by have := r.hi; have := u.2.1.2.2.2; omega)

private theorem hi_of (r : Room c) (u : S c m) : u.1.ppu.cc.toNat + 8 < ROOM := by
  have := r.hi; have := u.2.1.2.2.2; omega

/-- An operation that keeps `Good` keeps the invariant: the clock and the switch are kept by all. -/
private def lift (u : S c m) (v : Ppu.Unit) (g : Good v) (gg : GoodLy.G γ.j v)
    (hc : DmaPpu.cc v = DmaPpu.cc u.1)
    (hr : v.ppu.render = u.1.ppu.render) (q : m.Q v) : S c m :=
  ⟨v, ⟨g, gg, hr.trans u.2.1.2.2.1, (congrArg UInt64.toNat hc).trans u.2.1.2.2.2⟩, q⟩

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
          (L.write _ _ _ p.2.1.1 (hi_of r p) (by have := m.two h; have := p.2.1.2.2.2; omega)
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

/-- The specification's and the model's timing cores without the dot, the render switch and the
speed switch; `q` leaves out the bus write and the catch-up too. -/
abbrev coreB (q : Bool) : GbPpuCore PpuState.PpuState :=
  { coreS with dot := fun p => p, set_render := fun p _ => p, set_double_speed := fun p _ => p,
               write := bif q then (fun p _ _ => p) else coreS.write,
               sync_ahead := bif q then (fun p _ => p) else coreS.sync_ahead }

abbrev coreM (q : Bool) : GbPpuCore Ppu.Unit :=
  { coreOf Ppu.Unit with
    dot := fun p => p, set_render := fun p _ => p, set_double_speed := fun p _ => p,
    write := bif q then (fun p _ _ => p) else (coreOf Ppu.Unit).write,
    sync_ahead := bif q then (fun p _ => p) else (coreOf Ppu.Unit).sync_ahead }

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

private theorem bytes_toBytes (l : List Nat) : Cart.bytes (toBytes l) = l.map (fun x => x % 256) := by
  unfold Cart.bytes toBytes
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  show (UInt8.ofNat x).toNat = x % 256
  simp [UInt8.toNat_ofNat']

private theorem u8_toNat (x : Nat) : x.toUInt8.toNat = x % 256 := by
  show (UInt8.ofNat x).toNat = _
  simp [UInt8.toNat_ofNat']

private theorem u16_toNat (x : Nat) : x.toUInt16.toNat = x % 65536 := by
  show (UInt16.ofNat x).toNat = _
  simp [UInt16.toNat_ofNat']

private theorem toPpu_mk (u v : Ppu.Unit) (x : PpuState.PpuCore) (y : PpuState.PpuFifo)
    (hc : absCore v.ppu.toCore = x) (hf : absFifo v.ppu.fifo = y) (hr : v.ppu.render = u.ppu.render) :
    toPpu v = { core := x, render := u.ppu.render, fifo := y } := by
  unfold toPpu; rw [hc, hf, hr]

private theorem toPpu_core (u v : Ppu.Unit) (x : PpuState.PpuCore)
    (hc : absCore v.ppu.toCore = x) (hf : v.ppu.fifo = u.ppu.fifo) (hr : v.ppu.render = u.ppu.render) :
    toPpu v = { toPpu u with core := x } := by
  unfold toPpu; rw [hc, hf, hr]

theorem specPort :
    Nat.PortAgrees (fun p : S c m => toPpu p.1) (portA m r) portS := by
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
  case render => intro a; exact a.2.1.2.2.1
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

theorem specCore : Nat.CoreAgrees (fun p : S c m => toPpu p.1) (coreA m L r) (coreB m.quiet) := by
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

private theorem irr_ack_if (g : GbCore P B) (x : Option Nat) :
    ack_if port { core with dot := d, set_render := s } g x = ack_if port core g x := by
  cases x <;> rfl

private theorem irr_complete (g : GbCore P B) (v : Nat) :
    complete_cpu port { core with dot := d, set_render := s } apu g v =
      complete_cpu port core apu g v := by
  have e : ∀ x : GbCore P B, clock_cpu port { core with dot := d, set_render := s } x v =
      clock_cpu port core x v := fun _ => rfl
  have e2 : ∀ x : GbCore P B, after_clock port { core with dot := d, set_render := s } apu
      (reads { core with dot := d, set_render := s } apu) x =
      after_clock port core apu (reads core apu) x := fun _ => rfl
  simp only [complete_cpu, acknowledge, irr_ack_if, e, e2]

private theorem irr_service_read (a : RatboyModel.Spec.State.Access) (g : GbCore P B) :
    service_read port { core with dot := d, set_render := s } a g = service_read port core a g := by
  cases a <;> rfl

private theorem irr_service_data (a : RatboyModel.Spec.State.Access) (g : GbCore P B) :
    service_data port { core with dot := d, set_render := s } apu a g =
      service_data port core apu a g := by
  cases a <;> rfl

private theorem irr_service (g : GbCore P B) :
    service_start port { core with dot := d, set_render := s } apu
        (dma_stepped port { core with dot := d, set_render := s } g) =
      service_start port core apu (dma_stepped port core g) := by
  have e : dma_stepped port { core with dot := d, set_render := s } g =
      dma_stepped port core g := rfl
  rw [e]
  simp only [service_start, service_fetch, service_byte, irr_service_read, irr_service_data]

private theorem irr_accessed (a : RatboyModel.Spec.State.Access) (b : Bool) (g : GbCore P B) :
    accessed port { core with dot := d, set_render := s } apu a b g =
      accessed port core apu a b g := by
  cases a <;> rfl

private theorem irr_access_data (a : RatboyModel.Spec.State.Access) (b : Bool) (g : GbCore P B) :
    access_data port { core with dot := d, set_render := s } apu a b g =
      access_data port core apu a b g := by
  cases a <;> rfl

private theorem irr_bug_access (a : RatboyModel.Spec.State.Access) (g : GbCore P B) :
    bug_of_access { core with dot := d, set_render := s } a g = bug_of_access core a g := by
  cases a <;> rfl

private theorem irr_bug_idu (x : Option Nat) (g : GbCore P B) :
    bug_of_idu { core with dot := d, set_render := s } x g = bug_of_idu core x g := by
  cases x <;> rfl

private theorem irr_bug (a : RatboyModel.Spec.State.Access) (g : GbCore P B) :
    dmg_oam_bug { core with dot := d, set_render := s } a g = dmg_oam_bug core a g := by
  unfold dmg_oam_bug oam_bug_access
  simp only [irr_bug_access, irr_bug_idu]

private theorem irr_cpu_access (g : GbCore P B) :
    cpu_access port { core with dot := d, set_render := s } apu g = cpu_access port core apu g := by
  have e : before_access port { core with dot := d, set_render := s } g =
      before_access port core g := rfl
  have e' : dma_stepped port { core with dot := d, set_render := s } g =
      dma_stepped port core g := rfl
  simp only [cpu_access, cpu_access_with, e, e', irr_complete, irr_accessed, irr_access_data, irr_bug]

private theorem irr_body_after (g : GbCore P B) :
    body_after port { core with dot := d, set_render := s } apu g = body_after port core apu g := by
  have e : prologue port { core with dot := d, set_render := s } g = prologue port core g := rfl
  have e1 : stall_step port { core with dot := d, set_render := s } (prologue port core g) =
      stall_step port core (prologue port core g) := rfl
  have e2 : woken_cycle port { core with dot := d, set_render := s } g =
      woken_cycle port core g := rfl
  simp only [body_after, body_cpu, e, e1, e2, irr_cpu_access]

private theorem irr_sent (g : GbCore P B) :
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

abbrev GM := GbCore Ppu.Unit ApuCore
abbrev GS := GbCore PpuState.PpuState ApuCore

/-- The console with its display state as the specification's. -/
def M (g : GM) : GS := Nat.mapC toPpu id g

private instance sameApu {X : Type} (o : GbApuOps X) : Nat.Agrees (id : X → X) o o := by
  constructor <;> intros <;> rfl

/-- The console at `S c m`. -/
private def at_ (m : Mode c) (g : GM) (h : Inv c g.ppu) (q : m.Q g.ppu) :
    GbCore (S c m) ApuCore :=
  Nat.mapC (fun _ => ⟨g.ppu, h, q⟩) id g

/-- A function of the console that commutes with both changes of the display state. -/
private theorem carry (m : Mode c) (fA : GM → GM) (fS : GS → GS)
    (fX : GbCore (S c m) ApuCore → GbCore (S c m) ApuCore)
    (hA : ∀ x, fA (Nat.mapC Subtype.val id x) = Nat.mapC Subtype.val id (fX x))
    (hS : ∀ x, fS (Nat.mapC (fun p => toPpu p.1) id x) = Nat.mapC (fun p => toPpu p.1) id (fX x))
    (g : GM) (h : Inv c g.ppu) (q : m.Q g.ppu) :
    fS (M g) = M (fA g) ∧ Inv c (fA g).ppu ∧ m.Q (fA g).ppu := by
  have a : fA g = Nat.mapC Subtype.val id (fX (at_ m g h q)) := hA (at_ m g h q)
  have b : fS (M g) = Nat.mapC (fun p => toPpu p.1) id (fX (at_ m g h q)) := hS (at_ m g h q)
  refine ⟨?_, ?_⟩
  · rw [b, a]; rfl
  · rw [a]; exact (fX (at_ m g h q)).ppu.2

/-- The same for a value read off the console. -/
private theorem carry_value {α : Type} (m : Mode c) (fA : GM → α) (fS : GS → α)
    (fX : GbCore (S c m) ApuCore → α)
    (hA : ∀ x, fA (Nat.mapC Subtype.val id x) = fX x)
    (hS : ∀ x, fS (Nat.mapC (fun p => toPpu p.1) id x) = fX x)
    (g : GM) (h : Inv c g.ppu) (q : m.Q g.ppu) : fS (M g) = fA g :=
  (hS (at_ m g h q)).trans (hA (at_ m g h q)).symm

/-! ## Simulation with the clock budget -/

/-- `fS` follows `fA` from the states at any clock with room, and moves the clock by at most `K`. -/
def Sim (K : Nat) (fA : GM → GM) (fS : GS → GS) : Prop :=
  ∀ (c : Nat) (g : GM), Inv c g.ppu → c + K + 8 < ROOM →
    fS (M g) = M (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

theorem Sim.comp {a b : Nat} {f f' : GM → GM} {s s' : GS → GS} (x : Sim a f s) (y : Sim b f' s') :
    Sim (a + b) (fun g => f' (f g)) (fun g => s' (s g)) := by
  intro c g h hi
  obtain ⟨e1, c1, l1, u1, h1⟩ := x c g h (by omega)
  obtain ⟨e2, c2, l2, u2, h2⟩ := y c1 (f g) h1 (by omega)
  refine ⟨?_, c2, by omega, by omega, h2⟩
  show s' (s (M g)) = _
  rw [e1, e2]

theorem Sim.mono {a b : Nat} {f : GM → GM} {s : GS → GS} (x : Sim a f s) (le : a ≤ b) :
    Sim b f s := by
  intro c g h hi
  obtain ⟨e, c', l, u, h'⟩ := x c g h (by omega)
  exact ⟨e, c', l, by omega, h'⟩

theorem Sim.id : Sim 0 (fun g => g) (fun g => g) :=
  fun c _ h _ => ⟨rfl, c, Nat.le_refl _, Nat.le_refl _, h⟩

/-- A branch or a number read off the state, the same on both sides. -/
theorem Sim.dep {α : Type} {K : Nat} (dA : GM → α) (dS : GS → α) (f : α → GM → GM)
    (s : α → GS → GS) (x : ∀ v, (∃ g, dA g = v) → Sim K (f v) (s v))
    (d : ∀ (c : Nat) (g : GM), Inv c g.ppu → c + K + 8 < ROOM → dS (M g) = dA g) :
    Sim K (fun g => f (dA g) g) (fun g => s (dS g) g) := by
  intro c g h hi
  have e := d c g h hi
  obtain ⟨k, r⟩ := x (dA g) ⟨g, rfl⟩ c g h hi
  refine ⟨?_, r⟩
  show s (dS (M g)) (M g) = _
  rw [e, k]

/-- `Sim` from clock 2 on: what HDMA's copy needs, which writes VRAM. -/
def Sim2 (K : Nat) (fA : GM → GM) (fS : GS → GS) : Prop :=
  ∀ (c : Nat) (g : GM), Inv c g.ppu → 2 ≤ c → c + K + 8 < ROOM →
    fS (M g) = M (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

theorem Sim.two {K : Nat} {f : GM → GM} {s : GS → GS} (x : Sim K f s) : Sim2 K f s :=
  fun c g h _ hi => x c g h hi

theorem Sim2.comp {a b : Nat} {f f' : GM → GM} {s s' : GS → GS} (x : Sim2 a f s)
    (y : Sim2 b f' s') : Sim2 (a + b) (fun g => f' (f g)) (fun g => s' (s g)) := by
  intro c g h two hi
  obtain ⟨e1, c1, l1, u1, h1⟩ := x c g h two (by omega)
  obtain ⟨e2, c2, l2, u2, h2⟩ := y c1 (f g) h1 (by omega) (by omega)
  refine ⟨?_, c2, by omega, by omega, h2⟩
  show s' (s (M g)) = _
  rw [e1, e2]

theorem Sim2.dep {α : Type} {K : Nat} (dA : GM → α) (dS : GS → α) (f : α → GM → GM)
    (s : α → GS → GS) (x : ∀ v, (∃ g, dA g = v) → Sim2 K (f v) (s v))
    (d : ∀ (c : Nat) (g : GM), Inv c g.ppu → 2 ≤ c → c + K + 8 < ROOM → dS (M g) = dA g) :
    Sim2 K (fun g => f (dA g) g) (fun g => s (dS g) g) := by
  intro c g h two hi
  have e := d c g h two hi
  obtain ⟨k, r⟩ := x (dA g) ⟨g, rfl⟩ c g h two hi
  refine ⟨?_, r⟩
  show s (dS (M g)) (M g) = _
  rw [e, k]

theorem Sim2.ite {K : Nat} {a b : GM → GM} {a' b' : GS → GS} (q : GM → Bool) (q' : GS → Bool)
    (e : ∀ g, q' (M g) = q g) (x : Sim2 K a a') (y : Sim2 K b b') :
    Sim2 K (fun g => match q g with | true => a g | false => b g)
      (fun g => match q' g with | true => a' g | false => b' g) := by
  refine Sim2.dep q q' (fun v g => match v with | true => a g | false => b g)
    (fun v g => match v with | true => a' g | false => b' g) (fun v _ => ?_)
    (fun _ g _ _ _ => e g)
  cases v
  · exact y
  · exact x

/-! ### The dot -/

def noVideo : Ppu.Video := { frame := #[], pixels := 0 }

include L in
theorem dot_step (u : Ppu.Unit) (h : Inv c u) (hi : c + 2 + 8 < ROOM) :
    coreS.dot (toPpu u) = toPpu (DmaPpu.dot u) ∧
      ∃ c', c ≤ c' ∧ c' ≤ c + 2 ∧ Inv c' (DmaPpu.dot u) := by
  have r : Room c := ⟨by omega⟩
  have ok : LinkLcdOk.LcdOk u.ppu.toCore := lcdOk r (⟨u, h, trivial⟩ : S c (mQuiet c))
  have e : (DmaPpu.dot u).ppu = (Ratboy.Ppu.Ppu.dot u.ppu noVideo).1 :=
    FifoVideo.ppu_dot_fifo u.video noVideo u.ppu
  obtain ⟨a, b, _, d⟩ := LinkLcdOk.dot_ok u.ppu noVideo ok
  have av : absVideo noVideo = blank := rfl
  rw [av] at b
  refine ⟨?_, ?_⟩
  · have t : toPpu (DmaPpu.dot u) =
        { core := PpuPortLcd.dot_core (absCore u.ppu.toCore), render := u.ppu.render,
          fifo := PpuPortLcd.dot_fifo (absCore u.ppu.toCore) u.ppu.render (absFifo u.ppu.fifo) blank } :=
      toPpu_mk u (DmaPpu.dot u) _ _ (by rw [e]; exact a) (by rw [e]; exact b) (by rw [e]; exact d)
    exact t.symm
  · obtain ⟨n, le, cc⟩ := k.dot u
    have hc : u.ppu.cc.toNat = c := h.2.2.2
    have hr : ROOM = 2 ^ 60 := rfl
    have cc' : (DmaPpu.dot u).ppu.cc = u.ppu.cc + n.toUInt64 := cc
    have nn : n.toUInt64.toNat = n := by
      show (UInt64.ofNat n).toNat = n
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have val : (DmaPpu.dot u).ppu.cc.toNat = c + n := by
      rw [cc', UInt64.toNat_add, nn, hc, Nat.mod_eq_of_lt (by omega)]
    exact ⟨c + n, by omega, by omega,
      good_dot1 u h.1 (by omega), (GoodLy.G_dot u h.1 (by omega) h.2.1).mono (by omega),
      (o.dot u).trans h.2.2.1, val⟩

/-! ### The functions below the dot -/

theorem Sim.still {fA : GM → GM} {fS : GS → GS}
    (h : ∀ c, Room c → ∃ fX : GbCore (S c (mQuiet c)) ApuCore → GbCore (S c (mQuiet c)) ApuCore,
      (∀ x, fA (Nat.mapC Subtype.val _root_.id x) = Nat.mapC Subtype.val _root_.id (fX x)) ∧
      (∀ x, fS (Nat.mapC (fun p => toPpu p.1) _root_.id x) =
        Nat.mapC (fun p => toPpu p.1) _root_.id (fX x))) : Sim 0 fA fS := by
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
theorem sim_post : Sim 0 (fun g => apu_dot oA (frame_dot PA (take_ppu_irqs PA g))) (fun g => apu_dot oA (frame_dot portS (take_ppu_irqs portS g))) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
    refine ⟨fun g => apu_dot oA (frame_dot (portA (mQuiet c) r) (take_ppu_irqs (portA (mQuiet c) r) g)), fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => apu_dot oA (frame_dot PA (take_ppu_irqs PA g))) (Nat.mapC Subtype.val _root_.id x) = _
      exact (congrArg _ ((congrArg _ (Nat.GbClock_take_ppu_irqs _)).trans (Nat.GbClock_frame_dot _))).trans (Nat.GbClock_apu_dot _)
    · show (fun g : GS => apu_dot oA (frame_dot portS (take_ppu_irqs portS g))) (Nat.mapC (fun p => toPpu p.1) _root_.id x) = _
      exact (congrArg _ ((congrArg _ (Nat.GbClock_take_ppu_irqs _)).trans (Nat.GbClock_frame_dot _))).trans (Nat.GbClock_apu_dot _)

include L in
theorem sim_ticked : Sim 0 (fun g => GbClock.ticked g) (fun g => GbClock.ticked g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
    refine ⟨fun g => GbClock.ticked g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => GbClock.ticked g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbClock_ticked _
    · show (fun g : GS => GbClock.ticked g) (Nat.mapC (fun p => toPpu p.1) _root_.id x) = _
      exact Nat.GbClock_ticked _

include L in
theorem sim_crystal : Sim 0 (fun g => crystal g) (fun g => crystal g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
    refine ⟨fun g => crystal g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => crystal g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbClock_crystal _
    · show (fun g : GS => crystal g) (Nat.mapC (fun p => toPpu p.1) _root_.id x) = _
      exact Nat.GbClock_crystal _

include L in
theorem sim_counter_t : Sim 0 (fun g => counter_t g) (fun g => counter_t g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
    refine ⟨fun g => counter_t g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => counter_t g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbClock_counter_t _
    · show (fun g : GS => counter_t g) (Nat.mapC (fun p => toPpu p.1) _root_.id x) = _
      exact Nat.GbClock_counter_t _

include L in
theorem sim_copy_if (h4 : γ.j ≤ 4) (b : Bool) : Sim2 0 (fun g => copy_if PA CA (reads CA oA) g b) (fun g => copy_if portS coreS (reads coreS oA) g b) := by
  intro c g hi two room
  have r : Room c := ⟨by omega⟩
  haveI := valPort (mLoud c two h4) r; haveI := valCore (mLoud c two h4) L r
  haveI := specPort (mLoud c two h4) r; haveI := specCore (mLoud c two h4) L r
  have k := carry (mLoud c two h4) (fun g => copy_if PA CA (reads CA oA) g b)
    (fun g => copy_if portS coreS (reads coreS oA) g b)
    (fun g => copy_if (portA (mLoud c two h4) r) (coreA (mLoud c two h4) L r)
      (reads (coreA (mLoud c two h4) L r) oA) g b)
    (fun x => by
      show copy_if PA (coreM false) (reads (coreM false) oA) (Nat.mapC Subtype.val _root_.id x) b = _
      exact Nat.GbDmaMachine_copy_if _ _)
    (fun x => by
      show copy_if portS (coreB false) (reads (coreB false) oA)
        (Nat.mapC (fun p => toPpu p.1) _root_.id x) b = _
      exact Nat.GbDmaMachine_copy_if _ _) g hi trivial
  exact ⟨k.1, c, Nat.le_refl _, Nat.le_refl _, k.2.1⟩

include L in
theorem sim_window_done (b : Bool) : Sim 0 (fun g => window_done PA b g) (fun g => window_done portS b g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
    refine ⟨fun g => window_done (portA (mQuiet c) r) b g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => window_done PA b g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_window_done _ _
    · show (fun g : GS => window_done portS b g) (Nat.mapC (fun p => toPpu p.1) _root_.id x) = _
      exact Nat.GbCycle_window_done _ _

include L in
theorem sim_tail_resumed : Sim 0 (fun g => tail_resumed (hdma_finish PA g)) (fun g => tail_resumed (hdma_finish portS g)) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
    refine ⟨fun g => tail_resumed (hdma_finish (portA (mQuiet c) r) g), fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => tail_resumed (hdma_finish PA g)) (Nat.mapC Subtype.val _root_.id x) = _
      exact (congrArg _ (Nat.GbDmaMachine_hdma_finish _)).trans (Nat.GbCycle_tail_resumed _)
    · show (fun g : GS => tail_resumed (hdma_finish portS g)) (Nat.mapC (fun p => toPpu p.1) _root_.id x) = _
      exact (congrArg _ (Nat.GbDmaMachine_hdma_finish _)).trans (Nat.GbCycle_tail_resumed _)

include L in
theorem sim_resume_step : Sim 0 (fun g => resume_step PA CA g) (fun g => resume_step portS coreS g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
    refine ⟨fun g => resume_step (portA (mQuiet c) r) (coreA (mQuiet c) L r) g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => resume_step PA (coreM true) g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_resume_step _
    · show (fun g : GS => resume_step portS (coreB true) g) (Nat.mapC (fun p => toPpu p.1) _root_.id x) = _
      exact Nat.GbCycle_resume_step _

include L in
theorem sim_service : Sim 0 (fun g => service_start PA CA oA (dma_stepped PA CA g)) (fun g => service_start portS coreS oA (dma_stepped portS coreS g)) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
    haveI : Nat.CoreAgrees (Subtype.val : S c (mQuiet c) → Ppu.Unit) (coreA (mQuiet c) L r) (coreQuiet CA) :=
      valCore (mQuiet c) L r
    haveI : Nat.CoreAgrees (fun p : S c (mQuiet c) => toPpu p.1) (coreA (mQuiet c) L r) (coreQuiet coreS) :=
      specCore (mQuiet c) L r
    refine ⟨fun g => service_start (portA (mQuiet c) r) (coreA (mQuiet c) L r) oA (dma_stepped (portA (mQuiet c) r) (coreA (mQuiet c) L r) g), fun x => ?_, fun x => ?_⟩
    · show _ = _
      rw [← irr_service2 PA CA oA]
      exact (congrArg _ (Nat.GbCycle_dma_stepped _)).trans (Nat.GbCycle_service_start _)
    · show _ = _
      rw [← irr_service2 portS coreS oA]
      exact (congrArg _ (Nat.GbCycle_dma_stepped _)).trans (Nat.GbCycle_service_start _)

include L in
theorem sim_m_tail : Sim 0 (fun g => m_cycle_tail PA g) (fun g => m_cycle_tail portS g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
    refine ⟨fun g => m_cycle_tail (portA (mQuiet c) r) g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => m_cycle_tail PA g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbClock_m_cycle_tail _
    · show (fun g : GS => m_cycle_tail portS g) (Nat.mapC (fun p => toPpu p.1) _root_.id x) = _
      exact Nat.GbClock_m_cycle_tail _

include L in
theorem sim_buttons (b : Nat) : Sim 0 (fun g => buttons_set g b) (fun g => buttons_set g b) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
    refine ⟨fun g => buttons_set g b, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => buttons_set g b) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_buttons_set _ _
    · show (fun g : GS => buttons_set g b) (Nat.mapC (fun p => toPpu p.1) _root_.id x) = _
      exact Nat.GbCycle_buttons_set _ _

include L in
theorem sim_cut : Sim 0 (fun g => cut g) (fun g => cut g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
    refine ⟨fun g => cut g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => cut g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_cut _
    · show (fun g : GS => cut g) (Nat.mapC (fun p => toPpu p.1) _root_.id x) = _
      exact Nat.GbCycle_cut _

include L in
theorem sim_off : Sim 0 (fun g => off_cycle g) (fun g => off_cycle g) :=
  Sim.still fun c r => by
    haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r; haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
    refine ⟨fun g => off_cycle g, fun x => ?_, fun x => ?_⟩
    · show (fun g : GM => off_cycle g) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_off_cycle _
    · show (fun g : GS => off_cycle g) (Nat.mapC (fun p => toPpu p.1) _root_.id x) = _
      exact Nat.GbCycle_off_cycle _

open RatboyModel.Spec.GbDma (ticks_per_t)
open RatboyModel.Spec.Step (is_stopped)

/-! ### The dot chain -/

theorem Sim.ite {K : Nat} {a b : GM → GM} {a' b' : GS → GS} (q : GM → Bool) (q' : GS → Bool)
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
    (fun g => { g with ppu := coreS.dot g.ppu }) := by
  intro c g h hi
  obtain ⟨e, r⟩ := dot_step L g.ppu h hi
  refine ⟨?_, r⟩
  show { M g with ppu := coreS.dot (toPpu g.ppu) } = M { g with ppu := DmaPpu.dot g.ppu }
  rw [e]; rfl

include L in
theorem sim_dot : Sim 2 (dot PA CA oA) (dot portS coreS oA) :=
  (sim_dotStep L).comp (sim_post L)

include L in
theorem sim_dot_on_even : Sim 2 (dot_on_even PA CA oA) (dot_on_even portS coreS oA) :=
  Sim.ite (fun g => Nat.beq (Nat.land g.tick_phase 1) 0)
    (fun g => Nat.beq (Nat.land g.tick_phase 1) 0) (fun _ => rfl) (sim_dot L)
    (Sim.id.mono (Nat.zero_le _))

include L in
theorem sim_tick : Sim 2 (tick PA CA oA) (tick portS coreS oA) :=
  ((sim_ticked L).comp (sim_dot_on_even L)).comp (sim_crystal L)

include L in
theorem sim_ticks_n : ∀ n, Sim (2 * n) (ticks_n n PA CA oA) (ticks_n n portS coreS oA)
  | 0 => Sim.id
  | n + 1 => (sim_ticks_n n).comp (sim_tick L)

include L in
theorem sim_t_cycle : Sim 4 (t_cycle PA CA oA) (t_cycle portS coreS oA) := by
  have x : Sim 4 (fun g => ticks_n (ticks_per_t g.double_speed) PA CA oA g)
      (fun g => ticks_n (ticks_per_t g.double_speed) portS coreS oA g) :=
    Sim.dep (fun g => g.double_speed) (fun g => g.double_speed)
      (fun v g => ticks_n (ticks_per_t v) PA CA oA g)
      (fun v g => ticks_n (ticks_per_t v) portS coreS oA g)
      (fun v _ => (sim_ticks_n L _).mono (by cases v <;> decide)) (fun _ _ _ _ => rfl)
  exact (sim_counter_t L).comp x

include L in
theorem sim_run_t : ∀ n, Sim (4 * n) (run_t n PA CA oA) (run_t n portS coreS oA)
  | 0 => Sim.id
  | n + 1 => (sim_run_t n).comp (sim_t_cycle L)

include L in
theorem sim_window_double (h4 : γ.j ≤ 4) :
    Sim2 16 (fun g => window_double PA CA oA (reads CA oA) g)
      (fun g => window_double portS coreS oA (reads coreS oA) g) :=
  (sim_run_t L 4).two.comp (sim_copy_if L h4 true)

include L in
theorem sim_window_single (h4 : γ.j ≤ 4) :
    Sim2 16 (fun g => window_single PA CA oA (reads CA oA) g)
      (fun g => window_single portS coreS oA (reads coreS oA) g) :=
  (((sim_run_t L 2).two.comp (sim_copy_if L h4 false)).comp (sim_run_t L 2).two).comp (sim_copy_if L h4 true)

include L in
theorem sim_copy_cycle (h4 : γ.j ≤ 4) :
    Sim2 16 (copy_cycle PA CA oA (reads CA oA)) (copy_cycle portS coreS oA (reads coreS oA)) :=
  Sim2.ite (fun g => g.double_speed) (fun g => g.double_speed) (fun _ => rfl)
    (sim_window_double L h4) (sim_window_single L h4)

include L in
theorem sim_window (h4 : γ.j ≤ 4) : Sim2 16 (window PA CA oA) (window portS coreS oA) :=
  Sim2.dep (copy_cycle_result PA CA oA (reads CA oA))
    (copy_cycle_result portS coreS oA (reads coreS oA))
    (fun v g => window_done PA v (copy_cycle PA CA oA (reads CA oA) g))
    (fun v g => window_done portS v (copy_cycle portS coreS oA (reads coreS oA) g))
    (fun v _ => (sim_copy_cycle L h4).comp (sim_window_done L v).two)
    (fun c g h two hi => by
      have k := (sim_copy_cycle L h4 c g h two hi).1
      show Nat.beq (copy_cycle portS coreS oA (reads coreS oA) (M g)).hdma.bytes_left 0 = _
      rw [k]; rfl)

include L in
theorem sim_tail_cycle : Sim 16 (tail_cycle PA CA oA) (tail_cycle portS coreS oA) :=
  (sim_run_t L 4).comp (sim_tail_resumed L)

include L in
theorem body_runs_eq (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 8 < ROOM) :
    body_runs portS coreS (M g) = body_runs PA CA g := by
  have r : Room c := ⟨hi⟩
  haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r
  haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
  exact carry_value (mQuiet c) (body_runs PA CA) (body_runs portS coreS)
    (body_runs (portA (mQuiet c) r) (coreA (mQuiet c) L r))
    (fun x => by
      show body_runs PA (coreM true) (Nat.mapC Subtype.val _root_.id x) = _
      exact Nat.GbCycle_body_runs _)
    (fun x => by
      show body_runs portS (coreB true) (Nat.mapC (fun p => toPpu p.1) _root_.id x) = _
      exact Nat.GbCycle_body_runs _) g h trivial

/-! ### One state at a time: the speed switch and the resumed CPU -/

/-- `Sim K` at one state. -/
def At (K c : Nat) (g : GM) (fA : GM → GM) (fS : GS → GS) : Prop :=
  fS (M g) = M (fA g) ∧ ∃ c', c ≤ c' ∧ c' ≤ c + K ∧ Inv c' (fA g).ppu

theorem Sim.at_ {K : Nat} {f : GM → GM} {s : GS → GS} (x : Sim K f s) (c : Nat) (g : GM)
    (h : Inv c g.ppu) (hi : c + K + 8 < ROOM) : At K c g f s := x c g h hi

theorem At.andThen {a b c : Nat} {g : GM} {f f' : GM → GM} {s s' : GS → GS} (x : At a c g f s)
    (y : Sim b f' s') (hi : c + a + b + 8 < ROOM) :
    At (a + b) c g (fun g => f' (f g)) (fun g => s' (s g)) := by
  obtain ⟨e1, c1, l1, u1, h1⟩ := x
  obtain ⟨e2, c2, l2, u2, h2⟩ := y c1 (f g) h1 (by omega)
  refine ⟨?_, c2, by omega, by omega, h2⟩
  show s' (s (M g)) = _
  rw [e1, e2]

theorem At.mono {a b c : Nat} {g : GM} {f : GM → GM} {s : GS → GS} (x : At a c g f s) (le : a ≤ b) :
    At b c g f s := by
  obtain ⟨e, c', l, u, h⟩ := x
  exact ⟨e, c', l, by omega, h⟩

include L in
/-- A CPU that cannot reach STOP is clocked, at clock 2 or later. -/
theorem at_complete (h4 : γ.j ≤ 4) (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 8 < ROOM) (two : 2 ≤ c)
    (cm : Ratboy.Cpu.Cpu) (hc : g.cpu = Ratboy.Cpu.abs cm) (cap : ¬ Flip.Capable cm) (v : Nat)
    (hv : v < 256) :
    At 0 c g (fun g => complete_cpu PA CA oA g v) (fun g => complete_cpu portS coreS oA g v) := by
  have r : Room c := ⟨hi⟩
  let m := mLoud c two h4
  haveI := valPort m r; haveI := valCore m L r; haveI := specPort m r; haveI := specCore m L r
  have a : complete_cpu PA CA oA g v = complete_cpu PA (coreM false) oA g v :=
    (Flip.complete_noflip PA CA oA g v (Flip.clock_running PA CA g v cm hc cap hv)).trans
      (irr_complete PA (Flip.noSpeed CA) oA (fun p => p) (fun p _ => p) g v).symm
  have b : complete_cpu portS coreS oA (M g) v = complete_cpu portS (coreB false) oA (M g) v :=
    (Flip.complete_noflip portS coreS oA (M g) v
      (Flip.clock_running portS coreS (M g) v cm hc cap hv)).trans
      (irr_complete portS (Flip.noSpeed coreS) oA (fun p => p) (fun p _ => p) (M g) v).symm
  have k := carry m (fun g => complete_cpu PA (coreM false) oA g v)
    (fun g => complete_cpu portS (coreB false) oA g v)
    (fun g => complete_cpu (portA m r) (coreA m L r) oA g v)
    (fun x => Nat.GbCycle_complete_cpu _ _) (fun x => Nat.GbCycle_complete_cpu _ _) g h trivial
  refine ⟨?_, c, Nat.le_refl _, Nat.le_refl _, ?_⟩
  · show complete_cpu portS coreS oA (M g) v = M (complete_cpu PA CA oA g v)
    rw [a, b]
    exact k.1
  · show Inv c (complete_cpu PA CA oA g v).ppu
    rw [a]
    exact k.2.1

/-- What a transfer that resumes the CPU's instruction needs of the state: the CPU cannot reach
STOP, and the clock is 2 or later. -/
def Resumes (c : Nat) (g : GM) : Prop :=
  g.hdma.copying = true → g.hdma.resume = true →
    is_stopped (resume_step PA CA g).cpu.phase = false →
      2 ≤ c ∧ (resume_step PA CA g).hdma.fetched < 256 ∧
        ∃ cm, (resume_step PA CA g).cpu = Ratboy.Cpu.abs cm ∧ ¬ Flip.Capable cm

include L in
theorem at_resume_run (h4 : γ.j ≤ 4) (c : Nat) (g : GM) (h : Inv c g.ppu) (hi : c + 16 + 8 < ROOM)
    (x : is_stopped g.cpu.phase = false → 2 ≤ c ∧ g.hdma.fetched < 256 ∧
      ∃ cm, g.cpu = Ratboy.Cpu.abs cm ∧ ¬ Flip.Capable cm) :
    At 16 c g (resume_run PA CA oA) (resume_run portS coreS oA) := by
  have eA : ∀ g : GM, resume_run PA CA oA g =
      (match is_stopped g.cpu.phase with
        | true => g
        | false => run_t 4 PA CA oA (complete_cpu PA CA oA g g.hdma.fetched)) := fun _ => rfl
  have eS : ∀ g : GS, resume_run portS coreS oA g =
      (match is_stopped g.cpu.phase with
        | true => g
        | false => run_t 4 portS coreS oA (complete_cpu portS coreS oA g g.hdma.fetched)) :=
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
    At 16 c g (m_cycle_hdma PA CA oA) (m_cycle_hdma portS coreS oA) := by
  have eA : ∀ g : GM, m_cycle_hdma PA CA oA g =
      (match g.hdma.copying with
        | true => (match g.hdma.resume with
          | true => resume_run PA CA oA (resume_step PA CA g)
          | false => (match g.hdma.tail with
            | true => tail_cycle PA CA oA g
            | false => window PA CA oA g))
        | false => window PA CA oA (service_start PA CA oA (dma_stepped PA CA g))) := fun _ => rfl
  have eS : ∀ g : GS, m_cycle_hdma portS coreS oA g =
      (match g.hdma.copying with
        | true => (match g.hdma.resume with
          | true => resume_run portS coreS oA (resume_step portS coreS g)
          | false => (match g.hdma.tail with
            | true => tail_cycle portS coreS oA g
            | false => window portS coreS oA g))
        | false => window portS coreS oA (service_start portS coreS oA (dma_stepped portS coreS g))) :=
    fun _ => rfl
  have pf : (M g).hdma = g.hdma := rfl
  unfold At
  rw [eA, eS, pf]
  cases q : g.hdma.copying
  · obtain ⟨e, c1, l, u, h1⟩ := (sim_service L).at_ c g h (by omega)
    obtain ⟨e2, c2, l2, u2, h2⟩ := sim_window L h4 c1 _ h1 (by omega) (by omega)
    refine ⟨?_, c2, by omega, by omega, h2⟩
    show window portS coreS oA (service_start portS coreS oA (dma_stepped portS coreS (M g))) = _
    have e' : service_start portS coreS oA (dma_stepped portS coreS (M g)) =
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
        | true => resume_run portS coreS oA (resume_step portS coreS g')
        | false => match g.hdma.tail with
          | true => tail_cycle portS coreS oA g'
          | false => window portS coreS oA g')
    cases q' : g.hdma.resume
    · cases g.hdma.tail
      · exact sim_window L h4 c g h two (by omega)
      · exact (sim_tail_cycle L).at_ c g h (by omega)
    · obtain ⟨e, c1, l, u, h1⟩ := (sim_resume_step L).at_ c g h (by omega)
      have cc : c1 = c := by omega
      subst cc
      have k := at_resume_run L h4 c1 _ h1 (by omega) (x q q')
      refine ⟨?_, k.2⟩
      show resume_run portS coreS oA (resume_step portS coreS (M g)) = _
      have e' : resume_step portS coreS (M g) = M (resume_step PA CA g) := e
      rw [e']
      exact k.1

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

/-- What the walk `m` gives of the cycle's body. -/
structure Walked (m : Mode c) (g : GM) : Prop where
  woken : woken_cycle portS (coreB m.quiet) (M g) = M (woken_cycle PA (coreM m.quiet) g)
  atClock : Flip.atClock portS (coreB m.quiet) oA (M (woken_cycle PA (coreM m.quiet) g)) =
    M (Flip.atClock PA (coreM m.quiet) oA (woken_cycle PA (coreM m.quiet) g))
  byte : Flip.byte portS (coreB m.quiet) oA (M (woken_cycle PA (coreM m.quiet) g)) =
    Flip.byte PA (coreM m.quiet) oA (woken_cycle PA (coreM m.quiet) g)
  body : body_after portS (coreB m.quiet) oA (M g) = M (body_after PA (coreM m.quiet) oA g)
  inv : Inv c (body_after PA (coreM m.quiet) oA g).ppu
  kept : m.Q (body_after PA (coreM m.quiet) oA g).ppu

include L in
theorem walked (r : Room c) (m : Mode c) (g : GM) (h : Inv c g.ppu) (q : m.Q g.ppu) :
    Walked m g := by
  haveI := valPort m r; haveI := valCore m L r; haveI := specPort m r; haveI := specCore m L r
  have w := carry m (woken_cycle PA (coreM m.quiet)) (woken_cycle portS (coreB m.quiet))
    (woken_cycle (portA m r) (coreA m L r))
    (fun x => Nat.GbCycle_woken_cycle _) (fun x => Nat.GbCycle_woken_cycle _) g h q
  have b := carry m (body_after PA (coreM m.quiet) oA) (body_after portS (coreB m.quiet) oA)
    (body_after (portA m r) (coreA m L r) oA)
    (fun x => Nat.GbCycle_body_after _) (fun x => Nat.GbCycle_body_after _) g h q
  let x := at_ m (woken_cycle PA (coreM m.quiet) g) w.2.1 w.2.2
  have a := atClock_nat (f := Subtype.val) (h := _root_.id) (oX := oA) (oY := oA)
    (xA := portA m r) (xB := PA) (cA := coreA m L r) (cB := coreM m.quiet) x
  have s := atClock_nat (f := fun p : S c m => toPpu p.1) (h := _root_.id) (oX := oA) (oY := oA)
    (xA := portA m r) (xB := portS) (cA := coreA m L r) (cB := coreB m.quiet) x
  have ex : Nat.mapC Subtype.val _root_.id x = woken_cycle PA (coreM m.quiet) g := rfl
  have es : Nat.mapC (fun p : S c m => toPpu p.1) _root_.id x =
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
    Flip.patch coreS d (M r) = M (Flip.patch CA d r) ∧ @Inv g8 c (Flip.patch CA d r).ppu := by
  unfold Flip.patch
  have e : (M r).double_speed = r.double_speed := rfl
  rw [e]
  cases r.double_speed == d
  · have g := h.1
    have cc : r.ppu.ppu.cc.toNat = c := h.2.2.2
    have room : r.ppu.ppu.cc.toNat + 8 < ROOM := by omega
    have two' : 2 ≤ r.ppu.ppu.cc.toNat := by omega
    have l := GoodSpeed.set_double_speed_good r.ppu r.double_speed g room two' n
    have t : toPpu (DmaPpu.set_double_speed r.ppu r.double_speed) =
        { core := PpuPortLcd.set_double_speed (absCore r.ppu.ppu.toCore) r.double_speed,
          render := r.ppu.ppu.render,
          fifo := PpuPortLcd.set_double_speed_fifo (absCore r.ppu.ppu.toCore) r.double_speed
            (absFifo r.ppu.ppu.fifo) } :=
      toPpu_mk r.ppu (DmaPpu.set_double_speed r.ppu r.double_speed) _ _ l.1 l.2.1 l.2.2
    refine ⟨?_, ?_⟩
    · show { M r with ppu := coreS.set_double_speed (toPpu r.ppu) r.double_speed } =
        M { r with ppu := DmaPpu.set_double_speed r.ppu r.double_speed }
      have t' : coreS.set_double_speed (toPpu r.ppu) r.double_speed =
          toPpu (DmaPpu.set_double_speed r.ppu r.double_speed) := t.symm
      rw [t']
      rfl
    · exact ⟨L.set_double_speed _ _ g room two' n,
        GoodLy.G_switch _ _ g room,
        (o.set_double_speed _ _).trans h.2.2.1,
        (congrArg UInt64.toNat (k.set_double_speed _ _)).trans h.2.2.2⟩
  · exact ⟨rfl, h.1, h.2.1.mono (Nat.le_trans γ.eight (by decide)), h.2.2⟩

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

set_option maxHeartbeats 2000000 in
omit γ in
include L in
theorem at_body (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv g4 c zm.ppu)
    (hi : c + 8 < ROOM) (rd : Ready zm) :
    ∃ γ' : Grade, ((body_after PA CA oA (absGA zm)).double_speed = zm.double_speed → γ' = g4) ∧
      @At γ' 0 c (absGA zm) (body_after PA CA oA) (body_after portS coreS oA) := by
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
  have nxs : (woken_cycle portS coreS (M z)).cpu = (woken_cycle PA CA z).cpu →
      (woken_cycle portS coreS (M z)).cpu.next = Ratboy.Cpu.absAccess wm.cpu.next := fun e => by
    rw [e, nx]; rfl
  have nxa : (woken_cycle PA CA z).cpu.next = Ratboy.Cpu.absAccess wm.cpu.next := by rw [nx]; rfl
  have dz : (woken_cycle PA CA z).double_speed = z.double_speed := Flip.woken_ds _ _ _
  have dzs : (woken_cycle portS coreS (M z)).double_speed = (M z).double_speed :=
    Flip.woken_ds _ _ _
  by_cases cap : Flip.Capable wm.cpu
  · -- the CPU may switch speed: the silent walk, then the switch by hand
    have calm := Flip.capable_calm wm.cpu inv.step inv.ack cap
    have wk := walked L r (mQuiet c) z hz' trivial
    have eA : body_after PA (coreM true) oA z = body_after PA (Flip.silent CA) oA z :=
      irr_body_after PA (Flip.silent CA) oA (fun p => p) (fun p _ => p) z
    have eS : body_after portS (coreB true) oA (M z) = body_after portS (Flip.silent coreS) oA (M z) :=
      irr_body_after portS (Flip.silent coreS) oA (fun p => p) (fun p _ => p) (M z)
    have ws : woken_cycle portS coreS (M z) = M (woken_cycle PA CA z) := wk.woken
    have nwa := Flip.read_of_calm (woken_cycle PA CA z) wm.cpu nxa calm
    have nws := Flip.read_of_calm (woken_cycle portS coreS (M z)) wm.cpu
      (nxs (by rw [ws]; rfl)) calm
    have qa := Flip.silent_access PA CA oA (woken_cycle PA CA z) nwa
    have fq : Flip.Facts PA (Flip.silent CA) oA (woken_cycle PA CA z) wm.cpu :=
      ⟨qa.1 ▸ fa.cpu, qa.1 ▸ fa.ds, qa.2 ▸ fa.byte⟩
    have fs : Flip.Facts portS (Flip.silent coreS) oA (woken_cycle portS coreS (M z)) wm.cpu := by
      have x1 : Flip.atClock portS (Flip.silent coreS) oA (woken_cycle portS coreS (M z)) =
          M (Flip.atClock PA (Flip.silent CA) oA (woken_cycle PA CA z)) := by
        have k := wk.atClock
        rw [ws]
        rw [(irr_atClock PA _ oA (fun p => p) (fun p _ => p) _).1.symm,
          (irr_atClock portS _ oA (fun p => p) (fun p _ => p) _).1.symm]
        exact k
      have x2 : Flip.byte portS (Flip.silent coreS) oA (woken_cycle portS coreS (M z)) =
          Flip.byte PA (Flip.silent CA) oA (woken_cycle PA CA z) := by
        have k := wk.byte
        rw [ws]
        rw [(irr_atClock PA _ oA (fun p => p) (fun p _ => p) _).2.symm,
          (irr_atClock portS _ oA (fun p => p) (fun p _ => p) _).2.symm]
        exact k
      refine ⟨?_, ?_, ?_⟩
      · rw [x1]; exact fq.cpu
      · rw [x1, ws]; exact fq.ds
      · rw [x2]; exact fq.byte
    have sa := Flip.access_calm PA CA oA _ wm.cpu calm nwa fq
    have ss := Flip.access_calm portS coreS oA _ wm.cpu calm nws fs
    rw [dz] at sa
    rw [dzs] at ss
    have ba : body_after PA CA oA z =
        Flip.patch CA z.double_speed (body_after PA (Flip.silent CA) oA z) :=
      Flip.body_split PA CA oA (Flip.silent CA) z rfl rfl rfl (Flip.patch CA z.double_speed)
        (fun x e => Flip.patch_same _ _ _ e) sa
    have bs : body_after portS coreS oA (M z) =
        Flip.patch coreS z.double_speed (body_after portS (Flip.silent coreS) oA (M z)) :=
      Flip.body_split portS coreS oA (Flip.silent coreS) (M z) rfl rfl rfl
        (Flip.patch coreS z.double_speed) (fun x e => Flip.patch_same _ _ _ e) ss
    have walk : body_after portS (Flip.silent coreS) oA (M z) =
        M (body_after PA (Flip.silent CA) oA z) := by
      rw [← eS, ← eA]
      exact wk.body
    have pds : ∀ x : GM, (Flip.patch CA z.double_speed x).double_speed = x.double_speed :=
      fun x => by unfold Flip.patch; split <;> rfl
    by_cases e : (body_after PA (Flip.silent CA) oA z).double_speed = z.double_speed
    · have pa := Flip.patch_same CA z.double_speed (body_after PA (Flip.silent CA) oA z) e
      have ps := Flip.patch_same coreS z.double_speed (M (body_after PA (Flip.silent CA) oA z)) e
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
      have eS : body_after portS (coreB true) oA (M z) =
          body_after portS (Flip.silent coreS) oA (M z) :=
        irr_body_after portS (Flip.silent coreS) oA (fun p => p) (fun p _ => p) (M z)
      have ws : woken_cycle portS coreS (M z) = M (woken_cycle PA CA z) := wk.woken
      have nwa := Flip.read_of_calm (woken_cycle PA CA z) wm.cpu nxa calm
      have nws := Flip.read_of_calm (woken_cycle portS coreS (M z)) wm.cpu
        (nxs (by rw [ws]; rfl)) calm
      have qa := Flip.silent_access PA CA oA (woken_cycle PA CA z) nwa
      have fq : Flip.Facts PA (Flip.silent CA) oA (woken_cycle PA CA z) wm.cpu :=
        ⟨qa.1 ▸ fa.cpu, qa.1 ▸ fa.ds, qa.2 ▸ fa.byte⟩
      have fs : Flip.Facts portS (Flip.silent coreS) oA (woken_cycle portS coreS (M z)) wm.cpu := by
        have x1 : Flip.atClock portS (Flip.silent coreS) oA (woken_cycle portS coreS (M z)) =
            M (Flip.atClock PA (Flip.silent CA) oA (woken_cycle PA CA z)) := by
          have k := wk.atClock
          rw [ws]
          rw [(irr_atClock PA _ oA (fun p => p) (fun p _ => p) _).1.symm,
            (irr_atClock portS _ oA (fun p => p) (fun p _ => p) _).1.symm]
          exact k
        have x2 : Flip.byte portS (Flip.silent coreS) oA (woken_cycle portS coreS (M z)) =
            Flip.byte PA (Flip.silent CA) oA (woken_cycle PA CA z) := by
          have k := wk.byte
          rw [ws]
          rw [(irr_atClock PA _ oA (fun p => p) (fun p _ => p) _).2.symm,
            (irr_atClock portS _ oA (fun p => p) (fun p _ => p) _).2.symm]
          exact k
        refine ⟨?_, ?_, ?_⟩
        · rw [x1]; exact fq.cpu
        · rw [x1, ws]; exact fq.ds
        · rw [x2]; exact fq.byte
      have fsl : Flip.Facts portS coreS oA (woken_cycle portS coreS (M z)) wm.cpu := by
        have q := Flip.silent_access portS coreS oA _ nws
        exact ⟨q.1 ▸ fs.cpu, q.1 ▸ fs.ds, q.2 ▸ fs.byte⟩
      have sa := Flip.access_young PA CA oA _ wm.cpu calm cap nwa fa fq
      have ss := Flip.access_young portS coreS oA _ wm.cpu calm cap nws fsl fs
      have ba : body_after PA CA oA z = body_after PA (Flip.silent CA) oA z :=
        Flip.body_split PA CA oA (Flip.silent CA) z rfl rfl rfl (fun x => x) (fun _ _ => rfl) sa
      have bs : body_after portS coreS oA (M z) = body_after portS (Flip.silent coreS) oA (M z) :=
        Flip.body_split portS coreS oA (Flip.silent coreS) (M z) rfl rfl rfl (fun x => x)
          (fun _ _ => rfl) ss
      refine ⟨g4, fun _ => rfl, ?_, c, Nat.le_refl _, Nat.le_refl _, ?_⟩
      · rw [ba, bs, ← eS, ← eA]; exact wk.body
      · rw [ba, ← eA]; exact wk.inv
    · -- no speed switch in this cycle
      have two : 2 ≤ c := by omega
      have wk := walked L r (mLoud c two (by decide)) z hz' trivial
      have eA : body_after PA (coreM false) oA z = body_after PA (Flip.noSpeed CA) oA z :=
        irr_body_after PA (Flip.noSpeed CA) oA (fun p => p) (fun p _ => p) z
      have eS : body_after portS (coreB false) oA (M z) =
          body_after portS (Flip.noSpeed coreS) oA (M z) :=
        irr_body_after portS (Flip.noSpeed coreS) oA (fun p => p) (fun p _ => p) (M z)
      have ws : woken_cycle portS coreS (M z) = M (woken_cycle PA CA z) := wk.woken
      have fs : Flip.Facts portS coreS oA (woken_cycle portS coreS (M z)) wm.cpu := by
        have ea : ∀ w : GM, Flip.atClock PA (coreM false) oA w = Flip.atClock PA CA oA w ∧
            Flip.byte PA (coreM false) oA w = Flip.byte PA CA oA w := fun w => by
          have a := irr_atClock PA (Flip.noSpeed CA) oA (fun p => p) (fun p _ => p) w
          have b := Flip.noSpeed_atClock PA CA oA w
          exact ⟨a.1.trans b.1, a.2.trans b.2⟩
        have es : ∀ w : GS, Flip.atClock portS (coreB false) oA w = Flip.atClock portS coreS oA w ∧
            Flip.byte portS (coreB false) oA w = Flip.byte portS coreS oA w := fun w => by
          have a := irr_atClock portS (Flip.noSpeed coreS) oA (fun p => p) (fun p _ => p) w
          have b := Flip.noSpeed_atClock portS coreS oA w
          exact ⟨a.1.trans b.1, a.2.trans b.2⟩
        have x1 : Flip.atClock portS coreS oA (woken_cycle portS coreS (M z)) =
            M (Flip.atClock PA CA oA (woken_cycle PA CA z)) := by
          have k : Flip.atClock portS (coreB false) oA (M (woken_cycle PA CA z)) =
              M (Flip.atClock PA (coreM false) oA (woken_cycle PA CA z)) := wk.atClock
          rw [ws, ← (es _).1, ← (ea _).1]
          exact k
        have x2 : Flip.byte portS coreS oA (woken_cycle portS coreS (M z)) =
            Flip.byte PA CA oA (woken_cycle PA CA z) := by
          have k : Flip.byte portS (coreB false) oA (M (woken_cycle PA CA z)) =
              Flip.byte PA (coreM false) oA (woken_cycle PA CA z) := wk.byte
          rw [ws, ← (es _).2, ← (ea _).2]
          exact k
        refine ⟨?_, ?_, ?_⟩
        · rw [x1]; exact fa.cpu
        · rw [x1, ws]; exact fa.ds
        · rw [x2]; exact fa.byte
      have sa := Flip.access_noflip PA CA oA _ wm.cpu cap fa
      have ss := Flip.access_noflip portS coreS oA _ wm.cpu cap fs
      have ba : body_after PA CA oA z = body_after PA (Flip.noSpeed CA) oA z :=
        Flip.body_split PA CA oA (Flip.noSpeed CA) z rfl rfl rfl (fun x => x) (fun _ _ => rfl) sa
      have bs : body_after portS coreS oA (M z) = body_after portS (Flip.noSpeed coreS) oA (M z) :=
        Flip.body_split portS coreS oA (Flip.noSpeed coreS) (M z) rfl rfl rfl (fun x => x)
          (fun _ _ => rfl) ss
      refine ⟨g4, fun _ => rfl, ?_, c, Nat.le_refl _, Nat.le_refl _, ?_⟩
      · rw [ba, bs, ← eS, ← eA]; exact wk.body
      · rw [ba, ← eA]; exact wk.inv

/-! The body on the model's states (`body_link`, the sound unit swapped by naturality). -/

omit γ in
theorem body_after_real (zm : Gb Ppu.Unit Ratboy.Apu.Apu) :
    body_after PA CA oA (absGA zm) = absGA (Clock.m_cycle_body zm {}).1 := by
  have a : absG (Clock.m_cycle_body zm {}).1 =
      body_after PA CA (apuOf Ratboy.Apu.Apu) (absG zm) := (body_link zm {}).1
  show body_after PA CA oA (Nat.mapC _root_.id absApu (absG zm)) =
    Nat.mapC _root_.id absApu (absG (Clock.m_cycle_body zm {}).1)
  rw [a]
  exact Nat.GbCycle_body_after (f := _root_.id) (h := absApu) _

omit γ in
theorem body_ds_real (zm : Gb Ppu.Unit Ratboy.Apu.Apu) :
    (body_after PA CA oA (absGA zm)).double_speed = (Clock.m_cycle_body zm {}).1.double_speed := by
  rw [body_after_real]
  rfl

omit γ in
theorem body_runs_real (zm : Gb Ppu.Unit Ratboy.Apu.Apu) :
    body_runs PA CA (absGA zm) = (Clock.m_cycle_body zm {}).2.2 := by
  have a : (Clock.m_cycle_body zm {}).2.2 = body_runs PA CA (absG zm) := (body_link zm {}).2
  rw [a]
  exact Nat.GbCycle_body_runs (f := _root_.id) (h := absApu) _

omit γ in
include L in
/-- A cycle's body that switches no speed leaves the LY event at grade 4, on the model's states. -/
theorem body_G4 (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv g4 c zm.ppu)
    (hi : c + 8 < ROOM) (rd : Ready zm)
    (ds : (body_after PA CA oA (absGA zm)).double_speed = zm.double_speed) :
    @Inv g4 c (Clock.m_cycle_body zm {}).1.ppu := by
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
theorem at_m_cycle (c : Nat) (zm : Gb Ppu.Unit Ratboy.Apu.Apu) (h : @Inv g4 c zm.ppu)
    (hi : c + 16 + 8 < ROOM) (rd : Ready zm) :
    @At g4 16 c (absGA zm) (m_cycle PA CA oA) (m_cycle portS coreS oA) := by
  letI : Grade := g4
  have cc : zm.ppu.ppu.cc.toNat = c := h.2.2.2
  have hz : Inv c (absGA zm).ppu := h
  have v := body_runs_eq L c (absGA zm) hz (by omega)
  obtain ⟨γ', hγ, b⟩ := at_body L c zm h (by omega) rd
  have run : @At g4 16 c (absGA zm)
      (fun g => m_cycle_run PA CA oA (body_after PA CA oA g) (body_runs PA CA (absGA zm)))
      (fun g => m_cycle_run portS coreS oA (body_after portS coreS oA g) (body_runs PA CA (absGA zm))) := by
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
      show m_cycle_hdma portS coreS oA (body_after portS coreS oA (M (absGA zm))) = _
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
  have eS : ∀ g : GS, m_cycle portS coreS oA g =
      m_cycle_tail portS (m_cycle_run portS coreS oA (body_after portS coreS oA g)
        (body_runs portS coreS g)) := fun _ => rfl
  refine ⟨?_, ?_⟩
  · rw [eS, v, eA]; exact t.1
  · rw [eA]; exact t.2

/-! ### `Gb::cycle` -/

omit γ in
theorem sent_eq (L : Laws) (c : Nat) (g : GM) (h : @Inv g4 c g.ppu) (hi : c + 8 < ROOM) :
    m_cycle_sent portS coreS (M g) = m_cycle_sent PA CA g := by
  letI : Grade := g4
  have r : Room c := ⟨hi⟩
  haveI := valPort (mQuiet c) r; haveI := valCore (mQuiet c) L r
  haveI := specPort (mQuiet c) r; haveI := specCore (mQuiet c) L r
  haveI : Nat.CoreAgrees (Subtype.val : S c (mQuiet c) → Ppu.Unit) (coreA (mQuiet c) L r) (coreQuiet CA) :=
    valCore (mQuiet c) L r
  haveI : Nat.CoreAgrees (fun p : S c (mQuiet c) => toPpu p.1) (coreA (mQuiet c) L r) (coreQuiet coreS) :=
    specCore (mQuiet c) L r
  exact carry_value (mQuiet c) (m_cycle_sent PA CA) (m_cycle_sent portS coreS)
    (m_cycle_sent (portA (mQuiet c) r) (coreA (mQuiet c) L r))
    (fun x => by
      rw [← irr_sent2 PA CA]
      exact Nat.GbCycle_m_cycle_sent _)
    (fun x => by
      rw [← irr_sent2 portS coreS]
      exact Nat.GbCycle_m_cycle_sent _) g h trivial

/-- The console with both chips as their specifications state them. -/
def absGS (g : Gb Ppu.Unit Ratboy.Apu.Apu) : GS := M (absGA g)

/-- Powering up, on the specifications' states. -/
def upS (g : Gb Ppu.Unit Ratboy.Apu.Apu) (s : GS) : GS :=
  GbPower.power_up s (toPpu (Ratboy.Gb.power_up g).ppu) (absApu (Ratboy.Gb.power_up g).apu)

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
      ∃ c', c' ≤ max c c0 + 16 ∧ @Inv g4 c' (Machine.cycle g i).1.ppu := by
  letI : Grade := g4
  obtain ⟨k1, k2⟩ := cycle_link_apu g i serial
  -- the state the M-cycle starts from, on the model side and on the specification's
  let y : GM := buttons_set (absGA g) i.buttons.toNat
  let z : GM := settled (upReal (pressed g i)) y i.power
  have zs : ∃ c1, c1 ≤ max c c0 ∧ c1 + 24 < ROOM ∧ Inv c1 z.ppu ∧
      M z = settled (upS (pressed g i)) (buttons_set (absGS g) i.buttons.toNat) i.power := by
    have yp : y.powered = g.powered := rfl
    have e : ∀ {P X : Type} (u : GbCore P X → GbCore P X) (t : GbCore P X),
        settled u t i.power = (match t.powered with
          | true => (match i.power with | true => t | false => cut t)
          | false => (match i.power with | true => u t | false => t)) := fun _ _ => rfl
    have my : M y = buttons_set (absGS g) i.buttons.toNat := rfl
    have mp : (M y).powered = g.powered := rfl
    rw [← my]
    show ∃ c1, _ ∧ _ ∧ Inv c1 (settled (upReal (pressed g i)) y i.power).ppu ∧
      M (settled (upReal (pressed g i)) y i.power) = settled (upS (pressed g i)) (M y) i.power
    rw [e, e, yp, mp]
    cases hp : g.powered <;> cases hq : i.power
    · exact ⟨c, Nat.le_max_left _ _, hi, h, rfl⟩
    · obtain ⟨u, room⟩ := up hp hq
      refine ⟨c0, Nat.le_max_right _ _, room, u, ?_⟩
      exact (Nat.GbPower_power_up (f := toPpu) (h := _root_.id) y
        (Ratboy.Gb.power_up (pressed g i)).ppu
        (absApu (Ratboy.Gb.power_up (pressed g i)).apu)).symm
    · exact ⟨c, Nat.le_max_left _ _, hi, h, rfl⟩
    · exact ⟨c, Nat.le_max_left _ _, hi, h, rfl⟩
  obtain ⟨c1, le, room, inv, mz⟩ := zs
  have run : At 16 c1 z (powered_cycle PA CA oA i.power) (powered_cycle portS coreS oA i.power) := by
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

#print axioms cycle_link_real

end Ratboy.Machine.Link.Real
