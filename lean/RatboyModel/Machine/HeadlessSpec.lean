/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.RenderFreeLink
import RatboyModel.Machine.RenderIrr
/-! # The specification with the picture wanted or not

`Gb::cycle`'s contract is `GbCycle.cycle_video` with `Output::want_video`: after the power line is
acted on, the render switch is set as wanted (`switched`, as clock.rt's `render_switch`). Here:
with the picture wanted or not, `cycle_video` and `cycle` agree on the specification's state but
for the display unit's render switch and pixel pipeline (`RenderFree.coreView`, the display unit's
timing core only), and send the same serial byte. With `RenderFree.run_link_headless`: a run of
`Gb::cycle` with `want_video = false` (or any setting) is the model's run, under `coreView`.

The proof maps the display state to its timing core (`PpuState.core`), with the specification's
display operations on cores (`portC`, `coreC`); the render switch is not read off `rendered`
(`RenderNat.lean`), and `rendered` changes no core. -/

namespace Ratboy.Machine.HeadlessSpec

open RatboyModel.Spec RatboyModel.Spec.GbMachine
open RatboyModel.Spec.PpuState (PpuCore)
open Ratboy.Gb Ratboy.Machine Ratboy.Machine.Link
open Ratboy.Machine.Link.Real (portS coreS toPpu absGS upS GS)
open Ratboy.Machine.RenderFree (coreView)
open Ratboy.Ppu.PortLink (absCore absFifo)
open Ratboy.Quick.Behind (ROOM)

/-- `portS` on the display unit's timing core. The render switch is not there: it reads as on. -/
def portC : GbPpuPort PpuCore :=
  { cc := fun p => p.cc
    irq_cc := fun p => p.irq_time
    irq_lines := fun p => PpuPort.ppu_irq_lines p
    irq_lines_result := fun p => p.irq
    take_hdma := fun p => PpuPort.ppu_take_hdma p
    take_hdma_result := fun p => p.hdma_request
    vblank_started := fun p => p.vblank_edge
    lcd_on := fun p => PpuPort.ppu_lcd_on p
    hdma_enabled := fun p => PpuPort.ppu_hdma_enabled p
    dma_write := fun p i v => PpuPort.ppu_dma_write p (i % 256) (v % 256)
    set_compat := fun p on => PpuPort.set_compat p on
    set_halted := fun p on => PpuPort.ppu_set_halted p on
    set_stopped := fun p _ => p
    set_hdma_in_progress := fun p _ => p
    disable_hdma := fun p => PpuPort.disable_hdma p
    load_palettes := fun p bg obj =>
      PpuPort.load_palettes p (bg.map (fun x => x % 256)) (obj.map (fun x => x % 256))
    load_extra_oam := fun p b => PpuPort.load_extra_oam p (b.map (fun x => x % 256))
    render := fun _ => true
    vram := fun p => p.vram
    set_vram := fun p v => { p with vram := v.map (· % 256) }
    vram_bank := fun p => p.vram_bank
    oam := fun p => p.oam
    set_oam := fun p v => { p with oam := v.map (· % 256) }
    paint := fun p _ => p }

/-- `coreS` on the display unit's timing core; the render switch changes no core. -/
def coreC : GbPpuCore PpuCore :=
  { dot := fun p => PpuPortLcd.dot_core p
    sync_ahead := fun p n => PpuPort.flush (PpuPortLcd.synced p (n % 256))
    read := fun p a => (PpuPortLcd.read p (a % 65536)).1
    read_result := fun p a => (PpuPortLcd.read p (a % 65536)).2
    peek := fun p a => (PpuPortLcd.read p (a % 65536)).2
    write := fun p a v => PpuPortLcd.write p (a % 65536) (v % 256)
    oam_bug := fun p a k => PpuPortLcd.oam_bug p (a % 65536) (k % 256)
    hdma_period := fun p => (PpuPortLcd.hdma_period p).1
    hdma_period_result := fun p => (PpuPortLcd.hdma_period p).2
    enable_hdma := fun p => PpuPortLcd.enable_hdma_port p
    set_oam_dma := fun p on => PpuPortLcd.set_oam_dma p on
    set_double_speed := fun p on => PpuPortLcd.set_double_speed p on
    set_render := fun p _ => p
    oam_read_blocked := fun p => (PpuPortLcd.oam_read_blocked p).1
    oam_read_blocked_result := fun p => (PpuPortLcd.oam_read_blocked p).2
    oam_write_blocked := fun p => (PpuPortLcd.oam_write_blocked p).1
    oam_write_blocked_result := fun p => (PpuPortLcd.oam_write_blocked p).2 }

instance portC_agrees : RNat.PortAgrees PpuState.PpuState.core portS portC := by
  constructor <;> intros <;> rfl

instance coreC_agrees : Nat.CoreAgrees PpuState.PpuState.core coreS coreC := by
  constructor <;> intros <;> rfl

/-- The APU's operations, as the console calls them. -/
abbrev oA : GbApuOps ApuState.ApuCore := apuRustOps

/-- Powering up, on the timing cores. -/
def upC (g : Gb Ppu.Unit Ratboy.Apu.Apu) (s : GbCore PpuCore ApuState.ApuCore) :
    GbCore PpuCore ApuState.ApuCore :=
  GbPower.power_up s (toPpu (Ratboy.Gb.power_up g).ppu).core (Ratboy.Apu.absApu (Ratboy.Gb.power_up g).apu)

theorem up_core (g : Gb Ppu.Unit Ratboy.Apu.Apu) (s : GS) : coreView (upS g s) = upC g (coreView s) :=
  (RNat.GbPower_power_up (f := PpuState.PpuState.core) (h := _root_.id) s _ _).symm

/-- The render switch changes no core. -/
theorem switched_core (g : GS) (p w : Bool) : coreView (GbCycle.switched portS coreS g p w) = coreView g := by
  cases p
  · rfl
  · show coreView (match ((g.ppu.render && w) || (!g.ppu.render && !w)) with
      | true => g | false => { g with ppu := coreS.set_render g.ppu w }) = coreView g
    split <;> rfl

theorem settled_core (g : Gb Ppu.Unit Ratboy.Apu.Apu) (s : GS) (p : Bool) :
    coreView (GbCycle.settled (upS g) s p) = GbCycle.settled (upC g) (coreView s) p := by
  have k : ∀ {R X : Type} (u : GbCore R X → GbCore R X) (t : GbCore R X),
      GbCycle.settled u t p = (match t.powered with
        | true => (match p with | true => t | false => GbCycle.cut t)
        | false => (match p with | true => u t | false => t)) := fun _ _ => rfl
  rw [k, k]
  have hp : (coreView s).powered = s.powered := rfl
  rw [hp]
  cases s.powered <;> cases p
  · rfl
  · exact up_core g s
  · rfl
  · rfl

/-- **`cycle_video` on the timing cores**, with the picture wanted or not: `cycle` there. -/
theorem cycle_video_core (g : Gb Ppu.Unit Ratboy.Apu.Apu) (s : GS) (b : Nat) (p w : Bool) :
    coreView (GbCycle.cycle_video portS coreS oA (upS g) s b p w) =
      GbCycle.cycle portC coreC oA (upC g) (coreView s) b p := by
  have e : GbCycle.cycle_video portS coreS oA (upS g) s b p w =
      GbCycle.powered_cycle portS coreS oA p
        (GbCycle.switched portS coreS (GbCycle.settled (upS g) (GbCycle.buttons_set s b) p) p w) := rfl
  rw [e]
  show Nat.mapC PpuState.PpuState.core _root_.id (GbCycle.powered_cycle portS coreS oA p _) = _
  rw [← RNat.GbCycle_powered_cycle (xB := portC) (cB := coreC) (oB := oA)]
  show GbCycle.powered_cycle portC coreC oA p (coreView _) = _
  rw [switched_core, settled_core]
  rfl

/-- `cycle` on the timing cores. -/
theorem cycle_core (g : Gb Ppu.Unit Ratboy.Apu.Apu) (s : GS) (b : Nat) (p : Bool) :
    coreView (GbCycle.cycle portS coreS oA (upS g) s b p) =
      GbCycle.cycle portC coreC oA (upC g) (coreView s) b p := by
  have e : GbCycle.cycle portS coreS oA (upS g) s b p =
      GbCycle.powered_cycle portS coreS oA p (GbCycle.settled (upS g) (GbCycle.buttons_set s b) p) := rfl
  rw [e]
  show Nat.mapC PpuState.PpuState.core _root_.id (GbCycle.powered_cycle portS coreS oA p _) = _
  rw [← RNat.GbCycle_powered_cycle (xB := portC) (cB := coreC) (oB := oA)]
  show GbCycle.powered_cycle portC coreC oA p (coreView _) = _
  rw [settled_core]
  rfl

/-- **With the picture wanted or not**, `cycle_video` from a state with the same timing cores is
`cycle` but for the display unit's render switch and pixel pipeline. -/
theorem cycle_video_same (g : Gb Ppu.Unit Ratboy.Apu.Apu) (s s' : GS) (e : coreView s = coreView s')
    (b : Nat) (p w : Bool) :
    coreView (GbCycle.cycle_video portS coreS oA (upS g) s b p w) =
      coreView (GbCycle.cycle portS coreS oA (upS g) s' b p) := by
  rw [cycle_video_core, cycle_core, e]

/-- The serial byte a cycle starts to send reads the timing cores only. -/
theorem sent_core (g : GS) :
    GbCycle.m_cycle_sent portS coreS g = GbCycle.m_cycle_sent portC coreC (coreView g) :=
  (RNat.GbCycle_m_cycle_sent (f := PpuState.PpuState.core) (h := _root_.id) (xB := portC) (cB := coreC) g).symm

/-- **The same serial byte**, with the picture wanted or not. -/
theorem cycle_video_sent_same (g : Gb Ppu.Unit Ratboy.Apu.Apu) (s s' : GS) (e : coreView s = coreView s')
    (b : Nat) (p w : Bool) :
    GbCycle.cycle_video_sent portS coreS (upS g) s b p w = GbCycle.cycle_sent portS coreS (upS g) s' b p := by
  cases p
  · rfl
  · show GbCycle.m_cycle_sent portS coreS
        (GbCycle.rendered portS coreS (GbCycle.settled (upS g) (GbCycle.buttons_set s b) true) w) =
      GbCycle.m_cycle_sent portS coreS (GbCycle.settled (upS g) (GbCycle.buttons_set s' b) true)
    rw [sent_core, sent_core]
    have r : coreView (GbCycle.rendered portS coreS (GbCycle.settled (upS g) (GbCycle.buttons_set s b) true) w) =
        coreView (GbCycle.settled (upS g) (GbCycle.buttons_set s b) true) :=
      switched_core _ true w
    rw [r, settled_core, settled_core]
    have bs : ∀ t : GS, coreView (GbCycle.buttons_set t b) = GbCycle.buttons_set (coreView t) b := fun _ => rfl
    rw [bs, bs, e]

/-! ## The render switch at power-on -/

/-- Setting the switch where it is changes nothing. -/
theorem set_render_same (p : PpuState.PpuState) (w : Bool) (h : p.render = w) : coreS.set_render p w = p := by
  cases p with
  | mk c r f =>
    simp only at h
    subst h
    cases r <;> rfl

/-- `rendered` is the switch set as asked, whichever way it was. -/
theorem rendered_eq (t : GS) (w : Bool) :
    GbCycle.rendered portS coreS t w = { t with ppu := coreS.set_render t.ppu w } := by
  show (match ((t.ppu.render && w) || (!t.ppu.render && !w)) with
    | true => t | false => { t with ppu := coreS.set_render t.ppu w }) = _
  cases hr : t.ppu.render <;> cases w
  · show t = _
    rw [set_render_same t.ppu false hr]
  · rfl
  · rfl
  · show t = _
    rw [set_render_same t.ppu true hr]

/-- The model's render switch is the specification's. -/
theorem toPpu_set_render (u : Ppu.Unit) (r : Bool) :
    toPpu (u.map (Ratboy.Ppu.Ppu.set_render · r)) = coreS.set_render (toPpu u) r := by
  obtain ⟨a, b, c⟩ := Ratboy.Ppu.LinkPortLcd.set_render_link u.ppu r
  show PpuState.PpuState.mk (absCore (Ratboy.Ppu.Ppu.set_render u.ppu r).toCore)
      (Ratboy.Ppu.Ppu.set_render u.ppu r).render (absFifo (Ratboy.Ppu.Ppu.set_render u.ppu r).fifo) =
    PpuState.PpuState.mk (absCore u.ppu.toCore) r
      (PpuPortLcd.set_render_fifo (absCore u.ppu.toCore) u.ppu.render r (absFifo u.ppu.fifo))
  rw [a, b, c]

/-- **Setting the model's render switch is the specification's `rendered`**: so the console
started with the switch at `r` (`RenderFree.headless r`, `QuickUnit.start .. r`) is, on the
specification's side, power-on after the first cycle's picture switch. -/
theorem absGS_set_render (g : Gb Ppu.Unit Ratboy.Apu.Apu) (r : Bool) :
    absGS { g with ppu := g.ppu.map (Ratboy.Ppu.Ppu.set_render · r) } =
      GbCycle.rendered portS coreS (absGS g) r := by
  rw [rendered_eq]
  show { absGS g with ppu := toPpu (g.ppu.map (Ratboy.Ppu.Ppu.set_render · r)) } = _
  rw [toPpu_set_render]
  rfl

/-- The first cycle with the picture switch at `w`, from power-on or from power-on with the switch
already at `w`, is the same when the power stays on (a powered console's `settled` is the state, and
`buttons_set` does not touch the display unit). -/
theorem first_cycle_video (g : Gb Ppu.Unit Ratboy.Apu.Apu) (u : GS → GS) (b : Nat) (w : Bool)
    (pw : g.powered = true) :
    GbCycle.cycle_video portS coreS oA u
        (absGS { g with ppu := g.ppu.map (Ratboy.Ppu.Ppu.set_render · w) }) b true w =
      GbCycle.cycle_video portS coreS oA u (absGS g) b true w ∧
    GbCycle.cycle_video_sent portS coreS u
        (absGS { g with ppu := g.ppu.map (Ratboy.Ppu.Ppu.set_render · w) }) b true w =
      GbCycle.cycle_video_sent portS coreS u (absGS g) b true w := by
  rw [absGS_set_render]
  have p : (absGS g).powered = true := pw
  have st : ∀ t : GS, t.powered = true →
      GbCycle.settled u (GbCycle.buttons_set t b) true = GbCycle.buttons_set t b := fun t ht => by
    have k : GbCycle.settled u (GbCycle.buttons_set t b) true =
        (match (GbCycle.buttons_set t b).powered with
          | true => GbCycle.buttons_set t b
          | false => u (GbCycle.buttons_set t b)) := rfl
    have : (GbCycle.buttons_set t b).powered = t.powered := rfl
    rw [k, this, ht]
  have twice : ∀ t : GS, GbCycle.rendered portS coreS
      (GbCycle.buttons_set (GbCycle.rendered portS coreS t w) b) w =
      GbCycle.rendered portS coreS (GbCycle.buttons_set t b) w := fun t => by
    rw [rendered_eq, rendered_eq, rendered_eq]
    show { GbCycle.buttons_set t b with
        ppu := coreS.set_render (coreS.set_render t.ppu w) w } = _
    rw [set_render_same _ w rfl]
    rfl
  have pr : (GbCycle.rendered portS coreS (absGS g) w).powered = true := by
    rw [rendered_eq]; exact p
  constructor
  · show GbCycle.powered_cycle portS coreS oA true (GbCycle.rendered portS coreS
        (GbCycle.settled u (GbCycle.buttons_set (GbCycle.rendered portS coreS (absGS g) w) b) true) w) =
      GbCycle.powered_cycle portS coreS oA true (GbCycle.rendered portS coreS
        (GbCycle.settled u (GbCycle.buttons_set (absGS g) b) true) w)
    rw [st _ pr, st _ p, twice]
  · show GbCycle.m_cycle_sent portS coreS (GbCycle.rendered portS coreS
        (GbCycle.settled u (GbCycle.buttons_set (GbCycle.rendered portS coreS (absGS g) w) b) true) w) =
      GbCycle.m_cycle_sent portS coreS (GbCycle.rendered portS coreS
        (GbCycle.settled u (GbCycle.buttons_set (absGS g) b) true) w)
    rw [st _ pr, st _ p, twice]

/-! ## Runs -/

/-- The specification's run with the picture switch at `want`, beside the model's run. -/
def videoRun (want : Bool) (inputs : List Input) (m : Gb Ppu.Unit Ratboy.Apu.Apu × GS) :
    Gb Ppu.Unit Ratboy.Apu.Apu × GS :=
  inputs.foldl (fun (m : Gb Ppu.Unit Ratboy.Apu.Apu × GS) i =>
    ((Machine.cycle m.1 i).1,
      GbCycle.cycle_video portS coreS oA (upS (pressed m.1 i)) m.2 i.buttons.toNat i.power want)) m

/-- The same without the switch (`run_link_from_power_on`'s). -/
def plainRun (inputs : List Input) (m : Gb Ppu.Unit Ratboy.Apu.Apu × GS) : Gb Ppu.Unit Ratboy.Apu.Apu × GS :=
  inputs.foldl (fun (m : Gb Ppu.Unit Ratboy.Apu.Apu × GS) i =>
    ((Machine.cycle m.1 i).1,
      GbCycle.cycle portS coreS apuRustOps (upS (pressed m.1 i)) m.2 i.buttons.toNat i.power)) m

theorem videoRun_same (want : Bool) (inputs : List Input) :
    ∀ (g : Gb Ppu.Unit Ratboy.Apu.Apu) (s s' : GS), coreView s = coreView s' →
      (videoRun want inputs (g, s)).1 = (plainRun inputs (g, s')).1 ∧
      coreView (videoRun want inputs (g, s)).2 = coreView (plainRun inputs (g, s')).2 := by
  induction inputs with
  | nil => intro g s s' e; exact ⟨rfl, e⟩
  | cons i is ih =>
    intro g s s' e
    exact ih (Machine.cycle g i).1 _ _ (cycle_video_same (pressed g i) s s' e _ _ want)

/-- **The headless whole machine.** From power-on, the specification's run of `Gb::cycle` with the
picture wanted or not (`want`; `want = false` is a headless host), started from any state with
power-on's timing cores (for instance the Rattle console's at power-on, whatever its switch), is
the model's run of the console started with any render setting `r`, on the specification's
state but the display unit's render switch and pixel pipeline (`coreView`), for every input
sequence the display clock has room for; the model's outputs do not depend on `r`. -/
theorem run_link_video (want r : Bool) (cart : Cart.Cart) (boot : ByteArray) (init : InitData)
    (config : PowerOn) (inputs : List Input) (room : Reach.BOOT + 16 * inputs.length + 40 < ROOM)
    (s0 : GS) (h0 : coreView s0 = coreView (absGS (Gb.power_on cart boot init config))) :
    coreView (absGS (Machine.run (RenderFree.headless r cart boot init config) inputs)) =
      coreView (videoRun want inputs ((Gb.power_on cart boot init config : Gb Ppu.Unit Ratboy.Apu.Apu), s0)).2 ∧
    Machine.outputs (RenderFree.headless (A := Ratboy.Apu.Apu) r cart boot init config) inputs =
      Machine.outputs (Machine.power_on cart boot init config : Gb Ppu.Unit Ratboy.Apu.Apu) inputs := by
  obtain ⟨a, b⟩ := RenderFree.run_link_headless r cart boot init config inputs room
  refine ⟨a.trans ?_, b⟩
  exact (videoRun_same want inputs _ s0 _ h0).2.symm

/-- The specification's serial byte, cycle by cycle, along the two runs. -/
theorem videoRun_sent (want : Bool) (inputs : List Input) (g : Gb Ppu.Unit Ratboy.Apu.Apu) (s s' : GS)
    (e : coreView s = coreView s') (i : Input) :
    GbCycle.cycle_video_sent portS coreS (upS (pressed (videoRun want inputs (g, s)).1 i))
        (videoRun want inputs (g, s)).2 i.buttons.toNat i.power want =
      GbCycle.cycle_sent portS coreS (upS (pressed (plainRun inputs (g, s')).1 i))
        (plainRun inputs (g, s')).2 i.buttons.toNat i.power := by
  obtain ⟨a, b⟩ := videoRun_same want inputs g s s' e
  rw [a]
  exact cycle_video_sent_same _ _ _ b _ _ _

end Ratboy.Machine.HeadlessSpec

#print axioms Ratboy.Machine.HeadlessSpec.cycle_video_same
#print axioms Ratboy.Machine.HeadlessSpec.cycle_video_sent_same
#print axioms Ratboy.Machine.HeadlessSpec.run_link_video
#print axioms Ratboy.Machine.HeadlessSpec.videoRun_sent
#print axioms Ratboy.Machine.HeadlessSpec.absGS_set_render
#print axioms Ratboy.Machine.HeadlessSpec.first_cycle_video
