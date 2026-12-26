/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ChipNat
import RatboyModel.Machine.VideoNat
/-! The picture of `crates/gb`'s specification as a run on display states that carry it.

`GbCycle.cycle_picture` and the other `_picture` functions (`specs/Gb{Clock,BusMachine,Cycle}.antt`)
follow the console's functions and give the picture they leave, from the state before and the
picture before. Here the same is a run of the console's own functions on a display state paired
with its picture: `pairPort port pic w` and `pairCore core pic` act on the first component as `port`
and `core` do; the dot and the catch-up draw (`pic.dot`, `pic.sync_ahead`) and `paint` fills the
picture when `w` (`Output.want_video`) asks for it.

`pair_X`: running `X` on the paired state is running it on the state, with `X_picture` beside it.
Every theorem holds for every display and sound unit (`P`, `A`) and picture type `V`. -/

namespace Ratboy.Machine.Link.Video

open RatboyModel.Spec RatboyModel.Spec.GbMachine

variable {P V A : Type}

/-- The port on display states that carry their picture. -/
def pairPort (port : GbPpuPort P) (pic : GbPpuPicture P V) (w : Bool) : GbPpuPort (P × V) :=
  { cc := fun x => port.cc x.1
    irq_cc := fun x => port.irq_cc x.1
    irq_lines := fun x => (port.irq_lines x.1, x.2)
    irq_lines_result := fun x => port.irq_lines_result x.1
    take_hdma := fun x => (port.take_hdma x.1, x.2)
    take_hdma_result := fun x => port.take_hdma_result x.1
    vblank_started := fun x => port.vblank_started x.1
    lcd_on := fun x => port.lcd_on x.1
    hdma_enabled := fun x => port.hdma_enabled x.1
    dma_write := fun x i v => (port.dma_write x.1 i v, x.2)
    set_compat := fun x on => (port.set_compat x.1 on, x.2)
    set_halted := fun x on => (port.set_halted x.1 on, x.2)
    set_stopped := fun x on => (port.set_stopped x.1 on, x.2)
    set_hdma_in_progress := fun x on => (port.set_hdma_in_progress x.1 on, x.2)
    disable_hdma := fun x => (port.disable_hdma x.1, x.2)
    load_palettes := fun x bg obj => (port.load_palettes x.1 bg obj, x.2)
    load_extra_oam := fun x b => (port.load_extra_oam x.1 b, x.2)
    render := fun x => port.render x.1
    vram := fun x => port.vram x.1
    set_vram := fun x b => (port.set_vram x.1 b, x.2)
    vram_bank := fun x => port.vram_bank x.1
    oam := fun x => port.oam x.1
    set_oam := fun x b => (port.set_oam x.1 b, x.2)
    paint := fun x c => (port.paint x.1 c, bif w then pic.fill x.2 c else x.2) }

/-- The timing core on display states that carry their picture: the dot and the catch-up draw. -/
def pairCore (core : GbPpuCore P) (pic : GbPpuPicture P V) : GbPpuCore (P × V) :=
  { dot := fun x => (core.dot x.1, pic.dot x.1 x.2)
    sync_ahead := fun x n => (core.sync_ahead x.1 n, pic.sync_ahead x.1 n x.2)
    read := fun x a => (core.read x.1 a, x.2)
    read_result := fun x a => core.read_result x.1 a
    peek := fun x a => core.peek x.1 a
    write := fun x a v => (core.write x.1 a v, x.2)
    oam_bug := fun x a k => (core.oam_bug x.1 a k, x.2)
    hdma_period := fun x => (core.hdma_period x.1, x.2)
    hdma_period_result := fun x => core.hdma_period_result x.1
    enable_hdma := fun x => (core.enable_hdma x.1, x.2)
    set_oam_dma := fun x on => (core.set_oam_dma x.1 on, x.2)
    set_double_speed := fun x on => (core.set_double_speed x.1 on, x.2)
    set_render := fun x on => (core.set_render x.1 on, x.2)
    oam_read_blocked := fun x => (core.oam_read_blocked x.1, x.2)
    oam_read_blocked_result := fun x => core.oam_read_blocked_result x.1
    oam_write_blocked := fun x => (core.oam_write_blocked x.1, x.2)
    oam_write_blocked_result := fun x => core.oam_write_blocked_result x.1 }

/-- The picture that does not move: nothing draws, nothing paints. -/
def stillPic (pic : GbPpuPicture P V) : GbPpuPicture P V :=
  { dot := fun _ v => v, sync_ahead := fun _ _ v => v, fill := pic.fill }

/-- The console with its display state paired with the picture `v`. -/
abbrev lift (g : GbCore P A) (v : V) : GbCore (P × V) A := NatW.mapC (fun p => (p, v)) id g

@[simp] theorem lift_ppu (g : GbCore P A) (v : V) : (lift g v).ppu = (g.ppu, v) := rfl

/-- A state of the paired console is the lift of its first components. -/
theorem lift_eta (x : GbCore (P × V) A) : lift (Nat.mapC Prod.fst id x) x.ppu.2 = x := rfl

theorem lift_set_ppu (g : GbCore P A) (v : V) (x : P × V) :
    ({ lift g v with ppu := x } : GbCore (P × V) A) = lift { g with ppu := x.1 } x.2 := rfl

section Still
variable (port : GbPpuPort P) (core : GbPpuCore P) (pic : GbPpuPicture P V) (apu : GbApuOps A) (v : V)
  (w : Bool)

instance agreesW : NatW.Agrees (id : A → A) apu apu := by constructor <;> intros <;> rfl

instance stillPort : NatW.PortAgrees (fun p : P => (p, v)) port (pairPort port pic w) := by
  constructor <;> intros <;> rfl

instance stillCore : NatW.CoreAgrees (fun p : P => (p, v)) core (pairCore core pic) := by
  constructor <;> intros <;> rfl

instance agreesId : Nat.Agrees (id : A → A) apu apu := by constructor <;> intros <;> rfl

theorem fstPort : Nat.PortAgrees (Prod.fst : P × V → P) (pairPort port pic w) port := by
  constructor <;> intros <;> rfl

theorem fstCore : Nat.CoreAgrees (Prod.fst : P × V → P) (pairCore core pic) core := by
  constructor <;> intros <;> rfl

end Still

/-! ## The functions that draw or paint -/

section Draw
open RatboyModel.Spec.GbClock
variable {port : GbPpuPort P} {core : GbPpuCore P} {pic : GbPpuPicture P V} {apu : GbApuOps A}
  {w : Bool}

theorem pair_blit (g : GbCore P A) (v : V) :
    blit (pairPort port pic w) (lift g v) = lift (blit port g) (blit_picture port pic g w v) := by
  unfold blit paint_blank blit_picture
  have e1 : (pairPort port pic w).lcd_on (lift g v).ppu = port.lcd_on g.ppu := rfl
  have e2 : blit_held (lift g v) = blit_held g := rfl
  have e3 : blank_colour (lift g v) = blank_colour g := rfl
  have e4 : (lift g v).blank_lcd = g.blank_lcd := rfl
  simp only [e1, e2, e3, e4]
  cases port.lcd_on g.ppu <;> cases g.blank_lcd <;> cases blit_held g <;> cases w <;> rfl

theorem pair_count_frame (g : GbCore P A) (v : V) :
    count_frame (pairPort port pic w) (lift g v) =
      lift (count_frame port g) (blit_picture port pic g w v) := by
  simp only [count_frame]
  rw [pair_blit, NatW.GbClock_frame_counted, NatW.GbClock_count_vblank]

theorem pair_frame_dot (g : GbCore P A) (v : V) :
    frame_dot (pairPort port pic w) (lift g v) =
      lift (frame_dot port g) (frame_dot_picture port pic g w v) := by
  simp only [frame_dot, frame_dot_picture]
  have e : (pairPort port pic w).vblank_started (lift g v).ppu = port.vblank_started g.ppu := rfl
  simp only [e]
  cases port.vblank_started g.ppu
  · rfl
  · exact pair_count_frame g v

theorem pair_dot (g : GbCore P A) (v : V) :
    dot (pairPort port pic w) (pairCore core pic) apu (lift g v) =
      lift (dot port core apu g) (dot_picture port core pic g w v) := by
  have e : ({ lift g v with ppu := (pairCore core pic).dot (lift g v).ppu } : GbCore (P × V) A) =
      lift { g with ppu := core.dot g.ppu } (pic.dot g.ppu v) := rfl
  simp only [dot, dot_picture]
  rw [e, NatW.GbClock_take_ppu_irqs, pair_frame_dot, NatW.GbClock_apu_dot]

theorem pair_dot_on_even (g : GbCore P A) (v : V) :
    dot_on_even (pairPort port pic w) (pairCore core pic) apu (lift g v) =
      lift (dot_on_even port core apu g) (dot_on_even_picture port core pic g w v) := by
  simp only [dot_on_even, dot_on_even_picture]
  have e : (lift g v).tick_phase = g.tick_phase := rfl
  simp only [e]
  cases Nat.beq (Nat.land g.tick_phase 1) 0
  · rfl
  · exact pair_dot g v

theorem pair_tick (g : GbCore P A) (v : V) :
    tick (pairPort port pic w) (pairCore core pic) apu (lift g v) =
      lift (tick port core apu g) (tick_picture port core pic g w v) := by
  simp only [tick, tick_picture]
  rw [NatW.GbClock_ticked, pair_dot_on_even, NatW.GbClock_crystal]

theorem pair_ticks_n (n : Nat) (g : GbCore P A) (v : V) :
    ticks_n n (pairPort port pic w) (pairCore core pic) apu (lift g v) =
      lift (ticks_n n port core apu g) (ticks_n_picture n port core apu pic g w v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [ticks_n, ticks_n_picture]
    rw [ih, pair_tick]

theorem pair_t_cycle (g : GbCore P A) (v : V) :
    t_cycle (pairPort port pic w) (pairCore core pic) apu (lift g v) =
      lift (t_cycle port core apu g) (t_cycle_picture port core apu pic g w v) := by
  simp only [t_cycle, t_cycle_picture]
  rw [NatW.GbClock_counter_t, pair_ticks_n]
  rfl

theorem pair_run_t (n : Nat) (g : GbCore P A) (v : V) :
    run_t n (pairPort port pic w) (pairCore core pic) apu (lift g v) =
      lift (run_t n port core apu g) (run_t_picture n port core apu pic g w v) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [run_t, run_t_picture]
    rw [ih, pair_t_cycle]

theorem pair_ack_irq (g : GbCore P A) (v : V) (mask : Nat) :
    ack_irq (pairPort port pic w) (pairCore core pic) (lift g v) mask =
      lift (ack_irq port core g mask) (ack_irq_picture pic g v) := by
  have e : ∀ x : GbCore P A, ({ lift x v with ppu := (pairCore core pic).sync_ahead (lift x v).ppu 2 } :
      GbCore (P × V) A) = lift { x with ppu := core.sync_ahead x.ppu 2 } (pic.sync_ahead x.ppu 2 v) :=
    fun _ => rfl
  simp only [ack_irq, ack_irq_picture, ack_synced]
  rw [NatW.GbClock_ack_latched, e, NatW.GbClock_take_ppu_irqs, NatW.GbClock_release_held,
    NatW.GbClock_clear_if]

/-! ### The bus write: only `IF` catches the display unit up -/

section Bus
open RatboyModel.Spec.GbBusMachine

theorem pair_write_if (g : GbCore P A) (v : V) (x : Nat) :
    write_if (pairPort port pic w) (pairCore core pic) (lift g v) x =
      lift (write_if port core g x) (write_if_picture pic g v) := by
  simp only [write_if, write_if_picture, if_flagged]
  rw [NatW.GbClock_latch_serial_g, NatW.GbBusMachine_if_timed]
  have e : ∀ y : GbCore P A, if_synced (pairCore core pic) (lift y v) =
      lift (if_synced core y) (pic.sync_ahead y.ppu (RatboyModel.Spec.GbIrq.write_if_ahead y.double_speed) v) :=
    fun _ => rfl
  rw [e, NatW.GbClock_take_ppu_irqs, NatW.GbBusMachine_if_stored]
  rfl

theorem pair_write_irq_register (g : GbCore P A) (v : V) (addr x : Nat) :
    write_irq_register (pairPort port pic w) (pairCore core pic) apu (lift g v) addr x =
      lift (write_irq_register port core apu g addr x) (write_picture pic g addr v) := by
  simp only [write_irq_register, write_picture]
  cases h1 : Nat.beq addr 65284
  · cases h2 : Nat.beq addr 65295
    · exact NatW.GbBusMachine_timer_written (f := fun p : P => (p, v)) (h := id) g addr x
    · exact pair_write_if g v x
  · have e : addr = 65284 := Nat.eq_of_beq_eq_true h1
    subst e
    exact NatW.GbBusMachine_div_written (f := fun p : P => (p, v)) (h := id) (oA := apu) g

private theorem irq_port_of {addr : Nat} (h : Nat.beq addr 65295 = true) : is_irq_port addr = true := by
  simp [is_irq_port, h]

theorem pair_write_io (g : GbCore P A) (v : V) (addr x : Nat) :
    write_io (pairPort port pic w) (pairCore core pic) apu (lift g v) addr x =
      lift (write_io port core apu g addr x) (write_picture pic g addr v) := by
  have wi := pair_write_irq_register (port := port) (core := core) (pic := pic) (apu := apu) (w := w)
    g v addr x
  cases hb : Nat.beq addr 65295
  · have wi' : write_irq_register (pairPort port pic w) (pairCore core pic) apu (lift g v) addr x =
        lift (write_irq_register port core apu g addr x) v := by
      rw [wi]; simp only [write_picture, hb]
    have pv : write_picture pic g addr v = v := by simp only [write_picture, hb]
    rw [pv]
    simp only [write_io, wi', NatW.GbBusMachine_joypad_write, NatW.GbBusMachine_sb_written,
      NatW.GbBusMachine_serial_written, NatW.GbBusMachine_dma_written, NatW.GbBusMachine_write_latch,
      NatW.GbBusMachine_write_ff50, NatW.GbBusMachine_write_hdma_port]
    generalize Nat.beq addr 65280 = b1
    cases b1 <;> try rfl
    generalize Nat.beq addr 65281 = b2
    cases b2 <;> try rfl
    generalize Nat.beq addr 65282 = b3
    cases b3 <;> try rfl
    generalize is_irq_port addr = b4
    cases b4 <;> try rfl
    generalize Nat.beq addr 65350 = b5
    cases b5 <;> try rfl
    generalize is_latch_port addr = b6
    cases b6 <;> try rfl
    generalize Nat.beq addr 65360 = b7
    cases b7 <;> try rfl
    generalize is_hdma_port addr = b8
    cases b8 <;> rfl
  · have e : addr = 65295 := Nat.eq_of_beq_eq_true hb
    subst e
    exact wi

theorem pair_write_plain (g : GbCore P A) (v : V) (addr x : Nat) :
    write_plain (pairPort port pic w) (pairCore core pic) apu (lift g v) addr x =
      lift (write_plain port core apu g addr x) (write_picture pic g addr v) := by
  have wo := pair_write_io (port := port) (core := core) (pic := pic) (apu := apu) (w := w)
    g v addr x
  have wi := pair_write_irq_register (port := port) (core := core) (pic := pic) (apu := apu) (w := w)
    g v addr x
  cases hb : Nat.beq addr 65295
  · have pv : write_picture pic g addr v = v := by simp only [write_picture, hb]
    rw [pv] at wo wi ⊢
    have ea : ∀ y : GbCore P A, ({ lift y v with apu := apu.write (lift y v).apu addr x } :
        GbCore (P × V) A) = lift { y with apu := apu.write y.apu addr x } v := fun _ => rfl
    simp only [write_plain, wo, wi, ea, NatW.GbBusMachine_cart_written, NatW.GbBusMachine_ppu_written,
      NatW.GbBusMachine_wram_written, NatW.GbBusMachine_write_unusable, NatW.GbBusMachine_hram_written,
      NatW.GbBusMachine_ppu_register_written]
    generalize Nat.blt addr 32768 = b1
    cases b1 <;> try rfl
    generalize Nat.blt addr 40960 = b2
    cases b2 <;> try rfl
    generalize Nat.blt addr 49152 = b3
    cases b3 <;> try rfl
    generalize Nat.blt addr 65024 = b4
    cases b4 <;> try rfl
    generalize Nat.blt addr 65184 = b5
    cases b5 <;> try rfl
    generalize Nat.blt addr 65280 = b6
    cases b6 <;> try rfl
    generalize (Nat.ble 65408 addr && Nat.blt addr 65535) = b7
    cases b7 <;> try rfl
    generalize Nat.beq addr 65535 = b8
    cases b8 <;> try rfl
    generalize (Nat.ble 65296 addr && Nat.blt addr 65344) = b9
    cases b9 <;> try rfl
    generalize RatboyModel.Spec.GbConsole.is_ppu_register addr = b10
    cases b10 <;> rfl
  · have e : addr = 65295 := Nat.eq_of_beq_eq_true hb
    subst e
    exact wo

theorem pair_cpu_write (g : GbCore P A) (v : V) (addr x : Nat) :
    cpu_write (pairPort port pic w) (pairCore core pic) apu (lift g v) addr x =
      lift (cpu_write port core apu g addr x) (cpu_write_picture pic g addr v) := by
  have wp := pair_write_plain (port := port) (core := core) (pic := pic) (apu := apu) (w := w)
    g v addr x
  have h1 : dma_hides (lift g v) addr = dma_hides g addr := rfl
  have h2 : dma_clashes (lift g v) addr = dma_clashes g addr := rfl
  simp only [cpu_write, cpu_write_picture, h1, h2]
  cases dma_hides g addr
  · cases dma_clashes g addr
    · exact wp
    · exact NatW.GbBusMachine_conflict_write (f := fun p : P => (p, v)) (h := id) g addr x
  · rfl

end Bus

/-! ### The cycle -/

section Cycle
open RatboyModel.Spec.GbCycle RatboyModel.Spec.GbDmaMachine RatboyModel.Spec.GbBusMachine

theorem pair_ack_if (g : GbCore P A) (v : V) (x : Option Nat) :
    ack_if (pairPort port pic w) (pairCore core pic) (lift g v) x =
      lift (ack_if port core g x) (ack_if_picture pic g x v) := by
  cases x
  · rfl
  · exact pair_ack_irq g v _

theorem pair_acknowledge (g : GbCore P A) (v : V) :
    acknowledge (pairPort port pic w) (pairCore core pic) (lift g v) =
      lift (acknowledge port core g) (acknowledge_picture pic g v) := by
  simp only [acknowledge, acknowledge_picture]
  rw [NatW.GbCycle_cpu_acked]
  exact pair_ack_if _ v _

theorem pair_complete_cpu (g : GbCore P A) (v : V) (value : Nat) :
    complete_cpu (pairPort port pic w) (pairCore core pic) apu (lift g v) value =
      lift (complete_cpu port core apu g value) (complete_cpu_picture port core pic g value v) := by
  simp only [complete_cpu, complete_cpu_picture]
  rw [NatW.GbCycle_clock_cpu, pair_acknowledge, NatW.GbDmaMachine_after_clock]

theorem pair_accessed (acc : RatboyModel.Spec.State.Access) (b : Bool) (g : GbCore P A) (v : V) :
    accessed (pairPort port pic w) (pairCore core pic) apu acc b (lift g v) =
      lift (accessed port core apu acc b g) (accessed_picture pic acc g v) := by
  cases acc with
  | ARead a =>
    simp only [accessed, accessed_picture]
    cases b
    · exact NatW.GbBusMachine_cpu_read (f := fun p : P => (p, v)) (h := id) g a
    · rfl
  | AWrite a x => exact pair_cpu_write g v a x
  | AIdle => rfl

theorem pair_cpu_access_with (acc : RatboyModel.Spec.State.Access) (b : Bool) (g : GbCore P A)
    (v : V) :
    cpu_access_with (pairPort port pic w) (pairCore core pic) apu acc b (lift g v) =
      lift (cpu_access_with port core apu acc b g) (cpu_access_picture_with port core apu pic acc b g v) := by
  simp only [cpu_access_with, cpu_access_picture_with]
  rw [pair_accessed, NatW.GbCycle_dmg_oam_bug, NatW.GbCycle_access_data, pair_complete_cpu]

theorem pair_cpu_access (g : GbCore P A) (v : V) :
    cpu_access (pairPort port pic w) (pairCore core pic) apu (lift g v) =
      lift (cpu_access port core apu g) (cpu_access_picture port core apu pic g v) := by
  simp only [cpu_access, cpu_access_picture]
  rw [NatW.GbCycle_dma_stepped, NatW.GbCycle_before_access]
  exact pair_cpu_access_with _ _ _ v

theorem pair_body_after (g : GbCore P A) (v : V) :
    body_after (pairPort port pic w) (pairCore core pic) apu (lift g v) =
      lift (body_after port core apu g) (body_picture port core apu pic g v) := by
  simp only [body_after, body_picture, body_cpu]
  rw [NatW.GbCycle_prologue, NatW.GbCycle_woken_cycle, NatW.GbCycle_stall_step]
  have e1 : (lift (prologue port core g) v).hdma = (prologue port core g).hdma := rfl
  have e2 : (lift (prologue port core g) v).stall = (prologue port core g).stall := rfl
  have e3 : serves (lift (woken_cycle port core g) v) = serves (woken_cycle port core g) := rfl
  rw [e1, e2, e3, pair_cpu_access]
  cases (prologue port core g).hdma.copying
  · cases Nat.blt 0 (prologue port core g).stall
    · cases serves (woken_cycle port core g) <;> rfl
    · rfl
  · rfl

theorem pair_window (g : GbCore P A) (v : V) :
    window (pairPort port pic w) (pairCore core pic) apu (lift g v) =
      lift (window port core apu g) (window_picture port core apu pic g w v) := by
  have cc : copy_cycle (pairPort port pic w) (pairCore core pic) apu (reads (pairCore core pic) apu)
      (lift g v) = lift (copy_cycle port core apu (reads core apu) g) (window_picture port core apu pic g w v) := by
    simp only [copy_cycle, window_picture]
    have e : (lift g v).double_speed = g.double_speed := rfl
    rw [e]
    cases g.double_speed
    · simp only [window_single, window_single_picture]
      rw [pair_run_t, NatW.GbDmaMachine_copy_if, pair_run_t, NatW.GbDmaMachine_copy_if]
    · simp only [window_double]
      rw [pair_run_t, NatW.GbDmaMachine_copy_if]
  simp only [window, copy_cycle_result]
  rw [cc, NatW.GbCycle_window_done]
  rfl

theorem pair_resume_run (g : GbCore P A) (v : V) :
    resume_run (pairPort port pic w) (pairCore core pic) apu (lift g v) =
      lift (resume_run port core apu g) (resume_run_picture port core apu pic g w v) := by
  simp only [resume_run, resume_run_picture]
  have e : (lift g v).cpu = g.cpu := rfl
  have e2 : (lift g v).hdma = g.hdma := rfl
  rw [e, e2]
  cases RatboyModel.Spec.Step.is_stopped g.cpu.phase
  · rw [pair_complete_cpu, pair_run_t]
  · rfl

theorem pair_m_cycle_hdma (g : GbCore P A) (v : V) :
    m_cycle_hdma (pairPort port pic w) (pairCore core pic) apu (lift g v) =
      lift (m_cycle_hdma port core apu g) (m_cycle_hdma_picture port core apu pic g w v) := by
  simp only [m_cycle_hdma, m_cycle_hdma_picture, hdma_cycle, hdma_cycle_picture, tail_cycle]
  have e2 : (lift g v).hdma = g.hdma := rfl
  rw [e2]
  cases g.hdma.copying
  · dsimp only
    rw [NatW.GbCycle_dma_stepped, NatW.GbCycle_service_start, pair_window]
  · dsimp only
    cases g.hdma.resume
    · dsimp only
      cases g.hdma.tail
      · exact pair_window g v
      · dsimp only
        rw [pair_run_t, NatW.GbDmaMachine_hdma_finish, NatW.GbCycle_tail_resumed]
    · dsimp only
      rw [NatW.GbCycle_resume_step, pair_resume_run]

theorem pair_m_cycle (g : GbCore P A) (v : V) :
    m_cycle (pairPort port pic w) (pairCore core pic) apu (lift g v) =
      lift (m_cycle port core apu g) (m_cycle_picture port core apu pic g w v) := by
  simp only [m_cycle, m_cycle_picture]
  have e : body_runs (pairPort port pic w) (pairCore core pic) (lift g v) = body_runs port core g :=
    NatW.GbCycle_body_runs (f := fun p : P => (p, v)) (h := id) g
  rw [e, pair_body_after]
  cases body_runs port core g
  · simp only [m_cycle_run, m_cycle_run_picture]
    rw [pair_m_cycle_hdma, NatW.GbClock_m_cycle_tail]
  · simp only [m_cycle_run, m_cycle_run_picture]
    rw [pair_run_t, NatW.GbClock_m_cycle_tail]

/-- A power-up on the paired states that keeps the picture. -/
def liftUp (up : GbCore P A → GbCore P A) (x : GbCore (P × V) A) : GbCore (P × V) A :=
  lift (up (NatW.mapC Prod.fst id x)) x.ppu.2

/-- **`Gb::cycle` with the picture switch, on the paired states**, is the cycle beside its picture. -/
theorem pair_cycle_video (up : GbCore P A → GbCore P A) (g : GbCore P A) (v : V) (buttons : Nat)
    (power : Bool) :
    cycle_video (pairPort port pic w) (pairCore core pic) apu (liftUp up) (lift g v) buttons power w =
      lift (cycle_video port core apu up g buttons power w)
        (cycle_picture port core apu pic up g buttons power w v) := by
  simp only [cycle_video, cycle_picture]
  rw [NatW.GbCycle_buttons_set]
  have st : settled (liftUp up) (lift (buttons_set g buttons) v) power =
      lift (settled up (buttons_set g buttons) power) v := by
    simp only [settled]
    have e : (lift (buttons_set g buttons) v).powered = (buttons_set g buttons).powered := rfl
    rw [e]
    cases (buttons_set g buttons).powered <;> cases power
    · rfl
    · rfl
    · exact NatW.GbCycle_cut (f := fun p : P => (p, v)) (h := id) _
    · rfl
  rw [st]
  cases power
  · simp only [switched, powered_cycle]
    exact NatW.GbCycle_off_cycle (f := fun p : P => (p, v)) (h := id) _
  · simp only [switched, powered_cycle]
    rw [NatW.GbCycle_rendered, pair_m_cycle]

end Cycle

end Draw

end Ratboy.Machine.Link.Video
