/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Clock
import RatboyModel.Gb.ConsoleTheorems
import RatboyModel.Gb.HdmaTheorems
/-! The full M-cycle (`Gb/Clock.lean` `m_cycle`, with `Gb/{Dma,Hdma,Speed}.lean`) reaches the
cartridge only by the CPU's write and then crystal ticks. So `BusHooks.Frame` holds of the real
DMA and HDMA functions, `CartSteps` holds of `clock::m_cycle`, and the save theorem is about the
whole machine (`machine_save_survives_iff`). For every PPU and APU. -/

namespace Ratboy.Gb

open Ratboy.Cart

variable {P A : Type} [DmaPpu P] [ClockApu A]
set_option linter.unusedSectionVars false

/-! ## What does not tick leaves `fixed` alone -/

namespace Quiet

theorem ite {g a b : Gb P A} {c : Prop} [Decidable c] (x : fixed a = fixed g)
    (y : fixed b = fixed g) : fixed (if c then a else b) = fixed g := by
  split
  · exact x
  · exact y

theorem take_ppu_irqs (g : Gb P A) : fixed (Clock.take_ppu_irqs g) = fixed g := by
  unfold Clock.take_ppu_irqs
  generalize DmaPpu.irq_lines g.ppu = r
  generalize DmaPpu.irq_cc g.ppu = due
  obtain ⟨p, lines⟩ := r
  dsimp only
  have h : ∀ x : Gb P A, fixed x = fixed g → fixed
      (if x.ppu_irq_hold != 0 && decide (DmaPpu.cc x.ppu ≥ x.ppu_irq_due) then
        { x with iflag := x.iflag ||| x.ppu_irq_hold, ppu_irq_hold := 0, irq_time := x.ppu_irq_due }
      else x) = fixed g :=
    fun x t => ite t t
  apply h
  exact ite (ite rfl rfl) rfl

theorem joypad (g : Gb P A) : fixed (joypad_update g) = fixed g := rfl

theorem stop_wake (g : Gb P A) : fixed (Speed.stop_wake g) = fixed g := by
  unfold Speed.stop_wake
  exact ite rfl rfl

theorem poll (g : Gb P A) : fixed (Hdma.poll g) = fixed g := by
  unfold Hdma.poll Hdma.take_request
  generalize DmaPpu.take_hdma_request g.ppu = r
  obtain ⟨p, b⟩ := r
  dsimp only
  exact ite rfl rfl

theorem hdma_period (g : Gb P A) : fixed (Hdma.hdma_period g).1 = fixed g := rfl

theorem halt_exit (g : Gb P A) : fixed (Hdma.halt_exit g) = fixed g := by
  unfold Hdma.halt_exit
  dsimp only
  generalize (DmaPpu.hdma_enabled g.ppu && g.hdma.halt_state == 0) = ask
  generalize (ask && (Hdma.hdma_period g).2) = period
  have e : fixed (if ask = true then (Hdma.hdma_period g).1 else g) = fixed g :=
    ite (hdma_period g) rfl
  generalize (if ask = true then (Hdma.hdma_period g).1 else g) = x at e
  refine Eq.trans (b := fixed (if (period || x.hdma.halt_state == 2) = true then
    { x with hdma := { x.hdma with request := .Hblank, short := x.hdma.halt_state == 2 } }
    else x)) rfl (ite e e)

theorem track_halt (g : Gb P A) : fixed (Hdma.track_halt g) = fixed g := by
  unfold Hdma.track_halt
  dsimp only
  have p := poll g
  generalize Hdma.poll g = x at p
  generalize held x = h
  have e : fixed (if (h && !x.hdma.was_halted) = true then Hdma.halt_entry x
      else if (!h && x.hdma.was_halted) = true then Hdma.halt_exit x else x) = fixed g :=
    ite p (ite ((halt_exit x).trans p) p)
  exact Eq.trans rfl e

theorem enabled_in_period (g : Gb P A) : fixed (Hdma.enabled_in_period g).1 = fixed g := by
  unfold Hdma.enabled_in_period
  split <;> rfl

theorem halt_check (g : Gb P A) : fixed (Hdma.halt_check g) = fixed g := by
  unfold Hdma.halt_check
  split
  · rfl
  · have e := enabled_in_period g
    generalize Hdma.enabled_in_period g = r at e
    obtain ⟨x, high⟩ := r
    exact Eq.trans rfl e

theorem advance (g : Gb P A) : fixed (Dma.advance g) = fixed g := by
  unfold Dma.advance
  exact ite rfl rfl

theorem finish_dma (g : Gb P A) : fixed (Dma.finish_dma g) = fixed g := by
  unfold Dma.finish_dma
  exact ite rfl rfl

theorem dma_step (g : Gb P A) : fixed (Dma.step g) = fixed g := by
  unfold Dma.step
  dsimp only
  have a := advance g
  generalize Dma.advance g = x at a
  exact ite (Eq.trans rfl a) (ite ((finish_dma x).trans a) a)

theorem dma_begin (g : Gb P A) : fixed (Dma.begin g) = fixed g := by
  unfold Dma.begin
  exact ite rfl ((dma_step _).trans rfl)

theorem step_during_hdma (g : Gb P A) (src : UInt16) (v : UInt8) :
    fixed (Dma.step_during_hdma g src v) = fixed g := by
  unfold Dma.step_during_hdma
  refine ite rfl ?_
  dsimp only
  have a := advance g
  generalize Dma.advance g = x at a
  have o : fixed (Dma.hdma_oam_write x src v) = fixed x := by
    unfold Dma.hdma_oam_write
    exact ite rfl rfl
  exact ite (o.trans a) (ite ((finish_dma x).trans a) a)

theorem conflict_read (g : Gb P A) (a : UInt16) : fixed (Dma.conflict_read g a).1 = fixed g := by
  unfold Dma.conflict_read
  dsimp only
  split
  · rfl
  split <;> rfl

theorem conflict_write (g : Gb P A) (a : UInt16) (v : UInt8) :
    fixed (Dma.conflict_write g a v) = fixed g := by
  unfold Dma.conflict_write
  exact ite (ite rfl (ite rfl rfl)) rfl

theorem dma_write (g : Gb P A) (v : UInt8) : fixed (Dma.write g v) = fixed g := rfl

theorem write5_stop (g : Gb P A) (v : UInt8) : fixed (Hdma.write5_stop g v) = fixed g := by
  unfold Hdma.write5_stop
  exact ite (ite rfl rfl) rfl

theorem write5_new (g : Gb P A) (v : UInt8) : fixed (Hdma.write5_new g v) = fixed g := by
  unfold Hdma.write5_new
  exact ite (ite ((poll _).trans rfl) rfl) rfl

theorem write5 (g : Gb P A) (v : UInt8) : fixed (Hdma.write5 g v) = fixed g := by
  unfold Hdma.write5
  exact ite ((write5_stop _ v).trans rfl) ((write5_new _ v).trans rfl)

theorem hdma_write (g : Gb P A) (a : UInt16) (v : UInt8) : fixed (Hdma.write g a v) = fixed g := by
  unfold Hdma.write
  exact ite rfl (ite rfl (ite rfl (ite rfl (write5 g v))))

theorem lcd_turned_on (g : Gb P A) : fixed (Hdma.lcd_turned_on g) = fixed g := by
  unfold Hdma.lcd_turned_on
  exact ite ((poll _).trans rfl) rfl

end Quiet

/-- **`BusHooks.Frame` holds of the real DMA, HDMA and interrupt functions.** -/
theorem hooks_frame : (Hdma.hooks : BusHooks P A).Frame where
  area := by
    intro s c a h
    change Dma.in_conflict_area s c a = true at h
    unfold Dma.in_conflict_area at h
    split at h
    · exact absurd h Bool.false_ne_true
    · rename_i n
      rw [ge_iff_le, UInt16.le_iff_toNat_le] at n
      rw [UInt16.lt_iff_toNat_lt]
      exact Nat.lt_of_not_le n
  conflict_read := Quiet.conflict_read
  conflict_write := Quiet.conflict_write
  dma_write := Quiet.dma_write
  hdma_write := Quiet.hdma_write
  lcd_turned_on := Quiet.lcd_turned_on
  take_ppu_irqs := Quiet.take_ppu_irqs

namespace Quiet

theorem ack_serial (g : Gb P A) (c : UInt32) : fixed (Clock.ack_serial g c) = fixed g := by
  unfold Clock.ack_serial
  split
  · generalize ({ g.serial with left := 1 } : Serial).tick = r
    obtain ⟨s, d⟩ := r
    rfl
  · rfl

theorem ack_timer (g : Gb P A) (c : UInt32) : fixed (Clock.ack_timer g c) = fixed g := by
  unfold Clock.ack_timer
  exact ite rfl rfl

theorem ack_irq (g : Gb P A) (m : UInt8) : fixed (Clock.ack_irq g m) = fixed g := by
  unfold Clock.ack_irq
  dsimp only
  generalize (if g.config.is_cgb = true then (1 : UInt32) else 0) = c
  have e := (ack_timer (Clock.ack_serial g c) c).trans (ack_serial g c)
  generalize Clock.ack_timer (Clock.ack_serial g c) c = x at e
  have t := (take_ppu_irqs { x with ppu := PpuPort.sync_ahead x.ppu 2 }).trans (Eq.trans rfl e)
  generalize Clock.take_ppu_irqs { x with ppu := PpuPort.sync_ahead x.ppu 2 } = y at t
  have f : fixed (if (y.ppu_irq_hold != 0) = true then
      { y with iflag := y.iflag ||| y.ppu_irq_hold, ppu_irq_hold := 0 } else y) = fixed g :=
    ite t t
  exact Eq.trans rfl f

theorem acknowledge (g : Gb P A) : fixed (Clock.acknowledge g) = fixed g := by
  unfold Clock.acknowledge
  generalize Cpu.ack g.cpu = r
  obtain ⟨mask, cpu⟩ := r
  cases mask with
  | none => rfl
  | some m => exact (ack_irq _ m).trans rfl

theorem cpu_irq (g : Gb P A) : fixed (Clock.cpu_irq g).1 = fixed g := by
  unfold Clock.cpu_irq
  dsimp only
  split
  · exact (halt_check _).trans rfl
  · rfl

theorem clock_cpu (g : Gb P A) (d : UInt8) : fixed (Clock.clock_cpu g d) = fixed g := by
  unfold Clock.clock_cpu
  have c := cpu_irq g
  generalize Clock.cpu_irq g = r at c
  obtain ⟨x, irq⟩ := r
  dsimp only
  unfold Clock.halt_prefetched
  exact ite (Eq.trans rfl c) (Eq.trans rfl c)

theorem reset_counter (g : Gb P A) (s : Bool) : fixed (Speed.reset_counter g s) = fixed g := by
  unfold Speed.reset_counter
  dsimp only
  generalize (if s = true then g.timer.speed_switch_reset (Timer.apu_bit g.double_speed) 0
    else g.timer.reset_counter (Timer.apu_bit g.double_speed) 0) = r
  obtain ⟨t, e⟩ := r
  dsimp only
  cases e.irq <;> rfl

theorem keep_prefetch (g : Gb P A) : fixed (Hdma.keep_prefetch g) = fixed g := by
  unfold Hdma.keep_prefetch
  dsimp only
  have r := read_plain_fixed ({ g with cpu := { g.cpu with pc := g.cpu.pc - 1 } }) (g.cpu.pc - 1)
  generalize read_plain ({ g with cpu := { g.cpu with pc := g.cpu.pc - 1 } }) (g.cpu.pc - 1) = q at r
  obtain ⟨x, v⟩ := q
  exact Eq.trans rfl (r.trans rfl)

theorem speed_switch (g : Gb P A) : fixed (Hdma.speed_switch g) = fixed g := by
  unfold Hdma.speed_switch
  dsimp only
  have p := poll g
  generalize Hdma.poll g = x at p
  generalize (x.hdma.request == Request.Hblank) = skip
  have e := (enabled_in_period x).trans p
  generalize Hdma.enabled_in_period x = r at e
  obtain ⟨y, high⟩ := r
  dsimp only
  generalize (if (skip && y.double_speed) = true then (2 : UInt8)
    else if high = true then 1 else 0) = st
  generalize hz : ({ y with hdma := { y.hdma with halt_state := st, was_halted := true } } : Gb P A) = z
  have ez : fixed z = fixed g := by subst hz; exact Eq.trans rfl e
  have w : fixed (if skip = true then Hdma.keep_prefetch z else z) = fixed g :=
    ite ((keep_prefetch z).trans ez) ez
  generalize (if skip = true then Hdma.keep_prefetch z else z) = u at w
  exact ite (Eq.trans rfl w) w

theorem switch_speed (g : Gb P A) : fixed (Speed.switch_speed g) = fixed g := by
  unfold Speed.switch_speed
  dsimp only
  have c : fixed (Speed.switch_counter g) = fixed g := by
    unfold Speed.switch_counter
    exact ite rfl (reset_counter g true)
  have e := (speed_switch (Speed.switch_counter g)).trans c
  generalize Hdma.speed_switch (Speed.switch_counter g) = x at e
  exact Eq.trans rfl e

theorem after_clock (g : Gb P A) : fixed (Speed.after_clock g) = fixed g := by
  unfold Speed.after_clock
  refine ite ?_ (ite ?_ (ite rfl (ite (switch_speed g) ?_)))
  · unfold Speed.after_running
    refine ite ?_ rfl
    exact ite ((reset_counter _ true).trans rfl) rfl
  · unfold Speed.after_paused
    exact ite rfl rfl
  · unfold Speed.enter_stop_mode
    exact Eq.trans rfl (reset_counter g false)

theorem complete_cpu (g : Gb P A) (d : UInt8) : fixed (Clock.complete_cpu g d) = fixed g :=
  (after_clock _).trans ((acknowledge _).trans (clock_cpu g d))

theorem oam_bug (g : Gb P A) (a : Cpu.Access) : fixed (Clock.oam_bug g a) = fixed g := by
  unfold Clock.oam_bug Clock.oam_bug_access
  refine ite rfl ?_
  cases a <;> dsimp only <;> repeat' split
  all_goals rfl

theorem dmg_early_wake (g : Gb P A) : fixed (Clock.dmg_early_wake g) = fixed g := by
  unfold Clock.dmg_early_wake
  refine ite rfl ?_
  dsimp only
  exact ite rfl (ite rfl rfl)

theorem count_fetch (g : Gb P A) : fixed (Clock.count_fetch g) = fixed g := by
  unfold Clock.count_fetch
  exact ite rfl rfl

theorem prologue (g : Gb P A) : fixed (Clock.prologue g) = fixed g := by
  unfold Clock.prologue
  exact (track_halt _).trans ((stop_wake _).trans ((joypad _).trans rfl))

theorem service_fetch (g : Gb P A) : fixed (Clock.service_fetch g).1 = fixed g := by
  unfold Clock.service_fetch
  split
  · rfl
  · cases Cpu.pins g.cpu with
    | read a => exact cpu_read_fixed _ hooks_frame g a
    | write a v => rfl
    | idle => rfl

theorem start (g : Gb P A) (op : UInt8) : fixed (Hdma.start g op) = fixed g := by
  unfold Hdma.start
  generalize Hdma.lengths g.hdma = r
  obtain ⟨len, after, ff55⟩ := r
  rfl

theorem switch_off (g : Gb P A) : fixed (Hdma.switch_off g) = fixed g := by
  unfold Hdma.switch_off
  exact ite (ite rfl rfl) rfl

theorem finish (g : Gb P A) : fixed (Hdma.finish g) = fixed g := by
  unfold Hdma.finish
  exact (switch_off _).trans rfl

theorem bytes_done (g : Gb P A) : fixed (Clock.bytes_done g) = fixed g := by
  unfold Clock.bytes_done
  dsimp only
  have s : fixed (Clock.shorten_pause g) = fixed g := by
    unfold Clock.shorten_pause
    exact ite rfl rfl
  generalize Clock.shorten_pause g = x at s
  exact ite (Eq.trans rfl ((finish x).trans s)) (Eq.trans rfl s)

theorem copy_if (g : Gb P A) (s : Bool) : fixed (Hdma.copy_if g s) = fixed g := by
  unfold Hdma.copy_if
  refine ite ?_ rfl
  unfold Hdma.copy_byte
  dsimp only
  generalize Hdma.read_source g g.hdma.src = v
  have e : fixed (if s = true then
      Dma.step_during_hdma { g with hdma := { g.hdma with src := g.hdma.src + 1 } } g.hdma.src v
      else { g with hdma := { g.hdma with src := g.hdma.src + 1 } }) = fixed g :=
    ite ((step_during_hdma _ _ _).trans rfl) rfl
  generalize (if s = true then
      Dma.step_during_hdma { g with hdma := { g.hdma with src := g.hdma.src + 1 } } g.hdma.src v
      else { g with hdma := { g.hdma with src := g.hdma.src + 1 } }) = x at e
  exact Eq.trans rfl e

end Quiet

/-! ## Ticks -/

theorem crystal_add (p : UInt8) (n m : Nat) :
    crystal p (n + m) = crystal p n + crystal (p + UInt8.ofNat n) m := by
  induction n generalizing p with
  | zero => simp [crystal]
  | succ n ih =>
    have e : p + 1 + UInt8.ofNat n = p + UInt8.ofNat (n + 1) := by
      rw [UInt8.ofNat_add, UInt8.add_assoc, UInt8.add_comm 1]; rfl
    rw [Nat.add_right_comm, crystal, crystal, ih, e, Nat.add_assoc]

/-- `b` is `a` after at most `N` ticks of time, as far as the cartridge and the power latch are
concerned. -/
def Adv (N : Nat) (a b : Gb P A) : Prop :=
  ∃ n, n ≤ N ∧ b.cart = run a.cart (List.replicate (crystal a.tick_phase n) .tick) ∧
    b.tick_phase = a.tick_phase + UInt8.ofNat n ∧ b.powered = a.powered

theorem Adv.quiet {a b : Gb P A} (e : fixed b = fixed a) : Adv 0 a b := by
  simp only [fixed, Prod.mk.injEq] at e
  obtain ⟨c, _, _, _, _, p, t, _⟩ := e
  exact ⟨0, Nat.le_refl _, c, by rw [t]; simp, p⟩

theorem Adv.trans {N M : Nat} {a b c : Gb P A} (x : Adv N a b) (y : Adv M b c) :
    Adv (N + M) a c := by
  obtain ⟨n, ln, xc, xt, xp⟩ := x
  obtain ⟨m, lm, yc, yt, yp⟩ := y
  refine ⟨n + m, by omega, ?_, ?_, yp.trans xp⟩
  · rw [yc, xc, xt, crystal_add, ← List.replicate_append_replicate, run_append]
  · rw [yt, xt, UInt8.ofNat_add, UInt8.add_assoc]

theorem Adv.quiet_left {N : Nat} {a b c : Gb P A} (e : fixed b = fixed a) (y : Adv N b c) :
    Adv N a c := by
  have := (Adv.quiet e).trans y
  rwa [Nat.zero_add] at this

theorem Adv.quiet_right {N : Nat} {a b c : Gb P A} (x : Adv N a b) (e : fixed c = fixed b) :
    Adv N a c := x.trans (Adv.quiet e)

theorem Adv.mono {N M : Nat} {a b : Gb P A} (x : Adv N a b) (h : N ≤ M) : Adv M a b := by
  obtain ⟨n, ln, r⟩ := x
  exact ⟨n, Nat.le_trans ln h, r⟩

theorem dot_fixed (x : Gb P A) : fixed (Clock.dot x) = fixed x := by
  unfold Clock.dot
  dsimp only
  have i := (Quiet.take_ppu_irqs { x with ppu := DmaPpu.dot x.ppu }).trans
    (rfl : fixed { x with ppu := DmaPpu.dot x.ppu } = fixed x)
  generalize Clock.take_ppu_irqs { x with ppu := DmaPpu.dot x.ppu } = y at i
  have f : fixed (if DmaPpu.vblank_started y.ppu = true then Clock.count_frame y else y)
      = fixed x := by
    refine Quiet.ite ?_ i
    have b : fixed (Clock.blit y) = fixed x := by
      have a : fixed (if (DmaPpu.lcd_on y.ppu || y.blank_lcd) = true then Clock.paint_blank y else y)
          = fixed x := by
        refine Quiet.ite ?_ i
        unfold Clock.paint_blank
        exact Quiet.ite (Eq.trans rfl i) i
      unfold Clock.blit
      exact Eq.trans rfl a
    unfold Clock.count_frame
    generalize Clock.blit y = z at b
    dsimp only
    exact Quiet.ite (Eq.trans rfl b) (Eq.trans rfl b)
  generalize (if DmaPpu.vblank_started y.ppu = true then Clock.count_frame y else y) = w at f ⊢
  exact Quiet.ite f (Eq.trans rfl f)

/-- `tick` after the phase has moved: the dot, then the crystal. -/
theorem adv_tick_from (g x : Gb P A) (c : x.cart = g.cart) (t : x.tick_phase = g.tick_phase + 1)
    (p : x.powered = g.powered) :
    Adv 1 g (let y := if (x.tick_phase &&& 1 == 0) = true then Clock.dot x else x
             if (y.tick_phase == 0) = true then { y with cart := y.cart.tick } else y) := by
  dsimp only
  have m : fixed (if (x.tick_phase &&& 1 == 0) = true then Clock.dot x else x) = fixed x :=
    Quiet.ite (dot_fixed x) rfl
  generalize (if (x.tick_phase &&& 1 == 0) = true then Clock.dot x else x) = y at m
  simp only [fixed, Prod.mk.injEq] at m
  obtain ⟨yc, _, _, _, _, yp, yt, _⟩ := m
  have c' := yc.trans c
  have t' := yt.trans t
  have p' := yp.trans p
  by_cases z : (g.tick_phase + 1 == 0) = true
  · have zy : (y.tick_phase == 0) = true := by rw [t']; exact z
    rw [if_pos zy]
    refine ⟨1, Nat.le_refl _, ?_, t', p'⟩
    show y.cart.tick = _
    simp [crystal, z, c', run_cons, step, run]
  · have zy : ¬(y.tick_phase == 0) = true := by rw [t']; exact z
    rw [if_neg zy]
    refine ⟨1, Nat.le_refl _, ?_, t', p'⟩
    simp [crystal, z, c', run]

theorem adv_tick (g : Gb P A) : Adv 1 g (Clock.tick g) :=
  adv_tick_from g _ rfl rfl rfl

theorem adv_ticks_n (n : Nat) : ∀ g : Gb P A, Adv n g (Clock.ticks_n n g) := by
  induction n with
  | zero => exact fun g => .quiet rfl
  | succ n ih =>
    intro g
    have := (adv_tick g).trans (ih (Clock.tick g))
    rwa [Nat.add_comm] at this

theorem counter_t_fixed (g : Gb P A) : fixed (Clock.counter_t g) = fixed g := by
  unfold Clock.counter_t
  refine Quiet.ite rfl ?_
  generalize g.timer.tick (Timer.apu_bit g.double_speed) 0 = r
  obtain ⟨t, edges⟩ := r
  dsimp only
  have a : fixed (Clock.apply_edges { g with timer := t } edges) = fixed g := by
    unfold Clock.apply_edges
    exact Quiet.ite rfl rfl
  generalize Clock.apply_edges { g with timer := t } edges = x at a
  generalize x.serial.tick = q
  obtain ⟨s, done⟩ := q
  exact Quiet.ite (Eq.trans rfl a) (Eq.trans rfl a)

theorem adv_t_cycle (g : Gb P A) : Adv 2 g (Clock.t_cycle g) := by
  unfold Clock.t_cycle
  dsimp only
  have c := counter_t_fixed g
  generalize Clock.counter_t g = x at c
  refine Adv.quiet_left c (Adv.mono (adv_ticks_n _ x) ?_)
  unfold Clock.ticks_per_t
  split <;> omega

theorem adv_run_t (n : Nat) : ∀ g : Gb P A, Adv (2 * n) g (Clock.run_t n g) := by
  induction n with
  | zero => exact fun g => .quiet rfl
  | succ n ih =>
    intro g
    have := (adv_t_cycle g).trans (ih (Clock.t_cycle g))
    have e : 2 + 2 * n = 2 * (n + 1) := by omega
    rw [e] at this
    exact this

/-! ## The M-cycle -/

theorem adv_copy_cycle (g : Gb P A) : Adv 8 g (Hdma.copy_cycle g).1 := by
  show Adv 8 g (Hdma.copy_window g)
  unfold Hdma.copy_window
  split
  · exact (adv_run_t 4 g).quiet_right (Quiet.copy_if _ _)
  · dsimp only
    have a := (adv_run_t 2 g).quiet_right (Quiet.copy_if (Clock.run_t 2 g) false)
    have b := (adv_run_t 2 (Hdma.copy_if (Clock.run_t 2 g) false)).quiet_right
      (Quiet.copy_if _ true)
    exact a.trans b

theorem adv_window (g : Gb P A) : Adv 8 g (Clock.window g) := by
  unfold Clock.window
  have c := adv_copy_cycle g
  generalize Hdma.copy_cycle g = r at c
  obtain ⟨x, done⟩ := r
  dsimp only
  split
  · exact c.quiet_right (Quiet.bytes_done x)
  · exact c

/-- The end of `resume_cycle`: the CPU completes its fetch, unless it is paused. -/
theorem adv_resume (g y : Gb P A) (q : fixed y = fixed g) :
    Adv 8 g (if (y.cpu.phase == .stopped) = true then y
      else Clock.run_t Clock.M_T (Clock.complete_cpu y y.hdma.fetched)) := by
  split
  · exact (Adv.quiet q).mono (by omega)
  · exact Adv.quiet_left ((Quiet.complete_cpu y _).trans q) (adv_run_t 4 _)

theorem adv_hdma_cycle (g : Gb P A) : Adv 8 g (Clock.hdma_cycle g) := by
  unfold Clock.hdma_cycle
  split
  · unfold Clock.resume_cycle
    dsimp only
    split
    · exact adv_resume g _ ((Quiet.dma_begin _).trans rfl)
    · exact adv_resume g _ rfl
  split
  · dsimp only
    exact (adv_run_t 4 g).quiet_right (Eq.trans rfl (Quiet.finish _))
  · exact adv_window g

theorem adv_m_cycle_hdma (g : Gb P A) : Adv 8 g (Clock.m_cycle_hdma g) := by
  unfold Clock.m_cycle_hdma
  refine (show ∀ c : Bool, ∀ a b : Gb P A, Adv 8 g a → Adv 8 g b →
      Adv 8 g (if c = true then a else b) from fun c a b x y => by cases c <;> assumption)
    _ _ _ (adv_hdma_cycle g) ?_
  dsimp only
  have q := (Quiet.dma_begin (Clock.count_fetch g)).trans (Quiet.count_fetch g)
  generalize Dma.begin (Clock.count_fetch g) = x at q
  have f := (Quiet.service_fetch x).trans q
  generalize Clock.service_fetch x = r at f
  obtain ⟨y, data⟩ := r
  exact Adv.quiet_left ((Quiet.start y data).trans f) (adv_window _)

/-! ## The CPU's write -/

/-- The state at the CPU's access, after the M-cycle's prologue. -/
def at_access (g : Gb P A) : Gb P A :=
  let x := Dma.begin (Clock.count_fetch g)
  if x.hdma.prefetched && Cpu.at_fetch x.cpu then Clock.take_prefetch x else x

/-- The cartridge operations of the CPU's write in this M-cycle: none if the M-cycle is a stall or
belongs to HDMA, or the CPU does not write, or an OAM DMA conflict takes the write. -/
def cycle_write (gb : Gb P A) : List Op :=
  let g := Clock.prologue gb
  if g.hdma.copying || decide (g.stall > 0) then []
  else
    let g := Clock.dmg_early_wake g
    if Clock.serves g then []
    else match Cpu.pins g.cpu with
      | .write a v => bus_ops Hdma.hooks (at_access g) a v
      | _ => []

/-- `cpu_access` reaches the cartridge only by the CPU's write. -/
theorem cpu_access_cart (g : Gb P A) (out : Output) :
    (Clock.cpu_access g out).1.cart = run g.cart
        (match Cpu.pins g.cpu with
          | .write a v => bus_ops Hdma.hooks (at_access g) a v
          | _ => []) ∧
      (Clock.cpu_access g out).1.tick_phase = g.tick_phase ∧
      (Clock.cpu_access g out).1.powered = g.powered := by
  have q := (Quiet.dma_begin (Clock.count_fetch g)).trans (Quiet.count_fetch g)
  have tail : ∀ (y : Gb P A) (acc : Cpu.Access) (d : UInt8) (ops : List Op),
      y.cart = run g.cart ops → y.tick_phase = g.tick_phase → y.powered = g.powered →
      let z := Clock.complete_cpu
        (if y.config.model == .Dmg then Clock.oam_bug y acc else y) d
      z.cart = run g.cart ops ∧ z.tick_phase = g.tick_phase ∧ z.powered = g.powered := by
    intro y acc d ops c t p z
    have e : fixed z = fixed y :=
      (Quiet.complete_cpu _ d).trans (Quiet.ite (Quiet.oam_bug y acc) rfl)
    simp only [fixed, Prod.mk.injEq] at e
    obtain ⟨ec, _, _, _, _, ep, et, _⟩ := e
    exact ⟨ec.trans c, et.trans t, ep.trans p⟩
  have qx : fixed (at_access g) = fixed g := by
    unfold at_access
    dsimp only
    exact Quiet.ite (Eq.trans rfl q) q
  have xc : (at_access g).cart = g.cart ∧ (at_access g).tick_phase = g.tick_phase ∧
      (at_access g).powered = g.powered := by
    simp only [fixed, Prod.mk.injEq] at qx
    obtain ⟨a, _, _, _, _, b, c, _⟩ := qx
    exact ⟨a, c, b⟩
  -- `cpu_access` in terms of `at_access`
  have e : Clock.cpu_access g out =
      (let r := Clock.access (at_access g) (Cpu.pins g.cpu)
          ((Dma.begin (Clock.count_fetch g)).hdma.prefetched &&
            Cpu.at_fetch (Dma.begin (Clock.count_fetch g)).cpu) out
       (Clock.complete_cpu
          (if r.1.config.model == .Dmg then Clock.oam_bug r.1 (Cpu.pins g.cpu) else r.1) r.2.1,
        r.2.2)) := rfl
  rw [e]
  generalize ((Dma.begin (Clock.count_fetch g)).hdma.prefetched &&
    Cpu.at_fetch (Dma.begin (Clock.count_fetch g)).cpu) = pre
  dsimp only
  cases hp : Cpu.pins g.cpu with
  | idle => exact tail (at_access g) .idle 0xFF [] xc.1 xc.2.1 xc.2.2
  | read a =>
    dsimp only
    have r : fixed (Clock.access (at_access g) (.read a) pre out).1 = fixed (at_access g) := by
      unfold Clock.access
      cases pre
      · exact cpu_read_fixed _ hooks_frame _ a
      · rfl
    generalize Clock.access (at_access g) (.read a) pre out = w at r
    simp only [fixed, Prod.mk.injEq] at r
    obtain ⟨rc, _, _, _, _, rp, rt, _⟩ := r
    exact tail w.1 (.read a) w.2.1 [] (rc.trans xc.1) (rt.trans xc.2.1) (rp.trans xc.2.2)
  | write a v =>
    dsimp only
    have w := cpu_write_wrote Hdma.hooks hooks_frame (at_access g) a v out
    exact tail (cpu_write Hdma.hooks (at_access g) a v out).1 (.write a v) 0xFF _
      (by rw [w.cart, xc.1]) (w.phase.trans xc.2.1) (w.powered.trans xc.2.2)

/-- One `clock::m_cycle`: the CPU's write (`cycle_write`), then at most eight ticks. -/
theorem m_cycle_cart (gb : Gb P A) (out : Output) :
    ∃ n, n ≤ 8 ∧
      (Clock.m_cycle gb out).1.cart = run gb.cart
        (cycle_write gb ++ List.replicate (crystal gb.tick_phase n) .tick) ∧
      (Clock.m_cycle gb out).1.tick_phase = gb.tick_phase + UInt8.ofNat n ∧
      (Clock.m_cycle gb out).1.powered = gb.powered := by
  -- what follows the write: at most eight ticks
  have finish : ∀ (w : List Op) (x y : Gb P A), x.cart = run gb.cart w →
      x.tick_phase = gb.tick_phase → x.powered = gb.powered → Adv 8 x y →
      ∃ n, n ≤ 8 ∧ (Clock.m_cycle_tail y).cart =
          run gb.cart (w ++ List.replicate (crystal gb.tick_phase n) .tick) ∧
        (Clock.m_cycle_tail y).tick_phase = gb.tick_phase + UInt8.ofNat n ∧
        (Clock.m_cycle_tail y).powered = gb.powered := by
    intro w x y c t p a
    obtain ⟨n, ln, yc, yt, yp⟩ := a
    refine ⟨n, ln, ?_, ?_, yp.trans p⟩
    · show y.cart = _
      rw [yc, c, t, run_append]
    · show y.tick_phase = _
      rw [yt, t]
  have pq := Quiet.prologue gb
  have pq' := pq
  simp only [fixed, Prod.mk.injEq] at pq'
  obtain ⟨pc, _, _, _, _, pp, pt, _⟩ := pq'
  unfold Clock.m_cycle Clock.m_cycle_body cycle_write
  dsimp only
  generalize Clock.prologue gb = g at pc pp pt
  by_cases c : g.hdma.copying = true
  · simp only [c, Bool.true_or, if_true, Bool.false_eq_true, if_false]
    exact finish [] g _ pc pt pp (adv_m_cycle_hdma g)
  · have cf : g.hdma.copying = false := by cases h : g.hdma.copying <;> simp_all
    by_cases s : g.stall > 0
    · simp only [cf, s, decide_true, Bool.or_true, if_true, Bool.false_eq_true, if_false]
      have b := Quiet.dma_begin g
      generalize Dma.begin g = x at b
      exact finish [] g _ pc pt pp
        (Adv.quiet_left (show fixed { x with stall := x.stall - 1 } = fixed g from
          Eq.trans rfl b) (adv_run_t 4 _))
    · simp only [cf, s, decide_false, Bool.or_false, Bool.false_eq_true, if_false]
      have w := Quiet.dmg_early_wake g
      simp only [fixed, Prod.mk.injEq] at w
      obtain ⟨wc, _, _, _, _, wp, wt, _⟩ := w
      generalize Clock.dmg_early_wake g = d at wc wp wt
      by_cases sv : Clock.serves d = true
      · simp only [sv, if_true, Bool.false_eq_true, if_false]
        exact finish [] d _ (wc.trans pc) (wt.trans pt) (wp.trans pp) (adv_m_cycle_hdma d)
      · simp only [sv, if_false, if_true, Bool.false_eq_true]
        have a := cpu_access_cart d out
        generalize Clock.cpu_access d out = r at a
        obtain ⟨x, o⟩ := r
        dsimp only at a ⊢
        rw [wc, pc, wt, pt, wp, pp] at a
        exact finish _ x _ a.1 a.2.1 a.2.2 (adv_run_t 4 x)

/-! ## `CartSteps` and the save theorem of the whole machine -/

/-- The ticks of an M-cycle do not depend on what the output already holds. -/
theorem write_io_state (h : BusHooks P A) (g : Gb P A) (a : UInt16) (v : UInt8) (o o' : Output) :
    (write_io h g a v o).1 = (write_io h g a v o').1 := by
  unfold write_io
  split
  · unfold write_io_low
    split <;> rfl
  · rfl

theorem cpu_write_state (h : BusHooks P A) (g : Gb P A) (a : UInt16) (v : UInt8) (o o' : Output) :
    (cpu_write h g a v o).1 = (cpu_write h g a v o').1 := by
  unfold cpu_write write_plain
  simp only [apply_ite Prod.fst, write_io_state h g a v o {}, write_io_state h g a v o' {}]

theorem access_state (g : Gb P A) (acc : Cpu.Access) (p : Bool) (o o' : Output) :
    (Clock.access g acc p o).1 = (Clock.access g acc p o').1 ∧
      (Clock.access g acc p o).2.1 = (Clock.access g acc p o').2.1 := by
  unfold Clock.access
  cases acc with
  | idle => exact ⟨rfl, rfl⟩
  | read a => cases p <;> exact ⟨rfl, rfl⟩
  | write a v => exact ⟨cpu_write_state _ g a v o o', rfl⟩

theorem cpu_access_state (g : Gb P A) (o o' : Output) :
    (Clock.cpu_access g o).1 = (Clock.cpu_access g o').1 := by
  unfold Clock.cpu_access
  dsimp only
  generalize Dma.begin (Clock.count_fetch g) = x
  generalize (x.hdma.prefetched && Cpu.at_fetch x.cpu) = p
  generalize (if p = true then Clock.take_prefetch x else x) = y
  have a := access_state y (Cpu.pins g.cpu) p o o'
  generalize Clock.access y (Cpu.pins g.cpu) p o = r at a
  generalize Clock.access y (Cpu.pins g.cpu) p o' = r' at a
  obtain ⟨s, d, q⟩ := r
  obtain ⟨s', d', q'⟩ := r'
  obtain ⟨e1, e2⟩ := a
  dsimp only at e1 e2 ⊢
  rw [e1, e2]

theorem m_cycle_state (g : Gb P A) (o o' : Output) :
    (Clock.m_cycle g o).1 = (Clock.m_cycle g o').1 := by
  unfold Clock.m_cycle Clock.m_cycle_body
  dsimp only
  generalize Clock.prologue g = x
  by_cases c : x.hdma.copying = true
  · simp only [c, if_true, Bool.false_eq_true, if_false]
  · simp only [c, if_false, Bool.false_eq_true]
    by_cases s : x.stall > 0
    · simp only [s, if_true]
    · simp only [s, if_false]
      generalize Clock.dmg_early_wake x = d
      by_cases sv : Clock.serves d = true
      · simp only [sv, if_true, Bool.false_eq_true, if_false]
      · simp only [sv, if_false, if_true, Bool.false_eq_true]
        have a := cpu_access_state d o o'
        generalize Clock.cpu_access d o = r at a
        generalize Clock.cpu_access d o' = r' at a
        obtain ⟨s1, o1⟩ := r
        obtain ⟨s2, o2⟩ := r'
        dsimp only at a ⊢
        rw [a]

/-- The cartridge operations of one `clock::m_cycle`: the CPU's write, then the crystal ticks
(counted from how far the tick phase moves). -/
def cycle_cart_ops (gb : Gb P A) : List Op :=
  cycle_write gb ++ List.replicate
    (crystal gb.tick_phase ((Clock.m_cycle gb {}).1.tick_phase - gb.tick_phase).toNat) .tick

/-- **`CartSteps` holds of the real M-cycle.** -/
theorem m_cycle_cartSteps :
    CartSteps (Clock.m_cycle : Gb P A → Output → Gb P A × Output) cycle_cart_ops := by
  intro gb o hp
  obtain ⟨n, ln, c, t, p⟩ := m_cycle_cart gb o
  refine ⟨?_, p.trans hp⟩
  have d : ((Clock.m_cycle gb {}).1.tick_phase - gb.tick_phase).toNat = n := by
    rw [m_cycle_state gb {} o, t, UInt8.add_comm, UInt8.add_sub_cancel, UInt8.toNat_ofNat']
    omega
  unfold cycle_cart_ops
  rw [d]
  exact c

/-- **The save theorem of the whole machine.** `Gb::cycle` with `clock::m_cycle`: M-cycle number
`before.length` of the run writes `v` to battery RAM cell `j`, which nothing else in the run
touches and which held something else. The power goes off after `k` M-cycles, stays off for any
time, and comes back. The cell holds `v` iff `before.length < k`: iff the writing M-cycle ran.
`cycle_cart_ops` gives each M-cycle's operations: `cycle_write`, then ticks. -/
theorem machine_save_survives_iff (gb : Gb P A) (bs : List UInt8) (before after : List (List Op))
    (pre post : List Op) (a : UInt16) (v : UInt8) (j : Nat) (w : UInt8) (k n : Nat) (b : UInt8)
    (hp : gb.powered = true) (hb : gb.cart.battery = true)
    (hrun : cycle_ops Clock.m_cycle cycle_cart_ops bs gb =
      before ++ (pre ++ .write a v :: post) :: after)
    (ht : target (run gb.cart (before.flatten ++ pre)) (.write a v) = some (j, w))
    (hj : j < gb.cart.ram.size) (h0 : gb.cart.ram.get! j ≠ w)
    (hpre : Untouched j gb.cart (before.flatten ++ pre))
    (hpost : Untouched j (step (run gb.cart (before.flatten ++ pre)) (.write a v))
      (post ++ after.flatten)) :
    (off_and_on Clock.m_cycle b n (run_on Clock.m_cycle (bs.take k) gb)).cart.ram.get! j = w ↔
      before.length < k :=
  save_survives_iff Clock.m_cycle cycle_cart_ops m_cycle_cartSteps gb bs before after pre post a v
    j w k n b hp hb hrun ht hj h0 hpre hpost

/-! ## The exact number of ticks -/

/-- `b` is `n` ticks of time after `a`. -/
structure Count (n : Nat) (a b : Gb P A) : Prop where
  ticks : b.counters.ticks = a.counters.ticks + UInt64.ofNat n
  phase : b.tick_phase = a.tick_phase + UInt8.ofNat n

theorem Count.quiet {a b : Gb P A} (e : fixed b = fixed a) : Count 0 a b := by
  simp only [fixed, Prod.mk.injEq] at e
  obtain ⟨_, _, _, _, _, _, p, t⟩ := e
  exact ⟨by rw [t]; simp, by rw [p]; simp⟩

theorem Count.trans {n m : Nat} {a b c : Gb P A} (x : Count n a b) (y : Count m b c) :
    Count (n + m) a c :=
  ⟨by rw [y.ticks, x.ticks, UInt64.ofNat_add, UInt64.add_assoc],
   by rw [y.phase, x.phase, UInt8.ofNat_add, UInt8.add_assoc]⟩

theorem count_tick (g : Gb P A) : Count 1 g (Clock.tick g) := by
  have key : ∀ x : Gb P A, x.counters.ticks = g.counters.ticks + 1 →
      x.tick_phase = g.tick_phase + 1 →
      Count 1 g
        (let y := if (x.tick_phase &&& 1 == 0) = true then Clock.dot x else x
         if (y.tick_phase == 0) = true then { y with cart := y.cart.tick } else y) := by
    intro x k t
    dsimp only
    have m : fixed (if (x.tick_phase &&& 1 == 0) = true then Clock.dot x else x) = fixed x :=
      Quiet.ite (dot_fixed x) rfl
    generalize (if (x.tick_phase &&& 1 == 0) = true then Clock.dot x else x) = y at m
    simp only [fixed, Prod.mk.injEq] at m
    obtain ⟨_, _, _, _, _, _, yp, yk⟩ := m
    split
    · exact ⟨yk.trans k, yp.trans t⟩
    · exact ⟨yk.trans k, yp.trans t⟩
  exact key _ rfl rfl

theorem count_ticks_n (n : Nat) : ∀ g : Gb P A, Count n g (Clock.ticks_n n g) := by
  induction n with
  | zero => exact fun g => .quiet rfl
  | succ n ih =>
    intro g
    have := (count_tick g).trans (ih (Clock.tick g))
    rwa [Nat.add_comm] at this

theorem speed_of_ticked {a b : Gb P A} (t : Ticked a b) :
    Clock.ticks_per_t b = Clock.ticks_per_t a := by
  unfold Clock.ticks_per_t
  rw [t.double_speed]

theorem speed_eq {a b : Gb P A} (d : b.double_speed = a.double_speed) :
    Clock.ticks_per_t b = Clock.ticks_per_t a := by
  unfold Clock.ticks_per_t
  rw [d]

theorem count_t_cycle (g : Gb P A) : Count (Clock.ticks_per_t g) g (Clock.t_cycle g) := by
  unfold Clock.t_cycle
  dsimp only
  rw [speed_of_ticked (Clock.ticked_counter_t g)]
  have := (Count.quiet (counter_t_fixed g)).trans
    (count_ticks_n (Clock.ticks_per_t g) (Clock.counter_t g))
  rwa [Nat.zero_add] at this

/-- `k` T-cycles are `k * ticks_per_t` ticks; the speed does not change during them. -/
theorem count_run_t (k : Nat) : ∀ g : Gb P A,
    Count (k * Clock.ticks_per_t g) g (Clock.run_t k g) := by
  induction k with
  | zero => exact fun g => by rw [Nat.zero_mul]; exact .quiet rfl
  | succ k ih =>
    intro g
    have r := ih (Clock.t_cycle g)
    rw [speed_of_ticked (Clock.ticked_t_cycle g)] at r
    have := (count_t_cycle g).trans r
    rw [Nat.add_comm] at this
    rw [Nat.succ_mul]
    exact this

/-- `b` is `t` T-cycles' worth of ticks after `a`, at the speed `b` has. -/
def Ran (t : Nat) (a b : Gb P A) : Prop := Count (t * Clock.ticks_per_t b) a b

theorem ran_run_t (k : Nat) (a x : Gb P A) (q : fixed x = fixed a) :
    Ran k a (Clock.run_t k x) := by
  unfold Ran
  rw [speed_of_ticked (Clock.ticked_run_t k x)]
  have := (Count.quiet q).trans (count_run_t k x)
  rwa [Nat.zero_add] at this

theorem Ran.quiet_right {t : Nat} {a b c : Gb P A} (x : Ran t a b) (q : fixed c = fixed b)
    (d : c.double_speed = b.double_speed) : Ran t a c := by
  unfold Ran at *
  rw [speed_eq d]
  exact x.trans (Count.quiet q)

theorem Ran.quiet_left {t : Nat} {a b c : Gb P A} (q : fixed b = fixed a) (x : Ran t b c) :
    Ran t a c := by
  unfold Ran at *
  have s := (Count.quiet q).trans x
  rwa [Nat.zero_add] at s

theorem copy_if_speed (g : Gb P A) (s : Bool) :
    (Hdma.copy_if g s).double_speed = g.double_speed := by
  unfold Hdma.copy_if
  split
  · rename_i c
    have l : 0 < g.hdma.bytes_left.toNat := UInt16.lt_iff_toNat_lt.mp c
    exact (Hdma.moved_copy_byte g s l).double_speed
  · rfl

theorem ran_copy_window (g : Gb P A) : Ran 4 g (Hdma.copy_window g) := by
  unfold Hdma.copy_window
  split
  · exact (ran_run_t 4 g g rfl).quiet_right (Quiet.copy_if _ _) (copy_if_speed _ _)
  · change Ran 4 g (Hdma.copy_if (Clock.run_t 2 (Hdma.copy_if (Clock.run_t 2 g) false)) true)
    have a : Ran 2 g (Hdma.copy_if (Clock.run_t 2 g) false) :=
      (ran_run_t 2 g g rfl).quiet_right (Quiet.copy_if _ _) (copy_if_speed _ _)
    generalize Hdma.copy_if (Clock.run_t 2 g) false = m at a
    have b : Ran 2 m (Hdma.copy_if (Clock.run_t 2 m) true) :=
      (ran_run_t 2 m m rfl).quiet_right (Quiet.copy_if _ _) (copy_if_speed _ _)
    have d : Clock.ticks_per_t (Hdma.copy_if (Clock.run_t 2 m) true) = Clock.ticks_per_t m :=
      (speed_eq (copy_if_speed _ _)).trans (speed_of_ticked (Clock.ticked_run_t 2 m))
    unfold Ran at a b ⊢
    rw [d] at b ⊢
    have s := a.trans b
    rw [← Nat.add_mul] at s
    exact s

theorem finish_speed (x : Gb P A) : (Hdma.finish x).double_speed = x.double_speed := by
  unfold Hdma.finish Hdma.switch_off
  dsimp only
  split
  · split <;> rfl
  · rfl

theorem bytes_done_speed (g : Gb P A) : (Clock.bytes_done g).double_speed = g.double_speed := by
  have s : (Clock.shorten_pause g).double_speed = g.double_speed := by
    unfold Clock.shorten_pause
    split <;> rfl
  unfold Clock.bytes_done
  dsimp only
  generalize Clock.shorten_pause g = x at s
  split
  · exact (finish_speed x).trans s
  · exact s

theorem ran_window (g : Gb P A) : Ran 4 g (Clock.window g) := by
  unfold Clock.window Hdma.copy_cycle
  dsimp only
  split
  · exact (ran_copy_window g).quiet_right (Quiet.bytes_done _) (bytes_done_speed _)
  · exact ran_copy_window g

/-- The zero-length step: an HDMA transfer made inside a speed switch's pause resumes. -/
def zero_length (g : Gb P A) : Bool :=
  g.hdma.copying && g.hdma.resume && g.cpu.phase == .stopped

theorem dma_begin_cpu (x : Gb P A) : (Dma.begin x).cpu = x.cpu := by
  unfold Dma.begin Dma.step Dma.advance Dma.finish_dma
  dsimp only
  repeat' split
  all_goals rfl

theorem ran_resume (g y : Gb P A) (q : fixed y = fixed g) (e : y.cpu = g.cpu) :
    Ran (if (g.cpu.phase == .stopped) = true then 0 else 4) g
      (if (y.cpu.phase == .stopped) = true then y
       else Clock.run_t Clock.M_T (Clock.complete_cpu y y.hdma.fetched)) := by
  rw [e]
  split
  · unfold Ran
    rw [Nat.zero_mul]
    exact .quiet q
  · exact ran_run_t 4 g _ ((Quiet.complete_cpu y _).trans q)

theorem ran_hdma_cycle (g : Gb P A) (c : g.hdma.copying = true) :
    Ran (if zero_length g then 0 else 4) g (Clock.hdma_cycle g) := by
  unfold Clock.hdma_cycle zero_length
  rw [c, Bool.true_and]
  cases r : g.hdma.resume
  · rw [Bool.false_and, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    split
    · exact (ran_run_t 4 g g rfl).quiet_right (Eq.trans rfl (Quiet.finish _))
        (finish_speed _)
    · exact ran_window g
  · rw [Bool.true_and, if_pos rfl]
    unfold Clock.resume_cycle
    dsimp only
    generalize hx : ({ g with hdma := { g.hdma with resume := false, copying := false } }
      : Gb P A) = x
    have qx : fixed x = fixed g ∧ x.cpu = g.cpu := by subst hx; exact ⟨rfl, rfl⟩
    have key : fixed (if (!g.hdma.no_irq) = true then Dma.begin x else x) = fixed g ∧
        (if (!g.hdma.no_irq) = true then Dma.begin x else x).cpu = g.cpu := by
      cases (!g.hdma.no_irq)
      · exact qx
      · exact ⟨(Quiet.dma_begin x).trans qx.1, (dma_begin_cpu x).trans qx.2⟩
    generalize (if (!g.hdma.no_irq) = true then Dma.begin x else x) = y at key ⊢
    exact ran_resume g y key.1 key.2

/-- `cpu_access` takes no time. -/
theorem cpu_access_count (g : Gb P A) (out : Output) :
    Count 0 g (Clock.cpu_access g out).1 := by
  have q := (Quiet.dma_begin (Clock.count_fetch g)).trans (Quiet.count_fetch g)
  have qx : fixed (at_access g) = fixed g := by
    unfold at_access
    dsimp only
    exact Quiet.ite (Eq.trans rfl q) q
  have xk : (at_access g).counters.ticks = g.counters.ticks := by
    simp only [fixed, Prod.mk.injEq] at qx
    exact qx.2.2.2.2.2.2.2
  refine ⟨?_, by rw [(cpu_access_cart g out).2.1]; simp⟩
  have e : Clock.cpu_access g out =
      (let r := Clock.access (at_access g) (Cpu.pins g.cpu)
          ((Dma.begin (Clock.count_fetch g)).hdma.prefetched &&
            Cpu.at_fetch (Dma.begin (Clock.count_fetch g)).cpu) out
       (Clock.complete_cpu
          (if r.1.config.model == .Dmg then Clock.oam_bug r.1 (Cpu.pins g.cpu) else r.1) r.2.1,
        r.2.2)) := rfl
  rw [e]
  generalize ((Dma.begin (Clock.count_fetch g)).hdma.prefetched &&
    Cpu.at_fetch (Dma.begin (Clock.count_fetch g)).cpu) = pre
  dsimp only
  have acc : (Clock.access (at_access g) (Cpu.pins g.cpu) pre out).1.counters.ticks =
      (at_access g).counters.ticks := by
    cases Cpu.pins g.cpu with
    | idle => rfl
    | read a =>
      have r : fixed (Clock.access (at_access g) (.read a) pre out).1 = fixed (at_access g) := by
        unfold Clock.access
        cases pre
        · exact cpu_read_fixed _ hooks_frame _ a
        · rfl
      simp only [fixed, Prod.mk.injEq] at r
      exact r.2.2.2.2.2.2.2
    | write a v => exact (cpu_write_wrote Hdma.hooks hooks_frame (at_access g) a v out).ticks
  generalize Clock.access (at_access g) (Cpu.pins g.cpu) pre out = w at acc
  have z : fixed (Clock.complete_cpu
      (if w.1.config.model == .Dmg then Clock.oam_bug w.1 (Cpu.pins g.cpu) else w.1) w.2.1) =
      fixed w.1 :=
    (Quiet.complete_cpu _ _).trans (Quiet.ite (Quiet.oam_bug _ _) rfl)
  simp only [fixed, Prod.mk.injEq] at z
  rw [z.2.2.2.2.2.2.2, acc, xk]
  simp

theorem dmg_wake_hdma (x : Gb P A) : (Clock.dmg_early_wake x).hdma = x.hdma := by
  unfold Clock.dmg_early_wake
  split
  · rfl
  · dsimp only
    repeat' split
    all_goals rfl

theorem ran_m_cycle_hdma_start (d : Gb P A) (nc : d.hdma.copying = false) :
    Ran 4 d (Clock.m_cycle_hdma d) := by
  unfold Clock.m_cycle_hdma
  rw [nc, if_neg Bool.false_ne_true]
  dsimp only
  have q1 := (Quiet.dma_begin (Clock.count_fetch d)).trans (Quiet.count_fetch d)
  generalize Dma.begin (Clock.count_fetch d) = x at q1
  have f := (Quiet.service_fetch x).trans q1
  generalize Clock.service_fetch x = r at f
  obtain ⟨y, data⟩ := r
  exact Ran.quiet_left ((Quiet.start y data).trans f) (ran_window _)

/-- **The exact length of one `clock::m_cycle`**: four T-cycles' ticks (8 at normal speed, 4 at
double speed; the speed is the one after the M-cycle, at which the ticks ran), except the
zero-length HDMA resume inside a speed switch's pause, which takes none. -/
theorem m_cycle_ticks (gb : Gb P A) (out : Output) :
    Ran (if zero_length (Clock.prologue gb) then 0 else 4) gb (Clock.m_cycle gb out).1 := by
  have pq := Quiet.prologue gb
  have finish : ∀ (t : Nat) (y : Gb P A), Ran t gb y → Ran t gb (Clock.m_cycle_tail y) :=
    fun t y r => r.quiet_right rfl rfl
  unfold Clock.m_cycle Clock.m_cycle_body
  dsimp only
  generalize Clock.prologue gb = g at pq
  rcases Bool.eq_false_or_eq_true g.hdma.copying with c | c
  · rw [c]
    simp only [if_true, Bool.false_eq_true, if_false]
    refine finish _ _ (Ran.quiet_left pq ?_)
    unfold Clock.m_cycle_hdma
    rw [if_pos c]
    exact ran_hdma_cycle g c
  · rw [c]
    have z : zero_length g = false := by
      unfold zero_length
      rw [c]; rfl
    rw [z, if_neg Bool.false_ne_true]
    simp only [Bool.false_eq_true, if_false]
    by_cases s : g.stall > 0
    · simp only [s, if_true]
      have b := Quiet.dma_begin g
      generalize Dma.begin g = x at b
      exact finish _ _ (ran_run_t 4 gb _
        (show fixed { x with stall := x.stall - 1 } = fixed gb from
          Eq.trans rfl (b.trans pq)))
    · simp only [s, if_false]
      have w := (Quiet.dmg_early_wake g).trans pq
      have wc : (Clock.dmg_early_wake g).hdma.copying = false := by rw [dmg_wake_hdma]; exact c
      generalize Clock.dmg_early_wake g = d at w wc
      rcases Bool.eq_false_or_eq_true (Clock.serves d) with sv | sv
      · rw [sv]
        simp only [if_true, Bool.false_eq_true, if_false]
        exact finish _ _ (Ran.quiet_left w (ran_m_cycle_hdma_start d wc))
      · rw [sv]
        simp only [if_true, Bool.false_eq_true, if_false]
        have k := cpu_access_count d out
        generalize Clock.cpu_access d out = r at k
        obtain ⟨x, o⟩ := r
        dsimp only at k ⊢
        refine finish _ _ ?_
        unfold Ran
        rw [speed_of_ticked (Clock.ticked_run_t Clock.M_T x)]
        have rr := ((Count.quiet w).trans k).trans (count_run_t Clock.M_T x)
        rw [Nat.zero_add] at rr
        exact rr

end Ratboy.Gb
