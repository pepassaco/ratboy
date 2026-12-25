/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.Reach
/-! The two clocks. `counters.ticks` grows by at most 8 in a `Machine.cycle`, whatever the chips
are. Under `CcLaws` (only a dot moves the PPU's clock, by one or two) the PPU's clock moves by at
most twice as much, so `cc ≤ 2·ticks + 300000` holds on every reachable console. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Machine.Link

/-- What the machine needs of the PPU's clock: a dot moves it by at most 2, nothing else does. -/
structure CcLaws (P : Type) [MachinePpu P] : Prop where
  dot : ∀ p : P, ∃ d : Nat, d ≤ 2 ∧ DmaPpu.cc (DmaPpu.dot p) = DmaPpu.cc p + d.toUInt64
  set_halted : ∀ (p : P) b, DmaPpu.cc (DmaPpu.set_halted p b) = DmaPpu.cc p
  set_stopped : ∀ (p : P) b, DmaPpu.cc (DmaPpu.set_stopped p b) = DmaPpu.cc p
  set_hdma_in_progress : ∀ (p : P) b, DmaPpu.cc (DmaPpu.set_hdma_in_progress p b) = DmaPpu.cc p
  irq_lines : ∀ p : P, DmaPpu.cc (DmaPpu.irq_lines p).1 = DmaPpu.cc p
  take_hdma : ∀ p : P, DmaPpu.cc (DmaPpu.take_hdma_request p).1 = DmaPpu.cc p
  dma_write : ∀ (p : P) i v, DmaPpu.cc (DmaPpu.dma_write p i v) = DmaPpu.cc p
  set_oam : ∀ (p : P) b, DmaPpu.cc (PpuPort.set_oam p b) = DmaPpu.cc p
  set_vram : ∀ (p : P) b, DmaPpu.cc (PpuPort.set_vram p b) = DmaPpu.cc p
  load_extra_oam : ∀ (p : P) b, DmaPpu.cc (PpuPort.load_extra_oam p b) = DmaPpu.cc p
  load_palettes : ∀ (p : P) a b, DmaPpu.cc (PpuPort.load_palettes p a b) = DmaPpu.cc p
  set_compat : ∀ (p : P) b, DmaPpu.cc (PpuPort.set_compat p b) = DmaPpu.cc p
  read : ∀ (p : P) a, DmaPpu.cc (PpuPort.read p a).1 = DmaPpu.cc p
  write : ∀ (p : P) a v, DmaPpu.cc (PpuPort.write p a v) = DmaPpu.cc p
  oam_read_blocked : ∀ p : P, DmaPpu.cc (PpuPort.oam_read_blocked p).1 = DmaPpu.cc p
  oam_write_blocked : ∀ p : P, DmaPpu.cc (PpuPort.oam_write_blocked p).1 = DmaPpu.cc p
  sync_ahead : ∀ (p : P) n, DmaPpu.cc (PpuPort.sync_ahead p n) = DmaPpu.cc p
  hdma_period : ∀ p : P, DmaPpu.cc (DmaPpu.hdma_period p).1 = DmaPpu.cc p
  enable_hdma : ∀ p : P, DmaPpu.cc (DmaPpu.enable_hdma p) = DmaPpu.cc p
  disable_hdma : ∀ p : P, DmaPpu.cc (DmaPpu.disable_hdma p) = DmaPpu.cc p
  set_oam_dma : ∀ (p : P) b, DmaPpu.cc (DmaPpu.set_oam_dma p b) = DmaPpu.cc p
  set_double_speed : ∀ (p : P) b, DmaPpu.cc (DmaPpu.set_double_speed p b) = DmaPpu.cc p
  oam_bug : ∀ (p : P) a k, DmaPpu.cc (DmaPpu.oam_bug p a k) = DmaPpu.cc p
  paint : ∀ (p : P) c, DmaPpu.cc (DmaPpu.paint p c) = DmaPpu.cc p

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- No time passes from `g` to `g'`. -/
def Z (g g' : Gb P A) : Prop :=
  g'.counters.ticks = g.counters.ticks ∧ (CcLaws P → DmaPpu.cc g'.ppu = DmaPpu.cc g.ppu)

/-- `n` ticks pass from `g` to `g'`. -/
def Adv (n : Nat) (g g' : Gb P A) : Prop :=
  g'.counters.ticks = g.counters.ticks + n.toUInt64 ∧
    (CcLaws P → ∃ d : Nat, d ≤ 2 * n ∧ DmaPpu.cc g'.ppu = DmaPpu.cc g.ppu + d.toUInt64)

theorem Z.refl (g : Gb P A) : Z g g := ⟨rfl, fun _ => rfl⟩
theorem Z.trans {a b c : Gb P A} (x : Z a b) (y : Z b c) : Z a c :=
  ⟨y.1.trans x.1, fun L => (y.2 L).trans (x.2 L)⟩

/-- A change of the PPU alone, by an operation that leaves the clock. -/
theorem z_ppu (g : Gb P A) (p : P) (h : CcLaws P → DmaPpu.cc p = DmaPpu.cc g.ppu) :
    Z g { g with ppu := p } := ⟨rfl, h⟩

theorem Z.adv {g g' : Gb P A} (x : Z g g') : Adv 0 g g' :=
  ⟨by rw [x.1]; simp, fun L => ⟨0, Nat.le_refl _, by rw [x.2 L]; simp⟩⟩

theorem Adv.trans {m n : Nat} {a b c : Gb P A} (x : Adv m a b) (y : Adv n b c) : Adv (m + n) a c := by
  have add : ∀ i j : Nat, (i + j).toUInt64 = i.toUInt64 + j.toUInt64 := fun i j =>
    UInt64.ofNat_add i j
  refine ⟨by rw [y.1, x.1, add, UInt64.add_assoc], fun L => ?_⟩
  obtain ⟨d, hd, e⟩ := x.2 L
  obtain ⟨d', hd', e'⟩ := y.2 L
  exact ⟨d + d', by omega, by rw [e', e, add, UInt64.add_assoc]⟩

/-- Every branch leaves the ticks and the PPU alone. -/
macro "still" : tactic =>
  `(tactic| (all_goals ((repeat' split) <;> exact ⟨rfl, fun _ => rfl⟩)))

theorem z_take (g : Gb P A) : Z g (Clock.take_ppu_irqs g) := by
  have s : (Clock.take_ppu_irqs g).counters = g.counters ∧
      (Clock.take_ppu_irqs g).ppu = (DmaPpu.irq_lines g.ppu).1 := by
    unfold Clock.take_ppu_irqs
    dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl⟩
  exact ⟨congrArg Counters.ticks s.1, fun L => by rw [s.2, L.irq_lines]⟩

theorem z_blit (g : Gb P A) : Z g (Clock.count_frame g) := by
  have b : Z g (Clock.blit g) := by
    have p : Z g (Clock.paint_blank g) := by
      unfold Clock.paint_blank
      dsimp only
      split
      · exact z_ppu g _ (fun L => L.paint _ _)
      · exact Z.refl _
    unfold Clock.blit
    dsimp only
    refine Z.trans (b := if DmaPpu.lcd_on g.ppu || g.blank_lcd then Clock.paint_blank g else g) ?_
      ⟨rfl, fun _ => rfl⟩
    split
    · exact p
    · exact Z.refl _
  unfold Clock.count_frame
  dsimp only
  split <;> exact b.trans ⟨rfl, fun _ => rfl⟩

/-- A dot: no tick is counted here, and the PPU's clock moves by at most 2. -/
theorem dot_adv (g : Gb P A) : (Clock.dot g).counters.ticks = g.counters.ticks ∧
    (CcLaws P → ∃ d : Nat, d ≤ 2 ∧ DmaPpu.cc (Clock.dot g).ppu = DmaPpu.cc g.ppu + d.toUInt64) := by
  have rest : Z { g with ppu := DmaPpu.dot g.ppu } (Clock.dot g) := by
    unfold Clock.dot
    dsimp only
    have t := z_take ({ g with ppu := DmaPpu.dot g.ppu } : Gb P A)
    generalize Clock.take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu } = k at t ⊢
    have u : Z { g with ppu := DmaPpu.dot g.ppu }
        (if DmaPpu.vblank_started k.ppu then Clock.count_frame k else k) := by
      split
      · exact t.trans (z_blit k)
      · exact t
    generalize (if DmaPpu.vblank_started k.ppu then Clock.count_frame k else k) = m at u ⊢
    split
    · exact u
    · exact u.trans ⟨rfl, fun _ => rfl⟩
  refine ⟨rest.1, fun L => ?_⟩
  obtain ⟨d, hd, e⟩ := L.dot g.ppu
  exact ⟨d, hd, (rest.2 L).trans e⟩

theorem tick_adv (g : Gb P A) : Adv 1 g (Clock.tick g) := by
  let x : Gb P A := { g with tick_phase := g.tick_phase + 1,
                             counters := { g.counters with ticks := g.counters.ticks + 1 } }
  let y := if x.tick_phase &&& 1 == 0 then Clock.dot x else x
  have e : Clock.tick g = (if y.tick_phase == 0 then { y with cart := y.cart.tick } else y) := rfl
  have b : y.counters.ticks = g.counters.ticks + 1 ∧
      (CcLaws P → ∃ d : Nat, d ≤ 2 ∧ DmaPpu.cc y.ppu = DmaPpu.cc g.ppu + d.toUInt64) := by
    show (if x.tick_phase &&& 1 == 0 then Clock.dot x else x).counters.ticks = _ ∧
      (CcLaws P → ∃ d : Nat, d ≤ 2 ∧
        DmaPpu.cc (if x.tick_phase &&& 1 == 0 then Clock.dot x else x).ppu = _)
    split
    · exact ⟨(dot_adv x).1, (dot_adv x).2⟩
    · exact ⟨rfl, fun _ => ⟨0, Nat.zero_le _, by simp [x]⟩⟩
  have c : (Clock.tick g).counters = y.counters ∧ (Clock.tick g).ppu = y.ppu := by
    rw [e]; split <;> exact ⟨rfl, rfl⟩
  refine ⟨?_, fun L => ?_⟩
  · rw [c.1, b.1]; rfl
  · rw [c.2]; exact b.2 L

theorem ticks_adv (n : Nat) (g : Gb P A) : Adv n g (Clock.ticks_n n g) := by
  induction n generalizing g with
  | zero => exact (Z.refl g).adv
  | succ n ih =>
    have k := (tick_adv g).trans (ih (Clock.tick g))
    rw [Nat.add_comm] at k
    exact k

theorem z_counter (g : Gb P A) : Z g (Clock.counter_t g) := by
  unfold Clock.counter_t Clock.apply_edges; dsimp only; still

theorem t_adv (g : Gb P A) : ∃ n, n ≤ 2 ∧ Adv n g (Clock.t_cycle g) := by
  refine ⟨Clock.ticks_per_t (Clock.counter_t g), ?_, ?_⟩
  · unfold Clock.ticks_per_t; split <;> omega
  · have k := (z_counter g).adv.trans (ticks_adv (Clock.ticks_per_t (Clock.counter_t g))
      (Clock.counter_t g))
    rw [Nat.zero_add] at k
    exact k

theorem run_adv (n : Nat) (g : Gb P A) : ∃ t, t ≤ 2 * n ∧ Adv t g (Clock.run_t n g) := by
  induction n generalizing g with
  | zero => exact ⟨0, Nat.le_refl _, (Z.refl g).adv⟩
  | succ n ih =>
    obtain ⟨a, ha, x⟩ := t_adv g
    obtain ⟨b, hb, y⟩ := ih (Clock.t_cycle g)
    exact ⟨a + b, by omega, x.trans y⟩

/-! ## Everything that takes no time -/

theorem z_read_plain (g : Gb P A) (a : UInt16) : Z g (read_plain g a).1 := by
  unfold read_plain
  dsimp only
  split
  · exact Z.refl _
  split
  · exact z_ppu g _ (fun L => L.read _ _)
  split
  · split <;> exact z_ppu g _ (fun L => L.oam_read_blocked _)
  · exact Z.refl _

theorem z_cpu_read (g : Gb P A) (a : UInt16) : Z g (cpu_read (Gb.Hdma.hooks) g a).1 := by
  have c : Z g (Dma.conflict_read g a).1 := by
    unfold Dma.conflict_read Dma.set_oam_at
    dsimp only
    split
    · exact Z.refl _
    split
    · exact z_ppu g _ (fun L => L.set_oam _ _)
    · exact Z.refl _
  have u : cpu_read (Gb.Hdma.hooks) g a =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, 0xFF)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        Dma.conflict_read g a else read_plain g a) := rfl
  rw [u]
  split
  · exact Z.refl _
  split
  · exact c
  · exact z_read_plain g a

theorem z_poll (g : Gb P A) : Z g (Gb.Hdma.poll g) := by
  have t : Z g { g with ppu := (DmaPpu.take_hdma_request g.ppu).1 } :=
    z_ppu g _ (fun L => L.take_hdma _)
  unfold Gb.Hdma.poll Gb.Hdma.take_request
  dsimp only
  split
  · exact t.trans ⟨rfl, fun _ => rfl⟩
  · exact t

theorem z_period (g : Gb P A) : Z g (Gb.Hdma.hdma_period g).1 := by
  unfold Gb.Hdma.hdma_period
  exact z_ppu g _ (fun L => L.hdma_period _)

theorem z_enabled (g : Gb P A) : Z g (Gb.Hdma.enabled_in_period g).1 := by
  unfold Gb.Hdma.enabled_in_period
  split
  · exact z_period g
  · exact Z.refl _

theorem z_halt_exit (g : Gb P A) : Z g (Gb.Hdma.halt_exit g) := by
  unfold Gb.Hdma.halt_exit
  dsimp only
  have k : ∀ c : Bool, Z g (if c then (Gb.Hdma.hdma_period g).1 else g) := fun c => by
    split
    · exact z_period g
    · exact Z.refl _
  generalize (DmaPpu.hdma_enabled g.ppu && g.hdma.halt_state == 0) = ask
  have k := k ask
  generalize (if ask then (Gb.Hdma.hdma_period g).1 else g) = h at k ⊢
  split <;> exact k.trans ⟨rfl, fun _ => rfl⟩

theorem z_track (g : Gb P A) : Z g (Gb.Hdma.track_halt g) := by
  have p := z_poll g
  unfold Gb.Hdma.track_halt
  dsimp only
  generalize Gb.Hdma.poll g = q at p ⊢
  split
  · exact p.trans ⟨rfl, fun _ => rfl⟩
  split
  · exact p.trans ((z_halt_exit q).trans ⟨rfl, fun _ => rfl⟩)
  · exact p.trans ⟨rfl, fun _ => rfl⟩

theorem z_check (g : Gb P A) : Z g (Gb.Hdma.halt_check g) := by
  unfold Gb.Hdma.halt_check
  split
  · exact ⟨rfl, fun _ => rfl⟩
  · dsimp only
    have p := z_enabled g
    generalize Gb.Hdma.enabled_in_period g = q at p ⊢
    exact p.trans ⟨rfl, fun _ => rfl⟩

theorem z_hdma_write (g : Gb P A) (a : UInt16) (v : UInt8) : Z g (Gb.Hdma.write g a v) := by
  have w5 : ∀ h : Gb P A, Z h (Gb.Hdma.write5 h v) := fun h => by
    unfold Gb.Hdma.write5
    dsimp only
    split
    · unfold Gb.Hdma.write5_stop
      split
      · dsimp only
        split
        · exact ⟨rfl, fun L => L.disable_hdma _⟩
        · exact ⟨rfl, fun _ => rfl⟩
      · exact ⟨rfl, fun _ => rfl⟩
    · unfold Gb.Hdma.write5_new
      split
      · split
        · refine Z.trans ?_ (z_poll _)
          exact ⟨rfl, fun L => L.enable_hdma _⟩
        · exact ⟨rfl, fun _ => rfl⟩
      · exact ⟨rfl, fun _ => rfl⟩
  unfold Gb.Hdma.write
  repeat' split
  all_goals first
    | exact ⟨rfl, fun _ => rfl⟩
    | exact w5 g

theorem z_lcd_on (g : Gb P A) : Z g (Gb.Hdma.lcd_turned_on g) := by
  unfold Gb.Hdma.lcd_turned_on
  dsimp only
  split
  · refine Z.trans ?_ (z_poll _)
    exact ⟨rfl, fun L => L.enable_hdma _⟩
  · exact Z.refl _

theorem z_finish (g : Gb P A) : Z g (Gb.Hdma.finish g) := by
  have s : ∀ h : Gb P A, Z h (Gb.Hdma.switch_off h) := fun h => by
    unfold Gb.Hdma.switch_off
    split
    · dsimp only
      split
      · exact ⟨rfl, fun L => L.disable_hdma _⟩
      · exact ⟨rfl, fun _ => rfl⟩
    · exact Z.refl _
  unfold Gb.Hdma.finish Gb.Hdma.take_request
  dsimp only
  refine Z.trans ?_ (s _)
  exact ⟨rfl, fun L => (L.set_hdma_in_progress _ _).trans (L.take_hdma _)⟩

theorem z_start (g : Gb P A) (op : UInt8) : Z g (Gb.Hdma.start g op) := by
  unfold Gb.Hdma.start
  exact ⟨rfl, fun L => L.set_hdma_in_progress _ _⟩

theorem z_write_if (g : Gb P A) (v : UInt8) : Z g (write_if (Gb.Hdma.hooks) g v) := by
  have s : ∀ (h : Gb P A) (x : UInt32), Z h (write_if_serial h x) := fun h x => by
    unfold write_if_serial; dsimp only; still
  have t : ∀ (h : Gb P A) (x : UInt32), Z h (write_if_timer h x) := fun h x => by
    unfold write_if_timer; dsimp only; still
  let a : UInt32 := if g.double_speed then 2 else 1
  let k := write_if_timer (write_if_serial g a) a
  have x : Z g k := (s g a).trans (t _ a)
  have y : Z g { k with ppu := PpuPort.sync_ahead k.ppu a.toUInt8 } :=
    x.trans (z_ppu k _ (fun L => L.sync_ahead _ _))
  show Z g { Clock.take_ppu_irqs { k with ppu := PpuPort.sync_ahead k.ppu a.toUInt8 } with
    ppu_irq_hold := 0, iflag := v &&& 0x1F }
  exact (y.trans (z_take _)).trans ⟨rfl, fun _ => rfl⟩

theorem z_joypad_write (g : Gb P A) (v : UInt8) : Z g (joypad_write g v) := ⟨rfl, fun _ => rfl⟩

theorem z_write_io (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    Z g (write_io (Gb.Hdma.hooks) g a v out).1 := by
  unfold write_io
  split
  · unfold write_io_low
    dsimp only
    split
    · exact z_joypad_write g v
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
    · exact z_write_if g v
  · unfold write_io_high
    dsimp only
    split
    · exact ⟨rfl, fun _ => rfl⟩
    all_goals (repeat' split)
    all_goals first
      | exact ⟨rfl, fun _ => rfl⟩
      | exact z_hdma_write g _ v
      | (unfold write_ff50; (repeat' split) <;>
          first
            | exact ⟨rfl, fun _ => rfl⟩
            | exact ⟨rfl, fun L => L.set_compat _ _⟩)

theorem z_write_plain (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    Z g (write_plain (Gb.Hdma.hooks) g a v out).1 := by
  have u : Z g (write_unusable g a v) := by
    unfold write_unusable
    dsimp only
    split
    · have b : Z g { g with ppu := (PpuPort.oam_write_blocked g.ppu).1 } :=
        z_ppu g _ (fun L => L.oam_write_blocked _)
      split
      · exact b
      · exact b.trans ⟨rfl, fun _ => rfl⟩
    · exact Z.refl _
  have w : Z g { g with ppu := PpuPort.write g.ppu a v } := z_ppu g _ (fun L => L.write _ _ _)
  unfold write_plain
  dsimp only
  by_cases c1 : a < 0x8000
  · rw [if_pos c1]; exact ⟨rfl, fun _ => rfl⟩
  rw [if_neg c1]
  by_cases c2 : a < 0xA000
  · rw [if_pos c2]; exact w
  rw [if_neg c2]
  by_cases c3 : a < 0xC000
  · rw [if_pos c3]; exact ⟨rfl, fun _ => rfl⟩
  rw [if_neg c3]
  by_cases c4 : a < 0xFE00
  · rw [if_pos c4]; exact ⟨rfl, fun _ => rfl⟩
  rw [if_neg c4]
  by_cases c5 : a < 0xFEA0
  · rw [if_pos c5]; exact w
  rw [if_neg c5]
  by_cases c6 : a < 0xFF00
  · rw [if_pos c6]; exact u
  rw [if_neg c6]
  split
  · exact ⟨rfl, fun _ => rfl⟩
  split
  · exact ⟨rfl, fun _ => rfl⟩
  split
  · exact ⟨rfl, fun _ => rfl⟩
  split
  · show Z g (if a == 0xFF40 then Gb.Hdma.lcd_turned_on { g with ppu := PpuPort.write g.ppu a v }
        else { g with ppu := PpuPort.write g.ppu a v })
    split
    · exact w.trans (z_lcd_on _)
    · exact w
  · exact z_write_io g a v out

theorem z_cpu_write (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    Z g (cpu_write (Gb.Hdma.hooks) g a v out).1 := by
  have c : Z g (Dma.conflict_write g a v) := by
    unfold Dma.conflict_write Dma.set_oam_at
    dsimp only
    repeat' split
    all_goals first
      | exact ⟨rfl, fun L => L.set_oam _ _⟩
      | exact ⟨rfl, fun _ => rfl⟩
  have u : cpu_write (Gb.Hdma.hooks) g a v out =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, out)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        (Dma.conflict_write g a v, out) else write_plain (Gb.Hdma.hooks) g a v out) := rfl
  rw [u]
  split
  · exact Z.refl _
  split
  · exact c
  · exact z_write_plain g a v out

theorem z_finish_dma (g : Gb P A) : Z g (Dma.finish_dma g) := by
  unfold Dma.finish_dma
  dsimp only
  split <;> exact ⟨rfl, fun L => L.set_oam_dma _ _⟩

theorem z_advance (g : Gb P A) : Z g (Dma.advance g) := by
  unfold Dma.advance
  dsimp only
  split
  · exact ⟨rfl, fun L => L.set_oam_dma _ _⟩
  · exact ⟨rfl, fun _ => rfl⟩

theorem z_step (g : Gb P A) : Z g (Dma.step g) := by
  unfold Dma.step
  dsimp only
  refine Z.trans (z_advance g) ?_
  generalize Dma.advance g = h
  split
  · exact ⟨rfl, fun L => L.dma_write _ _ _⟩
  split
  · exact z_finish_dma h
  · exact Z.refl _

theorem z_begin (g : Gb P A) : Z g (Dma.«begin» g) := by
  have k : Z g { g with dma := { g.dma with halted_before := held g } } := ⟨rfl, fun _ => rfl⟩
  unfold Dma.«begin»
  dsimp only
  split
  · exact k
  · exact k.trans (z_step _)

theorem z_during (g : Gb P A) (src : UInt16) (v : UInt8) : Z g (Dma.step_during_hdma g src v) := by
  have w : ∀ h : Gb P A, Z h (Dma.hdma_oam_write h src v) := fun h => by
    unfold Dma.hdma_oam_write
    dsimp only
    split
    · exact ⟨rfl, fun L => L.set_oam _ _⟩
    · exact ⟨rfl, fun _ => rfl⟩
  unfold Dma.step_during_hdma
  dsimp only
  split
  · exact Z.refl _
  refine Z.trans (z_advance g) ?_
  generalize Dma.advance g = h
  split
  · exact w h
  split
  · exact z_finish_dma h
  · exact Z.refl _

theorem z_copy_byte (g : Gb P A) (b : Bool) : Z g (Gb.Hdma.copy_byte g b) := by
  let g1 : Gb P A := { g with hdma := { g.hdma with src := g.hdma.src + 1 } }
  let g2 := if b then Dma.step_during_hdma g1 g.hdma.src (Gb.Hdma.read_source g g.hdma.src) else g1
  have k : Z g g2 := by
    have k1 : Z g g1 := ⟨rfl, fun _ => rfl⟩
    show Z g (if b then _ else g1)
    split
    · exact k1.trans (z_during _ _ _)
    · exact k1
  have e : (Gb.Hdma.copy_byte g b).counters = g2.counters ∧
      (Gb.Hdma.copy_byte g b).ppu = PpuPort.write g2.ppu (0x8000 ||| (g2.hdma.dst &&& 0x1FFF))
        (Gb.Hdma.read_source g g.hdma.src) := ⟨rfl, rfl⟩
  exact ⟨(congrArg Counters.ticks e.1).trans k.1, fun L => by rw [e.2, L.write]; exact k.2 L⟩

/-! ## Speed, the CPU's completion, the M-cycle -/

theorem z_reset_counter (g : Gb P A) (s : Bool) : Z g (Gb.Speed.reset_counter g s) := by
  unfold Gb.Speed.reset_counter; dsimp only; still

theorem z_keep_prefetch (g : Gb P A) : Z g (Gb.Hdma.keep_prefetch g) := by
  unfold Gb.Hdma.keep_prefetch
  dsimp only
  refine Z.trans (b := { g with cpu := { g.cpu with pc := g.cpu.pc - 1 } }) ⟨rfl, fun _ => rfl⟩ ?_
  exact (z_read_plain _ _).trans ⟨rfl, fun _ => rfl⟩

theorem z_speed_switch (g : Gb P A) : Z g (Gb.Hdma.speed_switch g) := by
  have p : Z g (Gb.Hdma.enabled_in_period (Gb.Hdma.poll g)).1 := (z_poll g).trans (z_enabled _)
  have mid : ∀ (k : Gb P A) (b : Bool), Z g k →
      Z g (if b then Gb.Hdma.keep_prefetch k else k) := fun k b h => by
    split
    · exact h.trans (z_keep_prefetch k)
    · exact h
  have fin : ∀ (k : Gb P A) (c : Bool) (x : Ratboy.Gb.Hdma), Z g k →
      Z g (if c then { k with hdma := x } else k) := fun k c x h => by
    split
    · exact h.trans ⟨rfl, fun _ => rfl⟩
    · exact h
  unfold Gb.Hdma.speed_switch
  exact fin _ _ _ (mid _ _ (p.trans ⟨rfl, fun _ => rfl⟩))

theorem z_after_clock (g : Gb P A) : Z g (Gb.Speed.after_clock g) := by
  have sw : ∀ h : Gb P A, Z h (Gb.Speed.switch_counter h) := fun h => by
    unfold Gb.Speed.switch_counter
    split
    · exact ⟨rfl, fun _ => rfl⟩
    · exact z_reset_counter h true
  unfold Gb.Speed.after_clock
  split
  · unfold Gb.Speed.after_running
    split
    · dsimp only
      split
      · refine Z.trans (b := { g with switch_pause := g.switch_pause - 1, counter_reset_due := false })
          ⟨rfl, fun _ => rfl⟩ ?_
        exact z_reset_counter _ true
      · exact ⟨rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun _ => rfl⟩
  split
  · unfold Gb.Speed.after_paused
    dsimp only
    split <;> exact ⟨rfl, fun _ => rfl⟩
  split
  · exact Z.refl _
  split
  · unfold Gb.Speed.switch_speed
    dsimp only
    refine (sw g).trans ((z_speed_switch _).trans ?_)
    exact ⟨rfl, fun L => L.set_double_speed _ _⟩
  · unfold Gb.Speed.enter_stop_mode
    exact (z_reset_counter g false).trans ⟨rfl, fun L => L.set_stopped _ _⟩

theorem z_ack_irq (g : Gb P A) (m : UInt8) : Z g (Clock.ack_irq g m) := by
  have s : ∀ (h : Gb P A) (c : UInt32), Z h (Clock.ack_serial h c) := fun h c => by
    unfold Clock.ack_serial; dsimp only; still
  have t : ∀ (h : Gb P A) (c : UInt32), Z h (Clock.ack_timer h c) := fun h c => by
    unfold Clock.ack_timer; dsimp only; still
  have e : ∀ k : Gb P A, Z k (if k.ppu_irq_hold != 0
      then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 } else k) := fun k => by
    split <;> exact ⟨rfl, fun _ => rfl⟩
  have u : ∀ (h k : Gb P A), Z h k →
      Z h (Clock.take_ppu_irqs { k with ppu := PpuPort.sync_ahead k.ppu 2 }) := fun h k x =>
    x.trans ((z_ppu k _ (fun L => L.sync_ahead _ _)).trans (z_take _))
  have v : ∀ h k : Gb P A, Z h k → Z h
      { (if k.ppu_irq_hold != 0 then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 }
          else k) with
        iflag := (if k.ppu_irq_hold != 0
          then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 } else k).iflag &&& ~~~m } :=
    fun h k x => (x.trans (e k)).trans ⟨rfl, fun _ => rfl⟩
  unfold Clock.ack_irq
  exact v _ _ (u _ _ ((s _ _).trans (t _ _)))

theorem z_complete (g : Gb P A) (data : UInt8) : Z g (Clock.complete_cpu g data) := by
  have irq : Z g (Clock.cpu_irq g).1 := by
    unfold Clock.cpu_irq
    dsimp only
    split
    · exact Z.trans (b := { g with hdma := { g.hdma with no_irq := false } }) ⟨rfl, fun _ => rfl⟩
        (z_check _)
    · exact ⟨rfl, fun _ => rfl⟩
  have c : Z g (Clock.clock_cpu g data) := by
    unfold Clock.clock_cpu
    dsimp only
    generalize Clock.cpu_irq g = q at irq ⊢
    obtain ⟨h, l⟩ := q
    dsimp only at irq ⊢
    unfold Clock.halt_prefetched
    split <;> exact irq.trans ⟨rfl, fun _ => rfl⟩
  have a : Z g (Clock.acknowledge (Clock.clock_cpu g data)) := by
    unfold Clock.acknowledge Cpu.ack
    dsimp only
    generalize Clock.clock_cpu g data = h at c ⊢
    have base : Z g { h with cpu := { h.cpu with irq_ack := none } } := c.trans ⟨rfl, fun _ => rfl⟩
    split
    · exact base.trans (z_ack_irq _ _)
    · exact base
  exact a.trans (z_after_clock _)

theorem z_count_fetch (g : Gb P A) : Z g (Clock.count_fetch g) := by
  unfold Clock.count_fetch; still

theorem z_oam_bug (g : Gb P A) (x : Cpu.Access) : Z g (Clock.oam_bug g x) := by
  have b : ∀ (h : Gb P A) (a : UInt16) (k : UInt8), Z h { h with ppu := DmaPpu.oam_bug h.ppu a k } :=
    fun h a k => z_ppu h _ (fun L => L.oam_bug _ _ _)
  unfold Clock.oam_bug Clock.oam_bug_access
  dsimp only
  repeat' split
  all_goals first
    | exact Z.refl _
    | exact b _ _ _
    | exact (b _ _ _).trans (b _ _ _)

theorem z_cpu_access (g : Gb P A) (out : Gb.Output) : Z g (Clock.cpu_access g out).1 := by
  let h := Dma.«begin» (Clock.count_fetch g)
  let pre := h.hdma.prefetched && Cpu.at_fetch h.cpu
  let h2 := if pre then Clock.take_prefetch h else h
  have a : Z g h2 := by
    have x : Z g h := (z_count_fetch g).trans (z_begin _)
    show Z g (if pre then Clock.take_prefetch h else h)
    split
    · exact x.trans ⟨rfl, fun _ => rfl⟩
    · exact x
  have y : Z h2 (Clock.access h2 (Cpu.pins g.cpu) pre out).1 := by
    unfold Clock.access
    cases Cpu.pins g.cpu with
    | read x =>
      dsimp only
      split
      · exact Z.refl _
      · exact z_cpu_read _ _
    | write x v => exact z_cpu_write _ _ _ _
    | idle => exact Z.refl _
  have o : ∀ k : Gb P A, Z k (if k.config.model == .Dmg then Clock.oam_bug k (Cpu.pins g.cpu) else k) := by
    intro k
    split
    · exact z_oam_bug _ _
    · exact Z.refl _
  exact a.trans (y.trans ((o _).trans (z_complete _ _)))

theorem z_early (g : Gb P A) : Z g (Clock.dmg_early_wake g) := by
  unfold Clock.dmg_early_wake; dsimp only; still

theorem z_stop_wake (g : Gb P A) : Z g (Gb.Speed.stop_wake g) := by
  unfold Gb.Speed.stop_wake
  split
  · exact ⟨rfl, fun L => L.set_stopped _ _⟩
  · exact Z.refl _

theorem prologue_z (g : Gb P A) : (Clock.prologue g).counters.ticks = g.counters.ticks ∧
    (CcLaws P → DmaPpu.cc (Clock.prologue g).ppu = DmaPpu.cc g.ppu) := by
  have z : Z { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }
      (Clock.prologue g) := by
    unfold Clock.prologue
    dsimp only
    refine Z.trans ?_ (z_track _)
    refine Z.trans ?_ (z_stop_wake _)
    exact ⟨rfl, fun _ => rfl⟩
  exact z

theorem z_body (g : Gb P A) (out : Gb.Output) : Z g (Clock.m_cycle_body g out).1 := by
  have p : Z g (Clock.prologue g) := prologue_z g
  rw [body_unfold]
  generalize Clock.prologue g = h at p ⊢
  split
  · exact p
  split
  · exact p.trans ((z_begin h).trans ⟨rfl, fun _ => rfl⟩)
  have w : Z g (Clock.dmg_early_wake h) := p.trans (z_early h)
  generalize Clock.dmg_early_wake h = k at w ⊢
  split
  · exact w
  have c := z_cpu_access k out
  generalize Clock.cpu_access k out = q at c ⊢
  exact w.trans c

theorem z_shorten (g : Gb P A) : Z g (Clock.shorten_pause g) := by
  unfold Clock.shorten_pause; still

theorem z_bytes_done (g : Gb P A) : Z g (Clock.bytes_done g) := by
  have s := z_shorten g
  unfold Clock.bytes_done
  dsimp only
  split
  · exact s.trans ((z_finish _).trans ⟨rfl, fun _ => rfl⟩)
  · exact s.trans ⟨rfl, fun _ => rfl⟩

private theorem upto {n : Nat} {a b c : Gb P A} (x : Adv n a b) (y : Z b c) : Adv n a c := by
  have k := x.trans y.adv
  rwa [Nat.add_zero] at k

private theorem after {n : Nat} {a b c : Gb P A} (x : Z a b) (y : Adv n b c) : Adv n a c := by
  have k := x.adv.trans y
  rwa [Nat.zero_add] at k

theorem window_adv (g : Gb P A) : ∃ t, t ≤ 8 ∧ Adv t g (Clock.window g) := by
  have c : ∀ (h : Gb P A) (b : Bool), Z h (Gb.Hdma.copy_if h b) := fun h b => by
    unfold Gb.Hdma.copy_if
    split
    · exact z_copy_byte h b
    · exact Z.refl _
  have w : ∃ t, t ≤ 8 ∧ Adv t g (Gb.Hdma.copy_window g) := by
    unfold Gb.Hdma.copy_window
    split
    · obtain ⟨t, ht, x⟩ := run_adv Clock.M_T g
      exact ⟨t, ht, upto x (c _ _)⟩
    · dsimp only
      obtain ⟨t, ht, x⟩ := run_adv (Clock.M_T / 2) g
      have x' := upto x (c (Clock.run_t (Clock.M_T / 2) g) false)
      obtain ⟨u, hu, y⟩ := run_adv (Clock.M_T - Clock.M_T / 2)
        (Gb.Hdma.copy_if (Clock.run_t (Clock.M_T / 2) g) false)
      have m : Clock.M_T = 4 := rfl
      exact ⟨t + u, by omega, x'.trans (upto y (c _ _))⟩
  obtain ⟨t, ht, x⟩ := w
  refine ⟨t, ht, ?_⟩
  have e : (Gb.Hdma.copy_cycle g).1 = Gb.Hdma.copy_window g := rfl
  unfold Clock.window
  generalize hq : Gb.Hdma.copy_cycle g = q
  obtain ⟨h, done⟩ := q
  have eh : h = Gb.Hdma.copy_window g := by rw [← e, hq]
  dsimp only
  rw [eh]
  split
  · exact upto x (z_bytes_done _)
  · exact x

theorem hdma_adv (g : Gb P A) : ∃ t, t ≤ 8 ∧ Adv t g (Clock.hdma_cycle g) := by
  unfold Clock.hdma_cycle
  split
  · unfold Clock.resume_cycle
    let h : Gb P A := { g with hdma := { g.hdma with resume := false, copying := false } }
    let h2 := if !h.hdma.no_irq then Dma.«begin» h else h
    have a : Z g h2 := by
      have s : Z g h := ⟨rfl, fun _ => rfl⟩
      show Z g (if !h.hdma.no_irq then Dma.«begin» h else h)
      split
      · exact s.trans (z_begin h)
      · exact s
    show ∃ t, t ≤ 8 ∧ Adv t g (if h2.cpu.phase == .stopped then h2
      else Clock.run_t Clock.M_T (Clock.complete_cpu h2 h2.hdma.fetched))
    split
    · exact ⟨0, Nat.zero_le _, a.adv⟩
    · obtain ⟨t, ht, x⟩ := run_adv Clock.M_T (Clock.complete_cpu h2 h2.hdma.fetched)
      exact ⟨t, ht, after (a.trans (z_complete _ _)) x⟩
  split
  · obtain ⟨t, ht, x⟩ := run_adv Clock.M_T g
    exact ⟨t, ht, upto x ((z_finish _).trans ⟨rfl, fun _ => rfl⟩)⟩
  · exact window_adv g

theorem m_hdma_adv (g : Gb P A) : ∃ t, t ≤ 8 ∧ Adv t g (Clock.m_cycle_hdma g) := by
  unfold Clock.m_cycle_hdma
  split
  · exact hdma_adv g
  · let h := Dma.«begin» (Clock.count_fetch g)
    have a : Z g h := (z_count_fetch g).trans (z_begin _)
    have s : Z h (Clock.service_fetch h).1 := by
      unfold Clock.service_fetch
      split
      · exact ⟨rfl, fun _ => rfl⟩
      split
      · exact z_cpu_read _ _
      · exact Z.refl _
    show ∃ t, t ≤ 8 ∧ Adv t g
      (Clock.window (Gb.Hdma.start (Clock.service_fetch h).1 (Clock.service_fetch h).2))
    generalize Clock.service_fetch h = q at s ⊢
    obtain ⟨k, d⟩ := q
    dsimp only at s ⊢
    obtain ⟨t, ht, x⟩ := window_adv (Gb.Hdma.start k d)
    exact ⟨t, ht, after (a.trans (s.trans (z_start k d))) x⟩

/-- One powered M-cycle: at most 8 ticks. -/
theorem m_cycle_adv (g : Gb P A) (out : Gb.Output) :
    ∃ t, t ≤ 8 ∧ Adv t g (Clock.m_cycle g out).1 := by
  have b := z_body g out
  have tail : ∀ k : Gb P A, Z k (Clock.m_cycle_tail k) := fun k =>
    ⟨rfl, fun L => L.set_halted _ _⟩
  unfold Clock.m_cycle
  generalize Clock.m_cycle_body g out = q at b ⊢
  obtain ⟨h, o, ran⟩ := q
  dsimp only at b ⊢
  cases ran
  · obtain ⟨t, ht, x⟩ := m_hdma_adv h
    exact ⟨t, ht, upto (after b x) (tail _)⟩
  · obtain ⟨t, ht, x⟩ := run_adv Clock.M_T h
    exact ⟨t, ht, upto (after b x) (tail _)⟩

/-! ## The whole cycle -/

theorem power_up_ticks (g : Gb P A) : (power_up g).counters.ticks = g.counters.ticks := by
  have k : ∀ (c : Counters), (fresh g.cart.power_cycle g.boot g.init g.config c : Gb P A).counters = c := by
    intro c
    have io : ∀ (h : Gb P A) (i : InitData), (apply_io h i).counters = h.counters :=
      fun h i => by unfold apply_io apply_io_ppu; rfl
    have pb : ∀ h : Gb P A, (post_boot h).counters = h.counters := by
      intro h
      have s : ∀ (x : Gb P A) (b : Bool) (c : BootChoice), (boot_start x b c).counters = x.counters :=
        fun x b c => by unfold boot_start; dsimp only; repeat' split
                        all_goals rfl
      have cl : ∀ x : Gb P A, (boot_clear x).counters = x.counters := fun x => by
        unfold boot_clear; dsimp only
      have m : ∀ (x : Gb P A) (b : Bool) (t : UInt8), (boot_memory x b t).counters = x.counters :=
        fun x b t => by unfold boot_memory; dsimp only; repeat' split
                        all_goals rfl
      have v : ∀ (x : Gb P A) (c : BootChoice) (b : Bool), (boot_ppu x c b).counters = x.counters :=
        fun x c b => by unfold boot_ppu; dsimp only; repeat' split
                        all_goals rfl
      have f : ∀ (x : Gb P A) (b : Bool) (c : BootChoice), (boot_finish x b c).counters = x.counters :=
        fun x b c => by unfold boot_finish; dsimp only; repeat' split
                        all_goals rfl
      unfold post_boot
      dsimp only
      rw [f, v, m]
      split
      · rw [cl, s]
      · rw [s]
    unfold fresh
    dsimp only
    split
    · rw [pb, io]
    · rw [io]
  unfold power_up
  dsimp only
  rw [k]

/-- **One `Gb::cycle`: at most 8 ticks**, and if the machine was not powered up in it, the PPU's
clock moves by at most twice that. -/
theorem cycle_adv (g : Gb P A) (i : Input) (out : Gb.Output) :
    ∃ t : Nat, t ≤ 8 ∧ (Gb.cycle Clock.m_cycle g i out).1.counters.ticks = g.counters.ticks + t.toUInt64 ∧
      (CcLaws P → (∀ h : Gb P A, (DmaPpu.cc (power_up h).ppu).toNat ≤ 300000) →
        ∃ (c : UInt64) (d : Nat), d ≤ 2 * t ∧
          (c = DmaPpu.cc g.ppu ∨ c.toNat ≤ 300000) ∧
          DmaPpu.cc (Gb.cycle Clock.m_cycle g i out).1.ppu = c + d.toUInt64) := by
  let g0 : Gb P A := { g with joypad := { g.joypad with buttons := i.buttons } }
  have c : Gb.cycle Clock.m_cycle g i out =
      (if (settle g0 i.power).2 then Clock.m_cycle (settle g0 i.power).1 out
        else (Gb.off_cycle (settle g0 i.power).1, out)) := by
    unfold Gb.cycle
    rfl
  have s : (settle g0 i.power).1.counters.ticks = g.counters.ticks ∧
      ((∀ h : Gb P A, (DmaPpu.cc (power_up h).ppu).toNat ≤ 300000) →
        DmaPpu.cc (settle g0 i.power).1.ppu = DmaPpu.cc g.ppu ∨
          (DmaPpu.cc (settle g0 i.power).1.ppu).toNat ≤ 300000) := by
    unfold settle
    split
    · split
      · exact ⟨rfl, fun _ => Or.inl rfl⟩
      · exact ⟨rfl, fun _ => Or.inl rfl⟩
    split
    · exact ⟨rfl, fun _ => Or.inl rfl⟩
    · exact ⟨power_up_ticks g0, fun hb => Or.inr (hb g0)⟩
  rw [c]
  split
  · obtain ⟨t, ht, a⟩ := m_cycle_adv (settle g0 i.power).1 out
    refine ⟨t, ht, by rw [a.1, s.1], fun L hb => ?_⟩
    obtain ⟨d, hd, e⟩ := a.2 L
    exact ⟨_, d, hd, s.2 hb, e⟩
  · have o : (Gb.off_cycle (settle g0 i.power).1).counters.ticks =
          (settle g0 i.power).1.counters.ticks + (8 : Nat).toUInt64 ∧
        (Gb.off_cycle (settle g0 i.power).1).ppu = (settle g0 i.power).1.ppu := by
      unfold Gb.off_cycle
      rw [off_ticks_others 8 (settle g0 i.power).1]
      dsimp only
      split <;> exact ⟨rfl, rfl⟩
    refine ⟨8, Nat.le_refl _, by rw [o.1, s.1], fun _ hb => ?_⟩
    refine ⟨_, 0, Nat.zero_le _, s.2 hb, ?_⟩
    show DmaPpu.cc (Gb.off_cycle _).ppu = _
    rw [o.2]; simp

/-- The tick bound lean-qproof's `Env.step_ticks` asks for. -/
theorem step_ticks (i : Input) (g : Gb P A) (out : Gb.Output) (h : g.counters.ticks.toNat < 2 ^ 62) :
    (Gb.cycle Clock.m_cycle g i out).1.counters.ticks.toNat ≤ g.counters.ticks.toNat + 8 := by
  obtain ⟨t, ht, e, -⟩ := cycle_adv g i out
  have n : t.toUInt64.toNat = t := by
    show (UInt64.ofNat t).toNat = t
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [e, UInt64.toNat_add, n, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The PPU's clock stays within twice the tick count, plus the boot's dots. -/
def ClockOk (g : Gb P A) : Prop := (DmaPpu.cc g.ppu).toNat ≤ 2 * g.counters.ticks.toNat + 300000

/-- **The clock bound is kept by every cycle** below the tick bound. -/
theorem cycle_clock (L : CcLaws P) (hb : ∀ h : Gb P A, (DmaPpu.cc (power_up h).ppu).toNat ≤ 300000)
    (g : Gb P A) (i : Input) (out : Gb.Output) (room : g.counters.ticks.toNat < 2 ^ 62)
    (ok : ClockOk g) : ClockOk (Gb.cycle Clock.m_cycle g i out).1 := by
  obtain ⟨t, ht, e, k⟩ := cycle_adv g i out
  obtain ⟨c, d, hd, hc, ec⟩ := k L hb
  have n : ∀ m : Nat, m < 2 ^ 64 → m.toUInt64.toNat = m := fun m hm => by
    show (UInt64.ofNat m).toNat = m
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hm]
  have tk : (Gb.cycle Clock.m_cycle g i out).1.counters.ticks.toNat = g.counters.ticks.toNat + t := by
    rw [e, UInt64.toNat_add, n t (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold ClockOk at ok ⊢
  have cb : c.toNat ≤ 2 * g.counters.ticks.toNat + 300000 := by
    rcases hc with h | h
    · rw [h]; exact ok
    · omega
  rw [ec, tk, UInt64.toNat_add, n d (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

#print axioms step_ticks
#print axioms cycle_clock

end Ratboy.Machine.Reach
