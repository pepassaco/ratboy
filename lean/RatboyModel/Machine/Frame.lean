/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.Blind
import RatboyModel.Gb.ConsoleTheorems
import RatboyModel.Machine.Key
/-! # The machine never reads its counters

Every function of the M-cycle (`clock.rt` and what it calls: bus, OAM DMA, HDMA, speed switch,
joypad, serial, timer, power) maps machines that agree on everything but `counters` (`Sim`) to
machines that agree on everything but `counters`, with equal outputs. Proved by the `blind`
tactic (`Machine/Blind.lean`), one lemma per larger function, the smaller ones unfolded inline.
This discharges the hypothesis `Blind` of key soundness (`Machine/Key.lean`): `blind_holds`. -/

namespace Ratboy.Machine

open Ratboy.Gb

variable {P A : Type} [MachinePpu P] [MachineApu A]
set_option linter.unusedSectionVars false

/-! ## T-cycles (`ClockTick`) -/

theorem take_ppu_irqs_blind (x y : Gb P A) (h : Sim x y) :
    Sim (Clock.take_ppu_irqs x) (Clock.take_ppu_irqs y) := by blind []

theorem dot_blind (x y : Gb P A) (h : Sim x y) : Sim (Clock.dot x) (Clock.dot y) := by
  blind [take_ppu_irqs_blind]

theorem tick_blind (x y : Gb P A) (h : Sim x y) : Sim (Clock.tick x) (Clock.tick y) := by
  blind [dot_blind]

theorem ticks_n_blind (n n' : Nat) (x y : Gb P A) (hn : n = n') (h : Sim x y) :
    Sim (Clock.ticks_n n x) (Clock.ticks_n n' y) := by
  subst hn
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih _ _ (tick_blind x y h)

theorem counter_t_blind (x y : Gb P A) (h : Sim x y) :
    Sim (Clock.counter_t x) (Clock.counter_t y) := by blind []

theorem t_cycle_blind (x y : Gb P A) (h : Sim x y) : Sim (Clock.t_cycle x) (Clock.t_cycle y) := by
  blind [ticks_n_blind, counter_t_blind]

theorem run_t_blind (n n' : Nat) (x y : Gb P A) (hn : n = n') (h : Sim x y) :
    Sim (Clock.run_t n x) (Clock.run_t n' y) := by
  subst hn
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih _ _ (t_cycle_blind x y h)

/-! ## OAM DMA, the bus, HDMA, the speed switch -/

theorem dma_begin_blind (x y : Gb P A) (h : Sim x y) : Sim (Dma.begin x) (Dma.begin y) := by
  blind []

theorem cpu_read_blind (x y : Gb P A) (h : Sim x y) (a : UInt16) :
    Sim (cpu_read Hdma.hooks x a).1 (cpu_read Hdma.hooks y a).1 ∧
      (cpu_read Hdma.hooks x a).2 = (cpu_read Hdma.hooks y a).2 := by
  blind [take_ppu_irqs_blind, dma_begin_blind]

theorem cpu_write_blind (x y : Gb P A) (h : Sim x y) (a : UInt16) (v : UInt8) (o : Ratboy.Gb.Output) :
    Sim (cpu_write Hdma.hooks x a v o).1 (cpu_write Hdma.hooks y a v o).1 ∧
      (cpu_write Hdma.hooks x a v o).2 = (cpu_write Hdma.hooks y a v o).2 := by
  blind [take_ppu_irqs_blind, dma_begin_blind]

theorem track_halt_blind (x y : Gb P A) (h : Sim x y) : Sim (Hdma.track_halt x) (Hdma.track_halt y) := by
  blind []

theorem hdma_start_blind (x y : Gb P A) (h : Sim x y) (d : UInt8) :
    Sim (Hdma.start x d) (Hdma.start y d) := by blind []

theorem copy_cycle_blind (x y : Gb P A) (h : Sim x y) :
    Sim (Hdma.copy_cycle x).1 (Hdma.copy_cycle y).1 ∧ (Hdma.copy_cycle x).2 = (Hdma.copy_cycle y).2 := by
  blind [run_t_blind, dma_begin_blind]

theorem hdma_finish_blind (x y : Gb P A) (h : Sim x y) : Sim (Hdma.finish x) (Hdma.finish y) := by
  blind []

theorem after_clock_blind (x y : Gb P A) (h : Sim x y) :
    Sim (Speed.after_clock x) (Speed.after_clock y) := by blind []

theorem stop_wake_blind (x y : Gb P A) (h : Sim x y) : Sim (Speed.stop_wake x) (Speed.stop_wake y) := by
  blind []

/-! ## The M-cycle (`Clock`) -/

theorem prologue_blind (x y : Gb P A) (h : Sim x y) : Sim (Clock.prologue x) (Clock.prologue y) := by
  blind [stop_wake_blind, track_halt_blind]

theorem complete_cpu_blind (x y : Gb P A) (h : Sim x y) (d : UInt8) :
    Sim (Clock.complete_cpu x d) (Clock.complete_cpu y d) := by
  blind [take_ppu_irqs_blind, after_clock_blind]

theorem cpu_access_blind (x y : Gb P A) (h : Sim x y) (o : Ratboy.Gb.Output) :
    Sim (Clock.cpu_access x o).1 (Clock.cpu_access y o).1 ∧
      (Clock.cpu_access x o).2 = (Clock.cpu_access y o).2 := by
  blind [dma_begin_blind, cpu_read_blind, cpu_write_blind, complete_cpu_blind]

theorem m_cycle_body_blind (x y : Gb P A) (h : Sim x y) (o : Ratboy.Gb.Output) :
    Sim (Clock.m_cycle_body x o).1 (Clock.m_cycle_body y o).1 ∧
      (Clock.m_cycle_body x o).2 = (Clock.m_cycle_body y o).2 := by
  blind [prologue_blind, dma_begin_blind, cpu_access_blind]

theorem m_cycle_hdma_blind (x y : Gb P A) (h : Sim x y) :
    Sim (Clock.m_cycle_hdma x) (Clock.m_cycle_hdma y) := by
  blind [run_t_blind, dma_begin_blind, complete_cpu_blind, copy_cycle_blind, hdma_finish_blind,
    hdma_start_blind, cpu_read_blind]

/-- **The M-cycle never reads the counters.** -/
theorem m_cycle_sim (x y : Gb P A) (h : Sim x y) (o : Ratboy.Gb.Output) :
    Sim (Clock.m_cycle x o).1 (Clock.m_cycle y o).1 ∧ (Clock.m_cycle x o).2 = (Clock.m_cycle y o).2 := by
  blind [m_cycle_body_blind, run_t_blind, m_cycle_hdma_blind]

/-- `m_cycle_sim` in the form of the brief: changing the counters changes nothing else. -/
theorem m_cycle_blind (x : Gb P A) (c : Counters) (o : Ratboy.Gb.Output) :
    key (Clock.m_cycle { x with counters := c } o).1 = key (Clock.m_cycle x o).1 ∧
      (Clock.m_cycle { x with counters := c } o).2 = (Clock.m_cycle x o).2 :=
  m_cycle_sim { x with counters := c } x rfl o

/-! ## Power and the whole step (`Power`, `Machine.cycle`) -/

theorem off_ticks_blind (n n' : Nat) (x y : Gb P A) (hn : n = n') (h : Sim x y) :
    Sim (off_ticks n x) (off_ticks n' y) := by
  subst hn
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact ih _ _ (by blind [])

theorem off_cycle_blind (x y : Gb P A) (h : Sim x y) : Sim (off_cycle x) (off_cycle y) := by
  blind [off_ticks_blind]

theorem power_up_blind (x y : Gb P A) (h : Sim x y) : Sim (power_up x) (power_up y) := by
  blind []

theorem settle_blind (x y : Gb P A) (h : Sim x y) (pw : Bool) :
    Sim (settle x pw).1 (settle y pw).1 ∧ (settle x pw).2 = (settle y pw).2 := by
  blind [power_up_blind]

/-- **The step never reads the counters**: machines that agree on everything but the counters
step to machines that agree on everything but the counters, with the same output. -/
theorem cycle_sim (x y : Gb P A) (h : Sim x y) (i : Input) :
    Sim (cycle x i).1 (cycle y i).1 ∧ (cycle x i).2 = (cycle y i).2 := by
  blind [m_cycle_sim, settle_blind, off_cycle_blind]

theorem cycle_blind (x : Gb P A) (c : Counters) (i : Input) :
    key (cycle { x with counters := c } i).1 = key (cycle x i).1 ∧
      (cycle { x with counters := c } i).2 = (cycle x i).2 :=
  cycle_sim { x with counters := c } x rfl i

/-! ## Key soundness -/

/-- The hypothesis of `Machine/Key.lean`'s key soundness theorems, proved: `cycle` does not read
the host counters. So `key_sound blind_holds` is unconditional. -/
theorem blind_holds : Blind P A := fun x c i => cycle_blind x c i

/-! ## What every M-cycle keeps

The power latch, the boot ROM image, the power-on data, the configuration, and of the cartridge
its ROM, battery flag and RAM size: `Keeps` (`Machine/Blind.lean`), proved by the `keeps` walk. -/

theorem take_ppu_irqs_keeps (x : Gb P A) : Keeps (Clock.take_ppu_irqs x) x := by keeps []
theorem dot_keeps (x : Gb P A) : Keeps (Clock.dot x) x := by keeps [take_ppu_irqs_keeps]
theorem tick_keeps (x : Gb P A) : Keeps (Clock.tick x) x := by keeps [dot_keeps]
theorem ticks_n_keeps (n : Nat) (x : Gb P A) : Keeps (Clock.ticks_n n x) x := by
  induction n generalizing x with
  | zero => exact .refl _
  | succ n ih => exact (ih _).trans (tick_keeps x)
theorem counter_t_keeps (x : Gb P A) : Keeps (Clock.counter_t x) x := by keeps []
theorem t_cycle_keeps (x : Gb P A) : Keeps (Clock.t_cycle x) x := by
  keeps [ticks_n_keeps, counter_t_keeps]
theorem run_t_keeps (n : Nat) (x : Gb P A) : Keeps (Clock.run_t n x) x := by
  induction n generalizing x with
  | zero => exact .refl _
  | succ n ih => exact (ih _).trans (t_cycle_keeps x)
theorem dma_begin_keeps (x : Gb P A) : Keeps (Dma.begin x) x := by keeps []
theorem cpu_read_keeps (x : Gb P A) (a : UInt16) : Keeps (cpu_read Hdma.hooks x a).1 x := by
  keeps [take_ppu_irqs_keeps, dma_begin_keeps]
theorem cpu_write_keeps (x : Gb P A) (a : UInt16) (v : UInt8) (o : Ratboy.Gb.Output) :
    Keeps (cpu_write Hdma.hooks x a v o).1 x := by
  keeps [take_ppu_irqs_keeps, dma_begin_keeps]
theorem track_halt_keeps (x : Gb P A) : Keeps (Hdma.track_halt x) x := by keeps []
theorem hdma_start_keeps (x : Gb P A) (d : UInt8) : Keeps (Hdma.start x d) x := by keeps []
theorem copy_cycle_keeps (x : Gb P A) : Keeps (Hdma.copy_cycle x).1 x := by
  keeps [run_t_keeps, dma_begin_keeps]
theorem hdma_finish_keeps (x : Gb P A) : Keeps (Hdma.finish x) x := by keeps []
theorem after_clock_keeps (x : Gb P A) : Keeps (Speed.after_clock x) x := by keeps []
theorem stop_wake_keeps (x : Gb P A) : Keeps (Speed.stop_wake x) x := by keeps []
theorem prologue_keeps (x : Gb P A) : Keeps (Clock.prologue x) x := by
  keeps [stop_wake_keeps, track_halt_keeps]
theorem complete_cpu_keeps (x : Gb P A) (d : UInt8) : Keeps (Clock.complete_cpu x d) x := by
  keeps [take_ppu_irqs_keeps, after_clock_keeps]
theorem cpu_access_keeps (x : Gb P A) (o : Ratboy.Gb.Output) : Keeps (Clock.cpu_access x o).1 x := by
  keeps [dma_begin_keeps, cpu_read_keeps, cpu_write_keeps, complete_cpu_keeps]
theorem m_cycle_body_keeps (x : Gb P A) (o : Ratboy.Gb.Output) : Keeps (Clock.m_cycle_body x o).1 x := by
  keeps [prologue_keeps, dma_begin_keeps, cpu_access_keeps]
theorem m_cycle_hdma_keeps (x : Gb P A) : Keeps (Clock.m_cycle_hdma x) x := by
  keeps [run_t_keeps, dma_begin_keeps, complete_cpu_keeps, copy_cycle_keeps, hdma_finish_keeps,
    hdma_start_keeps, cpu_read_keeps]

/-- **What every powered M-cycle keeps**: the power latch, the boot ROM image, the power-on data,
the configuration, and the cartridge's ROM, battery flag and RAM size. -/
theorem m_cycle_keeps (x : Gb P A) (o : Ratboy.Gb.Output) : Keeps (Clock.m_cycle x o).1 x := by
  keeps [m_cycle_body_keeps, run_t_keeps, m_cycle_hdma_keeps]

theorem m_cycle_powered (x : Gb P A) (o : Ratboy.Gb.Output) :
    (Clock.m_cycle x o).1.powered = x.powered := (m_cycle_keeps x o).powered

theorem m_cycle_fixed (x : Gb P A) (o : Ratboy.Gb.Output) :
    (Clock.m_cycle x o).1.boot = x.boot ∧ (Clock.m_cycle x o).1.init = x.init ∧
      (Clock.m_cycle x o).1.config = x.config ∧ (Clock.m_cycle x o).1.cart.rom = x.cart.rom ∧
      (Clock.m_cycle x o).1.cart.battery = x.cart.battery ∧
      (Clock.m_cycle x o).1.cart.ram.size = x.cart.ram.size :=
  let k := m_cycle_keeps x o
  ⟨k.boot, k.init, k.config, k.cart.rom, k.cart.battery, k.cart.ram_size⟩

/-- With the power off: everything but the latch is kept (the cartridge only gets crystal ticks). -/
theorem off_ticks_keeps (n : Nat) (x : Gb P A) : Keeps (off_ticks n x) x := by
  induction n generalizing x with
  | zero => exact .refl _
  | succ n ih => exact (ih _).trans (by keeps [])

theorem off_cycle_keeps (x : Gb P A) : Keeps (off_cycle x) x := by keeps [off_ticks_keeps]

theorem settle_keeps_files (x : Gb P A) (pw : Bool) :
    (settle x pw).1.boot = x.boot ∧ (settle x pw).1.init = x.init ∧ (settle x pw).1.config = x.config ∧
      (settle x pw).1.cart.rom = x.cart.rom := by
  unfold settle
  split
  · split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, Cart.Cart.power_cycle_rom _⟩
  · split
    · exact ⟨rfl, rfl, rfl, rfl⟩
    · simp only [power_up]
      unfold fresh
      dsimp only
      split
      · simp only [post_boot_boot, post_boot_init, post_boot_config, post_boot_cart, apply_io,
          apply_io_ppu, Cart.Cart.power_cycle_rom, and_self]
      · simp only [apply_io, apply_io_ppu, Cart.Cart.power_cycle_rom, and_self]

theorem settle_powered (x : Gb P A) (pw : Bool) : (settle x pw).1.powered = pw := by
  unfold settle
  split
  · split
    · rename_i h1 h2; simp_all
    · rename_i h1 h2; simp_all
  · split
    · rename_i h1 h2; simp_all
    · rename_i h1 h2
      simp only [Bool.not_eq_true] at h2
      have e := fresh_powered (P := P) (A := A) x.cart.power_cycle x.boot x.init x.config
        { x.counters with resets := x.counters.resets + 1 }
      simp only [power_up, e]; simp_all

/-- **The power latch follows the input line**, and the files (boot ROM image, power-on data,
configuration, cartridge ROM) never change, over every step. -/
theorem cycle_powered (x : Gb P A) (i : Input) : (cycle x i).1.powered = i.power := by
  have hs := settle_powered { x with joypad := { x.joypad with buttons := i.buttons } } i.power
  simp only [cycle, Ratboy.Gb.cycle]
  generalize settle { x with joypad := { x.joypad with buttons := i.buttons } } i.power = r at hs
  obtain ⟨g, run⟩ := r
  dsimp only at hs ⊢
  split
  · rw [m_cycle_powered]; exact hs
  · rw [(off_cycle_keeps g).powered]; exact hs

theorem cycle_files (x : Gb P A) (i : Input) :
    (cycle x i).1.boot = x.boot ∧ (cycle x i).1.init = x.init ∧ (cycle x i).1.config = x.config ∧
      (cycle x i).1.cart.rom = x.cart.rom := by
  have hs := settle_keeps_files { x with joypad := { x.joypad with buttons := i.buttons } } i.power
  simp only [cycle, Ratboy.Gb.cycle]
  generalize settle { x with joypad := { x.joypad with buttons := i.buttons } } i.power = r at hs
  obtain ⟨g, run⟩ := r
  dsimp only at hs ⊢
  obtain ⟨h1, h2, h3, h4⟩ := hs
  split
  · obtain ⟨k1, k2, k3, k4, -, -⟩ := m_cycle_fixed g {}
    exact ⟨k1.trans h1, k2.trans h2, k3.trans h3, k4.trans h4⟩
  · have k := off_cycle_keeps g
    exact ⟨k.boot.trans h1, k.init.trans h2, k.config.trans h3, k.cart.rom.trans h4⟩

/-- **Key soundness, unconditional.** Two machines with equal keys give, under every input
sequence, the same outputs and machines with equal keys. -/
theorem equal_keys_same_future {s t : Gb P A} (h : key s = key t) (is : List Input) :
    outputs s is = outputs t is ∧ key (run s is) = key (run t is) :=
  key_sound blind_holds h is

end Ratboy.Machine
