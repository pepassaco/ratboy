/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.SpeedTheorems
/-! HALT's exit and its cases, and who has the bus in an M-cycle. -/

namespace Ratboy.Gb.Clock

open Ratboy.Gb

variable {P A : Type} [DmaPpu P] [ClockApu A]

/-! ## HALT -/

/-- HALT's M-cycles run `Cpu.halt`, whose overlapped fetch is `fetch_inner`. -/
theorem halt_step (c : Cpu.Cpu) (data : UInt8) (irq : Cpu.Irq) (hp : c.phase = .exec)
    (ho : c.opcode = 0x76) :
    Cpu.clock c data irq = Cpu.halt (fun x => Cpu.fetch_inner x data irq) c irq := by
  have e : Cpu.clock c data irq = Cpu.exec c data irq := by unfold Cpu.clock; rw [hp]
  have q : (c.opcode >>> 6).toNat = 1 := by rw [ho]; decide
  have w : Cpu.exec c data irq
      = Cpu.exec_load (fun x => Cpu.fetch_inner x data irq) c data irq := by
    unfold Cpu.exec Cpu.exec_with; rw [q]
  have l : (c.opcode == 0x76) = true := by rw [ho]; rfl
  rw [e, w]
  unfold Cpu.exec_load
  dsimp only
  rw [if_pos l]

/-- HALT's second M-cycle, no interrupt pending: the CPU halts. -/
theorem halt_halts (c : Cpu.Cpu) (data : UInt8) (irq : Cpu.Irq) (hp : c.phase = .exec)
    (ho : c.opcode = 0x76) (hs : c.step ≠ 0) (hg : c.gambatte_halt = true)
    (hq : irq.pending &&& 0x1F = 0) : (Cpu.clock c data irq).phase = .halted := by
  have s : (c.step == 0) = false := beq_false_of_ne hs
  have n : (irq.pending &&& 0x1F == 0) = true := by rw [hq]; rfl
  have g : (!c.gambatte_halt) = false := by rw [hg]; rfl
  rw [halt_step c data irq hp ho]
  unfold Cpu.halt
  rw [if_neg (by rw [g]; decide), if_neg (by rw [s]; decide), if_pos n]

/-- With an interrupt pending and IME set, HALT's second M-cycle starts the dispatch, and the
return address is the HALT itself. -/
theorem halt_ime (c : Cpu.Cpu) (data : UInt8) (irq : Cpu.Irq) (hp : c.phase = .exec)
    (ho : c.opcode = 0x76) (hs : c.step ≠ 0) (hg : c.gambatte_halt = true)
    (hq : irq.pending &&& 0x1F ≠ 0) (hi : c.ime = true) :
    Cpu.clock c data irq = Cpu.int_begin { c with pc := c.pc - 1 } := by
  have s : (c.step == 0) = false := beq_false_of_ne hs
  have n : (irq.pending &&& 0x1F == 0) = false := beq_false_of_ne hq
  have g : (!c.gambatte_halt) = false := by rw [hg]; rfl
  rw [halt_step c data irq hp ho]
  unfold Cpu.halt
  rw [if_neg (by rw [g]; decide), if_neg (by rw [s]; decide), if_neg (by rw [n]; decide), if_pos hi]

/-- **The HALT bug**: with an interrupt pending and IME clear, the byte read in HALT's second
M-cycle runs as the next opcode, and fetching it does not advance PC. -/
theorem halt_bug (c : Cpu.Cpu) (data : UInt8) (irq : Cpu.Irq) (hp : c.phase = .exec)
    (ho : c.opcode = 0x76) (hs : c.step ≠ 0) (hg : c.gambatte_halt = true)
    (hq : irq.pending &&& 0x1F ≠ 0) (hi : c.ime = false) :
    Cpu.clock c data irq = Cpu.fetch_inner { c with halt_bug := true } data irq ∧
      (Cpu.start_instr { c with halt_bug := true } data).pc = c.pc ∧
      (Cpu.start_instr { c with halt_bug := true } data).opcode = data := by
  refine ⟨?_, ?_, ?_⟩
  · have s : (c.step == 0) = false := beq_false_of_ne hs
    have n : (irq.pending &&& 0x1F == 0) = false := beq_false_of_ne hq
    have g : (!c.gambatte_halt) = false := by rw [hg]; rfl
    rw [halt_step c data irq hp ho]
    unfold Cpu.halt
    rw [if_neg (by rw [g]; decide), if_neg (by rw [s]; decide), if_neg (by rw [n]; decide),
      if_neg (by rw [hi]; decide)]
  · unfold Cpu.start_instr
    cases c.ime_scheduled <;> rfl
  · unfold Cpu.start_instr
    cases c.ime_scheduled <;> rfl

theorem after_running_cpu (g : Gb P A) : (Speed.after_running g).cpu = g.cpu := by
  have r : ∀ (x : Gb P A) (b : Bool), (Speed.reset_counter x b).cpu = x.cpu := by
    intro x b
    unfold Speed.reset_counter
    simp only [apply_ite Gb.cpu, ite_self]
  unfold Speed.after_running
  simp only [apply_ite Gb.cpu, r, ite_self]

theorem after_clock_running (g : Gb P A) (h : g.cpu.phase ≠ .stopped) :
    (Speed.after_clock g).cpu = g.cpu := by
  unfold Speed.after_clock
  have s : (!(g.cpu.phase == .stopped)) = true := by
    cases e : g.cpu.phase <;> first | rfl | exact absurd e h
  rw [if_pos s]
  exact after_running_cpu g

/-- **HALT ends exactly when `IE & IF` is not zero.** For a halted console M-cycle's completion:
the CPU is left about to fetch if an enabled interrupt is requested, and halted otherwise. (What
the fetch then does — dispatch with IME set, run on with it clear — is `Cpu.fetch_done`.) -/
theorem halt_exit_iff (g : Gb P A) (data : UInt8) (hh : g.cpu.phase = .halted)
    (ha : g.cpu.irq_ack = none) (hn : g.hdma.no_irq = false) :
    (complete_cpu g data).cpu.phase
      = if g.ie &&& g.iflag &&& 0x1F != 0 then .fetch else .halted := by
  have hc : halt_checking g.cpu = false := by unfold halt_checking; rw [hh]; rfl
  have e1 : clock_cpu g data = { g with
      hdma := { g.hdma with no_irq := false }
      cpu := Cpu.halted_done g.cpu { pending := g.ie &&& g.iflag &&& 0x1F } } := by
    have ci : cpu_irq g = ({ g with hdma := { g.hdma with no_irq := false } },
        { pending := g.ie &&& g.iflag &&& 0x1F }) := by
      unfold cpu_irq
      dsimp only
      rw [hc, hn]
      rfl
    unfold clock_cpu
    rw [ci, hc]
    dsimp only
    have k : Cpu.clock g.cpu data { pending := g.ie &&& g.iflag &&& 0x1F }
        = Cpu.halted_done g.cpu { pending := g.ie &&& g.iflag &&& 0x1F } := by
      unfold Cpu.clock; rw [hh]
    rw [k]
    unfold halt_prefetched
    rfl
  have m : (g.ie &&& g.iflag &&& 0x1F &&& 0x1F) = g.ie &&& g.iflag &&& 0x1F := by
    rw [UInt8.and_assoc (g.ie &&& g.iflag)]
    rfl
  generalize hq : g.ie &&& g.iflag &&& 0x1F = q at e1 m ⊢
  have hd : Cpu.halted_done g.cpu { pending := q }
      = if q != 0 then Cpu.finish g.cpu else g.cpu := by
    unfold Cpu.halted_done; rw [m]
  have kack : (Cpu.halted_done g.cpu { pending := q }).irq_ack = none := by
    rw [hd]; split <;> exact ha
  have kph : (Cpu.halted_done g.cpu { pending := q }).phase
      = if q != 0 then .fetch else .halted := by
    rw [hd]; split
    · rfl
    · exact hh
  unfold complete_cpu
  rw [e1]
  generalize Cpu.halted_done g.cpu { pending := q } = c at kack kph ⊢
  have e2 : (acknowledge { g with hdma := { g.hdma with no_irq := false }, cpu := c }).cpu = c := by
    unfold acknowledge Cpu.ack
    dsimp only
    rw [kack]
    dsimp only
    rw [← kack]
  rw [after_clock_running _ (by rw [e2, kph]; split <;> decide), e2, kph]

/-! ## The bus -/

/-- The console state after an M-cycle's prologue keeps the CPU, but for the joypad lines STOP
looks at, and keeps a running transfer's progress. -/
structure Frozen (g g' : Gb P A) : Prop where
  cpu : g'.cpu = { g.cpu with joypad_held := g'.cpu.joypad_held }
  copying : g'.hdma.copying = g.hdma.copying
  resume : g'.hdma.resume = g.hdma.resume

theorem Frozen.of_eq {g g' : Gb P A} (c : g'.cpu = g.cpu) (k : g'.hdma.copying = g.hdma.copying)
    (r : g'.hdma.resume = g.hdma.resume) : Frozen g g' := ⟨by rw [c], k, r⟩

theorem Frozen.trans {a b c : Gb P A} (x : Frozen a b) (y : Frozen b c) : Frozen a c :=
  ⟨by rw [y.cpu, x.cpu], y.copying.trans x.copying, y.resume.trans x.resume⟩

theorem frozen_ite {g a b : Gb P A} {c : Prop} [Decidable c] (x : Frozen g a) (y : Frozen g b) :
    Frozen g (if c then a else b) := by
  split
  · exact x
  · exact y

theorem frozen_poll (g : Gb P A) : Frozen g (Hdma.poll g) := by
  unfold Hdma.poll Hdma.take_request
  dsimp only
  exact frozen_ite (.of_eq rfl rfl rfl) (.of_eq rfl rfl rfl)

theorem frozen_halt_entry (g : Gb P A) : Frozen g (Hdma.halt_entry g) := .of_eq rfl rfl rfl

theorem frozen_halt_exit (g : Gb P A) : Frozen g (Hdma.halt_exit g) := by
  unfold Hdma.halt_exit
  dsimp only
  generalize (DmaPpu.hdma_enabled g.ppu && g.hdma.halt_state == 0) = ask
  have a : Frozen g (if ask = true then (Hdma.hdma_period g).1 else g) :=
    frozen_ite (.of_eq rfl rfl rfl) (.of_eq rfl rfl rfl)
  generalize (if ask = true then (Hdma.hdma_period g).1 else g) = x at a ⊢
  generalize (ask && (Hdma.hdma_period g).2) = period
  have b : Frozen x (if (period || x.hdma.halt_state == 2) = true then
      { x with hdma := { x.hdma with request := .Hblank, short := x.hdma.halt_state == 2 } }
    else x) := frozen_ite (.of_eq rfl rfl rfl) (.of_eq rfl rfl rfl)
  generalize (if (period || x.hdma.halt_state == 2) = true then
      ({ x with hdma := { x.hdma with request := .Hblank, short := x.hdma.halt_state == 2 } }
        : Gb P A) else x) = y at b ⊢
  exact (a.trans b).trans (.of_eq rfl rfl rfl)

theorem frozen_track_halt (g : Gb P A) : Frozen g (Hdma.track_halt g) := by
  unfold Hdma.track_halt
  dsimp only
  have a := frozen_poll g
  generalize Hdma.poll g = x at a ⊢
  have b : Frozen x (if (held x && !x.hdma.was_halted) = true then Hdma.halt_entry x
      else if (!held x && x.hdma.was_halted) = true then Hdma.halt_exit x else x) :=
    frozen_ite (frozen_halt_entry x) (frozen_ite (frozen_halt_exit x) (.of_eq rfl rfl rfl))
  generalize (if (held x && !x.hdma.was_halted) = true then Hdma.halt_entry x
      else if (!held x && x.hdma.was_halted) = true then Hdma.halt_exit x else x) = y at b ⊢
  exact (a.trans b).trans (.of_eq rfl rfl rfl)

theorem frozen_prologue (g : Gb P A) (hs : g.stop_mode = false) : Frozen g (prologue g) := by
  unfold prologue
  dsimp only
  have a : Frozen g (joypad_update
      { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }) := ⟨rfl, rfl, rfl⟩
  have m : (joypad_update
      { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }).stop_mode
      = false := hs
  generalize joypad_update
      { g with counters := { g.counters with cycles := g.counters.cycles + 1 } } = x at a m ⊢
  have w : Speed.stop_wake x = x := by
    unfold Speed.stop_wake
    rw [m]
    rfl
  rw [w]
  exact a.trans (frozen_track_halt x)

theorem bytes_done_cpu (g : Gb P A) : (bytes_done g).cpu = g.cpu := by
  have f : ∀ x : Gb P A, (Hdma.finish x).cpu = x.cpu := by
    intro x
    unfold Hdma.finish Hdma.take_request Hdma.switch_off
    dsimp only
    simp only [apply_ite Gb.cpu, ite_self]
  have s : ∀ x : Gb P A, (shorten_pause x).cpu = x.cpu := by
    intro x
    unfold shorten_pause
    simp only [apply_ite Gb.cpu, ite_self]
  unfold bytes_done
  dsimp only
  simp only [apply_ite Gb.cpu, f, s, ite_self]

theorem window_cpu (g : Gb P A) : (window g).cpu = g.cpu := by
  have m := (Hdma.moved_copy_window g).cpu
  unfold window Hdma.copy_cycle
  dsimp only
  simp only [apply_ite Gb.cpu, bytes_done_cpu, m, ite_self]

/-- **While a transfer owns the bus the CPU makes no access**: in a held M-cycle (bytes moving or
the extra M-cycle after them) the CPU is not clocked, so no access of its own happens or is
prepared. The one exception is the zero-length step that resumes it (`resume`). The M-cycle that
starts a service holds the CPU's one read (the opcode fetch, `service_fetch`) and then the first
byte window. -/
theorem copying_cpu_frozen (g : Gb P A) (out : Output) (hc : g.hdma.copying = true)
    (hr : g.hdma.resume = false) (hs : g.stop_mode = false) :
    (m_cycle g out).1.cpu = { g.cpu with joypad_held := (m_cycle g out).1.cpu.joypad_held } := by
  have p := frozen_prologue g hs
  have pc : (prologue g).hdma.copying = true := p.copying.trans hc
  have pr : (prologue g).hdma.resume = false := p.resume.trans hr
  have pcpu := p.cpu
  have e : (m_cycle g out).1.cpu = (prologue g).cpu := by
    unfold m_cycle m_cycle_body
    dsimp only
    generalize prologue g = x at pc pr ⊢
    rw [pc]
    try simp only [Bool.false_eq_true, if_false, if_true]
    show (m_cycle_hdma x).cpu = x.cpu
    unfold m_cycle_hdma
    rw [if_pos pc]
    unfold hdma_cycle
    rw [if_neg (by rw [pr]; decide)]
    split
    · have f : ∀ y : Gb P A, (Hdma.finish y).cpu = y.cpu := by
        intro y
        unfold Hdma.finish Hdma.take_request Hdma.switch_off
        dsimp only
        simp only [apply_ite Gb.cpu, ite_self]
      show (Hdma.finish (run_t M_T x)).cpu = x.cpu
      rw [f, (ticked_run_t M_T x).cpu]
    · exact window_cpu x
  rw [e]
  exact pcpu

/-- **HDMA moves at most two bytes in an M-cycle's window, one at double speed**, and the CPU is
not clocked by it (`moved_copy_window`). -/
theorem window_bytes (g : Gb P A) :
    (Hdma.copy_window g).hdma.dst - g.hdma.dst
      = UInt16.ofNat (min (Hdma.per_cycle g.double_speed) g.hdma.bytes_left.toNat) := by
  rw [(Hdma.moved_copy_window g).dst, UInt16.add_comm, UInt16.add_sub_cancel]

end Ratboy.Gb.Clock
