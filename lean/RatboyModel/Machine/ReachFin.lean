/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine
import RatboyModel.Machine.Reach
import RatboyModel.Machine.FlipKeep
import RatboyModel.Machine.Frame
import RatboyModel.Machine.ReachOff
/-! With the power on, a CPU at a fetch is at an instruction boundary: the IDU address is PC
(`Fin`). `Reach.Inv.fetch` gives the rest, and allows a console before its first fetch to have no
IDU address; that state is left by the first M-cycle, whose CPU is clocked. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Machine.FlipKeep

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- At a fetch, the IDU address is PC. -/
def Fin (c : Cpu.Cpu) : Prop := c.phase = .fetch → c.idu_addr = some c.pc

/-- The whole boundary at a fetch: what the pins read, the step, the IDU address. -/
theorem fin_boundary {g : Gb P A} (i : Inv g) (f : Fin g.cpu) (p : g.cpu.phase = .fetch) :
    g.cpu.next = .read g.cpu.pc ∧ g.cpu.step = 0 ∧ g.cpu.idu_addr = some g.cpu.pc :=
  ⟨(i.fetch p).1, (i.fetch p).2.1, f p⟩

theorem fin_clock (c : Cpu.Cpu) (d : UInt8) (i : Cpu.Irq) : Fin (Cpu.clock c d i) := fun p =>
  match (Cpu.clock_fetch (s := true) c d i p).2.2 with
  | .inl h => h
  | .inr h => (nomatch h.1)

/-- The CPU is the same but for fields `Fin` does not read. -/
theorem fin_congr {c c' : Cpu.Cpu} (f : Fin c) (a : c'.phase = c.phase) (b : c'.pc = c.pc)
    (d : c'.idu_addr = c.idu_addr) : Fin c' := fun p => by
  rw [d, b]; exact f (a ▸ p)

theorem fin_k {g g' : Gb P A} (x : K g g') (f : Fin g.cpu) : Fin g'.cpu := by
  rw [x.1]; exact fin_congr f rfl rfl rfl

theorem fin_leave {c : Cpu.Cpu} (f : Fin c) : Fin (Cpu.leave_stop c) := by
  unfold Cpu.leave_stop
  split
  · exact fun _ => rfl
  · exact f

/-! ### The clocked CPU -/

theorem after_fin (g : Gb P A) (f : Fin g.cpu) : Fin (Gb.Speed.after_clock g).cpu := by
  have rc : ∀ (x : Gb P A) (b : Bool), (Gb.Speed.reset_counter x b).cpu = x.cpu := fun x b => by
    unfold Gb.Speed.reset_counter
    dsimp only
    repeat' split
    all_goals rfl
  unfold Gb.Speed.after_clock
  by_cases s : g.cpu.phase = .stopped
  · have np : g.cpu.phase ≠ .fetch := by rw [s]; decide
    have n : (!(g.cpu.phase == .stopped)) = false := by simp [s]
    rw [n]
    simp only [Bool.false_eq_true, if_false]
    split
    · unfold Gb.Speed.after_paused
      dsimp only
      split
      · exact fin_leave f
      · exact f
    split
    · exact f
    split
    · intro p
      exfalso
      apply np
      have sp : ∀ x : Gb P A, (Gb.Hdma.speed_switch x).cpu.phase = x.cpu.phase := fun x => by
        have kp : ∀ y : Gb P A, (Gb.Hdma.keep_prefetch y).cpu.phase = y.cpu.phase := fun y => by
          unfold Gb.Hdma.keep_prefetch read_plain; dsimp only; repeat' split
          all_goals rfl
        have po : (Gb.Hdma.poll x).cpu = x.cpu := by
          unfold Gb.Hdma.poll Gb.Hdma.take_request; dsimp only; split <;> rfl
        have en : ∀ y : Gb P A, (Gb.Hdma.enabled_in_period y).1.cpu = y.cpu := fun y => by
          unfold Gb.Hdma.enabled_in_period Gb.Hdma.hdma_period; dsimp only; split <;> rfl
        rw [← po, ← en (Gb.Hdma.poll x)]
        unfold Gb.Hdma.speed_switch
        dsimp only
        repeat' split
        all_goals first
          | rfl
          | exact kp _
      have sc : (Gb.Speed.switch_counter g).cpu = g.cpu := by
        unfold Gb.Speed.switch_counter
        split
        · rfl
        · exact rc _ _
      have e : (Gb.Speed.switch_speed g).cpu.phase = g.cpu.phase := by
        show (Gb.Hdma.speed_switch (Gb.Speed.switch_counter g)).cpu.phase = _
        rw [sp, sc]
      rw [← e]; exact p
    · have e : (Gb.Speed.enter_stop_mode g).cpu = g.cpu := rc g false
      rw [e]; exact f
  · have n : (!(g.cpu.phase == .stopped)) = true := by
      have : (g.cpu.phase == .stopped) = false := by simpa using s
      rw [this]; rfl
    rw [n]
    simp only [if_true]
    have e : (Gb.Speed.after_running g).cpu = g.cpu := by
      unfold Gb.Speed.after_running
      dsimp only
      repeat' split
      all_goals first
        | rfl
        | exact rc _ _
    rw [e]; exact f

theorem ack_irq_cpu (g : Gb P A) (m : UInt8) : (Clock.ack_irq g m).cpu = g.cpu :=
  (ack_irq_same g m).1

theorem complete_fin (g : Gb P A) (data : UInt8) : Fin (Clock.complete_cpu g data).cpu := by
  unfold Clock.complete_cpu
  apply after_fin
  have c : Fin (Clock.clock_cpu g data).cpu := by
    unfold Clock.clock_cpu
    dsimp only
    obtain ⟨h, irq⟩ := Clock.cpu_irq g
    dsimp only
    unfold Clock.halt_prefetched
    split
    · exact fin_congr (fin_clock h.cpu data irq) rfl rfl rfl
    · exact fin_clock _ _ _
  generalize Clock.clock_cpu g data = h at c ⊢
  unfold Clock.acknowledge Cpu.ack
  dsimp only
  split
  · rw [ack_irq_cpu]; exact fin_congr c rfl rfl rfl
  · exact fin_congr c rfl rfl rfl

theorem access_fin (g : Gb P A) (out : Gb.Output) : Fin (Clock.cpu_access g out).1.cpu := by
  unfold Clock.cpu_access
  dsimp only
  exact complete_fin _ _

/-! ### The rest of the M-cycle leaves the CPU alone -/

theorem copy_byte_cpu (g : Gb P A) (b : Bool) : (Gb.Hdma.copy_byte g b).cpu = g.cpu := by
  have d : ∀ (x : Gb P A) (s : UInt16) (v : UInt8), (Dma.step_during_hdma x s v).cpu = x.cpu := by
    intro x s v
    have adv : (Dma.advance x).cpu = x.cpu := by unfold Dma.advance; dsimp only; split <;> rfl
    unfold Dma.step_during_hdma
    split
    · rfl
    dsimp only
    split
    · unfold Dma.hdma_oam_write; dsimp only; split <;> exact adv
    split
    · have fd : ∀ y : Gb P A, (Dma.finish_dma y).cpu = y.cpu := fun y => by
        unfold Dma.finish_dma; dsimp only; repeat' split
        all_goals rfl
      exact (fd _).trans adv
    · exact adv
  unfold Gb.Hdma.copy_byte
  dsimp only
  split
  · exact d _ _ _
  · rfl

theorem copy_window_cpu (g : Gb P A) : (Gb.Hdma.copy_window g).cpu = g.cpu := by
  have r : ∀ (n : Nat) (x : Gb P A), (Clock.run_t n x).cpu = x.cpu := fun n x =>
    (Clock.ticked_run_t n x).cpu
  have c : ∀ (x : Gb P A) (b : Bool), (Gb.Hdma.copy_if x b).cpu = x.cpu := fun x b => by
    unfold Gb.Hdma.copy_if; split
    · exact copy_byte_cpu _ _
    · rfl
  unfold Gb.Hdma.copy_window
  dsimp only
  split
  · rw [c, r]
  · rw [c, r, c, r]

theorem window_cpu (g : Gb P A) : (Clock.window g).cpu = g.cpu := by
  have b : ∀ x : Gb P A, (Clock.bytes_done x).cpu = x.cpu := fun x => by
    have s : (Clock.shorten_pause x).cpu = x.cpu := by unfold Clock.shorten_pause; split <;> rfl
    unfold Clock.bytes_done
    dsimp only
    split
    · exact (finish_same _).1.trans s
    · exact s
  unfold Clock.window Gb.Hdma.copy_cycle
  dsimp only
  split
  · exact (b _).trans (copy_window_cpu g)
  · exact copy_window_cpu g

theorem hdma_fin (g : Gb P A) (f : Fin g.cpu) : Fin (Clock.m_cycle_hdma g).cpu := by
  have beg : ∀ x : Gb P A, Fin x.cpu → Fin (Dma.«begin» x).cpu := fun x h => fin_k (begin_k x) h
  unfold Clock.m_cycle_hdma
  split
  · unfold Clock.hdma_cycle
    split
    · unfold Clock.resume_cycle
      let h : Gb P A := { g with hdma := { g.hdma with resume := false, copying := false } }
      let h2 := if !h.hdma.no_irq then Dma.«begin» h else h
      have a : Fin h2.cpu := by
        show Fin (if !h.hdma.no_irq then Dma.«begin» h else h).cpu
        split
        · exact beg h f
        · exact f
      show Fin (if h2.cpu.phase == .stopped then h2
        else Clock.run_t Clock.M_T (Clock.complete_cpu h2 h2.hdma.fetched)).cpu
      split
      · exact a
      · rw [(Clock.ticked_run_t _ _).cpu]; exact complete_fin _ _
    split
    · show Fin (Gb.Hdma.finish (Clock.run_t Clock.M_T g)).cpu
      rw [(finish_same _).1, (Clock.ticked_run_t _ _).cpu]; exact f
    · rw [window_cpu]; exact f
  · show Fin (Clock.window (Gb.Hdma.start
      (Clock.service_fetch (Dma.«begin» (Clock.count_fetch g))).1
      (Clock.service_fetch (Dma.«begin» (Clock.count_fetch g))).2)).cpu
    have c : Fin (Dma.«begin» (Clock.count_fetch g)).cpu := by
      have e : (Clock.count_fetch g).cpu = g.cpu := by unfold Clock.count_fetch; split <;> rfl
      exact beg _ (e ▸ f)
    have s : ∀ x : Gb P A, (Clock.service_fetch x).1.cpu = x.cpu := fun x => by
      unfold Clock.service_fetch
      split
      · rfl
      · split
        · exact (cpu_read_same _ _).1
        · rfl
    rw [window_cpu]
    show Fin (Clock.service_fetch (Dma.«begin» (Clock.count_fetch g))).1.cpu
    rw [s]; exact c

theorem prologue_fin (g : Gb P A) (f : Fin g.cpu) : Fin (Clock.prologue g).cpu := by
  unfold Clock.prologue
  dsimp only
  rw [(track_halt_same _).1]
  have j : ∀ x : Gb P A, Fin x.cpu → Fin (joypad_update x).cpu := fun x h => fin_k (joypad_k x) h
  unfold Gb.Speed.stop_wake
  split
  · show Fin (Cpu.leave_stop _)
    exact fin_leave (j { g with counters := { g.counters with cycles := g.counters.cycles + 1 } } f)
  · exact j { g with counters := { g.counters with cycles := g.counters.cycles + 1 } } f

theorem early_fin (g : Gb P A) (f : Fin g.cpu) : Fin (Clock.dmg_early_wake g).cpu := by
  unfold Clock.dmg_early_wake
  dsimp only
  repeat' split
  all_goals first
    | exact f
    | exact fin_clock _ _ _

theorem m_cycle_fin (g : Gb P A) (out : Gb.Output) (f : Fin g.cpu) :
    Fin (Clock.m_cycle g out).1.cpu := by
  have body : Fin (Clock.m_cycle_body g out).1.cpu := by
    have p := prologue_fin g f
    unfold Clock.m_cycle_body
    dsimp only
    generalize Clock.prologue g = h at p ⊢
    split
    · exact p
    split
    · show Fin (Dma.«begin» h).cpu
      exact fin_k (begin_k h) p
    have w := early_fin h p
    generalize Clock.dmg_early_wake h = k at w ⊢
    split
    · exact w
    have c := access_fin k out
    generalize Clock.cpu_access k out = q at c ⊢
    exact c
  unfold Clock.m_cycle
  generalize Clock.m_cycle_body g out = q at body ⊢
  obtain ⟨h, o, ran⟩ := q
  dsimp only at body ⊢
  show Fin (if ran then Clock.run_t Clock.M_T h else Clock.m_cycle_hdma h).cpu
  split
  · rw [(Clock.ticked_run_t _ _).cpu]; exact body
  · exact hdma_fin h body

/-! ### `Gb::cycle` -/

/-- A console whose next M-cycle ends at a fetch boundary or elsewhere: it is at a boundary, or it
is as power comes up with a boot ROM, before the first fetch, and then the CPU is clocked. -/
def Start (g : Gb P A) : Prop :=
  Fin g.cpu ∨ (g.stall = 0 ∧ g.hdma = {} ∧ g.stop_mode = false ∧ g.cpu.phase = .fetch ∧
    (DmaPpu.take_hdma_request g.ppu).2 = false)

/-- A console at a fetch boundary whose power is on. -/
def FinOk (input : Input) (g : Gb P A) : Prop := input.power = true → g.powered = true ∧ Fin g.cpu

theorem first_fin (g : Gb P A) (h1 : g.stall = 0) (h2 : g.hdma = {}) (h3 : g.stop_mode = false)
    (h4 : g.cpu.phase = .fetch) (h5 : (DmaPpu.take_hdma_request g.ppu).2 = false) :
    Fin (Clock.m_cycle g {}).1.cpu := by
  let x : Gb P A := { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }
  have j : (joypad_update x).stall = 0 ∧ (joypad_update x).hdma = {} ∧
      (joypad_update x).stop_mode = false ∧ (joypad_update x).cpu.phase = .fetch ∧
      (joypad_update x).ppu = g.ppu := by
    unfold joypad_update
    dsimp only
    repeat' split
    all_goals exact ⟨h1, h2, h3, h4, rfl⟩
  have pr : (Clock.prologue g).stall = 0 ∧ (Clock.prologue g).hdma.copying = false ∧
      (Clock.prologue g).hdma.request = .None ∧ (Clock.prologue g).cpu.phase = .fetch := by
    have e : Clock.prologue g = Gb.Hdma.track_halt (joypad_update x) := by
      show Gb.Hdma.track_halt (Gb.Speed.stop_wake (joypad_update x)) = _
      unfold Gb.Speed.stop_wake
      rw [j.2.2.1]
      rfl
    rw [e]
    generalize joypad_update x = y at j ⊢
    obtain ⟨a, b, _, d, f⟩ := j
    have r : (DmaPpu.take_hdma_request y.ppu).2 = false := f ▸ h5
    have po : Gb.Hdma.poll y = { y with ppu := (DmaPpu.take_hdma_request y.ppu).1 } := by
      unfold Gb.Hdma.poll Gb.Hdma.take_request
      dsimp only
      rw [r]
      rfl
    have nh : held ({ y with ppu := (DmaPpu.take_hdma_request y.ppu).1 } : Gb P A) = false := by
      unfold held
      show (y.cpu.phase == .halted || (y.cpu.phase == .stopped && _)) = false
      rw [d]
      rfl
    have w : y.hdma.was_halted = false := by rw [b]
    unfold Gb.Hdma.track_halt
    dsimp only
    rw [po, nh]
    simp only [w, Bool.false_and, Bool.and_false, Bool.not_false, Bool.false_eq_true, if_false]
    refine ⟨a, ?_, ?_, d⟩
    · show y.hdma.copying = false
      rw [b]
    · show y.hdma.request = .None
      rw [b]
  have body : Fin (Clock.m_cycle_body g {}).1.cpu ∧ (Clock.m_cycle_body g {}).2.2 = true := by
    unfold Clock.m_cycle_body
    dsimp only
    generalize Clock.prologue g = h at pr ⊢
    obtain ⟨a, b, c, d⟩ := pr
    have early : (Clock.dmg_early_wake h).hdma = h.hdma ∧ (Clock.dmg_early_wake h).cpu = h.cpu := by
      unfold Clock.dmg_early_wake
      have n : (!(h.cpu.phase == .halted)) = true := by rw [d]; rfl
      rw [if_pos n]
      exact ⟨rfl, rfl⟩
    have ns : Clock.serves (Clock.dmg_early_wake h) = false := by
      unfold Clock.serves
      rw [early.1, c]
      rfl
    rw [b, a]
    simp only [Bool.false_eq_true, if_false, UInt32.lt_irrefl, gt_iff_lt, ns]
    exact ⟨access_fin _ _, trivial⟩
  unfold Clock.m_cycle
  generalize Clock.m_cycle_body g {} = q at body ⊢
  obtain ⟨h, o, ran⟩ := q
  dsimp only at body ⊢
  show Fin (if ran then Clock.run_t Clock.M_T h else Clock.m_cycle_hdma h).cpu
  rw [body.2, if_pos rfl, (Clock.ticked_run_t _ _).cpu]
  exact body.1

theorem start_fin (g : Gb P A) (h : Start g) : Fin (Clock.m_cycle g {}).1.cpu := by
  rcases h with h | ⟨a, b, c, d, e⟩
  · exact m_cycle_fin g _ h
  · exact first_fin g a b c d e

theorem post_boot_fin (g : Gb P A) : Fin (post_boot g).cpu := by
  have s : ∀ (x : Gb P A) (b : Bool) (c : BootChoice), Fin (boot_start x b c).cpu :=
    fun x b c => by unfold boot_start; exact fun _ => rfl
  have cl : ∀ x : Gb P A, (boot_clear x).cpu = x.cpu := fun x => by unfold boot_clear; rfl
  have m : ∀ (x : Gb P A) (b : Bool) (t : UInt8), (boot_memory x b t).cpu = x.cpu :=
    fun x b t => by unfold boot_memory; rfl
  have p : ∀ (x : Gb P A) (c : BootChoice) (d : Bool), (boot_ppu x c d).cpu = x.cpu :=
    fun x c d => by unfold boot_ppu; dsimp only; repeat' split
                    all_goals rfl
  have f : ∀ (x : Gb P A) (b : Bool) (c : BootChoice), (boot_finish x b c).cpu = x.cpu :=
    fun x b c => by unfold boot_finish; dsimp only; repeat' split
                    all_goals rfl
  unfold post_boot
  dsimp only
  rw [f, p, m]
  split
  · rw [cl]; exact s _ _ _
  · exact s _ _ _

theorem apply_io_keeps (g : Gb P A) (init : InitData) :
    (apply_io g init).stall = g.stall ∧ (apply_io g init).hdma = g.hdma ∧
      (apply_io g init).stop_mode = g.stop_mode ∧ (apply_io g init).cpu = g.cpu := by
  unfold apply_io apply_io_ppu
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem off_apply (g : Gb Ppu.Unit A) (init : InitData) (h : Off g.ppu) :
    Off (apply_io g init).ppu := by
  unfold apply_io
  exact off_apply_io _ init h

theorem base_start (g : Gb Ppu.Unit A) (init : InitData) (h1 : g.stall = 0) (h2 : g.hdma = {})
    (h3 : g.stop_mode = false) (h4 : g.cpu.phase = .fetch) (h5 : Off g.ppu) :
    Start (apply_io g init) := by
  have k := apply_io_keeps g init
  refine .inr ⟨k.1.trans h1, k.2.1.trans h2, k.2.2.1.trans h3, ?_, (off_apply g init h5).2⟩
  rw [k.2.2.2]; exact h4

theorem fresh_start (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) : Start (fresh cart boot init config counters : Gb Ppu.Unit A) := by
  unfold fresh
  dsimp only
  split
  · exact .inl (post_boot_fin _)
  · exact base_start _ init rfl rfl rfl rfl (off_fresh _ init)

theorem power_up_start (g : Gb Ppu.Unit A) : Start (power_up g) :=
  fresh_start g.cart.power_cycle g.boot g.init g.config
    { g.counters with resets := g.counters.resets + 1 }

/-- **`Gb::cycle` leaves a powered console at a fetch boundary**, from a console that is at one or
as power came up (`Start`), or is off. -/
theorem fin_cycle_start (g : Gb Ppu.Unit A) (i : Input) (h : g.powered = true → Start g)
    (hi : i.power = true) :
    (Machine.cycle g i).1.powered = true ∧ Fin (Machine.cycle g i).1.cpu := by
  refine ⟨(Machine.cycle_powered g i).trans hi, ?_⟩
  let y : Gb Ppu.Unit A := { g with joypad := { g.joypad with buttons := i.buttons } }
  have e : (Machine.cycle g i).1 = (Clock.m_cycle (settle y i.power).1 {}).1 := by
    have r : (settle y i.power).2 = true := by
      unfold settle
      rw [hi]
      split <;> rfl
    unfold Machine.cycle Ratboy.Gb.cycle
    dsimp only
    show (match settle y i.power with
      | (gb, run) => if run = true then Clock.m_cycle gb {} else (off_cycle gb, {})).1 = _
    generalize settle y i.power = q at r ⊢
    obtain ⟨k, run⟩ := q
    dsimp only at r ⊢
    rw [r]
    rfl
  rw [e]
  apply start_fin
  have q : (settle y i.power).1 = if y.powered then y else power_up y := by
    unfold settle
    rw [hi]
    cases y.powered <;> rfl
  rw [q]
  show Start (if g.powered then y else power_up y)
  cases p : g.powered
  · exact power_up_start y
  · exact h p

/-- **`FinOk` is kept by every cycle** (`fin_cycle`). -/
theorem fin_cycle (g : Gb Ppu.Unit A) (i : Input) (h : FinOk i g) : FinOk i (Machine.cycle g i).1 :=
  fun hi => fin_cycle_start g i (fun _ => .inl (h hi).2) hi

/-- **After the first cycle from power-on** (`fin_first`). -/
theorem fin_first (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (i : Input) : FinOk i (Machine.cycle (Machine.power_on cart boot init config : Gb Ppu.Unit A) i).1 :=
  fun hi => fin_cycle_start _ i (fun _ => fresh_start cart (prepare_boot boot config) init config {}) hi

/-- The same from power-on with another display unit that still has no HBlank DMA request: a
headless console (`set_render false`). -/
theorem fin_first_with (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (i : Input) (p : Ppu.Unit)
    (hp : (DmaPpu.take_hdma_request p).2 =
      (DmaPpu.take_hdma_request (Machine.power_on cart boot init config : Gb Ppu.Unit A).ppu).2) :
    FinOk i (Machine.cycle { (Machine.power_on cart boot init config : Gb Ppu.Unit A) with ppu := p } i).1 := by
  refine fun hi => fin_cycle_start _ i (fun _ => ?_) hi
  have s : Start (Machine.power_on cart boot init config : Gb Ppu.Unit A) :=
    fresh_start cart (prepare_boot boot config) init config {}
  rcases s with s | ⟨a, b, c, d, e⟩
  · exact .inl s
  · exact .inr ⟨a, b, c, d, hp.trans e⟩

#print axioms fin_cycle
#print axioms fin_first

end Ratboy.Machine.Reach
