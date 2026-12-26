/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachClock
/-! A value of the PPU that no operation the console calls changes is the same after a
`Machine.cycle`. The walk of `ReachClock`, once for any invariant of the console that reads only the PPU (through
`obs`) and the OAM DMA (`Reach.Walk`); `ReachDmaFlag` and `ReachPend` run it again. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Machine.Link

/-- Every operation the console calls on a powered machine, except `set_oam_dma`, leaves `obs`. -/
structure BaseLaws {P : Type} [MachinePpu P] {β : Type} (obs : P → β) : Prop where
  dot : ∀ p : P, obs (DmaPpu.dot p) = obs p
  set_halted : ∀ (p : P) b, obs (DmaPpu.set_halted p b) = obs p
  set_stopped : ∀ (p : P) b, obs (DmaPpu.set_stopped p b) = obs p
  set_hdma_in_progress : ∀ (p : P) b, obs (DmaPpu.set_hdma_in_progress p b) = obs p
  irq_lines : ∀ p : P, obs (DmaPpu.irq_lines p).1 = obs p
  take_hdma : ∀ p : P, obs (DmaPpu.take_hdma_request p).1 = obs p
  dma_write : ∀ (p : P) i v, obs (DmaPpu.dma_write p i v) = obs p
  set_oam : ∀ (p : P) b, obs (PpuPort.set_oam p b) = obs p
  set_vram : ∀ (p : P) b, obs (PpuPort.set_vram p b) = obs p
  load_extra_oam : ∀ (p : P) b, obs (PpuPort.load_extra_oam p b) = obs p
  load_palettes : ∀ (p : P) a b, obs (PpuPort.load_palettes p a b) = obs p
  set_compat : ∀ (p : P) b, obs (PpuPort.set_compat p b) = obs p
  read : ∀ (p : P) a, obs (PpuPort.read p a).1 = obs p
  write : ∀ (p : P) a v, obs (PpuPort.write p a v) = obs p
  oam_read_blocked : ∀ p : P, obs (PpuPort.oam_read_blocked p).1 = obs p
  oam_write_blocked : ∀ p : P, obs (PpuPort.oam_write_blocked p).1 = obs p
  sync_ahead : ∀ (p : P) n, obs (PpuPort.sync_ahead p n) = obs p
  hdma_period : ∀ p : P, obs (DmaPpu.hdma_period p).1 = obs p
  enable_hdma : ∀ p : P, obs (DmaPpu.enable_hdma p) = obs p
  disable_hdma : ∀ p : P, obs (DmaPpu.disable_hdma p) = obs p
  set_double_speed : ∀ (p : P) b, obs (DmaPpu.set_double_speed p b) = obs p
  oam_bug : ∀ (p : P) a k, obs (DmaPpu.oam_bug p a k) = obs p
  paint : ∀ (p : P) c, obs (DmaPpu.paint p c) = obs p

/-- Every operation the console calls on a powered machine leaves `obs`. -/
structure ObsLaws {P : Type} [MachinePpu P] {β : Type} (obs : P → β) : Prop extends BaseLaws obs where
  set_oam_dma : ∀ (p : P) b, obs (DmaPpu.set_oam_dma p b) = obs p

namespace Walk

variable {P A : Type} [MachinePpu P] [MachineApu A]

/-- `I` goes from `g` to `g'`, given the display unit's laws `Λ`. -/
def O (Λ : Prop) (I : Gb P A → Prop) (g g' : Gb P A) : Prop := Λ → I g → I g'

/-- What the walk needs of `I`: it reads only `obs` of the PPU and the transfer's state, and
survives the DMA register's write, the transfer's end and its steps. -/
class Walk {β : outParam Type} (obs : outParam (P → β)) (Λ : Prop) (I : Gb P A → Prop) : Prop where
  base : Λ → BaseLaws obs
  flag : ∀ g g' : Gb P A, obs g'.ppu = obs g.ppu →
    (g'.dma.running, g'.dma.start_pos, g'.dma.pos) = (g.dma.running, g.dma.start_pos, g.dma.pos) →
    I g → I g'
  start : ∀ (g : Gb P A) v, I g → I ((Gb.Hdma.hooks).dma_write g v)
  finish : ∀ g : Gb P A, Λ → I g → I (Dma.finish_dma g)
  advance : ∀ g : Gb P A, Λ → g.dma.running = true → I g → I (Dma.advance g)

variable {β : Type} {obs : P → β} {Λ : Prop} {I : Gb P A → Prop}

theorem O.refl (g : Gb P A) : O Λ I g g := fun _ k => k
theorem O.trans {a b c : Gb P A} (x : O Λ I a b) (y : O Λ I b c) : O Λ I a c :=
  fun L k => y L (x L k)

variable [Walk obs Λ I]
include obs

theorem of_flag {g g' : Gb P A} (e : BaseLaws obs → obs g'.ppu = obs g.ppu)
    (r : (g'.dma.running, g'.dma.start_pos, g'.dma.pos) = (g.dma.running, g.dma.start_pos, g.dma.pos)) :
    O Λ I g g' := fun L => Walk.flag (Λ := Λ) g g' (e (Walk.base I L)) r

theorem o_ppu (g : Gb P A) (p : P) (h : BaseLaws obs → obs p = obs g.ppu) :
    O Λ I g { g with ppu := p } :=
  of_flag h rfl

local macro "dstill" : tactic =>
  `(tactic| (all_goals ((repeat' split) <;> exact of_flag (fun _ => rfl) rfl)))

theorem o_take (g : Gb P A) : O Λ I g (Clock.take_ppu_irqs g) := by
  have s : (Clock.take_ppu_irqs g).counters = g.counters ∧
      (Clock.take_ppu_irqs g).ppu = (DmaPpu.irq_lines g.ppu).1 ∧ (Clock.take_ppu_irqs g).dma = g.dma := by
    unfold Clock.take_ppu_irqs
    dsimp only
    repeat' split
    all_goals exact ⟨rfl, rfl, rfl⟩
  exact of_flag (fun L => by rw [s.2.1, L.irq_lines]) (by rw [s.2.2])

theorem o_blit (g : Gb P A) : O Λ I g (Clock.count_frame g) := by
  have b : O Λ I g (Clock.blit g) := by
    have p : O Λ I g (Clock.paint_blank g) := by
      unfold Clock.paint_blank
      dsimp only
      split
      · exact o_ppu g _ (fun L => L.paint _ _)
      · exact O.refl _
    unfold Clock.blit
    dsimp only
    refine O.trans (b := if DmaPpu.lcd_on g.ppu || g.blank_lcd then Clock.paint_blank g else g) ?_
      (of_flag (fun _ => rfl) rfl)
    split
    · exact p
    · exact O.refl _
  unfold Clock.count_frame
  dsimp only
  split <;> exact b.trans (of_flag (fun _ => rfl) rfl)

theorem o_dot (g : Gb P A) : O Λ I g (Clock.dot g) := by
  have t := o_take (Λ := Λ) (I := I) ({ g with ppu := DmaPpu.dot g.ppu } : Gb P A)
  have d : O Λ I g { g with ppu := DmaPpu.dot g.ppu } := o_ppu g _ (fun L => L.dot _)
  unfold Clock.dot
  dsimp only
  generalize Clock.take_ppu_irqs { g with ppu := DmaPpu.dot g.ppu } = k at t ⊢
  have u : O Λ I { g with ppu := DmaPpu.dot g.ppu }
      (if DmaPpu.vblank_started k.ppu then Clock.count_frame k else k) := by
    split
    · exact t.trans (o_blit k)
    · exact t
  generalize (if DmaPpu.vblank_started k.ppu then Clock.count_frame k else k) = m at u ⊢
  split
  · exact d.trans u
  · exact d.trans (u.trans (of_flag (fun _ => rfl) rfl))

theorem o_tick (g : Gb P A) : O Λ I g (Clock.tick g) := by
  let x : Gb P A := { g with tick_phase := g.tick_phase + 1,
                             counters := { g.counters with ticks := g.counters.ticks + 1 } }
  let y := if x.tick_phase &&& 1 == 0 then Clock.dot x else x
  have e : Clock.tick g = (if y.tick_phase == 0 then { y with cart := y.cart.tick } else y) := rfl
  have a : O Λ I g x := (of_flag (fun _ => rfl) rfl)
  have b : O Λ I x y := by
    show O Λ I x (if x.tick_phase &&& 1 == 0 then Clock.dot x else x)
    split
    · exact o_dot _
    · exact O.refl _
  rw [e]
  split
  · exact a.trans (b.trans (of_flag (fun _ => rfl) rfl))
  · exact a.trans b

theorem o_ticks (n : Nat) (g : Gb P A) : O Λ I g (Clock.ticks_n n g) := by
  induction n generalizing g with
  | zero => exact O.refl _
  | succ n ih => exact (o_tick g).trans (ih _)

theorem o_counter (g : Gb P A) : O Λ I g (Clock.counter_t g) := by
  unfold Clock.counter_t Clock.apply_edges; dsimp only; dstill

theorem o_run (n : Nat) (g : Gb P A) : O Λ I g (Clock.run_t n g) := by
  induction n generalizing g with
  | zero => exact O.refl _
  | succ n ih =>
    have t : O Λ I g (Clock.t_cycle g) := by
      unfold Clock.t_cycle
      dsimp only
      exact (o_counter g).trans (o_ticks _ _)
    exact t.trans (ih _)

/-! ## Everything that takes no time -/

theorem o_read_plain (g : Gb P A) (a : UInt16) : O Λ I g (read_plain g a).1 := by
  unfold read_plain
  dsimp only
  split
  · exact O.refl _
  split
  · exact o_ppu g _ (fun L => L.read _ _)
  split
  · split <;> exact o_ppu g _ (fun L => L.oam_read_blocked _)
  · exact O.refl _

theorem o_cpu_read (g : Gb P A) (a : UInt16) : O Λ I g (cpu_read (Gb.Hdma.hooks) g a).1 := by
  have c : O Λ I g (Dma.conflict_read g a).1 := by
    unfold Dma.conflict_read Dma.set_oam_at
    dsimp only
    split
    · exact O.refl _
    split
    · exact o_ppu g _ (fun L => L.set_oam _ _)
    · exact O.refl _
  have u : cpu_read (Gb.Hdma.hooks) g a =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, 0xFF)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        Dma.conflict_read g a else read_plain g a) := rfl
  rw [u]
  split
  · exact O.refl _
  split
  · exact c
  · exact o_read_plain g a

theorem o_poll (g : Gb P A) : O Λ I g (Gb.Hdma.poll g) := by
  have t : O Λ I g { g with ppu := (DmaPpu.take_hdma_request g.ppu).1 } :=
    o_ppu g _ (fun L => L.take_hdma _)
  unfold Gb.Hdma.poll Gb.Hdma.take_request
  dsimp only
  split
  · exact t.trans (of_flag (fun _ => rfl) rfl)
  · exact t

theorem o_period (g : Gb P A) : O Λ I g (Gb.Hdma.hdma_period g).1 := by
  unfold Gb.Hdma.hdma_period
  exact o_ppu g _ (fun L => L.hdma_period _)

theorem o_enabled (g : Gb P A) : O Λ I g (Gb.Hdma.enabled_in_period g).1 := by
  unfold Gb.Hdma.enabled_in_period
  split
  · exact o_period g
  · exact O.refl _

theorem o_halt_exit (g : Gb P A) : O Λ I g (Gb.Hdma.halt_exit g) := by
  unfold Gb.Hdma.halt_exit
  dsimp only
  have k : ∀ c : Bool, O Λ I g (if c then (Gb.Hdma.hdma_period g).1 else g) := fun c => by
    split
    · exact o_period g
    · exact O.refl _
  generalize (DmaPpu.hdma_enabled g.ppu && g.hdma.halt_state == 0) = ask
  have k := k ask
  generalize (if ask then (Gb.Hdma.hdma_period g).1 else g) = h at k ⊢
  split <;> exact k.trans (of_flag (fun _ => rfl) rfl)

theorem o_track (g : Gb P A) : O Λ I g (Gb.Hdma.track_halt g) := by
  have p := o_poll (Λ := Λ) (I := I) g
  unfold Gb.Hdma.track_halt
  dsimp only
  generalize Gb.Hdma.poll g = q at p ⊢
  split
  · exact p.trans (of_flag (fun _ => rfl) rfl)
  split
  · exact p.trans ((o_halt_exit q).trans (of_flag (fun _ => rfl) rfl))
  · exact p.trans (of_flag (fun _ => rfl) rfl)

theorem o_check (g : Gb P A) : O Λ I g (Gb.Hdma.halt_check g) := by
  unfold Gb.Hdma.halt_check
  split
  · exact (of_flag (fun _ => rfl) rfl)
  · dsimp only
    have p := o_enabled (Λ := Λ) (I := I) g
    generalize Gb.Hdma.enabled_in_period g = q at p ⊢
    exact p.trans (of_flag (fun _ => rfl) rfl)

theorem o_hdma_write (g : Gb P A) (a : UInt16) (v : UInt8) : O Λ I g (Gb.Hdma.write g a v) := by
  have w5 : ∀ h : Gb P A, O Λ I h (Gb.Hdma.write5 h v) := fun h => by
    unfold Gb.Hdma.write5
    dsimp only
    split
    · unfold Gb.Hdma.write5_stop
      split
      · dsimp only
        split
        · exact (of_flag (fun L => L.disable_hdma _) rfl)
        · exact (of_flag (fun _ => rfl) rfl)
      · exact (of_flag (fun _ => rfl) rfl)
    · unfold Gb.Hdma.write5_new
      split
      · split
        · refine O.trans ?_ (o_poll _)
          exact (of_flag (fun L => L.enable_hdma _) rfl)
        · exact (of_flag (fun _ => rfl) rfl)
      · exact (of_flag (fun _ => rfl) rfl)
  unfold Gb.Hdma.write
  repeat' split
  all_goals first
    | exact (of_flag (fun _ => rfl) rfl)
    | exact w5 g

theorem o_lcd_on (g : Gb P A) : O Λ I g (Gb.Hdma.lcd_turned_on g) := by
  unfold Gb.Hdma.lcd_turned_on
  dsimp only
  split
  · refine O.trans ?_ (o_poll _)
    exact (of_flag (fun L => L.enable_hdma _) rfl)
  · exact O.refl _

theorem o_finish (g : Gb P A) : O Λ I g (Gb.Hdma.finish g) := by
  have s : ∀ h : Gb P A, O Λ I h (Gb.Hdma.switch_off h) := fun h => by
    unfold Gb.Hdma.switch_off
    split
    · dsimp only
      split
      · exact (of_flag (fun L => L.disable_hdma _) rfl)
      · exact (of_flag (fun _ => rfl) rfl)
    · exact O.refl _
  unfold Gb.Hdma.finish Gb.Hdma.take_request
  dsimp only
  refine O.trans ?_ (s _)
  exact (of_flag (fun L => (L.set_hdma_in_progress _ _).trans (L.take_hdma _)) rfl)

theorem o_start (g : Gb P A) (op : UInt8) : O Λ I g (Gb.Hdma.start g op) := by
  unfold Gb.Hdma.start
  exact (of_flag (fun L => L.set_hdma_in_progress _ _) rfl)

theorem o_write_if (g : Gb P A) (v : UInt8) : O Λ I g (write_if (Gb.Hdma.hooks) g v) := by
  have s : ∀ (h : Gb P A) (x : UInt32), O Λ I h (write_if_serial h x) := fun h x => by
    unfold write_if_serial; dsimp only; dstill
  have t : ∀ (h : Gb P A) (x : UInt32), O Λ I h (write_if_timer h x) := fun h x => by
    unfold write_if_timer; dsimp only; dstill
  let a : UInt32 := if g.double_speed then 2 else 1
  let k := write_if_timer (write_if_serial g a) a
  have x : O Λ I g k := (s g a).trans (t _ a)
  have y : O Λ I g { k with ppu := PpuPort.sync_ahead k.ppu a.toUInt8 } :=
    x.trans (o_ppu k _ (fun L => L.sync_ahead _ _))
  show O Λ I g { Clock.take_ppu_irqs { k with ppu := PpuPort.sync_ahead k.ppu a.toUInt8 } with
    ppu_irq_hold := 0, iflag := v &&& 0x1F }
  exact (y.trans (o_take _)).trans (of_flag (fun _ => rfl) rfl)

theorem o_joypad_write (g : Gb P A) (v : UInt8) : O Λ I g (joypad_write g v) := (of_flag (fun _ => rfl) rfl)

theorem o_write_io (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    O Λ I g (write_io (Gb.Hdma.hooks) g a v out).1 := by
  unfold write_io
  split
  · unfold write_io_low
    dsimp only
    split
    · exact o_joypad_write g v
    · exact (of_flag (fun _ => rfl) rfl)
    · exact (of_flag (fun _ => rfl) rfl)
    · exact (of_flag (fun _ => rfl) rfl)
    · exact (of_flag (fun _ => rfl) rfl)
    · exact (of_flag (fun _ => rfl) rfl)
    · exact (of_flag (fun _ => rfl) rfl)
    · exact o_write_if g v
  · unfold write_io_high
    dsimp only
    split
    · exact fun _ => Walk.start (Λ := Λ) g v
    all_goals (repeat' split)
    all_goals first
      | exact (of_flag (fun _ => rfl) rfl)
      | exact o_hdma_write g _ v
      | (unfold write_ff50; (repeat' split) <;>
          first
            | exact (of_flag (fun _ => rfl) rfl)
            | exact (of_flag (fun L => L.set_compat _ _) rfl))

theorem o_write_plain (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    O Λ I g (write_plain (Gb.Hdma.hooks) g a v out).1 := by
  have u : O Λ I g (write_unusable g a v) := by
    unfold write_unusable
    dsimp only
    split
    · have b : O Λ I g { g with ppu := (PpuPort.oam_write_blocked g.ppu).1 } :=
        o_ppu g _ (fun L => L.oam_write_blocked _)
      split
      · exact b
      · exact b.trans (of_flag (fun _ => rfl) rfl)
    · exact O.refl _
  have w : O Λ I g { g with ppu := PpuPort.write g.ppu a v } := o_ppu g _ (fun L => L.write _ _ _)
  unfold write_plain
  dsimp only
  by_cases c1 : a < 0x8000
  · rw [if_pos c1]; exact (of_flag (fun _ => rfl) rfl)
  rw [if_neg c1]
  by_cases c2 : a < 0xA000
  · rw [if_pos c2]; exact w
  rw [if_neg c2]
  by_cases c3 : a < 0xC000
  · rw [if_pos c3]; exact (of_flag (fun _ => rfl) rfl)
  rw [if_neg c3]
  by_cases c4 : a < 0xFE00
  · rw [if_pos c4]; exact (of_flag (fun _ => rfl) rfl)
  rw [if_neg c4]
  by_cases c5 : a < 0xFEA0
  · rw [if_pos c5]; exact w
  rw [if_neg c5]
  by_cases c6 : a < 0xFF00
  · rw [if_pos c6]; exact u
  rw [if_neg c6]
  split
  · exact (of_flag (fun _ => rfl) rfl)
  split
  · exact (of_flag (fun _ => rfl) rfl)
  split
  · exact (of_flag (fun _ => rfl) rfl)
  split
  · show O Λ I g (if a == 0xFF40 then Gb.Hdma.lcd_turned_on { g with ppu := PpuPort.write g.ppu a v }
        else { g with ppu := PpuPort.write g.ppu a v })
    split
    · exact w.trans (o_lcd_on _)
    · exact w
  · exact o_write_io g a v out

theorem o_cpu_write (g : Gb P A) (a : UInt16) (v : UInt8) (out : Gb.Output) :
    O Λ I g (cpu_write (Gb.Hdma.hooks) g a v out).1 := by
  have c : O Λ I g (Dma.conflict_write g a v) := by
    unfold Dma.conflict_write Dma.set_oam_at
    dsimp only
    repeat' split
    all_goals first
      | exact (of_flag (fun L => L.set_oam _ _) rfl)
      | exact (of_flag (fun _ => rfl) rfl)
  have u : cpu_write (Gb.Hdma.hooks) g a v out =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, out)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        (Dma.conflict_write g a v, out) else write_plain (Gb.Hdma.hooks) g a v out) := rfl
  rw [u]
  split
  · exact O.refl _
  split
  · exact c
  · exact o_write_plain g a v out

theorem o_step (g : Gb P A) (r : g.dma.running = true) : O Λ I g (Dma.step g) := by
  unfold Dma.step
  dsimp only
  refine O.trans (fun L => Walk.advance g L r) ?_
  generalize Dma.advance g = h
  split
  · exact of_flag (fun L => L.dma_write _ _ _) rfl
  split
  · exact fun L => Walk.finish h L
  · exact O.refl _

theorem o_begin (g : Gb P A) : O Λ I g (Dma.«begin» g) := by
  have k : O Λ I g { g with dma := { g.dma with halted_before := held g } } := (of_flag (fun _ => rfl) rfl)
  unfold Dma.«begin»
  dsimp only
  split
  · exact k
  · rename_i h
    refine k.trans (o_step _ ?_)
    cases r : g.dma.running
    · simp [r] at h
    · rfl

theorem o_during (g : Gb P A) (src : UInt16) (v : UInt8) : O Λ I g (Dma.step_during_hdma g src v) := by
  have w : ∀ h : Gb P A, O Λ I h (Dma.hdma_oam_write h src v) := fun h => by
    unfold Dma.hdma_oam_write
    dsimp only
    split
    · exact (of_flag (fun L => L.set_oam _ _) rfl)
    · exact (of_flag (fun _ => rfl) rfl)
  unfold Dma.step_during_hdma
  dsimp only
  split
  · exact O.refl _
  rename_i c
  have r : g.dma.running = true := by
    cases r : g.dma.running
    · simp [r] at c
    · rfl
  refine O.trans (fun L => Walk.advance g L r) ?_
  generalize Dma.advance g = h
  split
  · exact w h
  split
  · exact fun L => Walk.finish h L
  · exact O.refl _

theorem o_copy_byte (g : Gb P A) (b : Bool) : O Λ I g (Gb.Hdma.copy_byte g b) := by
  let g1 : Gb P A := { g with hdma := { g.hdma with src := g.hdma.src + 1 } }
  let g2 := if b then Dma.step_during_hdma g1 g.hdma.src (Gb.Hdma.read_source g g.hdma.src) else g1
  have k : O Λ I g g2 := by
    have k1 : O Λ I g g1 := (of_flag (fun _ => rfl) rfl)
    show O Λ I g (if b then _ else g1)
    split
    · exact k1.trans (o_during _ _ _)
    · exact k1
  have e : (Gb.Hdma.copy_byte g b).ppu = PpuPort.write g2.ppu (0x8000 ||| (g2.hdma.dst &&& 0x1FFF))
      (Gb.Hdma.read_source g g.hdma.src) := rfl
  refine k.trans (of_flag (fun L => by rw [e, L.write]) ?_)
  rfl

/-! ## Speed, the CPU's completion, the M-cycle -/

theorem o_reset_counter (g : Gb P A) (s : Bool) : O Λ I g (Gb.Speed.reset_counter g s) := by
  unfold Gb.Speed.reset_counter; dsimp only; dstill

theorem o_keep_prefetch (g : Gb P A) : O Λ I g (Gb.Hdma.keep_prefetch g) := by
  unfold Gb.Hdma.keep_prefetch
  dsimp only
  refine O.trans (b := { g with cpu := { g.cpu with pc := g.cpu.pc - 1 } }) ((of_flag (fun _ => rfl) rfl)) ?_
  exact (o_read_plain _ _).trans (of_flag (fun _ => rfl) rfl)

theorem o_speed_switch (g : Gb P A) : O Λ I g (Gb.Hdma.speed_switch g) := by
  have p : O Λ I g (Gb.Hdma.enabled_in_period (Gb.Hdma.poll g)).1 := (o_poll g).trans (o_enabled _)
  have mid : ∀ (k : Gb P A) (b : Bool), O Λ I g k →
      O Λ I g (if b then Gb.Hdma.keep_prefetch k else k) := fun k b h => by
    split
    · exact h.trans (o_keep_prefetch k)
    · exact h
  have fin : ∀ (k : Gb P A) (c : Bool) (x : Ratboy.Gb.Hdma), O Λ I g k →
      O Λ I g (if c then { k with hdma := x } else k) := fun k c x h => by
    split
    · exact h.trans (of_flag (fun _ => rfl) rfl)
    · exact h
  unfold Gb.Hdma.speed_switch
  exact fin _ _ _ (mid _ _ (p.trans (of_flag (fun _ => rfl) rfl)))

theorem o_after_clock (g : Gb P A) : O Λ I g (Gb.Speed.after_clock g) := by
  have sw : ∀ h : Gb P A, O Λ I h (Gb.Speed.switch_counter h) := fun h => by
    unfold Gb.Speed.switch_counter
    split
    · exact (of_flag (fun _ => rfl) rfl)
    · exact o_reset_counter h true
  unfold Gb.Speed.after_clock
  split
  · unfold Gb.Speed.after_running
    split
    · dsimp only
      split
      · refine O.trans (b := { g with switch_pause := g.switch_pause - 1, counter_reset_due := false })
          ((of_flag (fun _ => rfl) rfl)) ?_
        exact o_reset_counter _ true
      · exact (of_flag (fun _ => rfl) rfl)
    · exact (of_flag (fun _ => rfl) rfl)
  split
  · unfold Gb.Speed.after_paused
    dsimp only
    split <;> exact (of_flag (fun _ => rfl) rfl)
  split
  · exact O.refl _
  split
  · unfold Gb.Speed.switch_speed
    dsimp only
    refine (sw g).trans ((o_speed_switch _).trans ?_)
    exact (of_flag (fun L => L.set_double_speed _ _) rfl)
  · unfold Gb.Speed.enter_stop_mode
    exact (o_reset_counter g false).trans (of_flag (fun L => L.set_stopped _ _) rfl)

theorem o_ack_irq (g : Gb P A) (m : UInt8) : O Λ I g (Clock.ack_irq g m) := by
  have s : ∀ (h : Gb P A) (c : UInt32), O Λ I h (Clock.ack_serial h c) := fun h c => by
    unfold Clock.ack_serial; dsimp only; dstill
  have t : ∀ (h : Gb P A) (c : UInt32), O Λ I h (Clock.ack_timer h c) := fun h c => by
    unfold Clock.ack_timer; dsimp only; dstill
  have e : ∀ k : Gb P A, O Λ I k (if k.ppu_irq_hold != 0
      then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 } else k) := fun k => by
    split <;> exact (of_flag (fun _ => rfl) rfl)
  have u : ∀ (h k : Gb P A), O Λ I h k →
      O Λ I h (Clock.take_ppu_irqs { k with ppu := PpuPort.sync_ahead k.ppu 2 }) := fun h k x =>
    x.trans ((o_ppu k _ (fun L => L.sync_ahead _ _)).trans (o_take _))
  have v : ∀ h k : Gb P A, O Λ I h k → O Λ I h
      { (if k.ppu_irq_hold != 0 then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 }
          else k) with
        iflag := (if k.ppu_irq_hold != 0
          then { k with iflag := k.iflag ||| k.ppu_irq_hold, ppu_irq_hold := 0 } else k).iflag &&& ~~~m } :=
    fun h k x => (x.trans (e k)).trans (of_flag (fun _ => rfl) rfl)
  unfold Clock.ack_irq
  exact v _ _ (u _ _ ((s _ _).trans (t _ _)))

theorem o_complete (g : Gb P A) (data : UInt8) : O Λ I g (Clock.complete_cpu g data) := by
  have irq : O Λ I g (Clock.cpu_irq g).1 := by
    unfold Clock.cpu_irq
    dsimp only
    split
    · exact O.trans (b := { g with hdma := { g.hdma with no_irq := false } }) ((of_flag (fun _ => rfl) rfl))
        (o_check _)
    · exact (of_flag (fun _ => rfl) rfl)
  have c : O Λ I g (Clock.clock_cpu g data) := by
    unfold Clock.clock_cpu
    dsimp only
    generalize Clock.cpu_irq g = q at irq ⊢
    obtain ⟨h, l⟩ := q
    dsimp only at irq ⊢
    unfold Clock.halt_prefetched
    split <;> exact irq.trans (of_flag (fun _ => rfl) rfl)
  have a : O Λ I g (Clock.acknowledge (Clock.clock_cpu g data)) := by
    unfold Clock.acknowledge Cpu.ack
    dsimp only
    generalize Clock.clock_cpu g data = h at c ⊢
    have base : O Λ I g { h with cpu := { h.cpu with irq_ack := none } } := c.trans (of_flag (fun _ => rfl) rfl)
    split
    · exact base.trans (o_ack_irq _ _)
    · exact base
  exact a.trans (o_after_clock _)

theorem o_count_fetch (g : Gb P A) : O Λ I g (Clock.count_fetch g) := by
  unfold Clock.count_fetch; dstill

theorem o_oam_bug (g : Gb P A) (x : Cpu.Access) : O Λ I g (Clock.oam_bug g x) := by
  have b : ∀ (h : Gb P A) (a : UInt16) (k : UInt8), O Λ I h { h with ppu := DmaPpu.oam_bug h.ppu a k } :=
    fun h a k => o_ppu h _ (fun L => L.oam_bug _ _ _)
  unfold Clock.oam_bug Clock.oam_bug_access
  dsimp only
  repeat' split
  all_goals first
    | exact O.refl _
    | exact b _ _ _
    | exact (b _ _ _).trans (b _ _ _)

theorem o_cpu_access (g : Gb P A) (out : Gb.Output) : O Λ I g (Clock.cpu_access g out).1 := by
  let h := Dma.«begin» (Clock.count_fetch g)
  let pre := h.hdma.prefetched && Cpu.at_fetch h.cpu
  let h2 := if pre then Clock.take_prefetch h else h
  have a : O Λ I g h2 := by
    have x : O Λ I g h := (o_count_fetch g).trans (o_begin _)
    show O Λ I g (if pre then Clock.take_prefetch h else h)
    split
    · exact x.trans (of_flag (fun _ => rfl) rfl)
    · exact x
  have y : O Λ I h2 (Clock.access h2 (Cpu.pins g.cpu) pre out).1 := by
    unfold Clock.access
    cases Cpu.pins g.cpu with
    | read x =>
      dsimp only
      split
      · exact O.refl _
      · exact o_cpu_read _ _
    | write x v => exact o_cpu_write _ _ _ _
    | idle => exact O.refl _
  have o : ∀ k : Gb P A, O Λ I k (if k.config.model == .Dmg then Clock.oam_bug k (Cpu.pins g.cpu) else k) := by
    intro k
    split
    · exact o_oam_bug _ _
    · exact O.refl _
  exact a.trans (y.trans ((o _).trans (o_complete _ _)))

theorem o_early (g : Gb P A) : O Λ I g (Clock.dmg_early_wake g) := by
  unfold Clock.dmg_early_wake; dsimp only; dstill

theorem o_stop_wake (g : Gb P A) : O Λ I g (Gb.Speed.stop_wake g) := by
  unfold Gb.Speed.stop_wake
  split
  · exact (of_flag (fun L => L.set_stopped _ _) rfl)
  · exact O.refl _

theorem prologue_o (g : Gb P A) : O Λ I g (Clock.prologue g) := by
  have z : O Λ I { g with counters := { g.counters with cycles := g.counters.cycles + 1 } }
      (Clock.prologue g) := by
    unfold Clock.prologue
    dsimp only
    refine O.trans ?_ (o_track _)
    refine O.trans ?_ (o_stop_wake _)
    exact (of_flag (fun _ => rfl) rfl)
  exact O.trans (b := { g with counters := { g.counters with cycles := g.counters.cycles + 1 } })
    (of_flag (fun _ => rfl) rfl) z

theorem o_body (g : Gb P A) (out : Gb.Output) : O Λ I g (Clock.m_cycle_body g out).1 := by
  have p : O Λ I g (Clock.prologue g) := prologue_o g
  rw [body_unfold]
  generalize Clock.prologue g = h at p ⊢
  split
  · exact p
  split
  · exact p.trans ((o_begin h).trans (of_flag (fun _ => rfl) rfl))
  have w : O Λ I g (Clock.dmg_early_wake h) := p.trans (o_early h)
  generalize Clock.dmg_early_wake h = k at w ⊢
  split
  · exact w
  have c := o_cpu_access (Λ := Λ) (I := I) k out
  generalize Clock.cpu_access k out = q at c ⊢
  exact w.trans c

theorem o_shorten (g : Gb P A) : O Λ I g (Clock.shorten_pause g) := by
  unfold Clock.shorten_pause; dstill

theorem o_bytes_done (g : Gb P A) : O Λ I g (Clock.bytes_done g) := by
  have s := o_shorten (Λ := Λ) (I := I) g
  unfold Clock.bytes_done
  dsimp only
  split
  · exact s.trans ((o_finish _).trans (of_flag (fun _ => rfl) rfl))
  · exact s.trans (of_flag (fun _ => rfl) rfl)

theorem o_window (g : Gb P A) : O Λ I g (Clock.window g) := by
  have c : ∀ (h : Gb P A) (b : Bool), O Λ I h (Gb.Hdma.copy_if h b) := fun h b => by
    unfold Gb.Hdma.copy_if
    split
    · exact o_copy_byte h b
    · exact O.refl _
  have w : O Λ I g (Gb.Hdma.copy_window g) := by
    unfold Gb.Hdma.copy_window
    split
    · exact (o_run _ g).trans (c _ _)
    · dsimp only
      exact (o_run _ g).trans ((c _ _).trans ((o_run _ _).trans (c _ _)))
  have e : (Gb.Hdma.copy_cycle g).1 = Gb.Hdma.copy_window g := rfl
  unfold Clock.window
  generalize hq : Gb.Hdma.copy_cycle g = q
  obtain ⟨h, done⟩ := q
  have eh : h = Gb.Hdma.copy_window g := by rw [← e, hq]
  dsimp only
  rw [eh]
  split
  · exact w.trans (o_bytes_done _)
  · exact w

theorem o_hdma_cycle (g : Gb P A) : O Λ I g (Clock.hdma_cycle g) := by
  unfold Clock.hdma_cycle
  split
  · unfold Clock.resume_cycle
    let h : Gb P A := { g with hdma := { g.hdma with resume := false, copying := false } }
    let h2 := if !h.hdma.no_irq then Dma.«begin» h else h
    have a : O Λ I g h2 := by
      have s : O Λ I g h := (of_flag (fun _ => rfl) rfl)
      show O Λ I g (if !h.hdma.no_irq then Dma.«begin» h else h)
      split
      · exact s.trans (o_begin h)
      · exact s
    show O Λ I g (if h2.cpu.phase == .stopped then h2
      else Clock.run_t Clock.M_T (Clock.complete_cpu h2 h2.hdma.fetched))
    split
    · exact a
    · exact a.trans ((o_complete _ _).trans (o_run _ _))
  split
  · exact (o_run _ g).trans ((o_finish _).trans (of_flag (fun _ => rfl) rfl))
  · exact o_window g

theorem o_m_hdma (g : Gb P A) : O Λ I g (Clock.m_cycle_hdma g) := by
  unfold Clock.m_cycle_hdma
  split
  · exact o_hdma_cycle g
  · let h := Dma.«begin» (Clock.count_fetch g)
    have a : O Λ I g h := (o_count_fetch g).trans (o_begin _)
    have s : O Λ I h (Clock.service_fetch h).1 := by
      unfold Clock.service_fetch
      split
      · exact (of_flag (fun _ => rfl) rfl)
      split
      · exact o_cpu_read _ _
      · exact O.refl _
    show O Λ I g (Clock.window (Gb.Hdma.start (Clock.service_fetch h).1 (Clock.service_fetch h).2))
    generalize Clock.service_fetch h = q at s ⊢
    obtain ⟨k, d⟩ := q
    dsimp only at s ⊢
    exact a.trans (s.trans ((o_start k d).trans (o_window _)))

theorem o_m_cycle (g : Gb P A) (out : Gb.Output) : O Λ I g (Clock.m_cycle g out).1 := by
  have b := o_body (Λ := Λ) (I := I) g out
  have tail : ∀ k : Gb P A, O Λ I k (Clock.m_cycle_tail k) := fun k =>
    (of_flag (fun L => L.set_halted _ _) rfl)
  unfold Clock.m_cycle
  generalize Clock.m_cycle_body g out = q at b ⊢
  obtain ⟨h, o, ran⟩ := q
  dsimp only at b ⊢
  cases ran
  · exact b.trans ((o_m_hdma h).trans (tail _))
  · exact b.trans ((o_run _ h).trans (tail _))

/-! ## The whole cycle -/

theorem cycle_keeps (L : Λ) (g : Gb P A) (i : Input) (out : Gb.Output)
    (up : ∀ h : Gb P A, I (power_up h)) (ok : I g) : I (Gb.cycle Clock.m_cycle g i out).1 := by
  let g0 : Gb P A := { g with joypad := { g.joypad with buttons := i.buttons } }
  have c : Gb.cycle Clock.m_cycle g i out =
      (if (settle g0 i.power).2 then Clock.m_cycle (settle g0 i.power).1 out
        else (Gb.off_cycle (settle g0 i.power).1, out)) := by
    unfold Gb.cycle
    rfl
  have keep : ∀ a b : Gb P A, b.ppu = a.ppu → b.dma = a.dma → I a → I b := fun a b p d =>
    of_flag (Λ := Λ) (I := I) (fun _ => by rw [p]) (by rw [d]) L
  have s : I (settle g0 i.power).1 := by
    unfold settle
    split
    · split <;> exact keep g _ rfl rfl ok
    split
    · exact keep g _ rfl rfl ok
    · exact up g0
  rw [c]
  split
  · exact o_m_cycle _ _ L s
  · have e : (Gb.off_cycle (settle g0 i.power).1).ppu = (settle g0 i.power).1.ppu ∧
        (Gb.off_cycle (settle g0 i.power).1).dma = (settle g0 i.power).1.dma := by
      unfold Gb.off_cycle
      rw [off_ticks_others 8 (settle g0 i.power).1]
      dsimp only
      split <;> exact ⟨rfl, rfl⟩
    exact keep _ _ e.1 e.2 s

end Walk

open Walk (O)

variable {P A : Type} [MachinePpu P] [MachineApu A] {β : Type} {obs : P → β}

private instance (c : β) : Walk.Walk obs (ObsLaws obs) (fun g : Gb P A => obs g.ppu = c) where
  base L := L.toBaseLaws
  flag _ _ e _ k := e.trans k
  start _ _ k := k
  finish g L k := by
    unfold Dma.finish_dma
    dsimp only
    split <;> exact (L.set_oam_dma _ _).trans k
  advance g L _ k := by
    unfold Dma.advance
    dsimp only
    split
    · exact (L.set_oam_dma _ _).trans k
    · exact k

theorem o_m_cycle (g : Gb P A) (out : Gb.Output) (L : ObsLaws obs) :
    obs (Clock.m_cycle g out).1.ppu = obs g.ppu :=
  Walk.o_m_cycle (Λ := ObsLaws obs) (I := fun k : Gb P A => obs k.ppu = obs g.ppu) g out L rfl

theorem cycle_obs (L : ObsLaws obs) (g : Gb P A) (i : Input) (out : Gb.Output)
    (up : ∀ h : Gb P A, obs (power_up h).ppu = obs g.ppu) :
    obs (Gb.cycle Clock.m_cycle g i out).1.ppu = obs g.ppu :=
  Walk.cycle_keeps (I := fun k : Gb P A => obs k.ppu = obs g.ppu) L g i out up rfl

#print axioms cycle_obs

end Ratboy.Machine.Reach
