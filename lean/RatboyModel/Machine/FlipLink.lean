/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.LinkRealApu
import RatboyModel.Machine.FlipKeep
/-! The speed flip taken out of the CPU's access.

`set_double_speed` is the last thing an M-cycle does to the display unit (`after_clock` →
`flip_speed`), and only in a cycle that enters STOP, which shows no bus write and acknowledges no
interrupt. So the access is the access with a dictionary whose `set_double_speed`, `write` and
`sync_ahead` do nothing, followed by the flip (`access_calm`); in every other cycle
`set_double_speed` is not called (`access_noflip`). -/

namespace Ratboy.Machine.Link.Flip

open RatboyModel.Spec RatboyModel.Spec.GbMachine RatboyModel.Spec.GbCycle
  RatboyModel.Spec.GbDmaMachine RatboyModel.Spec.GbBusMachine RatboyModel.Spec.GbClock
open RatboyModel.Spec.ApuState (ApuCore)
open RatboyModel.Spec.Step (is_stopped)
open Ratboy.Gb Ratboy.Machine Ratboy.Machine.Link
open Ratboy.Cpu (Cpu)

section Generic
variable {P B : Type}

/-- The dictionary without the speed switch. -/
def noSpeed (core : GbPpuCore P) : GbPpuCore P := { core with set_double_speed := fun p _ => p }

/-- Without the speed switch, the bus write and the interrupt acknowledge's catch-up. -/
def silent (core : GbPpuCore P) : GbPpuCore P :=
  { core with set_double_speed := fun p _ => p, write := fun p _ _ => p,
              sync_ahead := fun p _ => p }

/-- The display unit's speed switch, if the speed changed from `d`. -/
def patch (core : GbPpuCore P) (d : Bool) (r : GbCore P B) : GbCore P B :=
  match r.double_speed == d with
  | true => r
  | false => { r with ppu := core.set_double_speed r.ppu r.double_speed }

theorem patch_same (core : GbPpuCore P) (d : Bool) (r : GbCore P B) (h : r.double_speed = d) :
    patch core d r = r := by
  unfold patch
  rw [h]
  cases d <;> rfl

variable (port : GbPpuPort P) (core : GbPpuCore P) (apu : GbApuOps B)

theorem ack_cpu (g : GbCore P B) : (acknowledge port core g).cpu.phase = g.cpu.phase := by
  show (ack_if port core (cpu_acked g) g.cpu.irq_ack).cpu.phase = _
  cases g.cpu.irq_ack <;> rfl

private theorem ack_noSpeed (g : GbCore P B) :
    acknowledge port (noSpeed core) g = acknowledge port core g := by
  show ack_if port (noSpeed core) (cpu_acked g) g.cpu.irq_ack =
    ack_if port core (cpu_acked g) g.cpu.irq_ack
  cases g.cpu.irq_ack <;> rfl

/-- No speed switch unless the CPU is stopped after its clock. -/
theorem complete_noflip (x : GbCore P B) (v : Nat)
    (h : is_stopped (clock_cpu port core x v).cpu.phase = false) :
    complete_cpu port core apu x v = complete_cpu port (noSpeed core) apu x v := by
  have e : clock_cpu port (noSpeed core) x v = clock_cpu port core x v := rfl
  show after_clock port core apu (reads core apu)
      (acknowledge port core (clock_cpu port core x v)) =
    after_clock port (noSpeed core) apu (reads (noSpeed core) apu)
      (acknowledge port (noSpeed core) (clock_cpu port (noSpeed core) x v))
  rw [e, ack_noSpeed]
  have s : is_stopped (acknowledge port core (clock_cpu port core x v)).cpu.phase = false := by
    rw [ack_cpu]; exact h
  generalize acknowledge port core (clock_cpu port core x v) = y at s ⊢
  show (match is_stopped y.cpu.phase with
      | true => in_stop port core apu (reads core apu) y
      | false => after_running apu y) =
    (match is_stopped y.cpu.phase with
      | true => in_stop port (noSpeed core) apu (reads (noSpeed core) apu) y
      | false => after_running apu y)
  rw [s]

private theorem counter_ds (g : GbCore P B) :
    (switch_counter apu g).double_speed = g.double_speed := by
  unfold switch_counter
  dsimp only
  cases Nat.beq (pending_irqs g) 0 <;> rfl

private theorem poll_ds (g : GbCore P B) : (poll port g).double_speed = g.double_speed := by
  unfold poll
  dsimp only
  cases port.take_hdma_result g.ppu <;> rfl

private theorem period_ds (g : GbCore P B) :
    (enabled_period port core g).double_speed = g.double_speed := by
  unfold enabled_period
  dsimp only
  cases port.hdma_enabled g.ppu <;> rfl

private theorem read_plain_ds (g : GbCore P B) (a : Nat) :
    (GbBusMachine.read_plain core g a).double_speed = g.double_speed := by
  unfold GbBusMachine.read_plain
  dsimp only
  repeat' split
  all_goals rfl

private theorem prefetch_ds (bus : GbBusReads P B)
    (h : ∀ g a, (bus.read_plain g a).double_speed = g.double_speed) (s : Bool) (x : GbCore P B) :
    (prefetch_if bus s x).double_speed = x.double_speed := by
  have back : ∀ y : GbCore P B, (pc_back y).double_speed = y.double_speed := fun y => by
    unfold pc_back
    rfl
  have noted : ∀ (y : GbCore P B) (v : Nat), (prefetch_noted y v).double_speed = y.double_speed :=
    fun y v => by
      unfold prefetch_noted
      rfl
  unfold prefetch_if
  dsimp only
  cases s
  · rfl
  · show (keep_prefetch bus x).double_speed = x.double_speed
    unfold keep_prefetch
    dsimp only
    unfold prefetch_read
    dsimp only
    rw [noted, h, back]

private theorem speed_switch_ds (g : GbCore P B) :
    (speed_switch port core (reads core apu) g).double_speed = g.double_speed := by
  have pf : ∀ (s : Bool) (x : GbCore P B),
      (prefetch_if (reads core apu) s x).double_speed = x.double_speed :=
    prefetch_ds (reads core apu) (fun g a => read_plain_ds core g a)
  have d : ∀ (s : Bool) (x : GbCore P B), (speed_drop x s).double_speed = x.double_speed :=
    fun _ _ => rfl
  have n : ∀ (s : Bool) (x : GbCore P B), (speed_note x s).double_speed = x.double_speed :=
    fun _ _ => rfl
  unfold speed_switch speed_switch_polled speed_switch_after
  rw [d, pf, n, period_ds, poll_ds]

private theorem silent_switch (g : GbCore P B) :
    speed_switch port (silent core) (reads (silent core) apu) g =
      speed_switch port core (reads core apu) g := rfl

/-- The flip is a speed switch on the silent dictionary and then the display unit's. -/
theorem after_patch (y : GbCore P B) :
    after_clock port core apu (reads core apu) y =
      patch core y.double_speed (after_clock port (silent core) apu (reads (silent core) apu) y) := by
  have ar : ∀ x : GbCore P B, (after_running apu x).double_speed = x.double_speed := fun x => by
    unfold after_running
    dsimp only
    cases GbHdma.reset_now x.switch_pause x.counter_reset_due <;> rfl
  have ap : ∀ x : GbCore P B, (after_paused x).double_speed = x.double_speed := fun x => by
    show (paused_cpu x).double_speed = x.double_speed
    unfold paused_cpu
    dsimp only
    cases GbHdma.pause_over x.switch_pause (pending_irqs x) <;> rfl
  unfold after_clock
  dsimp only
  cases is_stopped y.cpu.phase
  · exact (patch_same _ _ _ (ar y)).symm
  · show in_stop port core apu (reads core apu) y =
      patch core y.double_speed (in_stop port (silent core) apu (reads (silent core) apu) y)
    unfold in_stop
    dsimp only
    cases Nat.blt 0 y.switch_pause
    · cases y.stop_mode
      · show new_stop port core apu (reads core apu) y =
          patch core y.double_speed (new_stop port (silent core) apu (reads (silent core) apu) y)
        unfold new_stop
        dsimp only
        cases (y.cgb_mode && y.speed_armed)
        · exact (patch_same _ _ _ rfl).symm
        · show switch_speed port core apu (reads core apu) y =
            patch core y.double_speed (switch_speed port (silent core) apu (reads (silent core) apu) y)
          unfold switch_speed
          dsimp only
          rw [silent_switch]
          have d : (speed_switch port core (reads core apu) (switch_counter apu y)).double_speed =
              y.double_speed := (speed_switch_ds port core apu _).trans (counter_ds apu y)
          generalize speed_switch port core (reads core apu) (switch_counter apu y) = z at d ⊢
          unfold patch flip_speed silent
          have n : ((!z.double_speed) == y.double_speed) = false := by
            rw [d]; cases y.double_speed <;> rfl
          dsimp only
          rw [n]
      · exact (patch_same _ _ _ rfl).symm
    · exact (patch_same _ _ _ (ap y)).symm

private theorem bug_same (c c' : GbPpuCore P) (e : c.oam_bug = c'.oam_bug)
    (a : RatboyModel.Spec.State.Access) (g : GbCore P B) :
    dmg_oam_bug c a g = dmg_oam_bug c' a g := by
  have b : ∀ (x : GbCore P B) (n k : Nat), bugged c x n k = bugged c' x n k := fun x n k => by
    unfold bugged
    dsimp only
    rw [e]
  have i : ∀ (o : Option Nat) (x : GbCore P B), bug_of_idu c o x = bug_of_idu c' o x :=
    fun o x => by
      cases o
      · rfl
      · exact b _ _ _
  have q : bug_of_access c a g = bug_of_access c' a g := by
    cases a <;> first
      | rfl
      | exact b _ _ _
  show (match (g.config.cgb || (g.dma.running && Nat.blt g.dma.pos 160)) with
      | true => g
      | false => bug_of_idu c (bug_of_access c a g).cpu.idu_addr (bug_of_access c a g)) =
    (match (g.config.cgb || (g.dma.running && Nat.blt g.dma.pos 160)) with
      | true => g
      | false => bug_of_idu c' (bug_of_access c' a g).cpu.idu_addr (bug_of_access c' a g))
  rw [q, i]

private theorem access_eq (w : GbCore P B) :
    cpu_access port core apu w =
      complete_cpu port core apu
        (dmg_oam_bug core w.cpu.next
          (accessed port core apu w.cpu.next (prefetch_waits (dma_stepped port core w))
            (before_access port core w)))
        (access_data port core apu w.cpu.next (prefetch_waits (dma_stepped port core w))
          (before_access port core w)) := rfl

/-- With no interrupt acknowledged, the clocked CPU's speed switch is the only thing left. -/
theorem complete_calm (x : GbCore P B) (v : Nat)
    (h : (clock_cpu port core x v).cpu.irq_ack = none)
    (d : (clock_cpu port core x v).double_speed = x.double_speed) :
    complete_cpu port core apu x v =
      patch core x.double_speed (complete_cpu port (silent core) apu x v) := by
  have e : clock_cpu port (silent core) x v = clock_cpu port core x v := rfl
  have a : ∀ c : GbPpuCore P, acknowledge port c (clock_cpu port core x v) =
      cpu_acked (clock_cpu port core x v) := fun c => by
    show ack_if port c (cpu_acked (clock_cpu port core x v))
      (clock_cpu port core x v).cpu.irq_ack = _
    rw [h]
    rfl
  show after_clock port core apu (reads core apu)
      (acknowledge port core (clock_cpu port core x v)) =
    patch core x.double_speed (after_clock port (silent core) apu (reads (silent core) apu)
      (acknowledge port (silent core) (clock_cpu port (silent core) x v)))
  rw [e, a core, a (silent core), after_patch]
  have d' : (cpu_acked (clock_cpu port core x v)).double_speed = x.double_speed := d
  rw [d']

private theorem clock_ds (x : GbCore P B) (v : Nat) :
    (clock_cpu port core x v).double_speed = x.double_speed := by
  have p : (enabled_period port core (irq_dropped x)).double_speed = x.double_speed :=
    period_ds port core _
  have c : (checked_cycle port core x).double_speed = x.double_speed := by
    unfold checked_cycle halt_check
    dsimp only
    cases halt_checking x
    · rfl
    · show (match GbHdma.waits_hblank (irq_dropped x).hdma.request with
        | true => note_check (irq_dropped x) false
        | false => note_check (enabled_period port core (irq_dropped x))
            (enabled_high port core (irq_dropped x))).double_speed = x.double_speed
      cases GbHdma.waits_hblank (irq_dropped x).hdma.request
      · exact p
      · rfl
  show (halt_prefetched (cpu_clocked (checked_cycle port core x) v (cpu_lines port core x))
    (halt_checking x) v).double_speed = x.double_speed
  unfold halt_prefetched
  dsimp only
  generalize (((halt_checking x && _) && _)) = q
  cases q <;> exact c

/-- The CPU the clock leaves, but for the HALT bug's flag. -/
private theorem clock_cpu_of (x : GbCore P B) (v : Nat) :
    (clock_cpu port core x v).cpu.phase =
        (Step.clock x.cpu v (cpu_lines port core x)).phase ∧
      (clock_cpu port core x v).cpu.irq_ack =
        (Step.clock x.cpu v (cpu_lines port core x)).irq_ack := by
  have c : (checked_cycle port core x).cpu = x.cpu := by
    unfold checked_cycle halt_check
    dsimp only
    cases halt_checking x
    · rfl
    · show (match GbHdma.waits_hblank (irq_dropped x).hdma.request with
        | true => note_check (irq_dropped x) false
        | false => note_check (enabled_period port core (irq_dropped x))
            (enabled_high port core (irq_dropped x))).cpu = x.cpu
      cases GbHdma.waits_hblank (irq_dropped x).hdma.request
      · show (enabled_period port core (irq_dropped x)).cpu = x.cpu
        unfold enabled_period
        dsimp only
        cases port.hdma_enabled (irq_dropped x).ppu <;> rfl
      · rfl
  show (halt_prefetched (cpu_clocked (checked_cycle port core x) v (cpu_lines port core x))
      (halt_checking x) v).cpu.phase = _ ∧
    (halt_prefetched (cpu_clocked (checked_cycle port core x) v (cpu_lines port core x))
      (halt_checking x) v).cpu.irq_ack = _
  unfold halt_prefetched
  dsimp only
  generalize (((halt_checking x && _) && _)) = q
  have k : (cpu_clocked (checked_cycle port core x) v (cpu_lines port core x)).cpu =
      Step.clock x.cpu v (cpu_lines port core x) := by
    show Step.clock (checked_cycle port core x).cpu v _ = _
    rw [c]
  cases q <;> exact ⟨congrArg (·.phase) k, congrArg (·.irq_ack) k⟩

private theorem lines_lt (x : GbCore P B) : cpu_lines port core x < 256 := by
  have s : ∀ a b, shown a b < 256 := fun a b =>
    Nat.lt_of_le_of_lt (Nat.and_le_right (n := Nat.land a b) (m := 31)) (by decide)
  unfold cpu_lines
  dsimp only
  cases halt_checking x <;> exact s _ _

/-- The specification's clock of a model CPU is the model's clock. -/
private theorem step_of (c : Cpu) (v p : Nat) (hv : v < 256) (hp : p < 256) :
    Step.clock (Cpu.abs c) v p =
      Cpu.abs (Ratboy.Cpu.clock c v.toUInt8 { pending := p.toUInt8 }) := by
  have a : v.toUInt8.toNat = v := by
    show (UInt8.ofNat v).toNat = v
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hv]
  have b : p.toUInt8.toNat = p := by
    show (UInt8.ofNat p).toNat = p
    rw [UInt8.toNat_ofNat', Nat.mod_eq_of_lt hp]
  rw [Ratboy.Cpu.clock_eq]
  dsimp only
  rw [a, b]

end Generic

/-! ## The CPU's access, on a model state -/

section Access

variable {P : Type} [MachinePpu P]

/-- The access shows no write, and no clock of this CPU acknowledges an interrupt. -/
structure Calm (c : Cpu) : Prop where
  read : ∀ a v, c.next ≠ .write a v
  ack : ∀ j d i, (Ratboy.Cpu.clock { c with joypad_held := j } d i).irq_ack = none

/-- The CPU may enter STOP, or restart a stopped one. -/
def Capable (c : Cpu) : Prop := c.phase = .stopped ∨ c.phase = .exec ∧ c.opcode = 0x10

instance (c : Cpu) : Decidable (Capable c) :=
  inferInstanceAs (Decidable (c.phase = .stopped ∨ c.phase = .exec ∧ c.opcode = 0x10))

theorem capable_calm (c : Cpu) (ok : Ratboy.Cpu.StepOk c) (a : c.irq_ack = none) (h : Capable c) :
    Calm c := by
  refine ⟨ok.st h, fun j d i => ?_⟩
  unfold Ratboy.Cpu.clock
  dsimp only
  rcases h with h | ⟨h, o⟩
  · rw [h]; exact a
  · rw [h]
    dsimp only
    unfold Ratboy.Cpu.exec
    have o' : ({ c with joypad_held := j } : Cpu).opcode = 0x10 := o
    rw [Ratboy.Cpu.exec_with_10 _ _ _ _ ?h]
    case h => exact o'
    unfold Ratboy.Cpu.stop
    dsimp only
    repeat' split
    all_goals exact a

variable (wm : Gb P Ratboy.Apu.Apu)

/-- What the access of a model state leaves for the clock: the state has `wm`'s CPU (but for the
joypad latch) and speed, and the byte is a byte. -/
theorem access_state :
    let w := absGA wm
    let acc := w.cpu.next
    let pre := prefetch_waits (dma_stepped (portOf P) (coreOf P) w)
    let b := before_access (portOf P) (coreOf P) w
    let x := dmg_oam_bug (coreOf P) acc (accessed (portOf P) (coreOf P) apuRustOps acc pre b)
    let v := access_data (portOf P) (coreOf P) apuRustOps acc pre b
    (∃ j, x.cpu = Cpu.abs { wm.cpu with joypad_held := j }) ∧
      x.double_speed = w.double_speed ∧ v < 256 := by
  intro w acc pre b x v
  let h := Dma.«begin» (Clock.count_fetch wm)
  have hs : dma_stepped (portOf P) (coreOf P) (absG wm) = absG h := by
    show dma_begin (portOf P) (coreOf P) (count_fetch (absG wm)) = _
    rw [← count_fetch_link, ← dma_begin_link]
  have pw : prefetch_waits (absG h) = (h.hdma.prefetched && Cpu.at_fetch h.cpu) := by
    show (h.hdma.prefetched && Step.is_fetch (absG h).cpu.phase) = _
    rw [at_fetch_g]
  let q := h.hdma.prefetched && Cpu.at_fetch h.cpu
  let h2 := if q then Clock.take_prefetch h else h
  have bq : before_access (portOf P) (coreOf P) (absG wm) = absG h2 := by
    have e : before_access (portOf P) (coreOf P) (absG wm) =
        taken_if (prefetch_waits (dma_stepped (portOf P) (coreOf P) (absG wm)))
          (dma_stepped (portOf P) (coreOf P) (absG wm)) := rfl
    rw [e, hs, pw]
    show taken_if q (absG h) = absG (if q then Clock.take_prefetch h else h)
    cases q <;> rfl
  have k := access_link h2 (Cpu.pins wm.cpu) q {}
  have keep := FlipKeep.accessed_k wm {}
  dsimp only at keep
  have acc_eq : (absG wm).cpu.next = Cpu.absAccess (Cpu.pins wm.cpu) := (Cpu.pins_link wm.cpu).symm
  -- the same access with the sound unit of the model
  have x0 : dmg_oam_bug (coreOf P) (absG wm).cpu.next
      (accessed (portOf P) (coreOf P) (apuOf Ratboy.Apu.Apu) (absG wm).cpu.next
        (prefetch_waits (dma_stepped (portOf P) (coreOf P) (absG wm)))
        (before_access (portOf P) (coreOf P) (absG wm))) =
      absG (if (Clock.access h2 (Cpu.pins wm.cpu) q {}).1.config.model == .Dmg then
        Clock.oam_bug (Clock.access h2 (Cpu.pins wm.cpu) q {}).1 (Cpu.pins wm.cpu)
        else (Clock.access h2 (Cpu.pins wm.cpu) q {}).1) := by
    rw [hs, pw, bq, acc_eq, dmg_oam_bug_link, k.1]
  have v0 : access_data (portOf P) (coreOf P) (apuOf Ratboy.Apu.Apu) (absG wm).cpu.next
      (prefetch_waits (dma_stepped (portOf P) (coreOf P) (absG wm)))
      (before_access (portOf P) (coreOf P) (absG wm)) =
      (Clock.access h2 (Cpu.pins wm.cpu) q {}).2.1.toNat := by
    rw [hs, pw, bq, acc_eq, k.2]
  -- moved to the sound unit's specification
  have em : ∀ y : GbCore P Ratboy.Apu.Apu,
      (Nat.mapC id Ratboy.Apu.absApu y).double_speed = y.double_speed := fun _ => rfl
  have b1 : b = Nat.mapC id Ratboy.Apu.absApu (before_access (portOf P) (coreOf P) (absG wm)) :=
    Nat.GbCycle_before_access (f := id) (h := Ratboy.Apu.absApu) (absG wm)
  have p1 : pre = prefetch_waits (dma_stepped (portOf P) (coreOf P) (absG wm)) := by
    have d1 : dma_stepped (portOf P) (coreOf P) w =
        Nat.mapC id Ratboy.Apu.absApu (dma_stepped (portOf P) (coreOf P) (absG wm)) :=
      Nat.GbCycle_dma_stepped (f := id) (h := Ratboy.Apu.absApu) (absG wm)
    exact congrArg prefetch_waits d1
  have acc1 : acc = (absG wm).cpu.next := rfl
  have x1 : x = Nat.mapC id Ratboy.Apu.absApu (dmg_oam_bug (coreOf P) (absG wm).cpu.next
      (accessed (portOf P) (coreOf P) (apuOf Ratboy.Apu.Apu) (absG wm).cpu.next
        (prefetch_waits (dma_stepped (portOf P) (coreOf P) (absG wm)))
        (before_access (portOf P) (coreOf P) (absG wm)))) := by
    show dmg_oam_bug (coreOf P) acc (accessed (portOf P) (coreOf P) apuRustOps acc pre b) = _
    rw [b1, p1, acc1]
    exact (congrArg _ (Nat.GbCycle_accessed (f := id) (h := Ratboy.Apu.absApu)  _ _ _)).trans
      (Nat.GbCycle_dmg_oam_bug (f := id) (h := Ratboy.Apu.absApu) _ _)
  have v1 : v = access_data (portOf P) (coreOf P) (apuOf Ratboy.Apu.Apu) (absG wm).cpu.next
      (prefetch_waits (dma_stepped (portOf P) (coreOf P) (absG wm)))
      (before_access (portOf P) (coreOf P) (absG wm)) := by
    show access_data (portOf P) (coreOf P) apuRustOps acc pre b = _
    rw [b1, p1, acc1]
    exact Nat.GbCycle_access_data (f := id) (h := Ratboy.Apu.absApu) _ _ _
  rw [x1, x0, v1, v0]
  refine ⟨⟨_, congrArg Cpu.abs keep.1⟩, keep.2, ?_⟩
  exact UInt8.toNat_lt _

end Access

/-! ## The access and the cycle's body, any dictionaries -/

section Body
variable {P B : Type} (port : GbPpuPort P) (core : GbPpuCore P) (apu : GbApuOps B)

/-- The console's state at the CPU's clock, and the byte it reads. -/
def atClock (w : GbCore P B) : GbCore P B :=
  dmg_oam_bug core w.cpu.next
    (accessed port core apu w.cpu.next (prefetch_waits (dma_stepped port core w))
      (before_access port core w))

def byte (w : GbCore P B) : Nat :=
  access_data port core apu w.cpu.next (prefetch_waits (dma_stepped port core w))
    (before_access port core w)

/-- What the access leaves for the clock: the state has the CPU `cm` and `w`'s speed. -/
structure Facts (w : GbCore P B) (cm : Cpu) : Prop where
  cpu : ∃ j, (atClock port core apu w).cpu = Cpu.abs { cm with joypad_held := j }
  ds : (atClock port core apu w).double_speed = w.double_speed
  byte : byte port core apu w < 256

/-- With no write on the pins, the access does not use `write` or `sync_ahead`. -/
theorem silent_access (w : GbCore P B) (nw : ∀ a v, w.cpu.next ≠ .AWrite a v) :
    atClock port (silent core) apu w = atClock port core apu w ∧
      byte port (silent core) apu w = byte port core apu w := by
  have acc : ∀ (p : Bool) (y : GbCore P B),
      accessed port (silent core) apu w.cpu.next p y = accessed port core apu w.cpu.next p y ∧
        access_data port (silent core) apu w.cpu.next p y =
          access_data port core apu w.cpu.next p y ∧
        ∀ z : GbCore P B,
          dmg_oam_bug (silent core) w.cpu.next z = dmg_oam_bug core w.cpu.next z := by
    intro p y
    cases h : w.cpu.next with
    | AIdle => exact ⟨rfl, rfl, fun _ => bug_same (silent core) core rfl _ _⟩
    | ARead a => exact ⟨rfl, rfl, fun _ => bug_same (silent core) core rfl _ _⟩
    | AWrite a v => exact absurd h (nw a v)
  have pre : prefetch_waits (dma_stepped port (silent core) w) =
      prefetch_waits (dma_stepped port core w) := rfl
  have bef : before_access port (silent core) w = before_access port core w := rfl
  refine ⟨?_, ?_⟩
  · unfold atClock
    rw [pre, bef, (acc _ _).1, (acc false w).2.2]
  · unfold byte
    rw [pre, bef, (acc _ _).2.1]

theorem read_of_calm (w : GbCore P B) (cm : Cpu) (h : w.cpu.next = Cpu.absAccess cm.next)
    (calm : Calm cm) : ∀ a v, w.cpu.next ≠ .AWrite a v := by
  intro a v e
  rw [h] at e
  cases h' : cm.next with
  | read _ => rw [h'] at e; cases e
  | write x y => exact calm.read x y h'
  | idle => rw [h'] at e; cases e

/-- A calm access is the silent access and then the display unit's speed switch. -/
theorem access_calm (w : GbCore P B) (cm : Cpu) (calm : Calm cm)
    (nw : ∀ a v, w.cpu.next ≠ .AWrite a v) (f : Facts port (silent core) apu w cm) :
    cpu_access port core apu w =
      patch core w.double_speed (cpu_access port (silent core) apu w) := by
  obtain ⟨⟨j, xc⟩, xd, vl⟩ := f
  have q := silent_access port core apu w nw
  rw [q.1] at xc xd
  rw [q.2] at vl
  rw [access_eq, access_eq]
  show complete_cpu port core apu (atClock port core apu w) (byte port core apu w) =
    patch core w.double_speed
      (complete_cpu port (silent core) apu (atClock port (silent core) apu w)
        (byte port (silent core) apu w))
  rw [q.1, q.2, ← xd]
  refine complete_calm _ _ _ _ _ ?_ (clock_ds _ _ _ _)
  rw [(clock_cpu_of _ _ _ _).2, xc, step_of _ _ _ vl (lines_lt _ _ _)]
  show Option.map UInt8.toNat _ = none
  rw [calm.ack]
  rfl

/-- A cycle whose CPU cannot reach STOP never calls the display unit's speed switch. -/
theorem access_noflip (w : GbCore P B) (cm : Cpu) (cap : ¬ Capable cm)
    (f : Facts port core apu w cm) :
    cpu_access port core apu w = cpu_access port (noSpeed core) apu w := by
  obtain ⟨⟨j, xc⟩, _, vl⟩ := f
  have acc : ∀ (a : RatboyModel.Spec.State.Access) (p : Bool) (y : GbCore P B),
      accessed port (noSpeed core) apu a p y = accessed port core apu a p y ∧
        access_data port (noSpeed core) apu a p y = access_data port core apu a p y ∧
        ∀ z : GbCore P B, dmg_oam_bug (noSpeed core) a z = dmg_oam_bug core a z := by
    intro a p y
    cases a <;> exact ⟨rfl, rfl, fun _ => bug_same (noSpeed core) core rfl _ _⟩
  have pre : prefetch_waits (dma_stepped port (noSpeed core) w) =
      prefetch_waits (dma_stepped port core w) := rfl
  have bef : before_access port (noSpeed core) w = before_access port core w := rfl
  have e1 : atClock port (noSpeed core) apu w = atClock port core apu w := by
    unfold atClock
    rw [pre, bef, (acc _ _ _).1, (acc _ false w).2.2]
  have e2 : byte port (noSpeed core) apu w = byte port core apu w := by
    unfold byte
    rw [pre, bef, (acc _ _ _).2.1]
  rw [access_eq, access_eq]
  show complete_cpu port core apu (atClock port core apu w) (byte port core apu w) =
    complete_cpu port (noSpeed core) apu (atClock port (noSpeed core) apu w)
      (byte port (noSpeed core) apu w)
  rw [e1, e2]
  refine complete_noflip _ _ _ _ _ ?_
  rw [(clock_cpu_of _ _ _ _).1, xc, step_of _ _ _ vl (lines_lt _ _ _)]
  generalize hc : Ratboy.Cpu.clock _ _ _ = r
  show is_stopped (Cpu.absPhase r.phase) = false
  have n : r.phase ≠ .stopped := by
    intro h
    rw [← hc] at h
    exact cap (Ratboy.Cpu.enters_stop { cm with joypad_held := j } _ _ h)
  cases h : r.phase with
  | stopped => exact absurd h n
  | _ => rfl

/-- The same for a young console: the access is silent. -/
theorem access_young (w : GbCore P B) (cm : Cpu) (calm : Calm cm) (cap : ¬ Capable cm)
    (nw : ∀ a v, w.cpu.next ≠ .AWrite a v) (f : Facts port core apu w cm)
    (fs : Facts port (silent core) apu w cm) :
    cpu_access port core apu w = cpu_access port (silent core) apu w := by
  have e : silent (noSpeed core) = silent core := rfl
  have h := access_calm port (noSpeed core) apu w cm calm nw (e ▸ fs)
  rw [access_noflip port core apu w cm cap f, h, e]
  unfold patch
  cases ((cpu_access port (silent core) apu w).double_speed == w.double_speed) <;> rfl

/-- A clock that cannot reach STOP leaves the CPU running. -/
theorem clock_running (x : GbCore P B) (v : Nat) (cm : Cpu) (h : x.cpu = Cpu.abs cm)
    (cap : ¬ Capable cm) (hv : v < 256) :
    is_stopped (clock_cpu port core x v).cpu.phase = false := by
  rw [(clock_cpu_of _ _ _ _).1, h, step_of _ _ _ hv (lines_lt _ _ _)]
  generalize hc : Ratboy.Cpu.clock _ _ _ = r
  show is_stopped (Cpu.absPhase r.phase) = false
  have n : r.phase ≠ .stopped := by
    intro q
    rw [← hc] at q
    exact cap (Ratboy.Cpu.enters_stop cm _ _ q)
  cases q : r.phase with
  | stopped => exact absurd q n
  | _ => rfl

/-- The access does not use the speed switch. -/
theorem noSpeed_atClock (w : GbCore P B) :
    atClock port (noSpeed core) apu w = atClock port core apu w ∧
      byte port (noSpeed core) apu w = byte port core apu w := by
  have acc : ∀ (a : RatboyModel.Spec.State.Access) (p : Bool) (y : GbCore P B),
      accessed port (noSpeed core) apu a p y = accessed port core apu a p y ∧
        access_data port (noSpeed core) apu a p y = access_data port core apu a p y ∧
        ∀ z : GbCore P B, dmg_oam_bug (noSpeed core) a z = dmg_oam_bug core a z := by
    intro a p y
    cases a <;> exact ⟨rfl, rfl, fun _ => bug_same (noSpeed core) core rfl _ _⟩
  have pre : prefetch_waits (dma_stepped port (noSpeed core) w) =
      prefetch_waits (dma_stepped port core w) := rfl
  have bef : before_access port (noSpeed core) w = before_access port core w := rfl
  refine ⟨?_, ?_⟩
  · unfold atClock
    rw [pre, bef, (acc _ _ _).1, (acc _ false w).2.2]
  · unfold byte
    rw [pre, bef, (acc _ _ _).2.1]

private theorem halt_ds (g : GbCore P B) :
    (track_halt port core g).double_speed = g.double_speed := by
  have per : ∀ x : GbCore P B, (period_g core x).double_speed = x.double_speed := fun _ => rfl
  have ex : ∀ x : GbCore P B, (halt_exit port core x).double_speed = x.double_speed := fun x => by
    unfold halt_exit
    dsimp only
    cases wake_asks port x <;> rfl
  have ch : ∀ x : GbCore P B, (halt_change port core x).double_speed = x.double_speed := fun x => by
    unfold halt_change
    dsimp only
    cases (held_g x && !x.hdma.was_halted)
    · show (match (!held_g x && x.hdma.was_halted) with
          | true => halt_exit port core x
          | false => x).double_speed = x.double_speed
      cases (!held_g x && x.hdma.was_halted)
      · rfl
      · exact ex x
    · rfl
  show (note_halted (halt_change port core (poll port g))
    (held_g (poll port g))).double_speed = g.double_speed
  exact (ch _).trans (poll_ds port g)

theorem prologue_ds (g : GbCore P B) :
    (prologue port core g).double_speed = g.double_speed := by
  have sw : ∀ x : GbCore P B, (stop_wake port x).double_speed = x.double_speed := fun x => by
    unfold stop_wake
    dsimp only
    cases (x.stop_mode && !Nat.beq x.joypad.lines 15) <;> rfl
  show (track_halt port core (stop_wake port (joypad_update (counted_cycle g)))).double_speed = _
  rw [halt_ds, sw]
  rfl

private theorem stall_ds (g : GbCore P B) :
    (stall_step port core g).double_speed = g.double_speed := by
  have b : (dma_begin port core g).double_speed = g.double_speed := by
    unfold dma_begin
    dsimp only
    cases (!g.dma.running || g.dma.halted_before)
    · show (dma_step port core (noted_halt g)).double_speed = g.double_speed
      have st : ∀ x : GbCore P B, (dma_stored port core x).double_speed = x.double_speed := fun x => by
        unfold dma_stored
        dsimp only
        cases Nat.blt x.dma.pos 160
        · show (dma_end core x).double_speed = x.double_speed
          unfold dma_end
          dsimp only
          cases Nat.beq x.dma.pos 160 <;> rfl
        · show (dma_put port x).double_speed = x.double_speed
          unfold dma_put
          dsimp only
          repeat' split
          all_goals rfl
      exact (st _).trans rfl
    · rfl
  exact b

private theorem either_ds (q : Bool) (a b : GbCore P B) (n : Bool) (x : a.double_speed = n)
    (y : b.double_speed = n) :
    (match q with | true => a | false => b : GbCore P B).double_speed = n := by
  cases q
  · exact y
  · exact x

private theorem early_ds (x : GbCore P B) : (early_wake port x).double_speed = x.double_speed := by
  unfold early_wake
  dsimp only
  exact either_ds _ _ _ _ rfl (either_ds _ _ _ _ rfl rfl)

theorem woken_ds (g : GbCore P B) :
    (woken_cycle port core g).double_speed = g.double_speed := by
  have e : ∀ x : GbCore P B, (dmg_early_wake port x).double_speed = x.double_speed := fun x => by
    unfold dmg_early_wake
    dsimp only
    exact either_ds _ _ _ _ (early_ds port _) rfl
  exact (e _).trans (prologue_ds port core g)

/-- The cycle's body is its access but for the pauses, which use neither. -/
theorem body_split (core' : GbPpuCore P) (g : GbCore P B)
    (p : prologue port core' g = prologue port core g)
    (st : stall_step port core' (prologue port core g) = stall_step port core (prologue port core g))
    (wk : woken_cycle port core' g = woken_cycle port core g)
    (k : GbCore P B → GbCore P B) (kid : ∀ x : GbCore P B, x.double_speed = g.double_speed → k x = x)
    (acc : cpu_access port core apu (woken_cycle port core g) =
      k (cpu_access port core' apu (woken_cycle port core g))) :
    body_after port core apu g = k (body_after port core' apu g) := by
  have e : ∀ c : GbPpuCore P, body_after port c apu g =
      (match (prologue port c g).hdma.copying with
        | true => prologue port c g
        | false => match Nat.blt 0 (prologue port c g).stall with
          | true => stall_step port c (prologue port c g)
          | false => match serves (woken_cycle port c g) with
            | true => woken_cycle port c g
            | false => cpu_access port c apu (woken_cycle port c g)) := fun _ => rfl
  rw [e, e, p, wk]
  cases (prologue port core g).hdma.copying
  · show (match Nat.blt 0 (prologue port core g).stall with
        | true => stall_step port core (prologue port core g)
        | false => match serves (woken_cycle port core g) with
          | true => woken_cycle port core g
          | false => cpu_access port core apu (woken_cycle port core g)) =
      k (match Nat.blt 0 (prologue port core g).stall with
        | true => stall_step port core' (prologue port core g)
        | false => match serves (woken_cycle port core g) with
          | true => woken_cycle port core g
          | false => cpu_access port core' apu (woken_cycle port core g))
    rw [st]
    cases Nat.blt 0 (prologue port core g).stall
    · show (match serves (woken_cycle port core g) with
          | true => woken_cycle port core g
          | false => cpu_access port core apu (woken_cycle port core g)) =
        k (match serves (woken_cycle port core g) with
          | true => woken_cycle port core g
          | false => cpu_access port core' apu (woken_cycle port core g))
      cases serves (woken_cycle port core g)
      · exact acc
      · exact (kid _ (woken_ds port core g)).symm
    · exact (kid _ ((stall_ds port core _).trans (prologue_ds port core g))).symm
  · exact (kid _ (prologue_ds port core g)).symm

end Body


end Ratboy.Machine.Link.Flip
