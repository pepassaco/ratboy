-- @GbClock.ticks_n
@[simp] theorem GbClock_ticks_n (n : Nat) (x3 : GbCore P A) :
    GbClock.ticks_n n xB cB oB (mapC f h x3) = mapC f h (GbClock.ticks_n n xA cA oA x3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold GbClock.ticks_n
    rw [ih]
    exact GbClock_tick _

-- @GbBusMachine.reads
/-- The bus reads of the mapped state agree too. -/
instance reads_nat : Reads f h (GbBusMachine.reads cA oA) (GbBusMachine.reads cB oB) :=
  { other := fun g a => by simp [GbBusMachine.reads]
    plain := fun g a => by simp [GbBusMachine.reads]
    result := fun g a => by simp [GbBusMachine.reads] }

-- @GbClock.early_wake
/-- `early_wake` with the interrupt's age taken as a number: rewriting the age in place would make
the kernel compute with its 2^64. -/
private def early_woken {X : Type} (g : GbCore P X) (age : Nat) : GbCore P X :=
  cond (g.config.cgb || Nat.blt g.halt_cycles 2 || Nat.beq (pending g.ie g.iflag) 0) g
    (cond (Nat.ble 2 age && Nat.blt age 4)
      { g with cpu := clock g.cpu 255 (pending g.ie g.iflag) } g)

private theorem early_wake_eq {X : Type} (x0 : GbPpuPort P) (g : GbCore P X) :
    GbClock.early_wake x0 g = early_woken g (GbClock.irq_age x0 g) := by
  have e : GbClock.early_wake x0 g =
      (match (g.config.cgb || Nat.blt g.halt_cycles 2 || Nat.beq (pending g.ie g.iflag) 0) with
        | true => g
        | false => (match (Nat.ble 2 (GbClock.irq_age x0 g) && Nat.blt (GbClock.irq_age x0 g) 4) with
          | true => { g with cpu := clock g.cpu 255 (pending g.ie g.iflag) }
          | false => g)) := by
    unfold GbClock.early_wake
    rfl
  rw [e]
  unfold early_woken
  generalize GbClock.irq_age x0 g = q
  generalize (g.config.cgb || Nat.blt g.halt_cycles 2 || Nat.beq (pending g.ie g.iflag) 0) = c
  generalize (Nat.ble 2 q && Nat.blt q 4) = d
  generalize ({ g with cpu := clock g.cpu 255 (pending g.ie g.iflag) } : GbCore P X) = w
  cases c <;> cases d <;> rfl

private theorem early_woken_nat (g : GbCore P A) (q : Nat) :
    early_woken (mapC f h g) q = mapC f h (early_woken g q) := by
  unfold early_woken
  simp only [mapC_config, mapC_halt_cycles, mapC_ie, mapC_iflag, mapC_cpu]
  cases (g.config.cgb || Nat.blt g.halt_cycles 2 || Nat.beq (pending g.ie g.iflag) 0) <;>
    cases (Nat.ble 2 q && Nat.blt q 4) <;> simp only [cond_true, cond_false] <;> rfl

@[simp] theorem GbClock_early_wake (x1 : GbCore P A) :
    GbClock.early_wake xB (mapC f h x1) = mapC f h (GbClock.early_wake xA x1) := by
  rw [early_wake_eq, early_wake_eq, GbClock_irq_age, early_woken_nat]

-- @GbClock.run_t
@[simp] theorem GbClock_run_t (n : Nat) (x3 : GbCore P A) :
    GbClock.run_t n xB cB oB (mapC f h x3) = mapC f h (GbClock.run_t n xA cA oA x3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold GbClock.run_t
    rw [ih]
    exact GbClock_t_cycle _

-- @end
/-! ## The whole cycle -/

section
open RatboyModel.Spec.GbCycle

variable (uA : GbCore P A → GbCore P A) (uB : GbCore Q B → GbCore Q B)
  (hu : ∀ s, uB (mapC f h s) = mapC f h (uA s))

include hu in
private theorem settled_nat (s : GbCore P A) (power : Bool) :
    GbCycle.settled uB (mapC f h s) power = mapC f h (GbCycle.settled uA s power) := by
  have e : ∀ {R X : Type} (u : GbCore R X → GbCore R X) (t : GbCore R X),
      GbCycle.settled u t power = (match t.powered with
        | true => (match power with | true => t | false => GbCycle.cut t)
        | false => (match power with | true => u t | false => t)) := fun _ _ => rfl
  rw [e, e, mapC_powered]
  cases s.powered <;> cases power
  · rfl
  · exact hu s
  · exact GbCycle_cut s
  · rfl

include hu in
/-- **`cycle` commutes with the change of chips**, given that powering up does. -/
theorem cycle_nat (g : GbCore P A) (buttons : Nat) (power : Bool) :
    GbCycle.cycle xB cB oB uB (mapC f h g) buttons power =
      mapC f h (GbCycle.cycle xA cA oA uA g buttons power) := by
  have u : ∀ {R X : Type} (x : GbPpuPort R) (c : GbPpuCore R) (o : GbApuOps X)
      (up : GbCore R X → GbCore R X) (t : GbCore R X),
      GbCycle.cycle x c o up t buttons power =
        GbCycle.powered_cycle x c o power (GbCycle.settled up (GbCycle.buttons_set t buttons) power) :=
    fun _ _ _ _ _ => rfl
  rw [u, u, GbCycle_buttons_set, settled_nat uA uB hu]
  exact GbCycle_powered_cycle _ _

include hu in
/-- The serial byte a cycle starts to send does not depend on the chips' states. -/
theorem cycle_sent_nat [CoreAgrees f cA cB] [PortAgrees f xA xB] (g : GbCore P A) (buttons : Nat)
    (power : Bool) :
    GbCycle.cycle_sent xB cB uB (mapC f h g) buttons power =
      GbCycle.cycle_sent xA cA uA g buttons power := by
  cases power
  · rfl
  have u : ∀ {R X : Type} (x : GbPpuPort R) (c : GbPpuCore R) (up : GbCore R X → GbCore R X)
      (t : GbCore R X), GbCycle.cycle_sent x c up t buttons true =
        GbCycle.m_cycle_sent x c (GbCycle.settled up (GbCycle.buttons_set t buttons) true) :=
    fun _ _ _ _ => rfl
  rw [u, u, GbCycle_buttons_set, settled_nat uA uB hu]
  exact GbCycle_m_cycle_sent _

include hu in
/-- `cycle` with the picture switch commutes too. -/
theorem cycle_video_nat (g : GbCore P A) (buttons : Nat) (power video : Bool) :
    GbCycle.cycle_video xB cB oB uB (mapC f h g) buttons power video =
      mapC f h (GbCycle.cycle_video xA cA oA uA g buttons power video) := by
  have u : ∀ {R X : Type} (x : GbPpuPort R) (c : GbPpuCore R) (o : GbApuOps X)
      (up : GbCore R X → GbCore R X) (t : GbCore R X),
      GbCycle.cycle_video x c o up t buttons power video =
        GbCycle.powered_cycle x c o power (GbCycle.switched x c
          (GbCycle.settled up (GbCycle.buttons_set t buttons) power) power video) :=
    fun _ _ _ _ _ => rfl
  rw [u, u, GbCycle_buttons_set, settled_nat uA uB hu, GbCycle_switched]
  exact GbCycle_powered_cycle _ _

end

#print axioms cycle_nat
#print axioms cycle_sent_nat
#print axioms cycle_video_nat

end Ratboy.Machine.Link.Nat
