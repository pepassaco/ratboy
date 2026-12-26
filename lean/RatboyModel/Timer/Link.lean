/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Timer
import RatboyModel.Cpu.KernelRfl
import RatboyModel.Spec.GbTimer
/-! The timer model is the specification. `crates/gb/src/timer.rt` is proved equal to
`crates/gb/specs/GbTimer.antt` (exported to `RatboyModel.Spec.GbTimer`); the theorems here prove
the model equal to the same. `absTimer`/`absEdges` are the Lean twins of `specs/GbAbs.antt`. -/

namespace Ratboy.Timer

open RatboyModel
open RatboyModel.Prelude
open RatboyModel.Spec

def absReload : Reload → GbTimer.GbReload
  | .Idle => .RIdle | .Overflowed => .ROverflowed | .Reloaded => .RReloaded

def absTimer (t : Timer) : GbTimer.TimerCore :=
  { counter := t.counter.toNat, tima := t.tima.toNat, tma := t.tma.toNat, tac := t.tac.toNat,
    reload := absReload t.reload, reload_t := t.reload_t.toNat, irq_sent := t.irq_sent }

def absEdges (e : Edges) : GbTimer.EdgesCore :=
  { irq := e.irq, apu_fall := e.apu_fall, apu_rise := e.apu_rise, serial_fall := e.serial_fall }

/-! ## Numbers -/

private theorem and8 (x y : UInt8) : (x &&& y).toNat = Nat.land x.toNat y.toNat := by
  rw [UInt8.toNat_and]; rfl
private theorem and16 (x y : UInt16) : (x &&& y).toNat = Nat.land x.toNat y.toNat := by
  rw [UInt16.toNat_and]; rfl
private theorem beq8 (x y : UInt8) : (x == y) = Nat.beq x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt8.toNat_inj]
private theorem beq16 (x y : UInt16) : (x == y) = Nat.beq x.toNat y.toNat := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt16.toNat_inj]
private theorem bne8 (x y : UInt8) : (x != y) = !Nat.beq x.toNat y.toNat := by
  show (!(x == y)) = _; rw [beq8]
private theorem bne16 (x y : UInt16) : (x != y) = !Nat.beq x.toNat y.toNat := by
  show (!(x == y)) = _; rw [beq16]

private theorem nat_all : ∀ (n : Nat) (f : (i : Nat) → i < n → Bool), Nat.all n f = true →
    ∀ i (h : i < n), f i h = true := by
  intro n
  induction n with
  | zero => intro _ _ i h; exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
    intro f hf i h
    rw [Nat.all_succ, Bool.and_eq_true] at hf
    by_cases e : i = n
    · subst e; exact hf.2
    · exact ih _ hf.1 i (by omega)

/-- Core's lemmas about `~~~` bring in `Classical.choice`; the kernel checks all 65,536 values. -/
private theorem not16_all : Nat.all 256 (fun h _ => Nat.all 256 (fun l _ =>
    Nat.beq (~~~(UInt16.ofNat (h * 256 + l))).toNat (65535 - (h * 256 + l)))) = true := by
  kernel_rfl

theorem not16 (x : UInt16) : (~~~x).toNat = 65535 - x.toNat := by
  have hx := x.toNat_lt
  have a := nat_all _ _ not16_all (x.toNat / 256) (by omega)
  have b := nat_all _ _ a (x.toNat % 256) (by omega)
  have e : x.toNat / 256 * 256 + x.toNat % 256 = x.toNat := by omega
  rw [e, UInt16.ofNat_toNat] at b
  exact Nat.eq_of_beq_eq_true b

/-! ## The functions -/

theorem tac_bit_abs (tac : UInt8) : (tac_bit tac).toNat = GbTimer.tac_bit tac.toNat := by
  have h : (tac &&& 3).toNat = Nat.land tac.toNat 3 := by rw [and8]; rfl
  have hk : Nat.land tac.toNat 3 < 4 := Nat.lt_succ_of_le Nat.and_le_right
  unfold tac_bit GbTimer.tac_bit
  dsimp only
  rw [h]
  generalize Nat.land tac.toNat 3 = k at hk ⊢
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl

theorem apu_bit_abs (d : Bool) : (apu_bit d).toNat = GbTimer.apu_bit d := by cases d <;> rfl
theorem serial_bit_abs (f : Bool) : (serial_bit f).toNat = GbTimer.serial_bit f := by cases f <;> rfl

theorem power_on_abs (c : UInt16) : absTimer (Timer.power_on c) =
    { counter := c.toNat, tima := 0, tma := 0, tac := 0, reload := .RIdle, reload_t := 0,
      irq_sent := false } := rfl

theorem div_abs (t : Timer) : t.div.toNat = GbTimer.div (absTimer t) := by
  have := t.counter.toNat_lt
  show ((t.counter >>> 8).toUInt8).toNat = t.counter.toNat / 256
  simp [UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; omega

theorem signal_abs (c : UInt16) (tac : UInt8) : signal c tac = GbTimer.signal c.toNat tac.toNat := by
  have a : (tac &&& 4 != 0) = !Nat.beq (Nat.land tac.toNat 4) 0 := by rw [bne8, and8]; rfl
  have b : (c &&& tac_bit tac != 0) =
      !Nat.beq (Nat.land c.toNat (GbTimer.tac_bit tac.toNat)) 0 := by
    rw [bne16, and16, tac_bit_abs]; rfl
  unfold signal GbTimer.signal
  rw [a, b]

theorem increment_abs (t : Timer) : absTimer t.increment = GbTimer.increment (absTimer t) := by
  obtain ⟨c, tima, tma, tac, r, rt, sent⟩ := t
  have e : (tima == 0xFF) = Nat.beq tima.toNat 255 := beq8 _ _
  have s : (tima + 1).toNat = (tima.toNat + 1) % 256 := by simp [UInt8.toNat_add]
  unfold Timer.increment GbTimer.increment
  show absTimer (if (tima == 0xFF) = true then _ else _) =
    (match Nat.beq tima.toNat 255 with | true => _ | false => _)
  rw [← e]
  cases tima == 0xFF with
  | true => rfl
  | false =>
    show _ = ({ counter := c.toNat, tima := (tima.toNat + 1) % 256, tma := tma.toNat,
                tac := tac.toNat, reload := absReload r, reload_t := rt.toNat,
                irq_sent := sent } : GbTimer.TimerCore)
    rw [← s]; rfl

theorem step_reload_abs (t : Timer) :
    absTimer t.step_reload.1 = GbTimer.step_reload (absTimer t) ∧
    t.step_reload.2 = GbTimer.reload_irq (absTimer t) := by
  obtain ⟨c, tima, tma, tac, r, rt, sent⟩ := t
  have lf : (rt - 1).toNat = (rt.toNat + 255) % 256 := by
    have := rt.toNat_lt
    simp only [UInt8.toNat_sub, UInt8.toNat_one]; omega
  have z : (rt - 1 == 0) = Nat.beq ((rt.toNat + 255) % 256) 0 := by rw [beq8, lf]; rfl
  cases r with
  | Idle => exact ⟨rfl, rfl⟩
  | Overflowed =>
    unfold Timer.step_reload
    dsimp only [GbTimer.step_reload, GbTimer.reload_irq, GbTimer.overflowed, GbTimer.reloaded,
      GbTimer.left, absTimer, absReload]
    rw [← z]
    cases h : (rt - 1 == 0) <;> simp only [h, ↓reduceIte, Bool.false_eq_true, ← lf] <;>
      first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, rfl⟩ | exact ⟨rfl, trivial⟩ | trivial | rfl
  | Reloaded =>
    unfold Timer.step_reload
    dsimp only [GbTimer.step_reload, GbTimer.reload_irq, GbTimer.overflowed, GbTimer.reloaded,
      GbTimer.left, absTimer, absReload]
    rw [← z]
    cases h : (rt - 1 == 0) <;> simp only [h, ↓reduceIte, Bool.false_eq_true, ← lf] <;>
      first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, rfl⟩ | exact ⟨rfl, trivial⟩ | trivial | rfl

private theorem succ16 (c : UInt16) : (c + 1).toNat = (c.toNat + 1) % 65536 := by
  simp [UInt16.toNat_add]

theorem step_count_abs (t : Timer) : absTimer t.step_count = GbTimer.step_count (absTimer t) := by
  have s := succ16 t.counter
  have a : signal t.counter t.tac = GbTimer.signal (absTimer t).counter (absTimer t).tac :=
    signal_abs _ _
  have b : signal (t.counter + 1) t.tac =
      GbTimer.signal (GbTimer.advanced (absTimer t)) (absTimer t).tac := by
    rw [signal_abs, s]; rfl
  have w : absTimer { t with counter := t.counter + 1 } =
      { absTimer t with counter := GbTimer.advanced (absTimer t) } := by
    show _ = { absTimer t with counter := (t.counter.toNat + 1) % 65536 }
    rw [← s]; rfl
  unfold Timer.step_count GbTimer.step_count
  dsimp only
  rw [a, b]
  cases GbTimer.signal (absTimer t).counter (absTimer t).tac &&
      !GbTimer.signal (GbTimer.advanced (absTimer t)) (absTimer t).tac with
  | true =>
    show absTimer (Timer.increment { t with counter := t.counter + 1 }) = GbTimer.increment _
    rw [increment_abs, w]
  | false => exact w

/-- One T-cycle: state and edges. -/
theorem tick_abs (t : Timer) (apu serial : UInt16) :
    absTimer (t.tick apu serial).1 = GbTimer.tick (absTimer t) ∧
    absEdges (t.tick apu serial).2 = GbTimer.tick_edges (absTimer t) apu.toNat serial.toNat := by
  have r := step_reload_abs t
  have s := succ16 t.counter
  have adv : GbTimer.advanced (absTimer t) = (t.counter + 1).toNat := s.symm
  have m : ∀ x y k : UInt16, (x &&& ~~~y &&& k != 0) =
      !Nat.beq (Nat.land (Nat.land x.toNat (65535 - y.toNat)) k.toNat) 0 := by
    intro x y k
    rw [bne16, and16, and16, not16]; rfl
  refine ⟨?_, ?_⟩
  · show absTimer (t.step_reload.1.step_count) = GbTimer.step_count (GbTimer.step_reload (absTimer t))
    rw [step_count_abs, r.1]
  · dsimp only [GbTimer.tick_edges, GbTimer.inv16]
    rw [adv]
    show ({ irq := t.step_reload.2, apu_fall := _, apu_rise := _, serial_fall := _ } :
      GbTimer.EdgesCore) = _
    dsimp only [Timer.tick]
    rw [r.2, m, m, m]; rfl

theorem glitch_abs (t : Timer) :
    absTimer t.glitch_increment.1 = GbTimer.glitch (absTimer t) ∧
    t.glitch_increment.2 = GbTimer.glitch_irq (absTimer t) := by
  obtain ⟨c, tima, tma, tac, r, rt, sent⟩ := t
  have e : (tima == 0xFF) = Nat.beq tima.toNat 255 := beq8 _ _
  have s : (tima + 1).toNat = (tima.toNat + 1) % 256 := by simp [UInt8.toNat_add]
  unfold Timer.glitch_increment
  dsimp only [GbTimer.glitch, GbTimer.glitch_irq, absTimer]
  rw [← e]
  cases h : (tima == 0xFF) <;> simp only [h, ↓reduceIte, Bool.false_eq_true, ← s] <;>
    first | exact ⟨rfl, rfl⟩ | exact ⟨trivial, rfl⟩ | exact ⟨rfl, trivial⟩ | trivial | rfl

private theorem enabled_eq (t : Timer) : (t.tac &&& 4 != 0) = GbTimer.enabled (absTimer t) := by
  show _ = !Nat.beq (Nat.land t.tac.toNat 4) 0
  rw [bne8, and8]; rfl

private theorem owed_eq (t : Timer) :
    (t.reload == .Overflowed && !t.irq_sent) = GbTimer.owed (absTimer t) := by
  obtain ⟨c, tima, tma, tac, r, rt, sent⟩ := t
  cases r <;> rfl

private theorem selected_eq (t : Timer) (tac : UInt8) :
    (t.counter &&& tac_bit tac != 0) = GbTimer.selected (absTimer t) tac.toNat := by
  show _ = !Nat.beq (Nat.land t.counter.toNat (GbTimer.tac_bit tac.toNat)) 0
  rw [bne16, and16, tac_bit_abs]; rfl

/-- A write to DIV. -/
theorem write_div_abs (t : Timer) (apu serial : UInt16) :
    absTimer (t.write_div apu serial).1 = GbTimer.write_div (absTimer t) ∧
    absEdges (t.write_div apu serial).2 =
      GbTimer.write_div_edges (absTimer t) apu.toNat serial.toNat := by
  have f : ∀ x y : UInt16, (x &&& y != 0) = !Nat.beq (Nat.land x.toNat y.toNat) 0 := by
    intro x y; rw [bne16, and16]; rfl
  have en := enabled_eq t
  have ow := owed_eq t
  have se := selected_eq t t.tac
  -- the two steps: the owed interrupt, then the glitch increment
  let marked : Timer := if (t.tac &&& 4 != 0 && (t.reload == .Overflowed && !t.irq_sent)) = true
    then { t with irq_sent := true } else t
  have mk : absTimer marked = GbTimer.div_marked (absTimer t) := by
    unfold GbTimer.div_marked
    dsimp only [marked]
    rw [← en, ← ow]
    cases t.tac &&& 4 != 0 && (t.reload == .Overflowed && !t.irq_sent) <;> rfl
  have mtac : marked.tac = t.tac := by dsimp only [marked]; split <;> rfl
  have mcounter : marked.counter = t.counter := by dsimp only [marked]; split <;> rfl
  have g := glitch_abs marked
  have state : (t.write_div apu serial).1 =
      { (if (t.tac &&& 4 != 0 && (t.counter &&& tac_bit t.tac != 0)) = true
          then marked.glitch_increment.1 else marked) with counter := 0 } := by
    dsimp only [marked]
    unfold Timer.write_div
    cases t.tac &&& 4 != 0 <;> cases h : (t.reload == .Overflowed && !t.irq_sent) <;>
      cases h2 : (t.counter &&& tac_bit t.tac != 0) <;> simp [h, h2]
  have edges : (t.write_div apu serial).2 =
      { irq := t.tac &&& 4 != 0 && ((t.reload == .Overflowed && !t.irq_sent) ||
            (t.counter &&& tac_bit t.tac != 0 && marked.glitch_increment.2)),
        apu_fall := t.counter &&& apu != 0,
        serial_fall := t.counter &&& serial != 0 } := by
    dsimp only [marked]
    unfold Timer.write_div
    cases t.tac &&& 4 != 0 <;> cases h : (t.reload == .Overflowed && !t.irq_sent) <;>
      cases h2 : (t.counter &&& tac_bit t.tac != 0) <;> simp [h, h2]
  refine ⟨?_, ?_⟩
  · rw [state]
    show { absTimer (if _ then marked.glitch_increment.1 else marked) with counter := 0 } =
      { GbTimer.div_ticked (absTimer t) with counter := 0 }
    have : absTimer (if (t.tac &&& 4 != 0 && (t.counter &&& tac_bit t.tac != 0)) = true
        then marked.glitch_increment.1 else marked) = GbTimer.div_ticked (absTimer t) := by
      unfold GbTimer.div_ticked
      dsimp only
      rw [← en, show GbTimer.selected (absTimer t) (absTimer t).tac = (t.counter &&& tac_bit t.tac != 0) from se.symm, ← mk, ← g.1]
      cases t.tac &&& 4 != 0 && (t.counter &&& tac_bit t.tac != 0) <;> rfl
    rw [this]
  · rw [edges]
    unfold GbTimer.write_div_edges
    dsimp only
    rw [← en, ← ow, show GbTimer.selected (absTimer t) (absTimer t).tac = (t.counter &&& tac_bit t.tac != 0) from se.symm,
      ← mk, ← g.2, show (absTimer t).counter = t.counter.toNat from rfl, ← f, ← f]
    rfl

theorem reset_counter_abs (t : Timer) (apu serial : UInt16) :
    absTimer (t.reset_counter apu serial).1 = GbTimer.write_div (absTimer t) ∧
    absEdges (t.reset_counter apu serial).2 =
      GbTimer.write_div_edges (absTimer t) apu.toNat serial.toNat :=
  write_div_abs t apu serial

theorem speed_switch_reset_abs (t : Timer) (apu serial : UInt16) :
    absTimer (t.speed_switch_reset apu serial).1 = GbTimer.speed_switch_reset (absTimer t) ∧
    absEdges (t.speed_switch_reset apu serial).2 =
      GbTimer.speed_switch_edges (absTimer t) apu.toNat serial.toNat := by
  have extra : (if 5 ≤ (t.tac &&& 7) then
        t.counter &&& ((tac_bit t.tac <<< 1) - 1) == tac_bit t.tac - 4 else false) =
      GbTimer.switch_extra (absTimer t) := by
    have h5 : decide (5 ≤ (t.tac &&& 7)) = Nat.ble 5 (Nat.land t.tac.toNat 7) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq, UInt8.le_iff_toNat_le, and8]; rfl
    have bit : 8 ≤ (tac_bit t.tac).toNat ∧ (tac_bit t.tac).toNat ≤ 512 := by
      rw [tac_bit_abs]
      have hk : Nat.land t.tac.toNat 3 < 4 := Nat.lt_succ_of_le Nat.and_le_right
      unfold GbTimer.tac_bit
      dsimp only
      generalize Nat.land t.tac.toNat 3 = k at hk ⊢
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ => decide
    have p : ((tac_bit t.tac <<< 1) - 1).toNat = (GbTimer.tac_bit t.tac.toNat * 2) % 65536 - 1 := by
      have s : (tac_bit t.tac <<< 1).toNat = (tac_bit t.tac).toNat * 2 := by
        rw [UInt16.toNat_shiftLeft, show (1 : UInt16).toNat % 16 = 1 from rfl, Nat.shiftLeft_eq]
        omega
      rw [← tac_bit_abs]
      simp only [UInt16.toNat_sub, s, UInt16.toNat_one]
      omega
    have q : (tac_bit t.tac - 4).toNat = GbTimer.tac_bit t.tac.toNat - 4 := by
      rw [← tac_bit_abs]
      simp only [UInt16.toNat_sub, show (4 : UInt16).toNat = 4 from rfl]
      omega
    unfold GbTimer.switch_extra
    show _ = (Nat.ble 5 (Nat.land t.tac.toNat 7) &&
      Nat.beq (Nat.land t.counter.toNat ((GbTimer.tac_bit t.tac.toNat * 2) % 65536 - 1))
        (GbTimer.tac_bit t.tac.toNat - 4))
    rw [← h5, ← p, ← q, ← and16, ← beq16]
    by_cases h : 5 ≤ (t.tac &&& 7)
    · simp [h]
    · simp [h]
  have g := glitch_abs t
  let ticked : Timer := if GbTimer.switch_extra (absTimer t) = true then t.glitch_increment.1 else t
  have tk : absTimer ticked = GbTimer.switch_ticked (absTimer t) := by
    unfold GbTimer.switch_ticked
    dsimp only [ticked]
    rw [← g.1]
    cases GbTimer.switch_extra (absTimer t) <;> rfl
  have shape : t.speed_switch_reset apu serial =
      ((ticked.write_div apu serial).1,
        { irq := (GbTimer.switch_extra (absTimer t) && t.glitch_increment.2) ||
              (ticked.write_div apu serial).2.irq,
          apu_fall := (ticked.write_div apu serial).2.apu_fall,
          serial_fall := (ticked.write_div apu serial).2.serial_fall }) := by
    dsimp only [ticked]
    rw [← extra]
    unfold Timer.speed_switch_reset
    dsimp only
    cases (if 5 ≤ (t.tac &&& 7) then
        t.counter &&& ((tac_bit t.tac <<< 1) - 1) == tac_bit t.tac - 4 else false) <;> rfl
  have d := write_div_abs ticked apu serial
  have rise : (ticked.write_div apu serial).2.apu_rise = false := by
    unfold Timer.write_div; rfl
  refine ⟨?_, ?_⟩
  · rw [shape]
    show absTimer (ticked.write_div apu serial).1 = GbTimer.write_div (GbTimer.switch_ticked _)
    rw [d.1, tk]
  · rw [shape]
    unfold GbTimer.speed_switch_edges
    dsimp only
    rw [← tk, ← d.2, ← g.2]
    simp only [absEdges, rise]

theorem write_tima_abs (t : Timer) (v : UInt8) :
    absTimer (t.write_tima v) = GbTimer.write_tima (absTimer t) v.toNat := by
  obtain ⟨c, tima, tma, tac, r, rt, sent⟩ := t
  cases r <;> rfl

theorem write_tma_abs (t : Timer) (v : UInt8) :
    absTimer (t.write_tma v) = GbTimer.write_tma (absTimer t) v.toNat := by
  obtain ⟨c, tima, tma, tac, r, rt, sent⟩ := t
  cases r <;> rfl

theorem read_tac_abs (t : Timer) : t.read_tac.toNat = GbTimer.read_tac (absTimer t) := by
  show (0xF8 ||| t.tac).toNat = Nat.lor 248 t.tac.toNat
  rw [UInt8.toNat_or]; rfl

/-- `agb_tac_tick` is the specification's `agb_tick`. -/
theorem agb_tick_abs (old new : UInt8) (c : UInt16) :
    agb_tac_tick old new c = GbTimer.agb_tick old.toNat new.toNat c.toNat := by
  have f : ∀ x y : UInt16, (x &&& y != 0) = !Nat.beq (Nat.land x.toNat y.toNat) 0 := by
    intro x y; rw [bne16, and16]; rfl
  have o : (c &&& tac_bit old != 0) = GbTimer.counter_bit c.toNat (GbTimer.tac_bit old.toNat) := by
    rw [f, tac_bit_abs]; rfl
  have n : (c &&& tac_bit new != 0) = GbTimer.counter_bit c.toNat (GbTimer.tac_bit new.toNat) := by
    rw [f, tac_bit_abs]; rfl
  have c9 : (c &&& 0x200 != 0) = GbTimer.counter_bit c.toNat 512 := by rw [f]; rfl
  have ot : ((old &&& 3 == 1) && (new &&& 3 == 2)) = GbTimer.tac_one_two old.toNat new.toNat := by
    rw [beq8, beq8, and8, and8]; rfl
  have z : (old &&& 4 == 0) = Nat.beq (Nat.land old.toNat 4) 0 := by rw [beq8, and8]; rfl
  unfold agb_tac_tick GbTimer.agb_tick
  dsimp only
  rw [o, n, c9, ot, z]
  cases Nat.beq (Nat.land old.toNat 4) 0 <;> rfl

/-- A write to TAC: state and whether it requests the interrupt. -/
theorem write_tac_abs (t : Timer) (v : UInt8) (agb : Bool) :
    absTimer (t.write_tac v agb).1 = GbTimer.write_tac (absTimer t) v.toNat agb ∧
    (t.write_tac v agb).2 = GbTimer.write_tac_irq (absTimer t) v.toNat := by
  have n7 : (v &&& 7).toNat = Nat.land v.toNat 7 := by rw [and8]; rfl
  have ne : (v &&& 7 != t.tac) = !Nat.beq (Nat.land v.toNat 7) t.tac.toNat := by rw [bne8, n7]
  have n4 : ((v &&& 7) &&& 4 != 0) = !Nat.beq (Nat.land (Nat.land v.toNat 7) 4) 0 := by
    rw [bne8, and8, n7]; rfl
  have en := enabled_eq t
  have ow := owed_eq t
  have so := selected_eq t t.tac
  have sn : (t.counter &&& tac_bit (v &&& 7) != 0) =
      GbTimer.selected (absTimer t) (Nat.land v.toNat 7) := by
    rw [selected_eq, n7]
  have falls : GbTimer.tac_falls (absTimer t) (Nat.land v.toNat 7) =
      (t.counter &&& tac_bit t.tac != 0 &&
        !(((v &&& 7) &&& 4 != 0) && (t.counter &&& tac_bit (v &&& 7) != 0))) := by
    rw [so, n4, sn]; rfl
  have quirk : GbTimer.tac_quirk (absTimer t) (Nat.land v.toNat 7) agb =
      (((v &&& 7) &&& 4 != 0) && agb && agb_tac_tick t.tac (v &&& 7) t.counter) := by
    rw [n4, agb_tick_abs, n7]; rfl
  -- the old setting's part: cancel a reload, and tick if the input falls
  let off : Timer := { t with reload := .Idle }
  have offabs : absTimer off = GbTimer.cancel (absTimer t) := rfl
  have g := glitch_abs off
  let mid : Timer := if (t.tac &&& 4 != 0) = true then
      (if GbTimer.tac_falls (absTimer t) (Nat.land v.toNat 7) = true then off.glitch_increment.1
        else off)
    else t
  have midabs : absTimer mid = GbTimer.tac_disabled_old (absTimer t) (Nat.land v.toNat 7) := by
    unfold GbTimer.tac_disabled_old
    dsimp only [mid]
    rw [← en, ← offabs, ← g.1]
    cases t.tac &&& 4 != 0 <;> cases GbTimer.tac_falls (absTimer t) (Nat.land v.toNat 7) <;> rfl
  have irqv : GbTimer.write_tac_irq (absTimer t) v.toNat =
      ((v &&& 7 != t.tac) && (t.tac &&& 4 != 0) &&
        ((t.reload == .Overflowed && !t.irq_sent) ||
          (GbTimer.tac_falls (absTimer t) (Nat.land v.toNat 7) && off.glitch_increment.2))) := by
    rw [ne, en, ow, g.2]; rfl
  have shape : t.write_tac v agb =
      if (v &&& 7 != t.tac) = true then
        ({ (if GbTimer.tac_quirk (absTimer t) (Nat.land v.toNat 7) agb = true
              then mid.increment else mid) with tac := v &&& 7 },
          (t.tac &&& 4 != 0) && ((t.reload == .Overflowed && !t.irq_sent) ||
            (GbTimer.tac_falls (absTimer t) (Nat.land v.toNat 7) && off.glitch_increment.2)))
      else ({ t with tac := v &&& 7 }, false) := by
    dsimp only [mid, off]
    rw [falls, quirk]
    unfold Timer.write_tac
    dsimp only
    cases v &&& 7 != t.tac <;> cases t.tac &&& 4 != 0 <;>
      cases h : (t.counter &&& tac_bit t.tac != 0 &&
        !(((v &&& 7) &&& 4 != 0) && (t.counter &&& tac_bit (v &&& 7) != 0))) <;>
      simp [h]
  have st : ∀ x : Timer, absTimer { x with tac := v &&& 7 } =
      { absTimer x with tac := Nat.land v.toNat 7 } := by
    intro x
    show _ = { absTimer x with tac := Nat.land v.toNat 7 }
    rw [← n7]; rfl
  have inc : absTimer { mid.increment with tac := v &&& 7 } =
      { GbTimer.increment (absTimer mid) with tac := Nat.land v.toNat 7 } := by
    rw [st, increment_abs]
  refine ⟨?_, ?_⟩
  · rw [shape]
    unfold GbTimer.write_tac GbTimer.tac_changed
    dsimp only
    show _ = (match Nat.beq (Nat.land v.toNat 7) t.tac.toNat with
      | true => { absTimer t with tac := Nat.land v.toNat 7 }
      | false => match GbTimer.tac_quirk (absTimer t) (Nat.land v.toNat 7) agb with
        | true => { GbTimer.increment (GbTimer.tac_disabled_old (absTimer t) (Nat.land v.toNat 7)) with
            tac := Nat.land v.toNat 7 }
        | false => { GbTimer.tac_disabled_old (absTimer t) (Nat.land v.toNat 7) with
            tac := Nat.land v.toNat 7 })
    rw [← midabs, ne]
    cases Nat.beq (Nat.land v.toNat 7) t.tac.toNat with
    | true => exact st t
    | false =>
      show absTimer { (if GbTimer.tac_quirk (absTimer t) (Nat.land v.toNat 7) agb = true
          then mid.increment else mid) with tac := v &&& 7 } = _
      cases GbTimer.tac_quirk (absTimer t) (Nat.land v.toNat 7) agb with
      | true => exact inc
      | false => exact st mid
  · rw [shape, irqv]
    cases v &&& 7 != t.tac with
    | true => simp only [↓reduceIte, Bool.true_and]
    | false => rfl

end Ratboy.Timer
