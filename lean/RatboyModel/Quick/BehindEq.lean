/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Behind
/-! The catch-up invariant. `run_t` splits into independent parts (the counters and serial port,
the PPU, the APU, the cartridge crystal, the tick count), which `sync` runs one after the other,
and none of them reads what the CPU does to plain memory. -/

namespace Ratboy.Quick.Behind

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Timer

variable {P A : Type} [QuickPpu P] [QuickApu A]

/-! ## Iteration -/

theorem iter_add {α} (f : α → α) (m n : Nat) (x : α) : iter f (m + n) x = iter f n (iter f m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.add_right_comm]
    exact ih (f x)

theorem iter_succ' {α} (f : α → α) (n : Nat) (x : α) : iter f (n + 1) x = f (iter f n x) := by
  rw [iter_add]; rfl

theorem iter_comm {α} (f g : α → α) (h : ∀ x, f (g x) = g (f x)) (n : Nat) (x : α) :
    iter f n (g x) = g (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => show iter f n (f (g x)) = _; rw [h, ih]; rfl

theorem iter_comm2 {α} (f g : α → α) (h : ∀ x, f (g x) = g (f x)) (m n : Nat) (x : α) :
    iter f m (iter g n x) = iter g n (iter f m x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    show iter f m (iter g n (g x)) = iter g n (g (iter f m x))
    rw [ih, iter_comm f g h]

/-! ## The parts -/

/-- Writes of the counters' side: timer, serial port, IF bits. -/
def Fr (t : Timer) (s : Serial) (b : UInt8) (gb : Gb P A) : Gb P A :=
  { gb with timer := t, serial := s, iflag := gb.iflag ||| b }

/-- Writes of the CPU's side: the CPU, plain memory, its counters. -/
def Gc (c : Cpu.Cpu) (w h : ByteArray) (cy ins : UInt64) (gb : Gb P A) : Gb P A :=
  { gb with cpu := c, wram := w, hram := h,
            counters := { gb.counters with cycles := cy, instructions := ins } }

/-- The APU's part of a dot: it stands still in STOP mode. -/
def Ap (gb : Gb P A) : Gb P A := if gb.stop_mode then gb else { gb with apu := ClockApu.tick gb.apu }
def Kt (gb : Gb P A) : Gb P A := { gb with cart := gb.cart.tick }
def Ht (m : Nat) (gb : Gb P A) : Gb P A :=
  { gb with tick_phase := gb.tick_phase + UInt8.ofNat m,
            counters := { gb.counters with ticks := gb.counters.ticks + UInt64.ofNat m } }

theorem iter_comm_inv {α} (f g : α → α) (I : α → Prop) (keep : ∀ x, I x → I (f x))
    (h : ∀ x, I x → f (g x) = g (f x)) (n : Nat) (x : α) (hx : I x) :
    iter f n (g x) = g (iter f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => show iter f n (f (g x)) = _; rw [h x hx, ih (f x) (keep x hx)]; rfl

theorem or_right (a b c : UInt8) : a ||| b ||| c = a ||| c ||| b := by
  rw [UInt8.or_assoc, UInt8.or_comm b, ← UInt8.or_assoc]

theorem take_Fr (t s b) (gb : Gb P A) : take_ppu_irqs (Fr t s b gb) = Fr t s b (take_ppu_irqs gb) := by
  unfold take_ppu_irqs Fr
  dsimp only
  repeat' split
  all_goals first
    | rfl
    | (simp_all only [or_right _ b]; done)
    | simp_all [or_right _ b]

theorem paint_blank_Fr (t s b) (gb : Gb P A) : paint_blank (Fr t s b gb) = Fr t s b (paint_blank gb) := by
  unfold paint_blank Fr
  dsimp only
  split <;> rfl

theorem blit_Fr (t s b) (gb : Gb P A) : blit (Fr t s b gb) = Fr t s b (blit gb) := by
  unfold blit
  dsimp only
  rw [show (Fr t s b gb).ppu = gb.ppu from rfl, show (Fr t s b gb).blank_lcd = gb.blank_lcd from rfl]
  split
  · rw [paint_blank_Fr]; rfl
  · rfl

theorem count_frame_Fr (t s b) (gb : Gb P A) : count_frame (Fr t s b gb) = Fr t s b (count_frame gb) := by
  unfold count_frame
  rw [blit_Fr]
  dsimp only
  rw [show (Fr t s b (blit gb)).ppu = (blit gb).ppu from rfl]
  split <;> rfl

/-- `blit` reads of the CPU only whether it is stopped. -/
theorem blit_Gc (c w h cy ins) (gb : Gb P A) (hs : (c.phase == .stopped) = (gb.cpu.phase == .stopped)) :
    blit (Gc c w h cy ins gb) = Gc c w h cy ins (blit gb) := by
  have pb : paint_blank (Gc c w h cy ins gb) = Gc c w h cy ins (paint_blank gb) := by
    unfold paint_blank Gc
    dsimp only
    rw [hs]
    split <;> rfl
  unfold blit
  dsimp only
  rw [show (Gc c w h cy ins gb).ppu = gb.ppu from rfl,
    show (Gc c w h cy ins gb).blank_lcd = gb.blank_lcd from rfl]
  split
  · rw [pb]; rfl
  · rfl

theorem count_frame_Gc (c w h cy ins) (gb : Gb P A)
    (hs : (c.phase == .stopped) = (gb.cpu.phase == .stopped)) :
    count_frame (Gc c w h cy ins gb) = Gc c w h cy ins (count_frame gb) := by
  unfold count_frame
  rw [blit_Gc _ _ _ _ _ _ hs]
  dsimp only
  rw [show (Gc c w h cy ins (blit gb)).ppu = (blit gb).ppu from rfl]
  split <;> rfl

theorem blit_set (gb : Gb P A) (a : A) (k : Cart.Cart) (ph : UInt8) (tk : UInt64) :
    count_frame { gb with apu := a, cart := k, tick_phase := ph,
                          counters := { gb.counters with ticks := tk } } =
      { count_frame gb with apu := a, cart := k, tick_phase := ph,
                            counters := { (count_frame gb).counters with ticks := tk } } := by
  unfold count_frame blit paint_blank
  dsimp only
  repeat' split
  all_goals first | rfl | simp_all

theorem ppu_dot_Fr (t s b) (gb : Gb P A) : ppu_dot (Fr t s b gb) = Fr t s b (ppu_dot gb) := by
  unfold ppu_dot after_dot
  have e : ({ Fr t s b gb with ppu := DmaPpu.dot (Fr t s b gb).ppu } : Gb P A) =
      Fr t s b { gb with ppu := DmaPpu.dot gb.ppu } := rfl
  rw [e, take_Fr]
  dsimp only
  have e2 : ∀ x : Gb P A, (Fr t s b x).ppu = x.ppu := fun _ => rfl
  rw [e2]
  split
  · rw [count_frame_Fr]
  · rfl

theorem take_Gc (c w h cy ins) (gb : Gb P A) :
    take_ppu_irqs (Gc c w h cy ins gb) = Gc c w h cy ins (take_ppu_irqs gb) := by
  unfold take_ppu_irqs Gc
  dsimp only
  repeat' split
  all_goals first | rfl | simp_all

theorem ppu_dot_Gc (c w h cy ins) (gb : Gb P A)
    (hs : (c.phase == .stopped) = (gb.cpu.phase == .stopped)) :
    ppu_dot (Gc c w h cy ins gb) = Gc c w h cy ins (ppu_dot gb) := by
  unfold ppu_dot after_dot
  have e : ({ Gc c w h cy ins gb with ppu := DmaPpu.dot (Gc c w h cy ins gb).ppu } : Gb P A) =
      Gc c w h cy ins { gb with ppu := DmaPpu.dot gb.ppu } := rfl
  rw [e, take_Gc]
  dsimp only
  have e2 : ∀ x : Gb P A, (Gc c w h cy ins x).ppu = x.ppu := fun _ => rfl
  rw [e2]
  split
  · refine count_frame_Gc _ _ _ _ _ _ ?_
    rw [hs]
    have : (take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu }).cpu = gb.cpu := by
      unfold take_ppu_irqs
      dsimp only
      repeat' split
      all_goals rfl
    rw [this]
  · rfl

/-- What the PPU's dot leaves alone. -/
structure Keeps (gb gb' : Gb P A) : Prop where
  apu : gb'.apu = gb.apu
  cart : gb'.cart = gb.cart
  timer : gb'.timer = gb.timer
  serial : gb'.serial = gb.serial
  stop : gb'.stop_mode = gb.stop_mode
  ds : gb'.double_speed = gb.double_speed
  phase : gb'.tick_phase = gb.tick_phase
  cpu : gb'.cpu = gb.cpu

theorem take_keeps (gb : Gb P A) : Keeps gb (take_ppu_irqs gb) := by
  unfold take_ppu_irqs
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ppu_dot_keeps (gb : Gb P A) : Keeps gb (ppu_dot gb) := by
  unfold ppu_dot after_dot
  have h := take_keeps { gb with ppu := DmaPpu.dot gb.ppu }
  generalize take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu } = x at h
  obtain ⟨a, b, c, d, e, f, g, cp⟩ := h
  dsimp only
  split
  · have q : Keeps x (count_frame x) := by
      unfold count_frame blit paint_blank
      dsimp only
      repeat' split
      all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨q.apu.trans a, q.cart.trans b, q.timer.trans c, q.serial.trans d, q.stop.trans e,
      q.ds.trans f, q.phase.trans g, q.cpu.trans cp⟩
  · exact ⟨a, b, c, d, e, f, g, cp⟩

/-- The PPU's dot does not read the APU, the cartridge, the tick count or the phase. -/
theorem take_set (gb : Gb P A) (a : A) (k : Cart.Cart) (ph : UInt8) (tk : UInt64) :
    take_ppu_irqs { gb with apu := a, cart := k, tick_phase := ph,
                            counters := { gb.counters with ticks := tk } } =
      { take_ppu_irqs gb with apu := a, cart := k, tick_phase := ph,
                              counters := { (take_ppu_irqs gb).counters with ticks := tk } } := by
  unfold take_ppu_irqs
  dsimp only
  repeat' split
  all_goals first | rfl | simp_all

theorem ppu_dot_set (gb : Gb P A) (a : A) (k : Cart.Cart) (ph : UInt8) (tk : UInt64) :
    ppu_dot { gb with apu := a, cart := k, tick_phase := ph,
                      counters := { gb.counters with ticks := tk } } =
      { ppu_dot gb with apu := a, cart := k, tick_phase := ph,
                        counters := { (ppu_dot gb).counters with ticks := tk } } := by
  unfold ppu_dot after_dot
  have e := take_set { gb with ppu := DmaPpu.dot gb.ppu } a k ph tk
  dsimp only at e ⊢
  rw [e]
  generalize take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu } = x
  dsimp only
  split
  · exact blit_set x a k ph tk
  · rfl

theorem D_ticks (gb : Gb P A) : (ppu_dot gb).counters.ticks = gb.counters.ticks := by
  have h := congrArg (fun x : Gb P A => x.counters.ticks)
    (ppu_dot_set gb gb.apu gb.cart gb.tick_phase gb.counters.ticks)
  exact h

theorem D_Ap (gb : Gb P A) : ppu_dot (Ap gb) = Ap (ppu_dot gb) := by
  have k := ppu_dot_keeps gb
  unfold Ap
  by_cases st : gb.stop_mode = true
  · rw [if_pos st, if_pos (by rw [k.stop]; exact st)]
  rw [if_neg st, if_neg (by rw [k.stop]; exact st)]
  have h := ppu_dot_set gb (ClockApu.tick gb.apu) gb.cart gb.tick_phase gb.counters.ticks
  refine Eq.trans h ?_
  rw [k.apu, ← k.cart, ← k.phase, ← D_ticks gb]

theorem D_Kt (gb : Gb P A) : ppu_dot (Kt gb) = Kt (ppu_dot gb) := by
  have h := ppu_dot_set gb gb.apu gb.cart.tick gb.tick_phase gb.counters.ticks
  have k := ppu_dot_keeps gb
  show ppu_dot (Kt gb) = { ppu_dot gb with cart := (ppu_dot gb).cart.tick }
  refine Eq.trans h ?_
  rw [k.cart, ← k.apu, ← k.phase, ← D_ticks gb]

theorem D_Ht (m : Nat) (gb : Gb P A) : ppu_dot (Ht m gb) = Ht m (ppu_dot gb) := by
  have h := ppu_dot_set gb gb.apu gb.cart (gb.tick_phase + UInt8.ofNat m)
    (gb.counters.ticks + UInt64.ofNat m)
  have k := ppu_dot_keeps gb
  show ppu_dot (Ht m gb) = { ppu_dot gb with
    tick_phase := (ppu_dot gb).tick_phase + UInt8.ofNat m,
    counters := { (ppu_dot gb).counters with
                  ticks := (ppu_dot gb).counters.ticks + UInt64.ofNat m } }
  refine Eq.trans h ?_
  rw [D_ticks, k.phase, ← k.apu, ← k.cart]

theorem Ap_Ht (m : Nat) (gb : Gb P A) : Ap (Ht m gb) = Ht m (Ap gb) := by
  unfold Ap
  rw [show (Ht m gb).stop_mode = gb.stop_mode from rfl]
  split <;> rfl

theorem Ap_Kt (gb : Gb P A) : Ap (Kt gb) = Kt (Ap gb) := by
  unfold Ap
  rw [show (Kt gb).stop_mode = gb.stop_mode from rfl]
  split <;> rfl

theorem Ap_keeps (gb : Gb P A) : (Ap gb).tick_phase = gb.tick_phase ∧ (Ap gb).stop_mode = gb.stop_mode := by
  unfold Ap
  split <;> exact ⟨rfl, rfl⟩

theorem Ap_Fr (t s b) (gb : Gb P A) : Ap (Fr t s b gb) = Fr t s b (Ap gb) := by
  unfold Ap
  rw [show (Fr t s b gb).stop_mode = gb.stop_mode from rfl]
  split <;> rfl

theorem Ap_Gc (c w h cy ins) (gb : Gb P A) : Ap (Gc c w h cy ins gb) = Gc c w h cy ins (Ap gb) := by
  unfold Ap
  rw [show (Gc c w h cy ins gb).stop_mode = gb.stop_mode from rfl]
  split <;> rfl

theorem Ht_add (a b : Nat) (gb : Gb P A) : Ht b (Ht a gb) = Ht (a + b) gb := by
  simp only [Ht, UInt8.ofNat_add, UInt64.ofNat_add, UInt8.add_assoc, UInt64.add_assoc]

theorem Ht_zero (gb : Gb P A) : Ht 0 gb = gb := by
  simp [Ht]

/-! ## `tick^m` -/

theorem hits_succ2 (p m : Nat) : hits p (m + 1) 2 = hits p m 2 + if (p + m + 1) % 2 = 0 then 1 else 0 := by
  unfold hits
  dsimp only
  split <;> split <;> split <;> omega

theorem hits_succ256 (p m : Nat) :
    hits p (m + 1) 256 = hits p m 256 + if (p + m + 1) % 256 = 0 then 1 else 0 := by
  unfold hits
  dsimp only
  split <;> split <;> split <;> omega

theorem hits_zero (p M : Nat) (h : 0 < M) : hits p 0 M = 0 := by
  unfold hits
  have := Nat.mod_lt p h
  dsimp only
  rw [if_pos (by omega)]

theorem tick_parts (gb : Gb P A) :
    tick gb =
      let g1 := Ht 1 gb
      let g2 := if g1.tick_phase &&& 1 == 0 then Ap (ppu_dot g1) else g1
      if g2.tick_phase == 0 then Kt g2 else g2 := by
  have d : ∀ x : Gb P A, dot x = Ap (ppu_dot x) := by
    intro x
    rfl
  unfold tick
  rw [show ({ gb with
      tick_phase := gb.tick_phase + 1,
      counters := { gb.counters with ticks := gb.counters.ticks + 1 } } : Gb P A) = Ht 1 gb from rfl]
  dsimp only
  rw [d]
  rfl

/-- `m` ticks: the dots, the APU's and the crystal's ticks, and the tick count, each by itself. -/
def parts (m : Nat) (gb : Gb P A) : Gb P A :=
  let p := gb.tick_phase.toNat
  iter Kt (hits p m 256) (iter Ap (hits p m 2) (iter ppu_dot (hits p m 2) (Ht m gb)))

theorem Ap_keeps_phase (n : Nat) (gb : Gb P A) : (iter Ap n gb).tick_phase = gb.tick_phase := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih => exact (ih (Ap gb)).trans (Ap_keeps gb).1

theorem Kt_keeps_phase (n : Nat) (gb : Gb P A) : (iter Kt n gb).tick_phase = gb.tick_phase := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih => exact ih (Kt gb)

theorem D_keeps_phase (n : Nat) (gb : Gb P A) : (iter ppu_dot n gb).tick_phase = gb.tick_phase := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih => exact (ih (ppu_dot gb)).trans (ppu_dot_keeps gb).phase

theorem ticks_parts (m : Nat) (gb : Gb P A) : iter tick m gb = parts m gb := by
  induction m with
  | zero => simp [iter, parts, hits_zero, Ht_zero]
  | succ m ih =>
    rw [iter_succ', ih, tick_parts]
    unfold parts
    dsimp only
    generalize hp : gb.tick_phase.toNat = p
    have h1 : ∀ a b c : Nat,
        Ht 1 (iter Kt a (iter Ap b (iter ppu_dot c (Ht m gb)))) =
          iter Kt a (iter Ap b (iter ppu_dot c (Ht (m + 1) gb))) := by
      intro a b c
      rw [← Ht_add, ← iter_comm Kt (Ht 1) (fun _ => rfl), ← iter_comm Ap (Ht 1) (Ap_Ht 1),
        ← iter_comm ppu_dot (Ht 1) (D_Ht 1)]
    rw [h1]
    have ph : ∀ a b c : Nat,
        (iter Kt a (iter Ap b (iter ppu_dot c (Ht (m + 1) gb)))).tick_phase.toNat =
          (p + m + 1) % 256 := by
      intro a b c
      rw [Kt_keeps_phase, Ap_keeps_phase, D_keeps_phase]
      show (gb.tick_phase + UInt8.ofNat (m + 1)).toNat = _
      rw [UInt8.toNat_add, UInt8.toNat_ofNat', hp]
      omega
    have even : ∀ x : UInt8, (x &&& 1 == 0) = decide (x.toNat % 2 = 0) := by
      intro x
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt8.toNat_inj, UInt8.toNat_and]
      simp
    have zero : ∀ x : UInt8, (x == 0) = decide (x.toNat = 0) := by
      intro x
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq, ← UInt8.toNat_inj]
      rfl
    rw [even, ph, hits_succ2, hits_succ256]
    have e2 : (p + m + 1) % 256 % 2 = (p + m + 1) % 2 := by omega
    rw [e2]
    have dstep : ∀ a b c : Nat,
        Ap (ppu_dot (iter Kt a (iter Ap b (iter ppu_dot c (Ht (m + 1) gb))))) =
          iter Kt a (iter Ap (b + 1) (iter ppu_dot (c + 1) (Ht (m + 1) gb))) := by
      intro a b c
      rw [← iter_comm Kt ppu_dot (fun x => (D_Kt x).symm ▸ rfl),
        ← iter_comm Kt Ap (fun x => (Ap_Kt x).symm), iter_succ' Ap, iter_succ' ppu_dot,
        ← iter_comm Ap ppu_dot (fun x => (D_Ap x).symm ▸ rfl)]
    by_cases h2 : (p + m + 1) % 2 = 0
    · simp only [decide_eq_true h2, ↓reduceIte, if_pos h2]
      rw [dstep, zero, ph]
      by_cases h3 : (p + m + 1) % 256 = 0
      · simp only [decide_eq_true h3, ↓reduceIte, if_pos h3]
        exact (iter_succ' Kt _ _).symm
      · simp only [decide_eq_false h3, Bool.false_eq_true, ↓reduceIte, if_neg h3, Nat.add_zero]
    · have h3 : ¬(p + m + 1) % 256 = 0 := by omega
      simp only [decide_eq_false h2, Bool.false_eq_true, ↓reduceIte, if_neg h2, if_neg h3,
        Nat.add_zero]
      rw [zero, ph]
      simp only [decide_eq_false h3, Bool.false_eq_true, ↓reduceIte]

/-! ## The counters -/

/-- The timer's part of `counter_t`, `n` times. -/
def Tn (n : Nat) (gb : Gb P A) : Gb P A :=
  Fr (Quick.Timer.ticked gb.timer n).1 gb.serial
    (if (Quick.Timer.ticked gb.timer n).2 then 0x04 else 0) gb

/-- The serial port's part. -/
def S1 (gb : Gb P A) : Gb P A :=
  Fr gb.timer gb.serial.tick.1 (if gb.serial.tick.2 then 0x08 else 0) gb

def C (gb : Gb P A) : Gb P A := if gb.stop_mode then gb else S1 (Tn 1 gb)

theorem counter_t_eq (gb : Gb P A) : counter_t gb = C gb := by
  unfold counter_t C
  split
  case isTrue => rfl
  dsimp only
  have t1 : (gb.timer.tick (apu_bit gb.double_speed) 0).1 = (gb.timer.tick 0 0).1 := rfl
  have t2 : (gb.timer.tick (apu_bit gb.double_speed) 0).2.irq = (gb.timer.tick 0 0).2.irq := rfl
  simp only [apply_edges, t1, t2, S1, Tn, Fr, Quick.Timer.ticked, Bool.false_or]
  cases (gb.timer.tick 0 0).2.irq <;> cases h : gb.serial.tick.2 <;> simp [h]

theorem S1_inactive (gb : Gb P A) (h : gb.serial.active = false) : S1 gb = gb := by
  have : gb.serial.tick = (gb.serial, false) := by simp [Serial.tick, h]
  unfold S1 Fr
  rw [this]
  cases gb
  simp

theorem serial_eq (n : Nat) (gb : Gb P A) : serial n gb = iter S1 n gb := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih =>
    unfold serial
    split
    · rename_i h
      have h' : gb.serial.active = false := by simpa using h
      have : ∀ m, iter S1 m gb = gb := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih => show iter S1 m (S1 gb) = gb; rw [S1_inactive gb h', ih]
      rw [this]
    · show _ = iter S1 n (S1 gb)
      rw [ih]
      congr 1
      unfold S1 Fr
      cases h : gb.serial.tick.2 <;> simp

theorem Tn_add (a b : Nat) (gb : Gb P A) : Tn b (Tn a gb) = Tn (a + b) gb := by
  unfold Tn Fr
  dsimp only
  rw [Quick.Timer.ticked_add gb.timer a b]
  dsimp only
  cases (Quick.Timer.ticked gb.timer a).2 <;>
    cases (Quick.Timer.ticked (Quick.Timer.ticked gb.timer a).1 b).2 <;>
    simp [UInt8.or_assoc]

theorem Tn_S1 (gb : Gb P A) : Tn 1 (S1 gb) = S1 (Tn 1 gb) := by
  unfold Tn S1 Fr
  dsimp only
  simp only [or_right]

theorem Tn_zero (gb : Gb P A) : Tn 0 gb = gb := by
  cases gb
  simp [Tn, Fr, Quick.Timer.ticked]

theorem S1_keeps (n : Nat) (gb : Gb P A) : (iter S1 n gb).stop_mode = gb.stop_mode := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih => exact ih (S1 gb)

/-- `n` times `counter_t` is what `sync` does for the timer and serial port. -/
theorem C_iter (n : Nat) (gb : Gb P A) : iter C n gb = counters_sync n gb := by
  have hs : counters_sync n gb = if !gb.stop_mode then iter S1 n (Tn n gb) else gb := by
    unfold counters_sync
    split
    case isFalse => rfl
    dsimp only
    rw [serial_eq, Quick.Timer.run_eq_ticks]
    congr 1
    unfold Tn Fr
    cases (Quick.Timer.ticked gb.timer n).2 <;> simp
  rw [hs]
  cases h : gb.stop_mode
  case true =>
    have : ∀ m, iter C m gb = gb := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => show iter C m (C gb) = gb; rw [show C gb = gb by simp [C, h], ih]
    simp [this]
  simp only [Bool.not_false, ↓reduceIte]
  clear hs
  induction n generalizing gb with
  | zero => simp [iter, Tn_zero]
  | succ n ih =>
    have hC : C gb = S1 (Tn 1 gb) := by simp [C, h]
    show iter C n (C gb) = iter S1 n (S1 (Tn (n + 1) gb))
    rw [hC, ih (S1 (Tn 1 gb)) h]
    congr 1
    have comm : ∀ m (x : Gb P A), Tn m (S1 x) = S1 (Tn m x) := by
      intro m
      induction m with
      | zero => intro x; rw [Tn_zero, Tn_zero]
      | succ m ih =>
        intro x
        rw [← Tn_add m 1, ih, Tn_S1, Tn_add]
    rw [comm, Tn_add, Nat.add_comm]

/-! ## `run_t` -/

theorem tick_Fr (t s b) (gb : Gb P A) : tick (Fr t s b gb) = Fr t s b (tick gb) := by
  rw [tick_parts, tick_parts]
  dsimp only
  have h1 : Ht 1 (Fr t s b gb) = Fr t s b (Ht 1 gb) := rfl
  rw [h1, ppu_dot_Fr]
  have p : ∀ x : Gb P A, (Fr t s b x).tick_phase = x.tick_phase := fun _ => rfl
  have ap : ∀ x : Gb P A, Ap (Fr t s b x) = Fr t s b (Ap x) := Ap_Fr t s b
  have kt : ∀ x : Gb P A, Kt (Fr t s b x) = Fr t s b (Kt x) := fun _ => rfl
  simp only [p, ap, ← apply_ite (Fr t s b), kt]

theorem tick_keeps (gb : Gb P A) :
    (tick gb).timer = gb.timer ∧ (tick gb).serial = gb.serial ∧ (tick gb).stop_mode = gb.stop_mode ∧
      (tick gb).double_speed = gb.double_speed ∧ (tick gb).cpu = gb.cpu := by
  have k := ppu_dot_keeps (Ht 1 gb)
  have a : ∀ x : Gb P A, (Ap x).timer = x.timer ∧ (Ap x).serial = x.serial ∧
      (Ap x).stop_mode = x.stop_mode ∧ (Ap x).double_speed = x.double_speed ∧ (Ap x).cpu = x.cpu := by
    intro x
    unfold Ap
    split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have ap := a (ppu_dot (Ht 1 gb))
  rw [tick_parts]
  dsimp only
  repeat' split
  all_goals first
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact ⟨k.timer, k.serial, k.stop, k.ds, k.cpu⟩
    | exact ⟨ap.1.trans k.timer, ap.2.1.trans k.serial, ap.2.2.1.trans k.stop,
        ap.2.2.2.1.trans k.ds, ap.2.2.2.2.trans k.cpu⟩

theorem tick_C (gb : Gb P A) : tick (C gb) = C (tick gb) := by
  obtain ⟨t, s, st, _, _⟩ := tick_keeps gb
  unfold C
  rw [st]
  split
  · rfl
  have e : ∀ x : Gb P A, S1 (Tn 1 x) =
      Fr (x.timer.tick 0 0).1 x.serial.tick.1
        ((if (x.timer.tick 0 0).2.irq then 0x04 else 0) ||| (if x.serial.tick.2 then 0x08 else 0)) x := by
    intro x
    simp only [S1, Tn, Fr, Quick.Timer.ticked, Bool.false_or, UInt8.or_assoc]
  rw [e, e, tick_Fr, t, s]

theorem ticks_n_eq (n : Nat) (gb : Gb P A) : ticks_n n gb = iter tick n gb := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih => exact ih (tick gb)

theorem C_ds (gb : Gb P A) : (C gb).double_speed = gb.double_speed := by
  unfold C; split <;> rfl

theorem iter_tick_ds (n : Nat) (gb : Gb P A) : (iter tick n gb).double_speed = gb.double_speed := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih => exact (ih (tick gb)).trans (tick_keeps gb).2.2.2.1

/-- The T-cycles of an M-cycle: all the counter steps, then all the ticks. -/
theorem run_t_eq (n : Nat) (gb : Gb P A) :
    run_t n gb = iter C n (iter tick (n * ticks_per_t gb) gb) := by
  induction n generalizing gb with
  | zero => simp [run_t, iter]
  | succ n ih =>
    have tc : t_cycle gb = iter tick (ticks_per_t gb) (C gb) := by
      unfold t_cycle
      rw [counter_t_eq, ticks_n_eq]
      unfold ticks_per_t
      rw [C_ds]
    have ds : ticks_per_t (t_cycle gb) = ticks_per_t gb := by
      unfold ticks_per_t
      rw [tc, iter_tick_ds, C_ds]
    show run_t n (t_cycle gb) = iter C n (C (iter tick ((n + 1) * ticks_per_t gb) gb))
    rw [ih, ds, tc, ← iter_add, iter_comm tick C tick_C, Nat.add_comm (ticks_per_t gb),
      Nat.succ_mul]

/-- **The CPU side and the T-cycles commute**: what the CPU does to itself, WRAM, HRAM and its own
counters can be done before or after any number of T-cycles. -/
theorem run_t_Gc (n : Nat) (c w h cy ins) (gb : Gb P A)
    (hs : (c.phase == .stopped) = (gb.cpu.phase == .stopped)) :
    run_t n (Gc c w h cy ins gb) = Gc c w h cy ins (run_t n gb) := by
  have tk : ∀ x : Gb P A, x.cpu = gb.cpu → tick (Gc c w h cy ins x) = Gc c w h cy ins (tick x) := by
    intro x hx
    rw [tick_parts, tick_parts]
    dsimp only
    have h1 : Ht 1 (Gc c w h cy ins x) = Gc c w h cy ins (Ht 1 x) := rfl
    rw [h1, ppu_dot_Gc _ _ _ _ _ _ (by rw [hs, ← hx]; rfl)]
    have p : ∀ y : Gb P A, (Gc c w h cy ins y).tick_phase = y.tick_phase := fun _ => rfl
    have ap : ∀ y : Gb P A, Ap (Gc c w h cy ins y) = Gc c w h cy ins (Ap y) := Ap_Gc c w h cy ins
    have kt : ∀ y : Gb P A, Kt (Gc c w h cy ins y) = Gc c w h cy ins (Kt y) := fun _ => rfl
    simp only [p, ap, ← apply_ite (Gc c w h cy ins), kt]
  have ck : ∀ x : Gb P A, C (Gc c w h cy ins x) = Gc c w h cy ins (C x) := by
    intro x
    unfold C
    have s : (Gc c w h cy ins x).stop_mode = x.stop_mode := rfl
    rw [s]
    split <;> rfl
  have keep : ∀ (m : Nat) (x : Gb P A), (iter tick m x).cpu = x.cpu := by
    intro m
    induction m with
    | zero => intro x; rfl
    | succ m ih => intro x; exact (ih (tick x)).trans (tick_keeps x).2.2.2.2
  rw [run_t_eq, run_t_eq]
  have ds : ticks_per_t (Gc c w h cy ins gb) = ticks_per_t gb := rfl
  rw [ds, iter_comm_inv tick _ (fun x => x.cpu = gb.cpu)
    (fun x hx => (tick_keeps x).2.2.2.2.trans hx) tk _ gb rfl, iter_comm C _ ck]

/-! ## `ppu_dots` -/

theorem dots_to_event_pos (gb : Gb P A) : 0 < dots_to_event gb := by
  unfold dots_to_event
  dsimp only
  split
  · decide
  generalize (if (gb.ppu_irq_hold != 0 && decide (gb.ppu_irq_due <
    (if QuickPpu.lcdc gb.ppu &&& 0x80 == 0 then _ else _))) = true then _ else _) = best
  split
  · decide
  split
  · decide
  rename_i h1 h2
  have h1' : best.toNat ≠ 18446744073709551615 := by
    intro h
    apply h1
    rw [beq_iff_eq, ← UInt64.toNat_inj, h]
    rfl
  have h2' : (DmaPpu.cc gb.ppu).toNat < best.toNat := by
    rw [UInt64.le_iff_toNat_le] at h2
    omega
  have hb : best.toNat < 18446744073709551616 := best.toNat_lt
  have e : ∀ step : UInt64, step = 1 ∨ step = 2 →
      0 < (best - DmaPpu.cc gb.ppu + step - 1).toNat / step.toNat := by
    intro step hs
    have : (best - DmaPpu.cc gb.ppu + step - 1).toNat =
        best.toNat - (DmaPpu.cc gb.ppu).toNat + (step.toNat - 1) := by
      rcases hs with rfl | rfl <;>
        simp only [UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_one,
          show (2 : UInt64).toNat = 2 from rfl, Nat.reducePow] <;> omega
    rw [this]
    rcases hs with rfl | rfl <;> simp only [UInt64.toNat_one, show (2 : UInt64).toNat = 2 from rfl] <;> omega
  refine e _ ?_
  cases QuickPpu.ds gb.ppu <;> simp

/-- `n` dots keep `Good` while the clock has room, and move the clock by at most `2 n`. -/
theorem good_iter {Good : Gb P A → Prop} (law : BulkPpu Good) : ∀ (n : Nat) (x : Gb P A), Good x →
    (DmaPpu.cc x.ppu).toNat + 2 * n < ROOM →
    Good (iter ppu_dot n x) ∧ (DmaPpu.cc (iter ppu_dot n x).ppu).toNat ≤ (DmaPpu.cc x.ppu).toNat + 2 * n := by
  intro n
  induction n with
  | zero => intro x h _; exact ⟨h, Nat.le_refl _⟩
  | succ n ih =>
    intro x h r
    have g1 := law.good_dot x h (by omega)
    have c1 := law.cc_dot x h
    have i := ih (ppu_dot x) g1 (by omega)
    exact ⟨i.1, by show (DmaPpu.cc (iter ppu_dot n (ppu_dot x)).ppu).toNat ≤ _; omega⟩

theorem ppu_dots_loop_eq (chunk : Bool) (Good : Gb P A → Prop) (law : BulkPpu Good) :
    ∀ (fuel left : Nat) (gb : Gb P A), Good gb → (DmaPpu.cc gb.ppu).toNat + 2 * left < ROOM →
      left ≤ fuel → ppu_dots_loop chunk fuel left gb = iter ppu_dot left gb := by
  intro fuel
  induction fuel with
  | zero =>
    intro left gb _ _ h
    have : left = 0 := by omega
    subst this; rfl
  | succ fuel ih =>
    intro left gb hg hr hl
    unfold ppu_dots_loop
    split
    · rename_i h; subst h; rfl
    rename_i h0
    dsimp only
    have pos := dots_to_event_pos gb
    generalize hk : (if (chunk && QuickPpu.lcdc gb.ppu &&& 0x80 != 0 &&
      decide (min (dots_to_event gb) left > CHUNK)) = true then CHUNK
      else min (dots_to_event gb) left) = k
    have hk1 : 0 < k ∧ k ≤ left ∧ k - 1 < dots_to_event gb := by
      subst hk
      split
      · rename_i c
        rw [Bool.and_eq_true, decide_eq_true_eq] at c
        unfold CHUNK at c ⊢
        refine ⟨?_, ?_, ?_⟩ <;> omega
      · refine ⟨?_, ?_, ?_⟩ <;> omega
    have step : ppu_dot { gb with ppu := QuickPpu.skip gb.ppu (UInt64.ofNat (ds_step gb * (k - 1))) } =
        iter ppu_dot k gb := by
      rw [← law.quiet gb (k - 1) hg (by omega) (by omega)]
      congr 1
      omega
    have gi := good_iter law k gb hg (by omega)
    rw [step, ih (left - k) _ gi.1 (by omega) (by omega), ← iter_add]
    congr 1
    omega

/-! ## The invariant -/

theorem hits_split256 (p a b : Nat) (hp : p < 256) :
    hits p a 256 + hits ((p + a) % 256) b 256 = hits p (a + b) 256 := by
  unfold hits
  dsimp only
  split <;> split <;> split <;> omega

theorem Kt_iter (n : Nat) (gb : Gb P A) :
    iter Kt n gb = { gb with cart := iter Cart.Cart.tick n gb.cart } := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih => show iter Kt n (Kt gb) = _; rw [ih]; rfl

theorem Ap_iter (n : Nat) (gb : Gb P A) :
    iter Ap n gb =
      { gb with apu := if gb.stop_mode then gb.apu else iter ClockApu.tick n gb.apu } := by
  induction n generalizing gb with
  | zero => simp [iter]
  | succ n ih =>
    show iter Ap n (Ap gb) = _
    rw [ih]
    unfold Ap
    cases h : gb.stop_mode
    · simp only [Bool.false_eq_true, ↓reduceIte, h]; rfl
    · simp only [↓reduceIte, h]

theorem ppu_dots_loop_apu (chunk : Bool) (fuel left : Nat) (g : Gb P A) :
    (ppu_dots_loop chunk fuel left g).apu = g.apu := by
  induction fuel generalizing left g with
  | zero => rfl
  | succ fuel ih =>
    unfold ppu_dots_loop
    split
    · rfl
    · rw [ih, (ppu_dot_keeps _).apu]

theorem counters_sync_apu (n : Nat) (g : Gb P A) : (counters_sync n g).apu = g.apu := by
  rw [← C_iter]
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    show (iter C n (C g)).apu = _
    rw [ih]; unfold C; split <;> rfl

/-- The catch-up leaves the sound unit alone (`apu_flush` runs it). -/
theorem sync_apu (chunk : Bool) (q : Lag) (g : Gb P A) : (sync chunk q g).2.apu = g.apu := by
  unfold sync
  dsimp only
  split
  · rfl
  · show (ppu_dots chunk _ (counters_sync _ (cart_sync q g).2)).apu = _
    rw [ppu_dots, ppu_dots_loop_apu, counters_sync_apu]
    unfold cart_sync; dsimp only; split <;> rfl

/-- Everything behind, caught up: `sync` then `apu_flush` (the order of `quick::settle`, whose
`cart_sync` `sync` has already done). -/
def flushed (chunk : Bool) (q : Lag) (gb : Gb P A) : Gb P A :=
  (apu_flush (sync chunk q gb).1 (sync chunk q gb).2).2

/-- **The catch-up invariant.** `gb` is the console with the CPU at `counters.ticks` and the other
parts `n` T-cycles behind, at `q.synced`: the cartridge crystal may already be at `q.cart_at`
(`cart0` is where it stood at `synced`), the APU additionally owes `q.apu_owed` dots. Catching up
gives the console that `n` T-cycles of `Gb::cycle` give from the state at `synced`. -/
theorem flushed_eq_run_t (chunk : Bool) (Good : Gb P A → Prop) (law : BulkPpu Good)
    (apu : BulkApu A) (q : Lag) (gb : Gb P A) (cart0 : Cart.Cart) (n : Nat) (hg : Good gb)
    (hsync : q.synced.toNat ≤ q.cart_at.toNat) (hcart : q.cart_at.toNat ≤ gb.counters.ticks.toNat)
    (hlen : gb.counters.ticks.toNat - q.synced.toNat = n * ticks_per_t gb)
    (hc : gb.cart = iter Cart.Cart.tick
      (hits gb.tick_phase.toNat (q.cart_at.toNat - q.synced.toNat) 256) cart0)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat (n * ticks_per_t gb) 2 < 2 ^ 64)
    (hroom : (DmaPpu.cc gb.ppu).toNat + 2 * (n * ticks_per_t gb) < ROOM)
    (hw : QuickApu.wf gb.apu) :
    flushed chunk q gb =
      run_t n { gb with counters := { gb.counters with ticks := q.synced }, cart := cart0,
                        apu := iter ClockApu.tick q.apu_owed.toNat gb.apu } := by
  have flush : ∀ (l : Lag) (x : Gb P A), QuickApu.wf x.apu →
      (apu_flush l x).2 = { x with apu := iter ClockApu.tick l.apu_owed.toNat x.apu } := by
    intro l x hx
    unfold apu_flush
    split
    · show ({ x with apu := QuickApu.run x.apu l.apu_owed } : Gb P A) = _
      rw [apu.run _ _ hx]
    · rename_i h
      have : l.apu_owed.toNat = 0 := by
        rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero] at h
        omega
      rw [this]; rfl
  have hp : gb.tick_phase.toNat < 256 := gb.tick_phase.toNat_lt
  unfold flushed
  rw [flush _ _ (by rw [sync_apu]; exact hw)]
  unfold sync
  dsimp only
  by_cases h : (gb.counters.ticks == q.synced) = true
  · rw [if_pos h]
    have h' : gb.counters.ticks = q.synced := by simpa using h
    have len0 : n * ticks_per_t gb = 0 := by rw [← hlen, h']; omega
    have n0 : n = 0 := by
      rcases Nat.mul_eq_zero.mp len0 with h | h
      · exact h
      · unfold ticks_per_t at h; split at h <;> omega
    have c0 : q.cart_at.toNat - q.synced.toNat = 0 := by rw [h'] at hcart; omega
    rw [c0, hits_zero _ _ (by omega)] at hc
    subst n0
    show _ = ({ gb with counters := { gb.counters with ticks := q.synced }, cart := cart0, apu := _ } : Gb P A)
    rw [← h', show cart0 = gb.cart from hc.symm]
  rw [if_neg h]
  generalize hlen' : (gb.counters.ticks - q.synced).toNat = len
  have hlen2 : len = n * ticks_per_t gb := by
    rw [← hlen', UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), hlen]
  -- the cartridge
  have cart : (cart_sync q gb).2 = { gb with cart := iter Cart.Cart.tick (hits gb.tick_phase.toNat len 256) cart0 }
      ∧ (cart_sync q gb).1.apu_owed = q.apu_owed := by
    have total : iter Cart.Cart.tick (hits (phase_at gb q q.cart_at)
          (gb.counters.ticks - q.cart_at).toNat 256) gb.cart =
        iter Cart.Cart.tick (hits gb.tick_phase.toNat len 256) cart0 := by
      have e1 : (q.cart_at - q.synced).toNat = q.cart_at.toNat - q.synced.toNat :=
        UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
      have e2 : (gb.counters.ticks - q.cart_at).toNat = gb.counters.ticks.toNat - q.cart_at.toNat :=
        UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
      rw [hc, ← iter_add, phase_at, e1, e2, hits_split256 _ _ _ hp]
      congr 2
      omega
    unfold cart_sync
    dsimp only
    split
    · rename_i h
      have h' : gb.counters.ticks = q.cart_at := by simpa using h
      refine ⟨?_, rfl⟩
      have z : (gb.counters.ticks - q.cart_at).toNat = 0 := by rw [h']; simp
      rw [z, hits_zero _ _ (by omega)] at total
      have total' : gb.cart = iter Cart.Cart.tick (hits gb.tick_phase.toNat len 256) cart0 := total
      rw [← total']
    · exact ⟨by rw [total], rfl⟩
  have tpt : ∀ k : Cart.Cart, ticks_per_t ({ gb with cart := k } : Gb P A) = ticks_per_t gb := fun _ => rfl
  have nt : len / ticks_per_t gb = n := by
    rw [hlen2]
    exact Nat.mul_div_cancel _ (by unfold ticks_per_t; split <;> omega)
  dsimp only
  rw [cart.1, cart.2]
  simp only [tpt, nt]
  rw [show ({ gb with cart := iter Cart.Cart.tick (hits gb.tick_phase.toNat len 256) cart0 } : Gb P A).stop_mode = gb.stop_mode from rfl]
  generalize hK : iter Cart.Cart.tick (hits gb.tick_phase.toNat len 256) cart0 = cartN
  have good : Good (counters_sync n { gb with cart := cartN }) := by
    have : ∃ t s f, counters_sync n ({ gb with cart := cartN } : Gb P A) =
        { gb with timer := t, serial := s, iflag := f, cart := cartN } := by
      rw [← C_iter]
      clear nt hlen hlen2 howed
      have : ∀ (m : Nat) (t : Timer) (s : Serial) (f : UInt8), ∃ t' s' f',
          iter C m ({ gb with timer := t, serial := s, iflag := f, cart := cartN } : Gb P A) =
            { gb with timer := t', serial := s', iflag := f', cart := cartN } := by
        intro m
        induction m with
        | zero => intro t s f; exact ⟨t, s, f, rfl⟩
        | succ m ih =>
          intro t s f
          show ∃ t' s' f', iter C m (C _) = _
          unfold C
          split
          · exact ih t s f
          · exact ih _ _ _
      exact this n gb.timer gb.serial gb.iflag
    obtain ⟨t, s, f, e⟩ := this
    rw [e]
    exact law.frame gb t s f cartN hg
  have ph : (counters_sync n ({ gb with cart := cartN } : Gb P A)).tick_phase = gb.tick_phase := by
    rw [← C_iter]
    have : ∀ (m : Nat) (x : Gb P A), (iter C m x).tick_phase = x.tick_phase := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        refine (ih (C x)).trans ?_
        unfold C; split <;> rfl
    rw [this]
  have ph' : ({ gb with cart := cartN } : Gb P A).tick_phase = gb.tick_phase := rfl
  have pp : (counters_sync n ({ gb with cart := cartN } : Gb P A)).ppu = gb.ppu := by
    rw [← C_iter]
    have : ∀ (m : Nat) (x : Gb P A), (iter C m x).ppu = x.ppu := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        refine (ih (C x)).trans ?_
        unfold C; split <;> rfl
    rw [this]
  have hle : hits gb.tick_phase.toNat len 2 ≤ len := by
    unfold hits; dsimp only; split <;> omega
  rw [ph', show ppu_dots chunk (hits gb.tick_phase.toNat len 2) (counters_sync n { gb with cart := cartN }) =
      iter ppu_dot (hits gb.tick_phase.toNat len 2) (counters_sync n { gb with cart := cartN }) from
    ppu_dots_loop_eq chunk Good law _ _ _ good (by rw [pp]; omega) (Nat.le_refl _)]
  -- the reference side
  generalize hg0 : ({ gb with counters := { gb.counters with ticks := q.synced }, cart := cart0, apu := iter ClockApu.tick q.apu_owed.toNat gb.apu } : Gb P A) = g0
  have tpt0 : ticks_per_t g0 = ticks_per_t gb := by rw [← hg0]; rfl
  have ph0 : g0.tick_phase = gb.tick_phase := by rw [← hg0]
  rw [run_t_eq, tpt0, ← hlen2, ticks_parts]
  unfold parts
  dsimp only
  rw [ph0]
  generalize hd : hits gb.tick_phase.toNat len 2 = d
  generalize hk : hits gb.tick_phase.toNat len 256 = k
  have owed : (if gb.stop_mode = true then q.apu_owed else q.apu_owed + UInt64.ofNat d).toNat =
      q.apu_owed.toNat + (if gb.stop_mode = true then 0 else d) := by
    by_cases st : gb.stop_mode = true
    · rw [if_pos st, if_pos st, Nat.add_zero]
    rw [if_neg st, if_neg st, UInt64.toNat_add, UInt64.toNat_ofNat']
    rw [← hlen2, hd] at howed
    omega
  rw [owed]
  -- order the parts: counters first, then dots, APU, crystal and the tick count
  have CK : ∀ x : Gb P A, C (Kt x) = Kt (C x) := by
    intro x; unfold C
    rw [show (Kt x).stop_mode = x.stop_mode from rfl]; split <;> rfl
  have CA : ∀ x : Gb P A, C (Ap x) = Ap (C x) := by
    intro x; unfold C
    rw [(Ap_keeps x).2]
    split
    · rfl
    have e : ∀ y : Gb P A, S1 (Tn 1 y) =
        Fr (y.timer.tick 0 0).1 y.serial.tick.1
          ((if (y.timer.tick 0 0).2.irq then 0x04 else 0) ||| (if y.serial.tick.2 then 0x08 else 0)) y := by
      intro y
      simp only [S1, Tn, Fr, Quick.Timer.ticked, Bool.false_or, UInt8.or_assoc]
    have k : (Ap x).timer = x.timer ∧ (Ap x).serial = x.serial := by
      unfold Ap; split <;> exact ⟨rfl, rfl⟩
    rw [e, e, Ap_Fr, k.1, k.2]
  have CH : ∀ x : Gb P A, C (Ht len x) = Ht len (C x) := by
    intro x; unfold C
    rw [show (Ht len x).stop_mode = x.stop_mode from rfl]; split <;> rfl
  have CD : ∀ x : Gb P A, C (ppu_dot x) = ppu_dot (C x) := by
    intro x
    have kp := ppu_dot_keeps x
    unfold C
    rw [kp.stop]
    split
    · rfl
    have e : ∀ y : Gb P A, S1 (Tn 1 y) =
        Fr (y.timer.tick 0 0).1 y.serial.tick.1
          ((if (y.timer.tick 0 0).2.irq then 0x04 else 0) ||| (if y.serial.tick.2 then 0x08 else 0)) y := by
      intro y
      simp only [S1, Tn, Fr, Quick.Timer.ticked, Bool.false_or, UInt8.or_assoc]
    rw [e, e, ppu_dot_Fr, kp.timer, kp.serial]
  rw [iter_comm2 C Kt CK, iter_comm2 C Ap CA, iter_comm2 C ppu_dot CD, iter_comm C (Ht len) CH,
    Kt_iter, Ap_iter]
  -- `g0` differs from `gb` only in parts that `C` and the dots do not touch
  have CD' : ∀ x : Gb P A, iter C n (iter ppu_dot d x) = iter ppu_dot d (iter C n x) :=
    fun x => iter_comm2 C ppu_dot CD n d x
  have back : ∀ x : Gb P A, iter ppu_dot d (Ht len x) = Ht len (iter ppu_dot d x) :=
    fun x => iter_comm ppu_dot (Ht len) (D_Ht len) d x
  rw [back]
  have Cset : ∀ (x : Gb P A) (a : A) (c : Cart.Cart) (tk : UInt64),
      iter C n { x with apu := a, cart := c, counters := { x.counters with ticks := tk } } =
        { iter C n x with apu := a, cart := c,
                          counters := { (iter C n x).counters with ticks := tk } } := by
    intro x a c tk
    refine iter_comm C (fun y => { y with
      apu := a, cart := c, counters := { y.counters with ticks := tk } }) ?_ n x
    intro y
    unfold C
    dsimp only
    split <;> rfl
  have Dset : ∀ (x : Gb P A) (a : A) (c : Cart.Cart) (tk : UInt64),
      iter ppu_dot d { x with apu := a, cart := c, counters := { x.counters with ticks := tk } } =
        { iter ppu_dot d x with apu := a, cart := c,
                                counters := { (iter ppu_dot d x).counters with ticks := tk } } := by
    intro x a c tk
    refine iter_comm ppu_dot (fun y => { y with
      apu := a, cart := c, counters := { y.counters with ticks := tk } }) ?_ d x
    intro y
    refine (ppu_dot_set y a c y.tick_phase tk).trans ?_
    rw [← (ppu_dot_keeps y).phase]
  have e0 : g0 = { ({ gb with cart := cartN } : Gb P A) with
                   apu := iter ClockApu.tick q.apu_owed.toNat gb.apu,
                   cart := cart0,
                   counters := { gb.counters with ticks := q.synced } } := by rw [← hg0]
  have cn : iter C n g0 = { iter C n ({ gb with cart := cartN } : Gb P A) with
      apu := iter ClockApu.tick q.apu_owed.toNat gb.apu, cart := cart0,
      counters := { (iter C n ({ gb with cart := cartN } : Gb P A)).counters with
                    ticks := q.synced } } := by
    rw [e0]
    exact Cset ({ gb with cart := cartN } : Gb P A) (iter ClockApu.tick q.apu_owed.toNat gb.apu)
      cart0 q.synced
  rw [cn, Dset (iter C n ({ gb with cart := cartN } : Gb P A))
    (iter ClockApu.tick q.apu_owed.toNat gb.apu) cart0 q.synced, ← C_iter]
  generalize hX : iter ppu_dot d (iter C n ({ gb with cart := cartN } : Gb P A)) = X
  -- what the two parts keep
  have keepD : ∀ (m : Nat) (x : Gb P A), (iter ppu_dot m x).apu = x.apu ∧
      (iter ppu_dot m x).cart = x.cart ∧ (iter ppu_dot m x).tick_phase = x.tick_phase ∧
      (iter ppu_dot m x).counters.ticks = x.counters.ticks := by
    intro m
    induction m with
    | zero => intro x; exact ⟨rfl, rfl, rfl, rfl⟩
    | succ m ih =>
      intro x
      have k := ppu_dot_keeps x
      have i := ih (ppu_dot x)
      exact ⟨i.1.trans k.apu, i.2.1.trans k.cart, i.2.2.1.trans k.phase, i.2.2.2.trans (D_ticks x)⟩
  have keepC : ∀ (m : Nat) (x : Gb P A), (iter C m x).apu = x.apu ∧ (iter C m x).cart = x.cart ∧
      (iter C m x).tick_phase = x.tick_phase ∧ (iter C m x).counters.ticks = x.counters.ticks := by
    intro m
    induction m with
    | zero => intro x; exact ⟨rfl, rfl, rfl, rfl⟩
    | succ m ih =>
      intro x
      have k : (C x).apu = x.apu ∧ (C x).cart = x.cart ∧ (C x).tick_phase = x.tick_phase ∧
          (C x).counters.ticks = x.counters.ticks := by
        unfold C; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
      have i := ih (C x)
      exact ⟨i.1.trans k.1, i.2.1.trans k.2.1, i.2.2.1.trans k.2.2.1, i.2.2.2.trans k.2.2.2⟩
  have Xa : X.apu = gb.apu := by rw [← hX, (keepD _ _).1, (keepC _ _).1]
  have Xp : X.tick_phase = gb.tick_phase := by rw [← hX, (keepD _ _).2.2.1, (keepC _ _).2.2.1]
  have Xc : X.cart = cartN := by rw [← hX, (keepD _ _).2.1, (keepC _ _).2.1]
  have now : q.synced + UInt64.ofNat len = gb.counters.ticks := by
    rw [← hlen', UInt64.ofNat_toNat, UInt64.add_comm, UInt64.sub_add_cancel]
  have Xt : X.counters.ticks = gb.counters.ticks := by
    rw [← hX, (keepD _ _).2.2.2, (keepC _ _).2.2.2]
  simp only [Ht]
  have cnt : ({ X.counters with ticks := gb.counters.ticks } : Counters) = X.counters := by rw [← Xt]
  rw [hk] at hK
  have Xs : X.stop_mode = gb.stop_mode := by
    have sD : ∀ (m : Nat) (x : Gb P A), (iter ppu_dot m x).stop_mode = x.stop_mode := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih => intro x; exact (ih (ppu_dot x)).trans (ppu_dot_keeps x).stop
    have sC : ∀ (m : Nat) (x : Gb P A), (iter C m x).stop_mode = x.stop_mode := by
      intro m
      induction m with
      | zero => intro x; rfl
      | succ m ih =>
        intro x
        refine (ih (C x)).trans ?_
        unfold C; split <;> rfl
    rw [← hX, sD, sC]
  rw [Xp, now, iter_add, Xa, hK, ← Xc, UInt8.ofNat_add, UInt8.ofNat_toNat, cnt]
  rw [Xs]
  by_cases st : gb.stop_mode = true
  · rw [if_pos st, if_pos st]; rfl
  · rw [if_neg st, if_neg st]

end Ratboy.Quick.Behind
