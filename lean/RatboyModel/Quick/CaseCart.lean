/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.Assembly
import RatboyModel.Quick.Loop
/-! # quick = cycle: M-cycles that access the cartridge after `cart_sync`

A read of cartridge RAM and a write to the cartridge (lib.rt `quick_cycle`).

A cartridge write does not commute with the crystal's ticks, so after one there is in general no
`cart0` with which `LagOk.crystal` holds again. `LagW` is `LagOk` without the crystal: it is kept
by cartridge writes, and it is enough to say what the lagging console stands for (`flushed_lagW`):
the other parts `n` T-cycles on from the base, and the cartridge ticked from `cart_at`. -/

namespace Ratboy.Quick.CaseCart

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Frame Ratboy.Quick.Assembly

variable {P A : Type} [QuickPpu P] [QuickApu A]

/-- The console with another cartridge. -/
def Sc (k : Cart.Cart) (gb : Gb P A) : Gb P A := { gb with cart := k }

/-! ## The T-cycles and the cartridge -/

theorem ppu_dot_Sc (k : Cart.Cart) (gb : Gb P A) : ppu_dot (Sc k gb) = Sc k (ppu_dot gb) := by
  have h := ppu_dot_set gb gb.apu k gb.tick_phase gb.counters.ticks
  have kp := ppu_dot_keeps gb
  refine Eq.trans h ?_
  rw [← kp.apu, ← kp.phase, ← D_ticks gb]
  rfl

theorem Ap_Sc (k : Cart.Cart) (gb : Gb P A) : Ap (Sc k gb) = Sc k (Ap gb) := by
  unfold Ap
  rw [show (Sc k gb).stop_mode = gb.stop_mode from rfl]
  split <;> rfl

theorem C_Sc (k : Cart.Cart) (gb : Gb P A) : C (Sc k gb) = Sc k (C gb) := by
  unfold C
  rw [show (Sc k gb).stop_mode = gb.stop_mode from rfl]
  split <;> rfl

theorem run_t_split (n : Nat) (x : Gb P A) (k : Cart.Cart) :
    run_t n (Sc k x) =
      Sc (iter Cart.Cart.tick (hits x.tick_phase.toNat (n * ticks_per_t x) 256) k)
        (iter C n (iter Ap (hits x.tick_phase.toNat (n * ticks_per_t x) 2)
          (iter ppu_dot (hits x.tick_phase.toNat (n * ticks_per_t x) 2) (Ht (n * ticks_per_t x) x)))) := by
  have CK : ∀ y : Gb P A, C (Kt y) = Kt (C y) := by
    intro y; unfold C
    rw [show (Kt y).stop_mode = y.stop_mode from rfl]; split <;> rfl
  rw [run_t_eq, ticks_parts]
  unfold parts
  dsimp only
  rw [show ticks_per_t (Sc k x) = ticks_per_t x from rfl,
    show (Sc k x).tick_phase = x.tick_phase from rfl,
    show ∀ m, Ht m (Sc k x) = Sc k (Ht m x) from fun _ => rfl,
    iter_comm ppu_dot (Sc k) (ppu_dot_Sc k), iter_comm Ap (Sc k) (Ap_Sc k),
    iter_comm2 C Kt CK, iter_comm C (Sc k) (C_Sc k), Kt_iter]
  rfl

/-- The T-cycles on another cartridge: everything else is the same, and that cartridge's crystal
has ticked. -/
theorem run_t_Sc (n : Nat) (x : Gb P A) (k : Cart.Cart) :
    run_t n (Sc k x) =
      Sc (iter Cart.Cart.tick (hits x.tick_phase.toNat (n * ticks_per_t x) 256) k) (run_t n x) := by
  have e : run_t n x = run_t n (Sc x.cart x) := rfl
  rw [e, run_t_split, run_t_split]
  rfl

/-- **The T-cycles tick the crystal `hits .. 256` times.** -/
theorem run_t_cart (n : Nat) (x : Gb P A) :
    (run_t n x).cart = iter Cart.Cart.tick (hits x.tick_phase.toNat (n * ticks_per_t x) 256) x.cart := by
  have e : run_t n x = run_t n (Sc x.cart x) := rfl
  rw [e, run_t_split]
  rfl

theorem run_t_phase (n : Nat) (x : Gb P A) :
    (run_t n x).tick_phase = x.tick_phase + UInt8.ofNat (n * ticks_per_t x) := by
  have e : run_t n x = run_t n (Sc x.cart x) := rfl
  have keep : ∀ (m : Nat) (y : Gb P A), (iter C m y).tick_phase = y.tick_phase := by
    intro m
    induction m with
    | zero => intro y; rfl
    | succ m ih =>
      intro y
      refine (ih (C y)).trans ?_
      unfold C; split <;> rfl
  rw [e, run_t_split]
  show (iter C _ _).tick_phase = _
  rw [keep, Ap_keeps_phase, D_keeps_phase]
  rfl

/-! ## `cart_sync` -/

theorem cart_sync_eq (q : Lag) (gb : Gb P A) :
    cart_sync q gb = ({ q with cart_at := gb.counters.ticks },
      Sc (iter Cart.Cart.tick (hits (phase_at gb q q.cart_at)
        (gb.counters.ticks - q.cart_at).toNat 256) gb.cart) gb) := by
  unfold cart_sync
  dsimp only
  split
  · rename_i h
    have h' : gb.counters.ticks = q.cart_at := by simpa using h
    have z : (gb.counters.ticks - q.cart_at).toNat = 0 := by rw [h']; simp
    rw [z, hits_zero _ _ (by omega), h']
    rfl
  · rfl

theorem cart_sync_synced (q : Lag) (gb : Gb P A) (h : q.cart_at = gb.counters.ticks) :
    cart_sync q gb = (q, gb) := by
  unfold cart_sync
  dsimp only
  rw [if_pos (beq_iff_eq.mpr h.symm)]

/-! ## Catching up with the cartridge already caught up -/

theorem loop_Sc (chunk : Bool) (k : Cart.Cart) :
    ∀ (fuel left : Nat) (gb : Gb P A),
      ppu_dots_loop chunk fuel left (Sc k gb) = Sc k (ppu_dots_loop chunk fuel left gb) := by
  intro fuel
  induction fuel with
  | zero => intro left gb; rfl
  | succ fuel ih =>
    intro left gb
    unfold ppu_dots_loop
    by_cases h : left = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      dsimp only
      rw [show dots_to_event (Sc k gb) = dots_to_event gb from rfl,
        show (Sc k gb).ppu = gb.ppu from rfl,
        show ds_step (Sc k gb) = ds_step gb from rfl]
      rw [show ∀ p : P, ({ Sc k gb with ppu := p } : Gb P A) = Sc k { gb with ppu := p } from fun _ => rfl,
        ppu_dot_Sc, ih]

/-- With the crystal caught up, catching the rest up neither reads nor moves the cartridge. -/
theorem flushed_Sc (chunk : Bool) (q : Lag) (gb : Gb P A) (k : Cart.Cart)
    (hc : q.cart_at = gb.counters.ticks) :
    flushed chunk q (Sc k gb) = Sc k (flushed chunk q gb) := by
  have fl : ∀ (l : Lag) (x : Gb P A), (apu_flush l (Sc k x)).2 = Sc k (apu_flush l x).2 := by
    intro l x
    unfold apu_flush
    dsimp only
    split <;> rfl
  have cs : ∀ (m : Nat) (x : Gb P A), counters_sync m (Sc k x) = Sc k (counters_sync m x) := by
    intro m x
    rw [← C_iter, ← C_iter, iter_comm C (Sc k) (C_Sc k)]
  unfold flushed sync
  dsimp only
  rw [show (Sc k gb).counters.ticks = gb.counters.ticks from rfl]
  by_cases h : (gb.counters.ticks == q.synced) = true
  · rw [if_pos h, if_pos h]
    exact fl q gb
  · rw [if_neg h, if_neg h]
    dsimp only
    rw [cart_sync_synced q gb hc, cart_sync_synced q (Sc k gb) hc]
    dsimp only
    rw [show ticks_per_t (Sc k gb) = ticks_per_t gb from rfl,
      show (Sc k gb).tick_phase = gb.tick_phase from rfl,
      show (Sc k gb).stop_mode = gb.stop_mode from rfl, cs]
    unfold ppu_dots
    rw [loop_Sc]
    exact fl _ { ppu_dots_loop chunk _ _ (counters_sync _ gb) with tick_phase := _ }

/-- `cart_sync` before catching up changes nothing (`sync` does it first anyway). -/
theorem flushed_cart_sync (chunk : Bool) (q : Lag) (gb : Gb P A)
    (hsync : q.synced.toNat ≤ q.cart_at.toNat) (hcart : q.cart_at.toNat ≤ gb.counters.ticks.toNat) :
    flushed chunk (cart_sync q gb).1 (cart_sync q gb).2 = flushed chunk q gb := by
  by_cases h : (gb.counters.ticks == q.synced) = true
  · have h' : gb.counters.ticks = q.synced := by simpa using h
    have e : q.cart_at = gb.counters.ticks := by
      apply UInt64.toNat_inj.mp
      have := congrArg UInt64.toNat h'
      omega
    rw [cart_sync_synced q gb e]
  · have hs : sync chunk (cart_sync q gb).1 (cart_sync q gb).2 = sync chunk q gb := by
      have again : cart_sync (cart_sync q gb).1 (cart_sync q gb).2 = cart_sync q gb := by
        apply cart_sync_synced
        rw [cart_sync_eq]
        rfl
      have t : (cart_sync q gb).2.counters.ticks = gb.counters.ticks := by rw [cart_sync_eq]; rfl
      have s : (cart_sync q gb).1.synced = q.synced := by rw [cart_sync_eq]
      unfold sync
      dsimp only
      rw [t, s, again, if_neg h, if_neg h]
    unfold flushed
    rw [hs]

/-! ## The invariant -/

/-- `LagOk` without the crystal. -/
structure LagW (Good : Gb P A → Prop) (q : Lag) (gb : Gb P A) (n : Nat) : Prop where
  good : Good gb
  sync : q.synced.toNat ≤ q.cart_at.toNat
  cart : q.cart_at.toNat ≤ gb.counters.ticks.toNat
  len : gb.counters.ticks.toNat - q.synced.toNat = n * ticks_per_t gb
  owed : q.apu_owed.toNat + hits gb.tick_phase.toNat (n * ticks_per_t gb) 2 < 2 ^ 64
  clock : (DmaPpu.cc gb.ppu).toNat ≤ 2 * q.synced.toNat + 2 ^ 19
  tick : gb.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18
  apu : QuickApu.wf gb.apu

theorem lagw_of_lagok {Good : Gb P A → Prop} {q : Lag} {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart}
    (h : LagOk Good q gb n cart0) : LagW Good q gb n :=
  ⟨h.good, h.sync, h.cart, h.len, h.owed, h.clock, h.tick, h.apu⟩

theorem good_Sc {Good Idle : Gb P A → Prop} (law : Laws Good Idle) (gb : Gb P A) (k : Cart.Cart)
    (h : Good gb) : Good (Sc k gb) :=
  law.bulk.frame gb gb.timer gb.serial gb.iflag k h

theorem lagw_Sc {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A} {n : Nat}
    (h : LagW Good q gb n) (k : Cart.Cart) : LagW Good q (Sc k gb) n :=
  ⟨good_Sc law gb k h.good, h.sync, h.cart, h.len, h.owed, h.clock, h.tick, h.apu⟩

/-- The console with the crystal that stands at `c` at `synced`, at `cart_at`. -/
def lagcart (q : Lag) (gb : Gb P A) (c : Cart.Cart) : Gb P A :=
  Sc (iter Cart.Cart.tick (hits gb.tick_phase.toNat (q.cart_at.toNat - q.synced.toNat) 256) c) gb

theorem lagok_lagcart {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A}
    {n : Nat} (h : LagW Good q gb n) (c : Cart.Cart) : LagOk Good q (lagcart q gb c) n c :=
  ⟨good_Sc law gb _ h.good, h.sync, h.cart, h.len, rfl, h.owed, h.clock, h.tick, h.apu⟩

/-! ## 1. The lag after `cart_sync` -/

/-- The crystal of `cart_sync`'s console, from `cart0` at `synced`. -/
theorem cart_sync_crystal {Good : Gb P A → Prop} {q : Lag} {gb : Gb P A} {n : Nat} {cart0 : Cart.Cart}
    (h : LagOk Good q gb n cart0) :
    (cart_sync q gb).2.cart = iter Cart.Cart.tick
      (hits gb.tick_phase.toNat (gb.counters.ticks.toNat - q.synced.toNat) 256) cart0 := by
  have hs := h.sync
  have hc := h.cart
  have hp : gb.tick_phase.toNat < 256 := gb.tick_phase.toNat_lt
  have e1 : (q.cart_at - q.synced).toNat = q.cart_at.toNat - q.synced.toNat :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
  have e2 : (gb.counters.ticks - q.cart_at).toNat = gb.counters.ticks.toNat - q.cart_at.toNat :=
    UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega)
  rw [cart_sync_eq]
  show iter Cart.Cart.tick _ gb.cart = _
  rw [h.crystal, ← iter_add, phase_at, e1, e2, hits_split256 _ _ _ hp]
  congr 2
  omega

/-- **`cart_sync` keeps the invariant, and the crystal is caught up.** -/
theorem lagok_cart_sync (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q q' : Lag}
    {gb g : Gb P A} {n : Nat} {cart0 : Cart.Cart} (h : LagOk Good q gb n cart0)
    (hcs : cart_sync q gb = (q', g)) :
    LagOk Good q' g n cart0 ∧ flushed chunk q' g = flushed chunk q gb ∧
      real chunk q' g = real chunk q gb ∧ q'.cart_at = gb.counters.ticks ∧
      g.cart = iter Cart.Cart.tick
        (hits gb.tick_phase.toNat (gb.counters.ticks.toNat - q.synced.toNat) 256) cart0 ∧
      (real chunk q' g).cart = g.cart := by
  have hq : q' = (cart_sync q gb).1 := by rw [hcs]
  have hg : g = (cart_sync q gb).2 := by rw [hcs]
  have cr := cart_sync_crystal h
  have fe := flushed_cart_sync chunk q gb h.sync h.cart
  rw [← hq, ← hg] at fe
  rw [← hg] at cr
  have eq : q' = { q with cart_at := gb.counters.ticks } := by rw [hq, cart_sync_eq]
  have eg : g = Sc g.cart gb := by rw [hg, cart_sync_eq]; rfl
  have lag : LagOk Good q' g n cart0 := by
    have hs := h.sync
    have hc := h.cart
    rw [eq, eg]
    exact ⟨good_Sc law gb _ h.good, Nat.le_trans hs hc, Nat.le_refl _, h.len, cr, h.owed, h.clock, h.tick, h.apu⟩
  refine ⟨lag, fe, ?_, ?_, cr, ?_⟩
  · unfold real; rw [fe]
  · rw [eq]
  · show (flushed chunk q' g).cart = g.cart
    rw [fe, flushed_base chunk law h, run_t_cart, cr, h.len]
    rfl

/-- What a `LagW` console stands for, `c` being any cartridge: the rest `n` T-cycles on from the
base, and the cartridge caught up from `cart_at`. -/
theorem flushed_lagW (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (c : Cart.Cart) :
    flushed chunk q gb = Sc (cart_sync q gb).2.cart (run_t n (base q gb c)) := by
  have hc := lagok_lagcart law h c
  have e : (cart_sync q gb).2 = Sc (cart_sync q gb).2.cart (cart_sync q (lagcart q gb c)).2 := by
    rw [cart_sync_eq, cart_sync_eq]; rfl
  have l : (cart_sync q gb).1 = (cart_sync q (lagcart q gb c)).1 := by
    rw [cart_sync_eq, cart_sync_eq]; rfl
  have at' : (cart_sync q (lagcart q gb c)).1.cart_at =
      (cart_sync q (lagcart q gb c)).2.counters.ticks := by
    rw [cart_sync_eq]; rfl
  rw [← flushed_cart_sync chunk q gb h.sync h.cart, l, e, flushed_Sc chunk _ _ _ at',
    flushed_cart_sync chunk q (lagcart q gb c) hc.sync hc.cart, flushed_base chunk law hc]
  rfl

/-- A quick M-cycle keeps `LagW`, four T-cycles further behind. -/
theorem lagw_adv {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag} {gb : Gb P A} {n : Nat}
    (h : LagW Good q gb n) (c : Cpu.Cpu) (w hh : ByteArray) (cy ins : UInt64)
    (hroom : gb.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits gb.tick_phase.toNat ((n + 4) * ticks_per_t gb) 2 < 2 ^ 64) :
    LagW Good q (adv gb c w hh cy ins) (n + 4) := by
  have a := lagok_adv law (lagok_lagcart law h gb.cart) c w hh cy ins hroom howed
  exact lagw_Sc law (lagw_of_lagok a) gb.cart

/-- The real state of a `LagW` console with the crystal caught up. -/
theorem real_synced (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {gb : Gb P A} {n : Nat} (h : LagW Good q gb n) (hc : q.cart_at = gb.counters.ticks) :
    (real chunk q gb).cart = gb.cart ∧ SameRest gb (real chunk q gb) := by
  have f := flushed_lagW chunk law h gb.cart
  rw [cart_sync_synced q gb hc] at f
  refine ⟨?_, ?_⟩
  · show (flushed chunk q gb).cart = gb.cart
    rw [f]; rfl
  · have r := run_t_rest n (base q gb gb.cart)
    have r' : SameRest gb (flushed chunk q gb) := by
      rw [f]
      exact ⟨r.1, r.2, r.3, r.4, r.5, r.6, r.7, r.8, r.9, r.10, r.11, r.12, r.13, r.14, r.15, r.16,
        r.17, r.18, r.19, r.20, r.21⟩
    exact ⟨r'.1, r'.2, r'.3, r'.4, r'.5, r'.6, r'.7, r'.8, r'.9, r'.10, r'.11, r'.12, r'.13, r'.14,
      r'.15, r'.16, r'.17, r'.18, r'.19, r'.20, r'.21⟩

/-- **The M-cycle core with a cartridge update.** The crystal is caught up, and the reference body
on the real state puts the cartridge `k` in and does the CPU's part. -/
theorem cart_core (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q : Lag}
    {g : Gb P A} {n : Nat} (h : LagW Good q g n) (hat : q.cart_at = g.counters.ticks)
    (k c0 : Cart.Cart) (c : Cpu.Cpu) (w hh : ByteArray) (cy ins : UInt64)
    (hroom : g.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q.apu_owed.toNat + hits g.tick_phase.toNat ((n + 4) * ticks_per_t g) 2 < 2 ^ 64)
    (hs : (c.phase == .stopped) = (g.cpu.phase == .stopped))
    (hidle : Idle (base q g c0)) (hen : DmaPpu.hdma_enabled (flushed chunk q g).ppu = false)
    (out : Output)
    (hbody : m_cycle_body (real chunk q g) out = (Gc c w hh cy ins (Sc k (real chunk q g)), out, true)) :
    m_cycle (real chunk q g) out = (real chunk q (adv (Sc k g) c w hh cy ins), out) := by
  -- `gs`: the same console with a crystal of known origin, so `LagOk` holds
  obtain ⟨gs, hgs⟩ : ∃ gs, gs = (cart_sync q (lagcart q g c0)).2 := ⟨_, rfl⟩
  have hsame : cart_sync q (lagcart q g c0) = (q, gs) := by
    have e1 : (cart_sync q (lagcart q g c0)).1 = q := by
      rw [cart_sync_eq]
      show ({ q with cart_at := g.counters.ticks } : Lag) = q
      rw [← hat]
    rw [hgs]
    exact Prod.ext e1 rfl
  have hok : LagOk Good q gs n c0 := (lagok_cart_sync chunk law (lagok_lagcart law h c0) hsame).1
  have egs : gs = Sc gs.cart g := by rw [hgs, cart_sync_eq]; rfl
  have eg : g = Sc g.cart gs := by rw [egs]; rfl
  have hats : q.cart_at = gs.counters.ticks := by rw [egs]; exact hat
  have hR := flushed_base chunk law hok
  have hbase : base q gs c0 = base q g c0 := by rw [egs]; rfl
  rw [hbase] at hR
  have eR : flushed chunk q g = Sc g.cart (flushed chunk q gs) :=
    (congrArg (flushed chunk q) eg).trans (flushed_Sc chunk q gs g.cart hats)
  -- the lag after the M-cycle
  have hsadv : (c.phase == .stopped) = (gs.cpu.phase == .stopped) := by rw [egs]; exact hs
  have hok' : LagOk Good q (adv gs c w hh cy ins) (n + 4) c0 :=
    lagok_adv law hok c w hh cy ins (by rw [egs]; exact hroom) (by rw [egs]; exact howed)
  have e3 : run_t M_T (Gc c w hh cy ins (flushed chunk q gs)) =
      flushed chunk q (adv gs c w hh cy ins) := by
    rw [flushed_base chunk law hok', base_adv, hbase, hR]
    exact (Equiv.lag_mcycle n (base q g c0) c w hh cy ins hs).symm
  have hw' := lagw_adv law (lagw_Sc law h k) c w hh cy ins hroom howed
  have post := flushed_lagW chunk law hw' c0
  have pbase : base q (adv (Sc k g) c w hh cy ins) c0 = base q (adv gs c w hh cy ins) c0 := by
    rw [egs]; rfl
  rw [pbase, ← flushed_base chunk law hok'] at post
  -- the crystal's ticks in this M-cycle, counted from either side
  have htk : hits (phase_at (adv (Sc k g) c w hh cy ins) q q.cart_at)
        ((adv (Sc k g) c w hh cy ins).counters.ticks - q.cart_at).toNat 256 =
      hits (Gc c w hh cy ins (flushed chunk q gs)).tick_phase.toNat
        (M_T * ticks_per_t (Gc c w hh cy ins (flushed chunk q gs))) 256 := by
    have tpt : ticks_per_t (Gc c w hh cy ins (flushed chunk q gs)) = ticks_per_t g := by
      rw [hR]
      show ticks_per_t (run_t n (base q g c0)) = _
      unfold ticks_per_t
      rw [(run_t_rest n (base q g c0)).double_speed]
      rfl
    have ph : (Gc c w hh cy ins (flushed chunk q gs)).tick_phase =
        g.tick_phase + UInt8.ofNat (n * ticks_per_t g) := by
      rw [hR]
      show (run_t n (base q g c0)).tick_phase = _
      rw [run_t_phase]
      rfl
    have le4 : 4 * ticks_per_t g ≤ 8 := by unfold ticks_per_t; split <;> omega
    have d : ((adv (Sc k g) c w hh cy ins).counters.ticks - q.cart_at).toNat = 4 * ticks_per_t g := by
      show (g.counters.ticks + UInt64.ofNat (4 * ticks_per_t g) - q.cart_at).toNat = _
      rw [hat, show g.counters.ticks + UInt64.ofNat (4 * ticks_per_t g) - g.counters.ticks =
          UInt64.ofNat (4 * ticks_per_t g) by rw [UInt64.add_comm, UInt64.add_sub_cancel],
        UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    have since : (q.cart_at - q.synced).toNat = n * ticks_per_t g := by
      have := h.len
      have := h.sync
      rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le]; omega), hat]
      exact h.len
    have p : phase_at (adv (Sc k g) c w hh cy ins) q q.cart_at =
        (g.tick_phase.toNat + n * ticks_per_t g) % 256 := by
      show (g.tick_phase.toNat + (q.cart_at - q.synced).toNat) % 256 = _
      rw [since]
    rw [p, d, tpt, ph, UInt8.toNat_add, UInt8.toNat_ofNat']
    have m : M_T = 4 := rfl
    rw [m]
    congr 1
    omega
  rw [cart_sync_eq] at post
  change flushed chunk q (adv (Sc k g) c w hh cy ins) =
    Sc (iter Cart.Cart.tick (hits (phase_at (adv (Sc k g) c w hh cy ins) q q.cart_at)
        ((adv (Sc k g) c w hh cy ins).counters.ticks - q.cart_at).toNat 256) k)
      (flushed chunk q (adv gs c w hh cy ins)) at post
  rw [htk] at post
  -- the reference M-cycle
  have rR : real chunk q g = Sc g.cart (tail (flushed chunk q gs)) := by
    unfold real; rw [eR]; rfl
  simp only [m_cycle, hbody, if_true]
  have e1 : Gc c w hh cy ins (Sc k (real chunk q g)) =
      Sc k { Gc c w hh cy ins (flushed chunk q gs) with
        ppu := DmaPpu.set_halted (Gc c w hh cy ins (flushed chunk q gs)).ppu (held (flushed chunk q gs)) } := by
    rw [rR]; rfl
  have hd : Idle (Gc c w hh cy ins (flushed chunk q gs)) := by
    rw [hR]; exact law.idle_gc _ _ _ _ _ _ (law.idle_run_t n _ hidle)
  have hen' : DmaPpu.hdma_enabled (Gc c w hh cy ins (flushed chunk q gs)).ppu = false := by
    have : (flushed chunk q g).ppu = (flushed chunk q gs).ppu := by rw [eR]; rfl
    show DmaPpu.hdma_enabled (flushed chunk q gs).ppu = false
    rw [← this]; exact hen
  have e2 := law.halt_flag M_T _ (held (flushed chunk q gs)) hd hen'
  rw [e1, run_t_Sc]
  rw [show ∀ (x : Gb P A) (p : P), ({ x with ppu := p } : Gb P A).tick_phase = x.tick_phase from fun _ _ => rfl,
    show ∀ (x : Gb P A) (p : P), ticks_per_t ({ x with ppu := p } : Gb P A) = ticks_per_t x from fun _ _ => rfl,
    e2, e3]
  unfold real
  rw [post]
  simp only [m_cycle_tail, tail, Sc, law.halted_twice]
  rfl

/-! ## What `cart_sync` gives the two steps -/

theorem synced_facts (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle) {q q' : Lag}
    {gb g : Gb P A} {n : Nat} (h : LagW Good q gb n) (hcs : cart_sync q gb = (q', g)) :
    LagW Good q' g n ∧ q'.cart_at = g.counters.ticks ∧ real chunk q gb = real chunk q' g := by
  have hq : q' = { q with cart_at := gb.counters.ticks } := by
    have := congrArg Prod.fst hcs; rw [cart_sync_eq] at this; exact this.symm
  have hg : g = Sc g.cart gb := by
    have := congrArg Prod.snd hcs; rw [cart_sync_eq] at this; dsimp only at this; subst this; rfl
  have fe := flushed_cart_sync chunk q gb h.sync h.cart
  rw [hcs] at fe
  refine ⟨?_, ?_, ?_⟩
  · have hs := h.sync
    have hc := h.cart
    rw [hq, hg]
    exact ⟨good_Sc law gb _ h.good, Nat.le_trans hs hc, Nat.le_refl _, h.len, h.owed, h.clock, h.tick, h.apu⟩
  · rw [hq, hg]; rfl
  · unfold real; rw [← fe]

/-! ## 2. A read of cartridge RAM -/

/-- **A plain read M-cycle of cartridge RAM** (`cart_sync`, then `Cart::read`). `c0` is any
cartridge: `base` only has to be `Idle`. -/
theorem plain_cartram_read_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    {q q' : Lag} {gb g : Gb P A} {n : Nat} (h : LagW Good q gb n) (out : Output)
    (a : UInt16) (ha1 : 0xA000 ≤ a.toNat) (ha2 : a.toNat < 0xC000)
    (hcs : cart_sync q gb = (q', g))
    (hpins : g.cpu.next = .read a) (c : PlainCond g (g.cart.read a))
    (hroom : g.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q'.apu_owed.toNat + hits g.tick_phase.toNat ((n + 4) * ticks_per_t g) 2 < 2 ^ 64)
    (hpend : g.ie &&& (flushed chunk q' g).iflag &&& 0x1F = g.ie &&& g.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q' g).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q' g).ppu = ((real chunk q' g).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base q' g c0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q' (adv g (Cpu.clock g.cpu (g.cart.read a) { pending := g.ie &&& g.iflag &&& 0x1F })
          g.wram g.hram (g.counters.cycles + 1)
          (if Cpu.at_fetch g.cpu then g.counters.instructions + 1 else g.counters.instructions)), out) := by
  obtain ⟨hw, hat, er⟩ := synced_facts chunk law h hcs
  rw [er]
  obtain ⟨hcart, rr⟩ := real_synced chunk law hw hat
  have hp : (real chunk q' g).ie &&& (real chunk q' g).iflag &&& 0x1F = g.ie &&& g.iflag &&& 0x1F := by
    show (real chunk q' g).ie &&& (flushed chunk q' g).iflag &&& 0x1F = _
    rw [rr.ie, hpend]
  have hrd : read_other (real chunk q' g) a = g.cart.read a := by
    rw [PlainBus.read_other_cart_ram _ _ ha1 ha2, hcart]
  have cR := c.transfer rr hp
  rw [← hrd] at cR
  have hbody := Equiv.plain_read_body _ out a (cR.quiet hrq) cR.phase cR.phase2 cR.was cR.copy cR.stall
    cR.halt cR.req (by rw [rr.cpu]; exact hpins) (Or.inr (Or.inl ⟨ha1, by omega⟩)) cR.plain
  rw [rr.cpu, hrd, hp, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  have hstop : ((Cpu.clock g.cpu (g.cart.read a) { pending := g.ie &&& g.iflag &&& 0x1F }).phase
      == .stopped) = (g.cpu.phase == .stopped) := by
    have e2 : (g.cpu.phase == .stopped) = false := by
      rw [Bool.eq_false_iff]; intro e; exact c.phase2 (by revert e; cases g.cpu.phase <;> intro e <;> first | rfl | cases e)
    rw [e2, Bool.eq_false_iff]
    intro e
    exact c.cstop (by
      revert e
      cases (Cpu.clock g.cpu (g.cart.read a) { pending := g.ie &&& g.iflag &&& 0x1F }).phase <;>
        intro e <;> first | rfl | cases e)
  have e : Sc g.cart (real chunk q' g) = real chunk q' g := by rw [← hcart]; rfl
  have core := cart_core chunk law hw hat g.cart c0 _ _ _ _ _ hroom howed hstop hidle hen out
    (by rw [e]; exact hbody)
  exact core

/-! ## 3. A write to the cartridge -/

/-- The body of a cartridge write M-cycle on the real console. -/
theorem plain_cart_body (R : Gb P A) (out : Output) (a : UInt16) (v : UInt8) (hq : Steps.Quiet R)
    (hph : R.cpu.phase ≠ .halted) (hph2 : R.cpu.phase ≠ .stopped)
    (hwas : R.hdma.was_halted = false) (hcopy : R.hdma.copying = false) (hstall : R.stall = 0)
    (hhalt : R.halt_cycles = 0) (hreq : R.hdma.request = .None)
    (hpins : R.cpu.next = .write a v)
    (ha : a.toNat < 0x8000 ∨ (0xA000 ≤ a.toNat ∧ a.toNat < 0xC000))
    (hp : Steps.PlainCpu { R with counters := { R.counters with cycles := R.counters.cycles + 1 } } 0xFF) :
    m_cycle_body R out =
      (Gc (Cpu.clock R.cpu 0xFF { pending := R.ie &&& R.iflag &&& 0x1F }) R.wram R.hram
        (R.counters.cycles + 1)
        (if Cpu.at_fetch R.cpu then R.counters.instructions + 1 else R.counters.instructions)
        (Sc (R.cart.write a v) R), out, true) := by
  rw [Steps.body_running R out hq hph hph2 hwas hcopy hstall hhalt hreq]
  have hbusy : (count_fetch { R with counters := { R.counters with cycles := R.counters.cycles + 1 } }).dma.busy
      = false := by
    have := hp.dma; simp only [count_fetch] at *; split <;> simp [OamDma.busy, this]
  have hw := PlainBus.cpu_write_cart Hdma.hooks _ a v out hbusy ha
  have hx : (decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)) = false := by
    rw [Bool.eq_false_iff]; intro hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt16.le_iff_toNat_le,
      UInt16.reduceToNat] at hc; omega
  rw [Steps.cpu_access_write ({ R with counters := { R.counters with cycles := R.counters.cycles + 1 } })
    out a v hpins hx _ hw (by unfold count_fetch; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hp]
  simp only [Steps.plain_done, count_fetch, Gc, Sc]
  split <;> rfl

/-- **A plain write M-cycle to the cartridge** (ROM area: the mapper; $A000-$BFFF: RAM or the
board's registers): `cart_sync`, then `Cart::write`. -/
theorem plain_cart_write_step (chunk : Bool) {Good Idle : Gb P A → Prop} (law : Laws Good Idle)
    {q q' : Lag} {gb g : Gb P A} {n : Nat} (h : LagW Good q gb n) (out : Output)
    (a : UInt16) (v : UInt8) (ha : a.toNat < 0x8000 ∨ (0xA000 ≤ a.toNat ∧ a.toNat < 0xC000))
    (hcs : cart_sync q gb = (q', g))
    (hpins : g.cpu.next = .write a v) (c : PlainCond g 0xFF)
    (hroom : g.counters.ticks.toNat + 8 < 2 ^ 59 - 2 ^ 18)
    (howed : q'.apu_owed.toNat + hits g.tick_phase.toNat ((n + 4) * ticks_per_t g) 2 < 2 ^ 64)
    (hpend : g.ie &&& (flushed chunk q' g).iflag &&& 0x1F = g.ie &&& g.iflag &&& 0x1F)
    (hen : DmaPpu.hdma_enabled (flushed chunk q' g).ppu = false)
    (hrq : DmaPpu.take_hdma_request (real chunk q' g).ppu = ((real chunk q' g).ppu, false))
    (c0 : Cart.Cart) (hidle : Idle (base q' g c0)) :
    m_cycle (real chunk q gb) out =
      (real chunk q' (adv (Sc (g.cart.write a v) g)
          (Cpu.clock g.cpu 0xFF { pending := g.ie &&& g.iflag &&& 0x1F })
          g.wram g.hram (g.counters.cycles + 1)
          (if Cpu.at_fetch g.cpu then g.counters.instructions + 1 else g.counters.instructions)), out) ∧
    LagW Good q' (adv (Sc (g.cart.write a v) g)
          (Cpu.clock g.cpu 0xFF { pending := g.ie &&& g.iflag &&& 0x1F })
          g.wram g.hram (g.counters.cycles + 1)
          (if Cpu.at_fetch g.cpu then g.counters.instructions + 1 else g.counters.instructions)) (n + 4) := by
  obtain ⟨hw, hat, er⟩ := synced_facts chunk law h hcs
  refine ⟨?_, lagw_adv law (lagw_Sc law hw _) _ _ _ _ _ hroom howed⟩
  rw [er]
  obtain ⟨hcart, rr⟩ := real_synced chunk law hw hat
  have hp : (real chunk q' g).ie &&& (real chunk q' g).iflag &&& 0x1F = g.ie &&& g.iflag &&& 0x1F := by
    show (real chunk q' g).ie &&& (flushed chunk q' g).iflag &&& 0x1F = _
    rw [rr.ie, hpend]
  have cR := c.transfer rr hp
  have hbody := plain_cart_body _ out a v (cR.quiet hrq) cR.phase cR.phase2 cR.was cR.copy cR.stall
    cR.halt cR.req (by rw [rr.cpu]; exact hpins) ha cR.plain
  rw [rr.cpu, hp, hcart, rr.wram, rr.hram, rr.cycles, rr.instructions] at hbody
  have hstop : ((Cpu.clock g.cpu 0xFF { pending := g.ie &&& g.iflag &&& 0x1F }).phase
      == .stopped) = (g.cpu.phase == .stopped) := by
    have e2 : (g.cpu.phase == .stopped) = false := by
      rw [Bool.eq_false_iff]; intro e; exact c.phase2 (by revert e; cases g.cpu.phase <;> intro e <;> first | rfl | cases e)
    rw [e2, Bool.eq_false_iff]
    intro e
    exact c.cstop (by
      revert e
      cases (Cpu.clock g.cpu 0xFF { pending := g.ie &&& g.iflag &&& 0x1F }).phase <;>
        intro e <;> first | rfl | cases e)
  exact cart_core chunk law hw hat _ c0 _ _ _ _ _ hroom howed hstop hidle hen out hbody

/-! ## `remap` and the map invariant -/

/-- `remap` after a ROM-area write: quick's map is the console's. -/
theorem remap_map (q : Loop.Quick) (g : Gb P A) :
    (Loop.remap q g).rom_lo = g.cart.rom_offset 0 ∧
    (Loop.remap q g).rom_hi = g.cart.rom_offset 0x4000 ∧
    (Loop.remap q g).boot = g.boot_mapped ∧
    (Loop.remap q g).wram_hi = wram_index g 0xD000 ∧
    (Loop.remap q g).lag = q.lag :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem huc3_extended_bank (m : Cart.Huc3) (v : UInt8) : (Cart.Huc3.extended m v).bank = m.bank := by
  unfold Cart.Huc3.extended
  dsimp only
  repeat' split
  all_goals rfl

theorem huc3_execute_bank (m : Cart.Huc3) : (Cart.Huc3.execute m).bank = m.bank := by
  unfold Cart.Huc3.execute
  dsimp only
  repeat' split
  all_goals first | rfl | exact huc3_extended_bank m _

theorem huc3_write_register_bank (m : Cart.Huc3) (v : UInt8) :
    (Cart.Huc3.write_register m v).bank = m.bank := by
  unfold Cart.Huc3.write_register
  repeat' split
  all_goals first | rfl | exact huc3_execute_bank m

/-- A write to $A000-$BFFF does not move ROM, so quick need not `remap`. -/
theorem ram_write_rom (k : Cart.Cart) (a : UInt16) (v : UInt8) (h1 : 0xA000 ≤ a.toNat)
    (h2 : a.toNat < 0xC000) : CartRom.SameRom k (k.write a v) := by
  have lt : ¬ a < 0x8000 := by
    rw [UInt16.lt_iff_toNat_lt, show (0x8000 : UInt16).toNat = 0x8000 from rfl]; omega
  have rg : (decide (0xA000 ≤ a) && decide (a < 0xC000)) = true := by
    rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, UInt16.le_iff_toNat_le,
      UInt16.lt_iff_toNat_lt, show (0xA000 : UInt16).toNat = 0xA000 from rfl,
      show (0xC000 : UInt16).toNat = 0xC000 from rfl]
    exact ⟨h1, h2⟩
  unfold Cart.Cart.write
  rw [if_neg lt, if_pos rg]
  unfold Cart.Cart.write_window
  split
  · exact CartRom.SameRom.refl _
  · exact ⟨rfl, fun _ => rfl⟩
  · exact CartRom.SameRom.refl _
  · exact ⟨rfl, fun _ => rfl⟩
  · split
    · rename_i m hm
      refine ⟨rfl, fun b => ?_⟩
      unfold Cart.Cart.rom_offset Cart.Cart.rom_bank_low Cart.Cart.rom_bank_high
      rw [hm]; rfl
    · exact CartRom.SameRom.refl _
  · split
    · rename_i m hm
      refine ⟨rfl, fun b => ?_⟩
      unfold Cart.Cart.rom_offset Cart.Cart.rom_bank_low Cart.Cart.rom_bank_high
      rw [hm]; rfl
    · exact CartRom.SameRom.refl _
  · split
    · rename_i m hm
      refine ⟨rfl, fun b => ?_⟩
      unfold Cart.Cart.rom_offset Cart.Cart.rom_bank_low Cart.Cart.rom_bank_high
      rw [hm]
      dsimp only
      unfold Cart.Huc3.bank_high
      rw [huc3_write_register_bank]
    · exact CartRom.SameRom.refl _

/-! ## What quick's code does (lib.rt `quick_read`, `quick_write`) -/

section Code

variable {P A : Type} [Lib.LibPpu P] [QuickApu A]

theorem quick_read_cartram (q : Loop.Quick) (gb : Gb P A) (a : UInt16) (h1 : 0xA000 ≤ a.toNat)
    (h2 : a.toNat < 0xC000) :
    Loop.quick_read q gb a = some ((cart_sync q.lag gb).2.cart.read a,
      { q with lag := (cart_sync q.lag gb).1 }, (cart_sync q.lag gb).2) := by
  have ne : ¬ (a == 0xFFFF) = true := by
    rw [beq_iff_eq]; intro e; subst e; exact absurd h2 (by decide)
  unfold Loop.quick_read
  simp only [ge_iff_le, Bool.and_eq_true, decide_eq_true_eq, UInt16.le_iff_toNat_le,
    UInt16.lt_iff_toNat_lt, UInt16.reduceToNat]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg ne, if_pos ⟨h1, h2⟩]

theorem quick_write_cart (q : Loop.Quick) (gb : Gb P A) (a : UInt16) (v : UInt8)
    (ha : a.toNat < 0x8000 ∨ (0xA000 ≤ a.toNat ∧ a.toNat < 0xC000)) :
    Loop.quick_write q gb a v =
      some (if a < 0x8000 then
          Loop.remap { q with lag := (cart_sync q.lag gb).1 }
            (Sc ((cart_sync q.lag gb).2.cart.write a v) (cart_sync q.lag gb).2)
        else { q with lag := (cart_sync q.lag gb).1 },
        Sc ((cart_sync q.lag gb).2.cart.write a v) (cart_sync q.lag gb).2) := by
  unfold Loop.quick_write
  simp only [ge_iff_le, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, UInt16.le_iff_toNat_le,
    UInt16.lt_iff_toNat_lt, UInt16.reduceToNat]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by intro h; omega), if_pos ha]
  rfl

end Code

end Ratboy.Quick.CaseCart
