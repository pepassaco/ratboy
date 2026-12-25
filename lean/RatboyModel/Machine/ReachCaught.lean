/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodIo
import RatboyModel.Ppu.GoodOam
import RatboyModel.Machine.ReachUnit
import RatboyModel.Machine.ReachAll
/-! `Gb::cycle` leaves the concrete PPU `Caught`: its event cache is fresh and, with the LCD on,
every event is after the clock. Only `Good` at the entry of the T-cycle runs is assumed. -/

namespace Ratboy.Machine.Reach

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Ppu Ratboy.Ppu.GoodPpu Ratboy.Quick Ratboy.Quick.Behind
open Ratboy.Machine.Link

variable {A : Type} [MachineApu A]

/-- A held window: `Good` at its first T-cycle run and, at normal speed, at its second. -/
def WindowRuns (w : Gb Ppu.Unit A) : Prop :=
  Good w.ppu ∧ (w.double_speed = false → Good (Hdma.copy_if (run_t 2 w) false).ppu)

/-- `Good` where an HDMA M-cycle needs it, from the body's state `b`. -/
def HdmaRuns (b : Gb Ppu.Unit A) : Prop :=
  if b.hdma.copying then
    if b.hdma.resume then
      let c : Gb Ppu.Unit A := { b with hdma := { b.hdma with resume := false, copying := false } }
      let d := if !c.hdma.no_irq then Dma.«begin» c else c
      if d.cpu.phase == .stopped then Good b.ppu
      else Good (complete_cpu d d.hdma.fetched).ppu
    else if b.hdma.tail then Good b.ppu
    else WindowRuns b
  else
    let f := service_fetch (Dma.«begin» (count_fetch b))
    WindowRuns (Hdma.start f.1 f.2)

/-- `Good` at the T-cycle runs of one powered M-cycle from `h`. -/
def MCycleRuns (h : Gb Ppu.Unit A) : Prop :=
  ∀ out, if (m_cycle_body h out).2.2 then Good (m_cycle_body h out).1.ppu
    else Good (prologue h).ppu ∧ HdmaRuns (m_cycle_body h out).1

/-- `Good` at the T-cycle runs inside one `Gb::cycle`. -/
def RunsGood (g : Gb Ppu.Unit A) (i : Input) : Prop :=
  let s := settle { g with joypad := { g.joypad with buttons := i.buttons } } i.power
  s.2 = true → MCycleRuns s.1

private theorem cc_of {g g' : Gb Ppu.Unit A} (z : Z g g') : g'.ppu.ppu.cc = g.ppu.ppu.cc :=
  z.2 unit_cc

/-- Four or two T-cycles from `Good` with room: `Good`, `Caught`, and at most 16 dots later. -/
private theorem run_c (g : Gb Ppu.Unit A) (n : Nat) (h1 : 2 ≤ n) (h4 : n ≤ 4) (good : Good g.ppu)
    (room : g.ppu.ppu.cc.toNat + 32 < ROOM) :
    Good (run_t n g).ppu ∧ Caught (run_t n g).ppu ∧ (run_t n g).ppu.ppu.cc.toNat ≤ g.ppu.ppu.cc.toNat + 16 := by
  have ht : ticks_per_t g ≤ 2 ∧ 1 ≤ ticks_per_t g := by
    unfold ticks_per_t
    exact ⟨by split <;> decide, by split <;> decide⟩
  have hm : n * ticks_per_t g ≤ 8 := Nat.mul_le_mul h4 ht.1
  have r := run_good g n good (by omega)
  have hs := CatchUp.stepN_cases g.ppu.ppu.toCore
  refine ⟨r.1, r.2.1 (Or.inl ?_), ?_⟩
  · have : n ≤ n * ticks_per_t g := Nat.le_mul_of_pos_right n (by omega)
    unfold dotsIn
    omega
  · rw [r.2.2.2.2.2.2]
    have hD : dotsIn g.tick_phase.toNat (n * ticks_per_t g) ≤ 4 := by unfold dotsIn; omega
    have : CatchUp.stepN g.ppu.ppu.toCore * dotsIn g.tick_phase.toNat (n * ticks_per_t g) ≤ 2 * 4 :=
      Nat.mul_le_mul (by omega) hD
    omega

private theorem c_advance (g : Gb Ppu.Unit A) (good : Good g.ppu) (room : g.ppu.ppu.cc.toNat + 8 < ROOM)
    (c : Caught g.ppu) : Caught (Dma.advance g).ppu := by
  unfold Dma.advance
  dsimp only
  split
  · exact caught_set_oam_dma _ _ good room c
  · exact c

/-- What `advance` leaves when it did not restart at position 0. -/
private theorem good_advance (g : Gb Ppu.Unit A) (good : Good g.ppu) (h : (Dma.advance g).dma.pos ≠ 0) :
    (Dma.advance g).ppu = g.ppu := by
  unfold Dma.advance at h ⊢
  dsimp only at h ⊢
  split
  · next e => rw [if_pos e] at h; exact absurd rfl h
  · rfl

private theorem c_finish_dma (g : Gb Ppu.Unit A) (good : Good g.ppu) (room : g.ppu.ppu.cc.toNat + 8 < ROOM)
    (c : Caught g.ppu) : Caught (Dma.finish_dma g).ppu := by
  unfold Dma.finish_dma
  dsimp only
  split <;> exact caught_set_oam_dma _ _ good room c

private theorem c_after (g : Gb Ppu.Unit A) (good : Good g.ppu) (room : g.ppu.ppu.cc.toNat + 8 < ROOM)
    (c : Caught g.ppu) (w : Gb Ppu.Unit A → Gb Ppu.Unit A)
    (hw : ∀ x, Caught x.ppu → Caught (w x).ppu) :
    Caught (let x := Dma.advance g
            if x.dma.pos < Dma.OAM_SIZE then w x else if x.dma.pos == Dma.OAM_SIZE then Dma.finish_dma x else x).ppu := by
  have a := c_advance g good room c
  dsimp only
  split
  · exact hw _ a
  · next h =>
    split
    · have e := good_advance g good (fun z => h (by rw [z]; exact (by decide : (0 : UInt8) < Dma.OAM_SIZE)))
      exact c_finish_dma _ (e ▸ good) (by rw [e]; exact room) a
    · exact a

private theorem c_begin (g : Gb Ppu.Unit A) (good : Good g.ppu) (room : g.ppu.ppu.cc.toNat + 8 < ROOM)
    (c : Caught g.ppu) : Caught (Dma.«begin» g).ppu := by
  unfold Dma.«begin»
  dsimp only
  split
  · exact c
  · unfold Dma.step
    refine c_after _ (by exact good) (by exact room) (by exact c) (fun x => { x with ppu := DmaPpu.dma_write x.ppu x.dma.pos (Dma.source_byte x x.dma.pos) })
      (fun x cx => caught_dma_write _ _ _ cx)

private theorem vram_dst (d : UInt16) :
    0x8000 ≤ (0x8000 ||| (d &&& 0x1FFF) : UInt16).toNat ∧ (0x8000 ||| (d &&& 0x1FFF) : UInt16).toNat ≤ 0x9FFF := by
  have h : (d &&& 0x1FFF : UInt16).toNat < 2 ^ 13 := by
    rw [UInt16.toNat_and]; exact Nat.lt_succ_of_le Nat.and_le_right
  have e : (0x8000 ||| (d &&& 0x1FFF) : UInt16).toNat = 2 ^ 15 * 1 + (d &&& 0x1FFF : UInt16).toNat := by
    rw [UInt16.toNat_or, Nat.two_pow_add_eq_or_of_lt (by omega)]; rfl
  exact ⟨by omega, by omega⟩

private theorem c_copy_byte (g : Gb Ppu.Unit A) (b : Bool) (good : Good g.ppu)
    (room : g.ppu.ppu.cc.toNat + 8 < ROOM) (c : Caught g.ppu) : Caught (Hdma.copy_byte g b).ppu := by
  unfold Hdma.copy_byte
  dsimp only
  refine caught_vram_write _ _ _ ?_ ?_ ?_
  · exact (vram_dst _).1
  · exact (vram_dst _).2
  · cases b
    · exact c
    · simp only [if_true]
      unfold Dma.step_during_hdma
      split
      · exact c
      · refine c_after _ (by exact good) (by exact room) (by exact c) (fun x => Dma.hdma_oam_write x g.hdma.src (Hdma.read_source g g.hdma.src)) (fun x cx => ?_)
        unfold Dma.hdma_oam_write
        dsimp only
        split
        · exact caught_of_fields cx rfl rfl rfl rfl rfl rfl rfl rfl
        · exact cx

private theorem c_copy_if (g : Gb Ppu.Unit A) (b : Bool) (good : Good g.ppu)
    (room : g.ppu.ppu.cc.toNat + 8 < ROOM) (c : Caught g.ppu) : Caught (Hdma.copy_if g b).ppu := by
  unfold Hdma.copy_if
  split
  · exact c_copy_byte g b good room c
  · exact c

private theorem z_copy_if' (g : Gb Ppu.Unit A) (b : Bool) : Z g (Hdma.copy_if g b) := by
  unfold Hdma.copy_if
  split
  · exact z_copy_byte g b
  · exact Z.refl _

private theorem c_switch_off (g : Gb Ppu.Unit A) (c : Caught g.ppu) : Caught (Hdma.switch_off g).ppu := by
  unfold Hdma.switch_off
  split
  · dsimp only
    split
    · exact caught_disable_hdma _ c
    · exact c
  · exact c

private theorem c_finish (g : Gb Ppu.Unit A) (c : Caught g.ppu) : Caught (Hdma.finish g).ppu := by
  unfold Hdma.finish
  refine c_switch_off _ (caught_set_hdma_in_progress _ _ ?_)
  exact caught_take_hdma_request _ c

private theorem c_bytes_done (g : Gb Ppu.Unit A) (c : Caught g.ppu) : Caught (bytes_done g).ppu := by
  have s : Caught (shorten_pause g).ppu := by unfold shorten_pause; split <;> exact c
  unfold bytes_done
  dsimp only
  split
  · exact c_finish _ s
  · exact s

private theorem c_window (w : Gb Ppu.Unit A) (r : WindowRuns w) (room : w.ppu.ppu.cc.toNat + 64 < ROOM) :
    Caught (window w).ppu := by
  have k : Caught (Hdma.copy_window w).ppu := by
    unfold Hdma.copy_window
    cases hd : w.double_speed
    · have a := run_c w 2 (by omega) (by omega) r.1 (by omega)
      have e1 := cc_of (z_copy_if' (run_t 2 w) false)
      have g2 := r.2 hd
      have b := run_c (Hdma.copy_if (run_t 2 w) false) 2 (by omega) (by omega) g2 (by rw [e1]; omega)
      simp only [Bool.false_eq_true, if_false]
      refine c_copy_if _ true b.1 ?_ b.2.1
      have := b.2.2
      rw [e1] at this
      show (run_t 2 (Hdma.copy_if (run_t 2 w) false)).ppu.ppu.cc.toNat + 8 < ROOM
      omega
    · have a := run_c w 4 (by omega) (by omega) r.1 (by omega)
      simp only [if_true]
      exact c_copy_if _ true a.1 (show (run_t 4 w).ppu.ppu.cc.toNat + 8 < ROOM by omega) a.2.1
  unfold window Hdma.copy_cycle
  dsimp only
  split
  · exact c_bytes_done _ k
  · exact k

private theorem c_prologue (h : Gb Ppu.Unit A) (c : Caught h.ppu) : Caught (prologue h).ppu := by
  have s : ∀ x : Gb Ppu.Unit A, Caught x.ppu → Caught (Speed.stop_wake x).ppu := fun x cx => by
    unfold Speed.stop_wake
    split
    · exact caught_set_stopped _ _ cx
    · exact cx
  have p : ∀ x : Gb Ppu.Unit A, Caught x.ppu → Caught (Hdma.poll x).ppu := fun x cx => by
    unfold Hdma.poll Hdma.take_request
    dsimp only
    split <;> exact caught_take_hdma_request _ cx
  have t : ∀ x : Gb Ppu.Unit A, Caught x.ppu → Caught (Hdma.track_halt x).ppu := fun x cx => by
    have px := p x cx
    unfold Hdma.track_halt
    dsimp only
    split
    · exact px
    · split
      · unfold Hdma.halt_exit Hdma.hdma_period
        dsimp only
        repeat' split
        all_goals first
          | exact caught_hdma_period _ px
          | exact px
      · exact px
  unfold prologue
  exact t _ (s _ (by unfold joypad_update; exact c))

private theorem prologue_copying (h : Gb Ppu.Unit A) : (prologue h).hdma.copying = h.hdma.copying := by
  have s : ∀ x : Gb Ppu.Unit A, (Speed.stop_wake x).hdma = x.hdma := fun x => by
    unfold Speed.stop_wake; split <;> rfl
  have p : ∀ x : Gb Ppu.Unit A, (Hdma.poll x).hdma.copying = x.hdma.copying := fun x => by
    unfold Hdma.poll Hdma.take_request
    dsimp only
    split <;> rfl
  have t : ∀ x : Gb Ppu.Unit A, (Hdma.track_halt x).hdma.copying = x.hdma.copying := fun x => by
    rw [← p x]
    unfold Hdma.track_halt
    dsimp only
    split
    · rfl
    · split
      · unfold Hdma.halt_exit Hdma.hdma_period
        dsimp only
        repeat' split
        all_goals rfl
      · rfl
  unfold prologue
  dsimp only
  rw [t, s]
  rfl

private theorem m_cycle_caught (h : Gb Ppu.Unit A) (out : Gb.Output) (r : MCycleRuns h)
    (room : h.ppu.ppu.cc.toNat + 128 < ROOM) (c : h.hdma.copying = false ∨ Caught h.ppu) :
    Caught (m_cycle h out).1.ppu := by
  have zb := cc_of (z_body h out)
  have rb := r out
  have nr : (m_cycle_body h out).2.2 = false →
      (m_cycle_body h out).1 = prologue h ∨ (m_cycle_body h out).1.hdma.copying = false := by
    unfold m_cycle_body
    dsimp only
    split
    · exact fun _ => Or.inl rfl
    · next nc =>
      split
      · exact fun e => Bool.noConfusion e
      · split
        · refine fun _ => Or.inr ?_
          have e : (dmg_early_wake (prologue h)).hdma = (prologue h).hdma := by
            unfold dmg_early_wake; split
            · rfl
            · dsimp only; repeat' split
              all_goals rfl
          rw [e]; exact Bool.eq_false_iff.mpr nc
        · exact fun e => Bool.noConfusion e
  unfold m_cycle
  dsimp only
  show Caught (DmaPpu.set_halted _ _)
  refine caught_set_halted _ _ ?_
  generalize m_cycle_body h out = m at zb rb nr ⊢
  obtain ⟨b, o, ran⟩ := m
  dsimp only at zb rb nr ⊢
  have rm : b.ppu.ppu.cc.toNat + 128 < ROOM := by rw [zb]; exact room
  cases ran
  case true => exact (run_c b 4 (by omega) (by omega) rb (by omega)).2.1
  obtain ⟨gp, hr⟩ := rb
  simp only [Bool.false_eq_true, if_false]
  unfold m_cycle_hdma
  unfold HdmaRuns at hr
  cases hc : b.hdma.copying
  · simp only [hc, Bool.false_eq_true, if_false] at hr ⊢
    refine c_window _ hr ?_
    have e1 := cc_of (z_count_fetch b)
    have e2 := cc_of (z_begin (count_fetch b))
    have e3 : (service_fetch (Dma.«begin» (count_fetch b))).1.ppu.ppu.cc =
        (Dma.«begin» (count_fetch b)).ppu.ppu.cc := by
      unfold service_fetch
      split
      · rfl
      · split
        · exact cc_of (z_cpu_read _ _)
        · rfl
    have e4 := cc_of (z_start (service_fetch (Dma.«begin» (count_fetch b))).1
      (service_fetch (Dma.«begin» (count_fetch b))).2)
    rw [e4, e3, e2, e1]; omega
  · simp only [hc, if_true] at hr ⊢
    unfold hdma_cycle
    cases hres : b.hdma.resume
    · simp only [hres, Bool.false_eq_true, if_false] at hr ⊢
      cases ht : b.hdma.tail
      · simp only [ht, Bool.false_eq_true, if_false] at hr ⊢
        exact c_window b hr (by omega)
      · simp only [ht, if_true] at hr ⊢
        exact c_finish _ (run_c b 4 (by omega) (by omega) hr (by omega)).2.1
    · simp only [hres, if_true] at hr ⊢
      unfold resume_cycle
      dsimp only
      generalize hcc : ({ b with hdma := { b.hdma with resume := false, copying := false } } : Gb Ppu.Unit A) = k at hr ⊢
      have ek : k.ppu = b.ppu := by rw [← hcc]
      have zd : (if !b.hdma.no_irq then Dma.«begin» k else k).ppu.ppu.cc = b.ppu.ppu.cc := by
        split
        · rw [cc_of (z_begin k), ek]
        · rw [ek]
      have cd : Caught b.ppu → Good b.ppu → Caught (if !b.hdma.no_irq then Dma.«begin» k else k).ppu := by
        intro cb gb
        split
        · exact c_begin k (ek ▸ gb) (by rw [ek]; omega) (ek ▸ cb)
        · exact ek ▸ cb
      generalize (if !b.hdma.no_irq then Dma.«begin» k else k) = d at hr zd cd ⊢
      cases hs : (d.cpu.phase == .stopped)
      · have hn : ¬ (d.cpu.phase == .stopped) = true := by rw [hs]; decide
        rw [if_neg hn] at hr
        rw [if_neg Bool.false_ne_true]
        refine (run_c _ 4 (by omega) (by omega) hr ?_).2.1
        rw [cc_of (z_complete d d.hdma.fetched), zd]; omega
      · rw [if_pos hs] at hr
        rw [if_pos rfl]
        have eb : b = prologue h := (nr rfl).resolve_right (by rw [hc]; decide)
        have ch : Caught h.ppu := c.resolve_left (by
          rw [← prologue_copying, ← eb, hc]; decide)
        exact cd (eb ▸ c_prologue h ch) hr

private theorem off_ppu (y : Gb Ppu.Unit A) : (off_cycle y).ppu = y.ppu := by
  have t : ∀ (n : Nat) (z : Gb Ppu.Unit A), (off_ticks n z).ppu = z.ppu := by
    intro n
    induction n with
    | zero => intro z; rfl
    | succ n ih => intro z; exact (ih (off_tick z)).trans rfl
  unfold off_cycle
  dsimp only
  split <;> simp only [t]

private theorem fresh_copying (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) :
    (fresh cart boot init config counters : Gb Ppu.Unit A).hdma.copying = false := by
  have pb : ∀ g : Gb Ppu.Unit A, (post_boot g).hdma.copying = g.hdma.copying := fun g => by
    have s : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_start x b c).hdma.copying = x.hdma.copying :=
      fun x b c => by unfold boot_start; dsimp only; repeat' split
                      all_goals rfl
    have cl : ∀ x : Gb Ppu.Unit A, (boot_clear x).hdma.copying = x.hdma.copying := fun x => by unfold boot_clear; rfl
    have m : ∀ (x : Gb Ppu.Unit A) (b : Bool) (t : UInt8), (boot_memory x b t).hdma.copying = x.hdma.copying :=
      fun x b t => by unfold boot_memory; rfl
    have p : ∀ (x : Gb Ppu.Unit A) (c : BootChoice) (d : Bool), (boot_ppu x c d).hdma.copying = x.hdma.copying :=
      fun x c d => by unfold boot_ppu; dsimp only; repeat' split
                      all_goals rfl
    have f : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_finish x b c).hdma.copying = x.hdma.copying :=
      fun x b c => by unfold boot_finish; dsimp only; repeat' split
                      all_goals rfl
    unfold post_boot
    dsimp only
    rw [f, p, m]
    split
    · rw [cl, s]
    · rw [s]
  have io : ∀ g : Gb Ppu.Unit A, (apply_io g init).hdma.copying = g.hdma.copying := fun g => by
    have q : ∀ h : Gb Ppu.Unit A, (apply_io_ppu h init).hdma.copying = h.hdma.copying := fun h => by
      unfold apply_io_ppu; rfl
    unfold apply_io
    exact q _
  have k : ∀ (g : Gb Ppu.Unit A) (has : Bool), g.hdma.copying = false →
      (if !has then post_boot (apply_io g init) else apply_io g init).hdma.copying = false := by
    intro g has h
    cases has
    · exact (pb _).trans ((io _).trans h)
    · exact (io _).trans h
  unfold fresh
  dsimp only
  refine k _ _ ?_
  rfl

/-- **`Gb::cycle` leaves the PPU `Caught`**, whatever the output so far. -/
theorem cycle_caught (g : Gb Ppu.Unit A) (i : Input) (out : Gb.Output) (s : Sane g) (c : Caught g.ppu)
    (r : RunsGood g i) (ticks : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18) :
    Caught (Gb.cycle Clock.m_cycle g i out).1.ppu := by
  have room : g.ppu.ppu.cc.toNat + 128 < ROOM := by
    have h := s.clock
    unfold ClockOk at h
    change g.ppu.ppu.cc.toNat ≤ _ at h
    unfold ROOM
    omega
  unfold RunsGood at r
  unfold Gb.cycle
  dsimp only
  generalize e : ({ g with joypad := { g.joypad with buttons := i.buttons } } : Gb Ppu.Unit A) = x at r ⊢
  have xp : x.ppu = g.ppu := by rw [← e]
  unfold settle at r ⊢
  cases hp : x.powered <;> cases hi : i.power <;>
    simp only [hp, hi, Bool.false_eq_true, if_false, if_true, Bool.not_true, Bool.not_false] at r ⊢
  · rw [off_ppu, xp]; exact c
  · have rr := r trivial
    have bd := power_up_cc x
    have hc : (power_up x).hdma.copying = false := by
      unfold power_up
      exact fresh_copying _ _ _ _ _
    generalize power_up x = y at rr bd hc ⊢
    change y.ppu.ppu.cc.toNat ≤ 300000 at bd
    exact m_cycle_caught y out rr (by unfold ROOM; omega) (Or.inl hc)
  · rw [off_ppu]
    exact xp ▸ c
  · exact m_cycle_caught _ out (r trivial) (by rw [xp]; exact room) (Or.inr (xp ▸ c))

#print axioms cycle_caught

end Ratboy.Machine.Reach
