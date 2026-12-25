/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.QuickAssembly
import RatboyModel.Ppu.VramLcd
import RatboyModel.Ppu.LoopEnds
import RatboyModel.Ppu.Wake
/-! **`RunPutVblank`**: a VRAM store commutes with the dots that stay before the renderer's
wake-up position (`wake`) and before `ly_time`. Only the renderer's run reads VRAM
(`Render.vram_at`); before `wake` no `Render.update` runs a state, and the events, the LY counter,
the predictions and the sprite tables commute with `setV` (`VramLcd.lean`). -/

namespace Ratboy.Ppu.VblankPut

open Lean Elab Tactic Meta in
/-- Splits the conjunctions among the hypotheses and drops the implications between propositions:
`omega` decides those through `Classical.propDecidable`, which the audit rejects. -/
local elab "clear_imps" : tactic => do
  let rec split (g : MVarId) (fuel : Nat) : MetaM MVarId := g.withContext do
    match fuel with
    | 0 => return g
    | fuel + 1 =>
      for d in (← getLCtx) do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        if t.isAppOfArity ``And 2 then
          let gs ← g.cases d.fvarId
          match gs[0]? with
          | some sg => return ← split sg.mvarId fuel
          | none => return g
      return g
  let g ← split (← getMainGoal) 64
  let g ← g.withContext do
    let mut g := g
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if t.isArrow then
        if (← isProp t.bindingDomain!) then
          g ← (try g.clear d.fvarId catch _ => pure g)
    return g
  replaceMainGoal [g]

/-- `omega` on each part of a conjunction, first without implications among the hypotheses
(see `clear_imps`). -/
local macro "omega_c" : tactic =>
  `(tactic| focus ((repeat' apply And.intro) <;> first | (clear_imps; omega) | omega))

open Ratboy.Ppu Ratboy.Ppu.CatchUp Ratboy.Ppu.GoodDot

/-- The renderer's wake-up position, as an integer. -/
def V (p : Core) : Int := (p.now.toNat : Int) - stepN p * p.cycles.toInt

/-! ## A renderer call before the wake-up position -/

theorem norun (q : Core) (t : UInt64) (x : ByteArray) (hc : q.cycles.toInt < 0)
    (hlo : -(2 ^ 40) ≤ q.cycles.toInt) (h1 : (t.toNat : Int) - q.now.toNat < 2 ^ 40)
    (h2 : -(2 ^ 40) < (t.toNat : Int) - q.now.toNat) (hn : q.now.toNat < 2 ^ 62)
    (h0 : q.now.toNat ≤ t.toNat ∨ 1 ≤ t.toNat) (hV : (t.toNat : Int) < V q) :
    Render.update (setV x q) t = setV x (Render.update q t) ∧ V (Render.update q t) = V q ∧
      (Render.update q t).cycles.toInt < 0 ∧ (Render.update q t).ds = q.ds ∧
      (Render.update q t).ly_time = q.ly_time := by
  have hS' : ((stepN q : Nat) : Int) = (if q.ds then 2 else 1) := by unfold stepN; cases q.ds <;> rfl
  unfold V at hV
  generalize hb : (if q.ds then (t - q.now).toInt64 >>> 1 else (t - q.now).toInt64) = b
  have e := bud_toInt q t (by omega_c) (by omega_c)
  rw [hb] at e
  have bd : ((stepN q : Nat) : Int) * b.toInt ≤ (t.toNat : Int) - q.now.toNat ∧
      (t.toNat : Int) - q.now.toNat < ((stepN q : Nat) : Int) * b.toInt + (stepN q : Nat) ∧
      0 ≤ (q.now.toNat : Int) + ((stepN q : Nat) : Int) * b.toInt ∧
      (q.now.toNat : Int) * 0 + b.toInt ≤ 2 ^ 40 ∧ -(2 ^ 40) ≤ b.toInt ∧ ((stepN q : Nat) = 1 ∨ (stepN q : Nat) = 2) := by
    rw [hS']
    cases hd : q.ds <;> simp only [hd, Bool.false_eq_true, if_false, if_true, Int.ediv_one] at e ⊢ <;>
      rcases h0 with h0 | h0 <;> omega_c
  obtain ⟨bd1, bd2, bd3, bd4, bd5, bd6⟩ := bd
  have hsum : (q.cycles + b).toInt = q.cycles.toInt + b.toInt := by
    rw [Int64.toInt_add, Int.bmod_eq_of_le] <;> omega_c
  have hneg : (q.cycles + b).toInt < 0 := by
    rw [hsum]
    rcases bd6 with h | h <;> rw [h] at bd1 bd2 hV <;> push_cast at bd1 bd2 hV <;> omega_c
  have hc1 : ¬ (q.cycles + b ≥ 0) := by
    intro h; have := (ge0 _).mp h; omega_c
  have hc2 : ¬ ((setV x q).cycles + b ≥ 0) := hc1
  have hb' : (if (setV x q).ds then (t - (setV x q).now).toInt64 >>> 1 else (t - (setV x q).now).toInt64) = b := hb
  rw [upd_named q t b hb, if_neg hc1, upd_named (setV x q) t b hb', if_neg hc2]
  refine ⟨rfl, ?_, hneg, rfl, rfl⟩
  have hN := shl_toNat' q q.now b (by rw [← hS']; omega_c) (by rw [← hS']; omega_c)
  unfold V
  have hs2 : stepN ({ q with now := q.now + Render.shl_ds q b.toUInt64, cycles := q.cycles + b } : Core) = stepN q := rfl
  rw [hs2]
  show ((q.now + Render.shl_ds q b.toUInt64).toNat : Int) - stepN q * (q.cycles + b).toInt = _
  rw [hN, hsum, ← hS']
  rcases bd6 with h | h <;> rw [h] <;> push_cast <;> omega_c

/-! ## The event loop before the wake-up position -/

theorem mem_V (r : Core) (i : Nat) (t : UInt64) (hi : i < 8) :
    V (Lcd.mem_event r i t) = V r ∧ (Lcd.mem_event r i t).ly_time = r.ly_time ∧
      (Lcd.mem_event r i t).ds = r.ds := by
  have k := mem_event_ctl r i t hi
  have e3 : (Lcd.mem_event r i t).ds = r.ds := congrArg Ctl.ds k
  have hs : stepN (Lcd.mem_event r i t) = stepN r := by unfold stepN; rw [e3]
  refine ⟨?_, congrArg Ctl.ly_time k, e3⟩
  unfold V; rw [hs, GoodKeeps.mem_event_now, GoodKeeps.mem_event_cycles]

theorem loop_c (c : UInt64) (B : Nat) (x : ByteArray) : ∀ (f : Nat) (q : Core), LI c B q →
    (c.toNat : Int) < V q → c.toNat < q.ly_time.toNat →
    Lcd.update_loop f (setV x q) c = setV x (Lcd.update_loop f q c) ∧
      V (Lcd.update_loop f q c) = V q ∧ (Lcd.update_loop f q c).ly_time = q.ly_time ∧
      (Lcd.update_loop f q c).ds = q.ds := by
  have ms := GoodPpu.memStep_of c B (LoopEnds.evs_step c B)
  intro f
  induction f with
  | zero => intro q _ _ _; exact ⟨rfl, rfl, rfl, rfl⟩
  | succ f ih =>
    intro q h hV hly
    have M := nme_le q NUM_EVENTS 0 DISABLED 0
    have hmin : ∀ i < NUM_EVENTS, (Lcd.next_mem_event q).1.toNat ≤ (q.evAt i).toNat :=
      fun i hi => M.2.1 i (Nat.zero_le _) (by omega)
    have hro := h.room
    rw [Lcd.update_loop, Lcd.update_loop]
    simp only [Lcd.next_mem_event_setV, setV.ev_ly]
    by_cases hf : q.ev_ly ≤ (Lcd.next_mem_event q).1
    · have hct : c < q.ev_ly := by rw [h.evly]; exact UInt64.lt_iff_toNat_lt.mpr hly
      simp only [if_pos hf, if_pos hct, and_self]
    · by_cases hct : c < (Lcd.next_mem_event q).1
      · simp only [if_neg hf, if_pos hct, and_self]
      · simp only [if_neg hf, if_neg hct]
        have hf' : (Lcd.next_mem_event q).1.toNat < q.ev_ly.toNat := by
          have := mt UInt64.le_iff_toNat_le.mpr hf; omega
        have hc' : (Lcd.next_mem_event q).1.toNat ≤ c.toNat := by
          have := mt UInt64.lt_iff_toNat_lt.mpr hct; omega
        rw [h.evly] at hf'
        rcases next_mem_event_val q with ⟨a, _⟩ | ⟨a, b⟩
        · exfalso; rw [a] at hc'
          have : DISABLED.toNat = 2 ^ 64 - 1 := rfl
          omega
        · have hnt : q.now.toNat ≤ (Lcd.next_mem_event q).1.toNat := by
            rw [a]; exact h.evs _ b
          have hlead := h.lead
          have hlag := h.lag
          have hcl := h.cyc_lo
          obtain ⟨E1, E2, _, _, E5⟩ := norun q (Lcd.next_mem_event q).1 x h.neg (by omega) (by omega_c)
            (by omega_c) (by omega_c) (Or.inl hnt) (by omega_c)
          rw [E1, Lcd.mem_event_setV]
          obtain ⟨L, hk, hn1, hn2, _⟩ := li_update h _ hnt (by omega) hc' hmin
          obtain ⟨_, e2, _, e4, e5, _, _, _⟩ := kept_fields hk
          have hs : stepN (Render.update q (Lcd.next_mem_event q).1) = stepN q := by unfold stepN; rw [e5]
          have L2 := ms _ _ _ L b (by rw [evAt_of_ev e4]; exact a.symm) hc' (by rw [e2]; exact hf')
            (fun i hi => by rw [evAt_of_ev e4]; exact hmin i hi) hn1 (by rw [hs]; exact hn2)
          obtain ⟨m1, m2, m3⟩ := mem_V (Render.update q (Lcd.next_mem_event q).1) (Lcd.next_mem_event q).2
            (Lcd.next_mem_event q).1 b
          obtain ⟨i1, i2, i3, i4⟩ := ih _ L2 (by rw [m1, E2]; exact hV) (by rw [m2, e2]; exact hly)
          exact ⟨i1, i2.trans (m1.trans E2), i3.trans (m2.trans e2), i4.trans (m3.trans e5)⟩

/-! ## One dot -/

theorem flush_nc (p : Core) (v : Video) :
    (Ppu.flush p v).1.now = p.now ∧ (Ppu.flush p v).1.cycles = p.cycles ∧ (Ppu.flush p v).1.ds = p.ds ∧
      (Ppu.flush p v).1.ly_time = p.ly_time := by
  obtain ⟨px, e⟩ := flush_shape p v
  rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩

theorem V_flush (p : Core) (v : Video) : V (Ppu.flush p v).1 = V p := by
  obtain ⟨a, b, c, _⟩ := flush_nc p v
  have hs : stepN (Ppu.flush p v).1 = stepN p := by unfold stepN; rw [c]
  unfold V; rw [hs, a, b]

theorem V_refresh (R : Core) : V (Ppu.refresh_ev_next R) = V R := by
  rw [refresh_eq]; generalize evmin R = e; rfl

theorem dot_c (p : Core) (v : Video) (x : ByteArray) (hl : (p.lcdc &&& 0x80 == 0) = false)
    (hr : p.r717_pixels = false) (hb : RunBounds.Bnd p) (hly : p.ly.toNat < 154) (hev : EvLy p) (T : Tm p)
    (room : p.cc.toNat + 2 < 2 ^ 60) (hV : (p.cc.toNat : Int) + stepN p < V p)
    (hlt : p.cc.toNat + stepN p < p.ly_time.toNat) :
    Ppu.dot_core (setV x p) v = (setV x (Ppu.dot_core p v).1, (Ppu.dot_core p v).2) ∧
      V (Ppu.dot_core p v).1 = V p := by
  obtain ⟨L, hc⟩ := li_dotIn p hr hb hly hev T room
  have hl' : ((setV x p).lcdc &&& 0x80 == 0) = false := hl
  rw [dot_core_on _ _ hl', dot_core_on _ _ hl]
  have ed : dotIn (setV x p) = setV x (dotIn p) := rfl
  have en : (setV x p).ev_next = p.ev_next := rfl
  rw [ed, en, setV.cc]
  have hVd : V (dotIn p) = V p := rfl
  have hlyd : (dotIn p).ly_time = p.ly_time := rfl
  generalize hq : dotIn p = q at L hc hVd hlyd
  have hlead := L.lead
  have hlag := L.lag
  have hcl := L.cyc_lo
  have hro := L.room
  have hS1 := stepN_cases p
  by_cases hct : q.cc < p.ev_next
  · simp only [if_pos hct]
    have a1 : (q.cc.toNat : Int) - q.now.toNat < 2 ^ 40 := by omega_c
    have a2 : -(2 ^ 40) < (q.cc.toNat : Int) - q.now.toNat := by omega_c
    have a3 : q.now.toNat < 2 ^ 62 := by omega_c
    have a4 : 1 ≤ q.cc.toNat := by omega_c
    have hcI : (q.cc.toNat : Int) = p.cc.toNat + stepN p := by exact_mod_cast hc
    have a5 : (q.cc.toNat : Int) < V q := by rw [hVd, hcI]; exact hV
    obtain ⟨E1, E2, _, _, _⟩ := norun q q.cc x L.neg (by omega) a1 a2 a3 (Or.inr a4) a5
    rw [E1, Ppu.flush_setV]
    exact ⟨rfl, (V_flush _ v).trans (E2.trans hVd)⟩
  · simp only [if_neg hct]
    have hcI0 : (q.cc.toNat : Int) = p.cc.toNat + stepN p := by exact_mod_cast hc
    obtain ⟨l1, l2, l3, _⟩ := loop_c q.cc _ x 10000 q L (by rw [hVd, hcI0]; exact hV) (by rw [hlyd]; omega)
    have L2 := loop_inv q.cc _ (GoodPpu.memStep_of _ _ (LoopEnds.evs_step _ _)) 10000 q L
    have h2lead := L2.lead
    have h2lag := L2.lag
    have h2cl := L2.cyc_lo
    have a1 : (q.cc.toNat : Int) - (Lcd.update_loop 10000 q q.cc).now.toNat < 2 ^ 40 := by omega_c
    have a2 : -(2 ^ 40) < (q.cc.toNat : Int) - (Lcd.update_loop 10000 q q.cc).now.toNat := by omega_c
    have a3 : (Lcd.update_loop 10000 q q.cc).now.toNat < 2 ^ 62 := by omega_c
    have a4 : 1 ≤ q.cc.toNat := by omega_c
    have hcI : (q.cc.toNat : Int) = p.cc.toNat + stepN p := by exact_mod_cast hc
    have a5 : (q.cc.toNat : Int) < V (Lcd.update_loop 10000 q q.cc) := by rw [l2, hVd, hcI]; exact hV
    obtain ⟨E1, E2, _, _, _⟩ := norun (Lcd.update_loop 10000 q q.cc) q.cc x L2.neg (by omega) a1 a2 a3
      (Or.inr a4) a5
    rw [l1, E1, Ppu.refresh_ev_next_setV, Ppu.flush_setV]
    refine ⟨rfl, (V_flush _ v).trans ?_⟩
    rw [V_refresh]
    exact E2.trans (l2.trans hVd)

/-! ## `run_t` with a budget of dots -/

section Run
set_option linter.unusedSectionVars false
open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Gb.Clock.Equivar Ratboy.Quick Ratboy.Quick.Behind

variable {A : Type} [QuickApu A]

section Gen
variable {P : Type} [DmaPpu P] [ClockApu A]

/-- The PPU operations of `run_t` other than the dot commute with `f`. -/
structure Side (f : P → P) : Prop where
  irq_cc : ∀ u, DmaPpu.irq_cc (f u) = DmaPpu.irq_cc u
  irq_lines : ∀ u, DmaPpu.irq_lines (f u) = (f (DmaPpu.irq_lines u).1, (DmaPpu.irq_lines u).2)
  cc : ∀ u, DmaPpu.cc (f u) = DmaPpu.cc u
  vblank : ∀ u, DmaPpu.vblank_started (f u) = DmaPpu.vblank_started u
  lcd_on : ∀ u, DmaPpu.lcd_on (f u) = DmaPpu.lcd_on u
  paint : ∀ u c, DmaPpu.paint (f u) c = f (DmaPpu.paint u c)

variable {f : P → P}

theorem take_c (H : Side f) (gb : Gb P A) :
    take_ppu_irqs (mapped f gb) = mapped f (take_ppu_irqs gb) := by
  unfold take_ppu_irqs mapped
  simp only [H.irq_cc, H.irq_lines, H.cc]
  generalize DmaPpu.irq_lines gb.ppu = r
  obtain ⟨p', lines⟩ := r
  dsimp only
  repeat' split
  all_goals (try simp only [H.cc] at *)
  all_goals first | rfl | (exfalso; simp_all; done) | simp_all

theorem count_c (H : Side f) (gb : Gb P A) : count_frame (mapped f gb) = mapped f (count_frame gb) := by
  have hp : ∀ g : Gb P A, paint_blank (mapped f g) = mapped f (paint_blank g) := by
    intro g
    unfold paint_blank mapped
    dsimp only
    split
    · simp only [H.paint]
    · rfl
  have hb : blit (mapped f gb) = mapped f (blit gb) := by
    have e : DmaPpu.lcd_on (mapped f gb).ppu = DmaPpu.lcd_on gb.ppu := H.lcd_on _
    have eb : (mapped f gb).blank_lcd = gb.blank_lcd := rfl
    unfold blit
    dsimp only
    rw [e, eb]
    split
    · rw [hp]; rfl
    · rfl
  unfold count_frame
  dsimp only
  rw [hb]
  have el' : DmaPpu.lcd_on (f (blit gb).ppu) = DmaPpu.lcd_on (blit gb).ppu := H.lcd_on _
  unfold mapped
  simp only [el']
  split <;> rfl

theorem dot_g (H : Side f) (gb : Gb P A) (hd : DmaPpu.dot (f gb.ppu) = f (DmaPpu.dot gb.ppu)) :
    Clock.dot (mapped f gb) = mapped f (Clock.dot gb) := by
  have e0 : { mapped f gb with ppu := DmaPpu.dot (mapped f gb).ppu } =
      mapped f { gb with ppu := DmaPpu.dot gb.ppu } := by
    unfold mapped; simp only [hd]
  unfold Clock.dot
  dsimp only
  rw [e0, take_c H]
  generalize take_ppu_irqs { gb with ppu := DmaPpu.dot gb.ppu } = t
  have ev : DmaPpu.vblank_started (mapped f t).ppu = DmaPpu.vblank_started t.ppu := H.vblank _
  rw [ev]
  have mid : (if DmaPpu.vblank_started t.ppu = true then count_frame (mapped f t) else mapped f t) =
      mapped f (if DmaPpu.vblank_started t.ppu = true then count_frame t else t) := by
    split
    · exact count_c H t
    · rfl
  rw [mid]
  generalize (if DmaPpu.vblank_started t.ppu = true then count_frame t else t) = m
  have es : (mapped f m).stop_mode = m.stop_mode := rfl
  try simp only [es]
  (try split) <;> rfl

end Gen

/-- A change `f` of the PPU that the dots commute with while `R k` (`k` dots left) holds, and that the
other PPU operations of `run_t` commute with always. -/
structure Hyp (f : Unit → Unit) (R : Nat → Ppu → Prop) : Prop where
  side : Side f
  dot : ∀ k u, R (k + 1) u.ppu → DmaPpu.dot (f u) = f (DmaPpu.dot u)
  step : ∀ k u, R (k + 1) u.ppu → R k (afterDot u).ppu

variable {f : Unit → Unit} {R : Nat → Ppu → Prop}

theorem dot_c' (H : Hyp f R) (k : Nat) (gb : Gb Unit A) (h : R (k + 1) gb.ppu.ppu) :
    Clock.dot (mapped f gb) = mapped f (Clock.dot gb) ∧ R k (Clock.dot gb).ppu.ppu :=
  ⟨dot_g H.side gb (H.dot k gb.ppu h), by rw [dot_ppu]; exact H.step k gb.ppu h⟩

theorem even_phase (gb : Gb Unit A) :
    ((gb.tick_phase + 1) &&& 1 == 0) = decide ((gb.tick_phase.toNat + 1) % 2 = 0) := by
  have e : ((gb.tick_phase + 1) &&& 1).toNat = (gb.tick_phase.toNat + 1) % 2 := by
    rw [UInt8.toNat_and, UInt8.toNat_add]
    have one : (1 : UInt8).toNat = 1 := rfl
    rw [one, Nat.and_one_is_mod]
    omega
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, decide_eq_true_eq, ← UInt8.toNat_inj, e]
  exact Iff.rfl

theorem tick_c (H : Hyp f R) (k : Nat) (gb : Gb Unit A)
    (h : R (k + (if (gb.tick_phase.toNat + 1) % 2 = 0 then 1 else 0)) gb.ppu.ppu) :
    tick (mapped f gb) = mapped f (tick gb) ∧ R k (tick gb).ppu.ppu := by
  rw [Equivar.tick_eq, Equivar.tick_eq]
  have eb : Equivar.bump (mapped f gb) = mapped f (Equivar.bump gb) := rfl
  rw [eb]
  have hph : (Equivar.bump gb).tick_phase = gb.tick_phase + 1 := rfl
  have hd : Equivar.dotIf (mapped f (Equivar.bump gb)) = mapped f (Equivar.dotIf (Equivar.bump gb)) ∧
      R k (Equivar.dotIf (Equivar.bump gb)).ppu.ppu := by
    unfold Equivar.dotIf
    rw [show (mapped f (Equivar.bump gb)).tick_phase = (Equivar.bump gb).tick_phase from rfl, hph, even_phase gb]
    by_cases c : (gb.tick_phase.toNat + 1) % 2 = 0
    · simp only [c, decide_true, if_true] at h ⊢
      exact dot_c' H k (Equivar.bump gb) h
    · simp only [c, decide_false, Bool.false_eq_true, if_false, Nat.add_zero] at h ⊢
      first | exact ⟨rfl, h⟩ | exact ⟨trivial, h⟩ | exact h
  obtain ⟨e1, r1⟩ := hd
  rw [e1]
  unfold Equivar.crystal
  rw [show (mapped f (Equivar.dotIf (Equivar.bump gb))).tick_phase =
    (Equivar.dotIf (Equivar.bump gb)).tick_phase from rfl]
  split
  · exact ⟨rfl, r1⟩
  · exact ⟨rfl, r1⟩

theorem ticks_c (H : Hyp f R) : ∀ (m k : Nat) (gb : Gb Unit A),
    R (k + dotsIn gb.tick_phase.toNat m) gb.ppu.ppu →
    ticks_n m (mapped f gb) = mapped f (ticks_n m gb) ∧ R k (ticks_n m gb).ppu.ppu := by
  intro m
  induction m with
  | zero =>
    intro k gb h
    have z : dotsIn gb.tick_phase.toNat 0 = 0 := by unfold dotsIn; omega
    rw [z, Nat.add_zero] at h
    exact ⟨rfl, h⟩
  | succ m ih =>
    intro k gb h
    have tp : (tick gb).tick_phase.toNat % 2 = (gb.tick_phase.toNat + 1) % 2 := by
      have := (ticks_ppu (A := A) (fun _ _ => True) 1 (fun _ _ _ _ => trivial) 1 0 gb trivial
        (by unfold dotsIn; omega)).2.1
      exact this
    have n : dotsIn gb.tick_phase.toNat (m + 1) =
        (if (gb.tick_phase.toNat + 1) % 2 = 0 then 1 else 0) + dotsIn (tick gb).tick_phase.toNat m := by
      unfold dotsIn; rw [tp]; split <;> omega
    rw [n] at h
    obtain ⟨e1, r1⟩ := tick_c H (k + dotsIn (tick gb).tick_phase.toNat m) gb (by
      generalize (if (gb.tick_phase.toNat + 1) % 2 = 0 then 1 else 0) = j at h ⊢
      have e : k + (j + dotsIn (tick gb).tick_phase.toNat m) = k + dotsIn (tick gb).tick_phase.toNat m + j := by
        omega
      rw [← e]; exact h)
    obtain ⟨e2, r2⟩ := ih k (tick gb) r1
    refine ⟨?_, r2⟩
    show ticks_n m (tick (mapped f gb)) = mapped f (ticks_n m (tick gb))
    rw [e1, e2]

theorem run_c (H : Hyp f R) : ∀ (n k : Nat) (gb : Gb Unit A),
    R (k + dotsIn gb.tick_phase.toNat (n * ticks_per_t gb)) gb.ppu.ppu →
    run_t n (mapped f gb) = mapped f (run_t n gb) ∧ R k (run_t n gb).ppu.ppu := by
  intro n
  induction n with
  | zero =>
    intro k gb h
    have z : dotsIn gb.tick_phase.toNat (0 * ticks_per_t gb) = 0 := by unfold dotsIn; omega
    rw [z, Nat.add_zero] at h
    exact ⟨rfl, h⟩
  | succ n ih =>
    intro k gb h
    have c : (counter_t gb).ppu = gb.ppu ∧ (counter_t gb).tick_phase = gb.tick_phase ∧
        (counter_t gb).double_speed = gb.double_speed := by
      unfold counter_t apply_edges
      dsimp only
      repeat' split
      all_goals exact ⟨rfl, rfl, rfl⟩
    have tc : ticks_per_t (counter_t gb) = ticks_per_t gb := by unfold ticks_per_t; rw [c.2.2]
    have halves : dotsIn gb.tick_phase.toNat ((n + 1) * ticks_per_t gb) =
        dotsIn gb.tick_phase.toNat (ticks_per_t gb) +
          dotsIn (gb.tick_phase.toNat + ticks_per_t gb) (n * ticks_per_t gb) := by
      unfold dotsIn; rw [Nat.succ_mul]; omega
    have tq := ticks_ppu (A := A) (fun _ _ => True) (dotsIn gb.tick_phase.toNat (ticks_per_t gb))
      (fun _ _ _ _ => trivial) (ticks_per_t gb) 0 (counter_t gb) trivial (by rw [c.2.1]; omega)
    have e : t_cycle gb = ticks_n (ticks_per_t gb) (counter_t gb) := by
      unfold t_cycle; dsimp only; rw [tc]
    have tp : ticks_per_t (t_cycle gb) = ticks_per_t gb := by
      unfold ticks_per_t; rw [e, tq.2.2, c.2.2]
    have par : dotsIn (t_cycle gb).tick_phase.toNat (n * ticks_per_t gb) =
        dotsIn (gb.tick_phase.toNat + ticks_per_t gb) (n * ticks_per_t gb) := by
      unfold dotsIn; rw [e, tq.2.1, c.2.1]
    obtain ⟨ec, _⟩ := counter_comm (Q := fun _ : Unit => True) (f := f) (A := A) gb trivial
    obtain ⟨e1, r1⟩ := ticks_c H (ticks_per_t gb)
      (k + dotsIn (gb.tick_phase.toNat + ticks_per_t gb) (n * ticks_per_t gb)) (counter_t gb)
      (by
        rw [c.1, c.2.1]; rw [halves] at h
        have e : k + (dotsIn gb.tick_phase.toNat (ticks_per_t gb) +
            dotsIn (gb.tick_phase.toNat + ticks_per_t gb) (n * ticks_per_t gb)) =
            k + dotsIn (gb.tick_phase.toNat + ticks_per_t gb) (n * ticks_per_t gb) +
              dotsIn gb.tick_phase.toNat (ticks_per_t gb) := by omega
        rw [← e]; exact h)
    rw [← e] at e1 r1
    obtain ⟨e2, r2⟩ := ih k (t_cycle gb) (by rw [tp, par]; exact r1)
    refine ⟨?_, r2⟩
    show run_t n (t_cycle (mapped f gb)) = mapped f (run_t n (t_cycle gb))
    have et : t_cycle (mapped f gb) = mapped f (t_cycle gb) := by
      unfold t_cycle; dsimp only
      rw [show ticks_per_t (counter_t (mapped f gb)) = ticks_per_t gb from (by rw [ec]; exact tc), ec]
      rw [tc, ← e]; exact e1
    rw [et, e2]

end Run

/-! ## The VRAM store -/

section Put
open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Gb.Clock.Equivar Ratboy.Quick Ratboy.Quick.Behind

variable {A : Type} [QuickApu A]

/-- `k` more dots stay before `ly_time` and the renderer's wake-up position, with room. -/
def R (k : Nat) (p : Ppu) : Prop :=
  GoodPpu.Good { ppu := p, video := Video.new } ∧ (p.lcdc &&& 0x80 == 0) = false ∧ p.render = false ∧
    p.cc.toNat + stepN p.toCore * k < p.ly_time.toNat ∧ (p.cc.toNat : Int) + stepN p.toCore * k < V p.toCore ∧
    p.cc.toNat + 2 * k < ROOM

theorem good_any {u : Unit} (g : GoodPpu.Good u) (vd : Video) : GoodPpu.Good { ppu := u.ppu, video := vd } :=
  GoodPpu.good_ppu rfl g

theorem dot_put (i : Nat) (v : UInt8) (k : Nat) (u : Unit) (h : R (k + 1) u.ppu) :
    DmaPpu.dot (CaseIo.put u i v) = CaseIo.put (DmaPpu.dot u) i v ∧ R k (afterDot u).ppu := by
  obtain ⟨g, hl, hr, hlt, hV, hroom⟩ := h
  have hS := stepN_cases u.ppu.toCore
  have hR : ROOM = 2 ^ 60 := rfl
  obtain ⟨U, C⟩ := g
  have Cc := C (by show u.ppu.cc.toNat < ROOM; rcases hS with e | e <;> omega_c)
  have T := Cc.tm hl
  have hm1 : u.ppu.cc.toNat + stepN u.ppu.toCore < u.ppu.ly_time.toNat := by
    have : stepN u.ppu.toCore ≤ stepN u.ppu.toCore * (k + 1) := Nat.le_mul_of_pos_right _ (by omega_c)
    omega_c
  have hm2 : (u.ppu.cc.toNat : Int) + stepN u.ppu.toCore < V u.ppu.toCore := by
    have : stepN u.ppu.toCore ≤ stepN u.ppu.toCore * (k + 1) := Nat.le_mul_of_pos_right _ (by omega_c)
    have : ((stepN u.ppu.toCore * (k + 1) : Nat) : Int) = (stepN u.ppu.toCore : Int) * (k + 1) := by push_cast; rfl
    omega_c
  have D := dot_c u.ppu.toCore u.video (u.ppu.vram.set! i v) hl U.r717 U.bnd U.ly (U.evly hl) T
    (by show u.ppu.cc.toNat + 2 < 2 ^ 60; omega_c) hm2 hm1
  have kv := (dot_keeps_vram u.ppu.toCore u.video).1
  have e1 : ∀ p : Ppu, p.render = false → ∀ vd, Ppu.dot p vd =
      ({ p with toCore := (Ppu.dot_core p.toCore vd).1 }, (Ppu.dot_core p.toCore vd).2) := by
    intro p r vd
    unfold Ppu.dot
    simp only [r, Bool.false_eq_true, if_false]
  have d : ∀ w : Unit, DmaPpu.dot w = { ppu := (Ppu.dot w.ppu w.video).1, video := (Ppu.dot w.ppu w.video).2 } :=
    fun _ => rfl
  constructor
  · rw [d, d, e1 u.ppu hr, e1 (CaseIo.put u i v).ppu (show (CaseIo.put u i v).ppu.render = false from hr)]
    rw [show (CaseIo.put u i v).ppu.toCore = setV (u.ppu.vram.set! i v) u.ppu.toCore from rfl,
      show (CaseIo.put u i v).video = u.video from rfl, D.1]
    show ({ ppu := _, video := _ } : Unit) = { ppu := _, video := _ }
    congr 1
    show ({ toCore := _, render := u.ppu.render, fifo := u.ppu.fifo } : Ppu) =
      { toCore := { (Ppu.dot_core u.ppu.toCore u.video).1 with
          vram := (Ppu.dot_core u.ppu.toCore u.video).1.vram.set! i v },
        render := u.ppu.render, fifo := u.ppu.fifo }
    rw [kv]; rfl
  · have dk := dot_keeps u.ppu.toCore u.video (U.evly hl) U.refreshed
    have e := afterDot_core u
    have hs : stepN (afterDot u).ppu.toCore = stepN u.ppu.toCore := by
      unfold stepN; rw [congrArg Core.ds e, dk.ds]
    have sN : (if u.ppu.ds then (2 : UInt64) else 1).toNat = stepN u.ppu.toCore := by
      unfold stepN; cases u.ppu.ds <;> rfl
    have cN : (afterDot u).ppu.cc.toNat = u.ppu.cc.toNat + stepN u.ppu.toCore := by
      rw [congrArg Core.cc e, dk.cc, UInt64.toNat_add, sN, Nat.mod_eq_of_lt (by omega_c)]
    have line := dk.line (by
      show u.ppu.cc + (if u.ppu.ds then 2 else 1) < u.ppu.ly_time
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, sN, Nat.mod_eq_of_lt (by omega_c)]; exact hm1)
    have hly : (afterDot u).ppu.ly_time = u.ppu.ly_time := (congrArg Core.ly_time e).trans line.2
    have hVa : V (afterDot u).ppu.toCore = V u.ppu.toCore := by
      rw [e]; exact D.2
    refine ⟨good_any (LoopEnds.good_afterDot' u ⟨U, C⟩ (by omega_c)).1 _,
      (by rw [congrArg Core.lcdc e, dk.lcdc]; exact hl), (afterDot_render u).trans hr, ?_, ?_, ?_⟩
    · rw [hly, cN, hs]
      have : stepN u.ppu.toCore * (k + 1) = stepN u.ppu.toCore * k + stepN u.ppu.toCore := Nat.mul_succ _ _
      omega_c
    · rw [hVa, cN, hs]
      have : ((stepN u.ppu.toCore * (k + 1) : Nat) : Int) = (stepN u.ppu.toCore : Int) * k + stepN u.ppu.toCore := by
        push_cast; rw [Int.mul_add, Int.mul_one]
      push_cast
      omega_c
    · rw [cN]; rcases hS with e' | e' <;> omega_c

theorem hyp_put (i : Nat) (v : UInt8) : Hyp (fun u => CaseIo.put u i v) R where
  side := { irq_cc := fun _ => rfl, irq_lines := fun _ => rfl, cc := fun _ => rfl, vblank := fun _ => rfl,
            lcd_on := fun _ => rfl, paint := fun _ _ => rfl }
  dot k u h := (dot_put i v k u h).1
  step k u h := (dot_put i v k u h).2

theorem wake_toNat (p : Core) (hc : p.cycles.toInt < 0) (hlo : -(2 ^ 40) ≤ p.cycles.toInt)
    (hn : p.now.toNat < 2 ^ 62) : ((wake p).toNat : Int) = V p := by
  have hlt : p.cycles < 0 := Int64.lt_iff_toInt_lt.mpr (by simpa using hc)
  unfold wake V
  rw [if_pos hlt]
  have hng : (-p.cycles).toInt = -p.cycles.toInt := by
    rw [Int64.toInt_neg, Int.bmod_eq_of_le] <;> omega_c
  have u := u64_of_i64 (-p.cycles)
  rw [hng, Int.emod_eq_of_lt (by omega_c) (by omega_c)] at u
  generalize (-p.cycles).toUInt64 = X at u
  cases hd : p.ds
  · have e : stepN p = 1 := by unfold stepN; rw [hd]; rfl
    rw [e]
    simp only [Bool.false_eq_true, if_false]
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    have o : (1 : UInt64).toNat = 1 := rfl
    rw [o]
    omega_c
  · have e : stepN p = 2 := by unfold stepN; rw [hd]; rfl
    rw [e]
    simp only [if_true]
    rw [UInt64.toNat_add, UInt64.toNat_mul]
    have o : (2 : UInt64).toNat = 2 := rfl
    rw [o]
    omega_c

/-- **`RunPutVblank`**, with its hypotheses spelled out. -/
theorem run_put_vblank' (q : Lag) (gb : Gb Unit A) (cart0 : Cart.Cart) (n i : Nat) (v : UInt8)
    (good : GoodPpu.Good gb.ppu) (nr : gb.ppu.ppu.render = false) (on : (gb.ppu.ppu.lcdc &&& 0x80 == 0) = false)
    (hlt : gb.ppu.ppu.cc.toNat + ds_step gb * CaseIo.lag_dots gb n < gb.ppu.ppu.ly_time.toNat)
    (hw : gb.ppu.ppu.cc.toNat + ds_step gb * CaseIo.lag_dots gb n < (wake gb.ppu.ppu.toCore).toNat)
    (room : gb.ppu.ppu.cc.toNat + 2 * (n * ticks_per_t gb) < ROOM) :
    run_t n { Assembly.base q gb cart0 with ppu := CaseIo.put (Assembly.base q gb cart0).ppu i v } =
      { run_t n (Assembly.base q gb cart0) with
        ppu := CaseIo.put (run_t n (Assembly.base q gb cart0)).ppu i v } := by
  have lag : CaseIo.lag_dots gb n = dotsIn gb.tick_phase.toNat (n * ticks_per_t gb) := hits_two _ _
  rw [lag] at hlt hw
  have hds : ds_step gb = stepN gb.ppu.ppu.toCore := by
    show (if gb.ppu.ppu.ds then 2 else 1) = _; rfl
  rw [hds] at hlt hw
  have hR : ROOM = 2 ^ 60 := rfl
  have hdl : dotsIn gb.tick_phase.toNat (n * ticks_per_t gb) ≤ n * ticks_per_t gb := by
    unfold dotsIn; have : gb.tick_phase.toNat % 2 ≤ 1 := by omega_c
    rcases Nat.eq_zero_or_pos (n * ticks_per_t gb) with z | z
    · rw [z]; omega_c
    · omega_c
  obtain ⟨U, C⟩ := good
  have Cc := C (by omega_c)
  have T := Cc.tm on
  have hlo := T.lo; have hlag := T.lag; have hneg := T.neg; have hlead := T.lead
  have hS := stepN_cases gb.ppu.ppu.toCore
  have hcl : -(2 ^ 40) ≤ gb.ppu.ppu.cycles.toInt := by
    have := gb.ppu.ppu.now.toNat_lt
    show -(2 ^ 40) ≤ gb.ppu.ppu.toCore.cycles.toInt
    rcases hS with e | e <;> rw [e] at hlo <;> push_cast at hlo <;> omega_c
  have W := wake_toNat gb.ppu.ppu.toCore hneg hcl (by show gb.ppu.ppu.now.toNat < 2 ^ 62; omega_c)
  have hwI : ((gb.ppu.ppu.cc.toNat + stepN gb.ppu.ppu.toCore *
      dotsIn gb.tick_phase.toNat (n * ticks_per_t gb) : Nat) : Int) < V gb.ppu.ppu.toCore := by
    rw [← W]; exact_mod_cast hw
  have r0 : R (0 + dotsIn gb.tick_phase.toNat (n * ticks_per_t gb)) gb.ppu.ppu := by
    rw [Nat.zero_add]
    refine ⟨good_any ⟨U, C⟩ _, on, nr, hlt, ?_, ?_⟩
    · push_cast at hwI; exact hwI
    · rcases hS with e | e <;> omega_c
  have r := run_c (A := A) (hyp_put i v) n 0 (Assembly.base q gb cart0) r0
  exact r.1

end Put

end Ratboy.Ppu.VblankPut

namespace Ratboy.Ppu
open Ratboy.Quick Ratboy.Quick.Behind

/-- **`RunPutVblank`** for the display unit's invariant `Good` (the `vblank` hypothesis of
`Ppu.quick_laws`). -/
theorem run_put_vblank {A : Type} [QuickApu A] : RunPutVblank A (fun gb => GoodPpu.Good gb.ppu) :=
  fun q gb cart0 n i v g nr on _ hlt hw room => VblankPut.run_put_vblank' q gb cart0 n i v g nr on hlt hw room

end Ratboy.Ppu
