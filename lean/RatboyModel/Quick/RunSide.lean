/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.AssembleDma
import RatboyModel.Quick.CaseRun
import RatboyModel.Quick.CaseRunBlk
/-! # quick = cycle: what a run changes

A run of quick's own M-cycles (`quick_run`: blocks and `quick_cycle`s) changes only the CPU's side
of the lagging console (`CpuSide`: the CPU, WRAM, HRAM, the HDMA registers, the cartridge and the
CPU's counters), and possibly the VRAM (`Side`). The T-cycles behind commute with the CPU's side
(`Commute.run_t_Wr`, `Behind.run_t_Gc`), so the window facts of `Sound.Inv` carry over: `Quiet` and
`QuietH` for the console itself, `Win` for every VRAM content. -/

namespace Ratboy.Quick.RunSide

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
  Ratboy.Quick.Assembly Ratboy.Quick.CaseCart

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- `g'` is `g` with only the CPU's side changed, the CPU out of STOP before and after. -/
def CpuSide (g g' : Gb P A) : Prop :=
  ∃ (c : Cpu.Cpu) (w h : ByteArray) (hd : Ratboy.Gb.Hdma) (k : Cart.Cart) (cy ins t : UInt64),
    g' = { g with cpu := c, wram := w, hram := h, hdma := hd, cart := k,
                  counters := { g.counters with cycles := cy, instructions := ins, ticks := t } } ∧
    c.phase ≠ .stopped ∧ g.cpu.phase ≠ .stopped

theorem CpuSide.trans {g g' g'' : Gb P A} (a : CpuSide g g') (b : CpuSide g' g'') : CpuSide g g'' := by
  obtain ⟨c, w, h, hd, k, cy, ins, t, e, _, p2⟩ := a
  obtain ⟨c', w', h', hd', k', cy', ins', t', e', p1', _⟩ := b
  subst e e'
  exact ⟨c', w', h', hd', k', cy', ins', t', rfl, p1', p2⟩

theorem CpuSide.vr {g g' : Gb P A} (a : CpuSide g g') (b : ByteArray) : CpuSide (Stop.vr g b) (Stop.vr g' b) := by
  obtain ⟨c, w, h, hd, k, cy, ins, t, e, p1, p2⟩ := a
  subst e
  exact ⟨c, w, h, hd, k, cy, ins, t, rfl, p1, p2⟩

theorem CpuSide.fields {g g' : Gb P A} (a : CpuSide g g') :
    g'.ie = g.ie ∧ g'.iflag = g.iflag ∧ g'.ppu_irq_hold = g.ppu_irq_hold ∧
      g'.counters.frames = g.counters.frames ∧ ticks_per_t g' = ticks_per_t g ∧ g'.ppu = g.ppu := by
  obtain ⟨c, w, h, hd, k, cy, ins, t, e, _, _⟩ := a
  subst e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ne_stopped_beq {c : Cpu.Cpu} (h : c.phase ≠ .stopped) : (c.phase == .stopped) = false := by
  cases e : c.phase <;> first | rfl | exact absurd e h

/-- The T-cycles behind a `CpuSide` change are those behind the old console, with the change. -/
theorem run_side {q q' : Lag} (hs : q'.synced = q.synced) (ho : q'.apu_owed = q.apu_owed) {g g' : Gb P A}
    (a : CpuSide g g') (c0 : Cart.Cart) (j : Nat) :
    (run_t j (base q' g' c0)).iflag = (run_t j (base q g c0)).iflag ∧
      (run_t j (base q' g' c0)).ppu_irq_hold = (run_t j (base q g c0)).ppu_irq_hold ∧
      (run_t j (base q' g' c0)).counters.frames = (run_t j (base q g c0)).counters.frames := by
  obtain ⟨c, w, h, hd, k, cy, ins, t, e, p1, p2⟩ := a
  subst e
  have hb : base q' { g with cpu := c, wram := w, hram := h, hdma := hd, cart := k, counters := { g.counters with cycles := cy, instructions := ins, ticks := t } } c0 =
      Commute.Wr g.halt_cycles hd g.dma g.ie g.joypad (Gc c w h cy ins (base q g c0)) := by
    unfold base; rw [hs, ho]; rfl
  have hst : (c.phase == .stopped) = ((base q g c0).cpu.phase == .stopped) := by
    show _ = (g.cpu.phase == .stopped)
    rw [ne_stopped_beq p1, ne_stopped_beq p2]
  rw [hb, Commute.run_t_Wr, Behind.run_t_Gc j _ _ _ _ _ _ hst]
  exact ⟨rfl, rfl, rfl⟩

theorem win_side {lim : UInt64} {m : UInt8} {q q' : Quick} (hs : q'.lag.synced = q.lag.synced)
    (ho : q'.lag.apu_owed = q.lag.apu_owed) {g g' : Gb P A} (a : CpuSide g g') {c0 : Cart.Cart}
    (hw : Stop.Win lim m q g c0) : Stop.Win lim m q' g' c0 := by
  obtain ⟨fie, fif, fho, ffr, ftp, _⟩ := a.fields
  intro j h1 h2
  rw [hs, ftp] at h1 h2
  obtain ⟨r1, r2, r3⟩ := run_side hs ho a c0 j
  rw [r1, r2, r3, fif, fho, ffr]
  exact hw j h1 h2

theorem quiet_side {q q' : Quick} (hs : q'.lag.synced = q.lag.synced) (ho : q'.lag.apu_owed = q.lag.apu_owed)
    (hn : q'.next_event = q.next_event) {g g' : Gb P A} (a : CpuSide g g') {c0 : Cart.Cart}
    (hq : Stop.Quiet q g c0) (hh : Stop.QuietH q g c0) : Stop.Quiet q' g' c0 ∧ Stop.QuietH q' g' c0 := by
  obtain ⟨fie, fif, fho, ffr, ftp, _⟩ := a.fields
  refine ⟨fun j h1 h2 => ?_, fun j h1 h2 => ?_⟩
  · rw [hs, ftp, hn] at h1; rw [hs, ftp] at h2
    obtain ⟨r1, _, r3⟩ := run_side hs ho a c0 j
    rw [r1, r3, fif, fie, ffr]
    exact hq j h1 h2
  · rw [hs, ftp, hn] at h1; rw [hs, ftp] at h2
    obtain ⟨_, r2, _⟩ := run_side hs ho a c0 j
    rw [r2, fho, fie]
    exact hh j h1 h2

/-! ## Changes to the CPU's side and the VRAM -/

/-- `g'` is `g` with the CPU's side changed, and maybe the VRAM replaced. -/
def Side (g g' : Gb P A) : Prop := CpuSide g g' ∨ ∃ b, CpuSide (Stop.vr g b) g'

theorem Side.trans {Good : Gb P A → Prop} (vl : Stop.VramLaws Good) {g g' g'' : Gb P A}
    (a : Side g g') (b : Side g' g'') : Side g g'' := by
  rcases a with a | ⟨b0, a⟩
  · rcases b with b | ⟨b1, b⟩
    · exact Or.inl (a.trans b)
    · exact Or.inr ⟨b1, (a.vr b1).trans b⟩
  · rcases b with b | ⟨b1, b⟩
    · exact Or.inr ⟨b0, a.trans b⟩
    · refine Or.inr ⟨b1, ?_⟩
      have := (a.vr b1).trans b
      rwa [Stop.vr_vr vl] at this

theorem Side.refl (g : Gb P A) (hp : g.cpu.phase ≠ .stopped) : Side g g :=
  Or.inl ⟨g.cpu, g.wram, g.hram, g.hdma, g.cart, g.counters.cycles, g.counters.instructions,
    g.counters.ticks, rfl, hp, hp⟩

/-- **The window for every VRAM content carries over a `Side` change.** -/
theorem winv_side {Good : Gb P A → Prop} (vl : Stop.VramLaws Good) {lim : UInt64} {m : UInt8} {q q' : Quick}
    (hs : q'.lag.synced = q.lag.synced) (ho : q'.lag.apu_owed = q.lag.apu_owed) {g g' : Gb P A}
    (a : Side g g') {c0 : Cart.Cart} (hw : ∀ b, Stop.Win lim m q (Stop.vr g b) c0) :
    ∀ b, Stop.Win lim m q' (Stop.vr g' b) c0 := by
  intro b
  rcases a with a | ⟨b0, a⟩
  · exact win_side hs ho (a.vr b) (hw b)
  · have := a.vr b
    rw [Stop.vr_vr vl] at this
    exact win_side hs ho this (hw b)

/-- **`Quiet` and `QuietH` carry over a `Side` change** (after a VRAM store, from the window for
that VRAM content). -/
theorem quietv_side {Good : Gb P A → Prop} {q q' : Quick}
    (hs : q'.lag.synced = q.lag.synced) (ho : q'.lag.apu_owed = q.lag.apu_owed)
    (hn : q'.next_event = q.next_event) {g g' : Gb P A} (a : Side g g') {c0 : Cart.Cart}
    (hq : Stop.Quiet q g c0) (hh : Stop.QuietH q g c0)
    (hw : ∀ b, Stop.Win q.next_event g.ie q (Stop.vr g b) c0) :
    Stop.Quiet q' g' c0 ∧ Stop.QuietH q' g' c0 := by
  rcases a with a | ⟨b0, a⟩
  · exact quiet_side hs ho hn a hq hh
  · obtain ⟨q1, q2⟩ := Stop.quiet_of_win (q := q) (gb := Stop.vr g b0) (hw b0)
    exact quiet_side hs ho hn a q1 q2

/-! ## `quick_cycle`'s access -/

/-- What the access of `quick_cycle` changes: WRAM, HRAM, the cartridge and maybe the VRAM of the
console; of `Quick`, the cartridge's tick, the map and the IF cache (filled at most). -/
def AccOk (q q1 : Quick) (gb g1 : Gb P A) : Prop :=
  (g1 = { gb with wram := g1.wram, hram := g1.hram, cart := g1.cart } ∨
    ∃ b, g1 = { gb with ppu := PpuPort.set_vram gb.ppu b, wram := g1.wram, hram := g1.hram, cart := g1.cart }) ∧
  q1.lag.synced = q.lag.synced ∧ q1.lag.apu_owed = q.lag.apu_owed ∧ q1.next_event = q.next_event ∧
  (q.if_valid = true → q1.if_valid = true ∧ q1.if_until = q.if_until) ∧
  (q1.if_valid = true → q.if_valid = false → q1.if_until = next_event_for gb q.lag 0x1F)

theorem no_fill {q : Quick} : q.if_valid = true → q.if_valid = false → q.if_until = q.if_until :=
  fun _ _ => rfl

theorem acc_same (q : Quick) (gb : Gb P A) : AccOk q q gb gb :=
  ⟨Or.inl rfl, rfl, rfl, rfl, fun h => ⟨h, rfl⟩, fun h1 h2 => absurd ((show q.if_valid = true from h1).symm.trans h2) (fun e => Bool.noConfusion e)⟩

theorem acc_w (q : Quick) (gb : Gb P A) (w : ByteArray) : AccOk q q gb { gb with wram := w } :=
  ⟨Or.inl rfl, rfl, rfl, rfl, fun h => ⟨h, rfl⟩, fun h1 h2 => absurd ((show q.if_valid = true from h1).symm.trans h2) (fun e => Bool.noConfusion e)⟩

theorem acc_h (q : Quick) (gb : Gb P A) (w : ByteArray) : AccOk q q gb { gb with hram := w } :=
  ⟨Or.inl rfl, rfl, rfl, rfl, fun h => ⟨h, rfl⟩, fun h1 h2 => absurd ((show q.if_valid = true from h1).symm.trans h2) (fun e => Bool.noConfusion e)⟩

theorem acc_v (q : Quick) (gb : Gb P A) (b : ByteArray) :
    AccOk q q gb { gb with ppu := PpuPort.set_vram gb.ppu b } :=
  ⟨Or.inr ⟨b, rfl⟩, rfl, rfl, rfl, fun h => ⟨h, rfl⟩, fun h1 h2 => absurd ((show q.if_valid = true from h1).symm.trans h2) (fun e => Bool.noConfusion e)⟩

theorem acc_cs (q : Quick) (gb : Gb P A) :
    AccOk q { q with lag := (cart_sync q.lag gb).1 } gb (cart_sync q.lag gb).2 := by
  rw [cart_sync_eq]
  exact ⟨Or.inl rfl, rfl, rfl, rfl, fun h => ⟨h, rfl⟩, fun h1 h2 => absurd ((show q.if_valid = true from h1).symm.trans h2) (fun e => Bool.noConfusion e)⟩

theorem acc_csw (q : Quick) (gb : Gb P A) (a : UInt16) (v : UInt8) :
    AccOk q { q with lag := (cart_sync q.lag gb).1 } gb
      { (cart_sync q.lag gb).2 with cart := (cart_sync q.lag gb).2.cart.write a v } := by
  rw [cart_sync_eq]
  exact ⟨Or.inl rfl, rfl, rfl, rfl, fun h => ⟨h, rfl⟩, fun h1 h2 => absurd ((show q.if_valid = true from h1).symm.trans h2) (fun e => Bool.noConfusion e)⟩

theorem acc_csr (q : Quick) (gb : Gb P A) (a : UInt16) (v : UInt8) :
    AccOk q (remap { q with lag := (cart_sync q.lag gb).1 }
        { (cart_sync q.lag gb).2 with cart := (cart_sync q.lag gb).2.cart.write a v }) gb
      { (cart_sync q.lag gb).2 with cart := (cart_sync q.lag gb).2.cart.write a v } := by
  rw [cart_sync_eq]
  exact ⟨Or.inl rfl, rfl, rfl, rfl, fun h => ⟨h, rfl⟩, fun h1 h2 => absurd ((show q.if_valid = true from h1).symm.trans h2) (fun e => Bool.noConfusion e)⟩

theorem acc_if (q : Quick) (gb : Gb P A) : AccOk q (if_exact q gb).2 gb gb := by
  unfold if_exact
  cases hv : q.if_valid
  · show AccOk q { q with if_until := next_event_for gb q.lag 0x1F, if_valid := true } gb gb
    exact ⟨Or.inl rfl, rfl, rfl, rfl, fun h => absurd (hv.symm.trans h) Bool.false_ne_true, fun _ _ => rfl⟩
  · show AccOk q q gb gb
    exact acc_same q gb

theorem acc_side {q q' : Quick} {gb g1 : Gb P A} {d : UInt8} (h : CaseQCycle.acc q gb = some (d, q', g1)) :
    AccOk q q' gb g1 := by
  unfold CaseQCycle.acc at h
  split at h
  · split at h
    · rename_i a _ d' qr gr hqr
      split at h
      · cases h
      injection h with h
      injection h with _ h
      injection h with h1 h
      subst h h1
      unfold quick_read at hqr
      dsimp only at hqr
      repeat' split at hqr
      all_goals first
        | (cases hqr; done)
        | (injection hqr with hqr
           injection hqr with _ hqr
           injection hqr with h1 hqr
           subst hqr h1
           first
             | exact acc_same _ _
             | exact acc_cs _ _
             | exact acc_if _ _)
    · cases h
  · rename_i a v _
    cases hqw : quick_write q gb a v with
    | none => rw [hqw] at h; cases h
    | some r =>
      obtain ⟨qw, gw⟩ := r
      rw [hqw] at h
      injection h with h
      injection h with _ h
      injection h with h1 h
      subst h h1
      unfold quick_write at hqw
      dsimp only at hqw
      repeat' split at hqw
      all_goals first
        | (cases hqw; done)
        | (injection hqw with hqw
           injection hqw with h1 hqw
           subst hqw h1
           first
             | exact acc_w _ _ _
             | exact acc_h _ _ _
             | exact acc_v _ _ _
             | exact acc_csw _ _ _ _
             | exact acc_csr _ _ _ _)
  · injection h with h
    injection h with _ h
    injection h with h1 h
    subst h h1
    exact acc_same _ _

/-- **A `quick_cycle` is a `Side` change**, with `Quick`'s window kept and the IF cache at most filled. -/
theorem qcycle_side {Good : Gb P A → Prop} (vl : Stop.VramLaws Good) {q q' : Quick} {gb g' : Gb P A}
    {m : UInt64} (hreq : gb.hdma.request = .None) (hen : DmaPpu.hdma_enabled gb.ppu = false)
    (hph : gb.cpu.phase ≠ .stopped) (hq : quick_cycle_opt q gb m = some (q', g')) :
    Side gb g' ∧ q'.lag.synced = q.lag.synced ∧ q'.lag.apu_owed = q.lag.apu_owed ∧
      q'.next_event = q.next_event ∧ (q.if_valid = true → q'.if_valid = true ∧ q'.if_until = q.if_until) ∧
      (q'.if_valid = true → q.if_valid = false → q'.if_until = next_event_for gb q.lag 0x1F) := by
  obtain ⟨hr, d, g1, ha, he⟩ := CaseQCycle.quick_cycle_some hq
  have ao := acc_side ha
  have ck := CaseQCycle.cpu_ok hr
  have hns := CaseQCycle.clock_ns gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F } ck.stp hph
  refine ⟨?_, ao.2.1, ao.2.2.1, ao.2.2.2.1, ao.2.2.2.2.1, ao.2.2.2.2.2⟩
  subst he
  rcases ao.1 with e1 | ⟨b, e1⟩
  · obtain ⟨w, hh, k, rfl⟩ : ∃ w hh k, g1 = { gb with wram := w, hram := hh, cart := k } := ⟨_, _, _, e1⟩
    refine Or.inl ⟨Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }, w, hh, CaseQCycle.chk gb, k,
      gb.counters.cycles + 1,
      (if gb.cpu.phase == .fetch then gb.counters.instructions + 1 else gb.counters.instructions),
      gb.counters.ticks + m, ?_, hns, hph⟩
    have hc := CaseQCycle.complete_form ({ ({ gb with wram := w, hram := hh, cart := k } : Gb P A) with counters := { gb.counters with cycles := gb.counters.cycles + 1, instructions := if gb.cpu.phase == .fetch then gb.counters.instructions + 1 else gb.counters.instructions } } : Gb P A) d hreq hen
    unfold CaseQCycle.done quick_done
    dsimp only at hc ⊢
    rw [hc]
    rfl
  · obtain ⟨w, hh, k, rfl⟩ : ∃ w hh k,
        g1 = { gb with ppu := PpuPort.set_vram gb.ppu b, wram := w, hram := hh, cart := k } := ⟨_, _, _, e1⟩
    refine Or.inr ⟨b, Cpu.clock gb.cpu d { pending := gb.ie &&& gb.iflag &&& 0x1F }, w, hh, CaseQCycle.chk gb, k,
      gb.counters.cycles + 1,
      (if gb.cpu.phase == .fetch then gb.counters.instructions + 1 else gb.counters.instructions),
      gb.counters.ticks + m, ?_, hns, hph⟩
    have hc := CaseQCycle.complete_form ({ ({ gb with ppu := PpuPort.set_vram gb.ppu b, wram := w, hram := hh, cart := k } : Gb P A) with counters := { gb.counters with cycles := gb.counters.cycles + 1, instructions := if gb.cpu.phase == .fetch then gb.counters.instructions + 1 else gb.counters.instructions } } : Gb P A) d hreq
      (show DmaPpu.hdma_enabled (PpuPort.set_vram gb.ppu b) = false by rw [vl.en]; exact hen)
    unfold CaseQCycle.done quick_done
    dsimp only at hc ⊢
    rw [hc]
    rfl

/-! ## Blocks -/

/-- `CpuSide` without the STOP condition. -/
def CpuSide0 (g g' : Gb P A) : Prop :=
  ∃ (c : Cpu.Cpu) (w h : ByteArray) (hd : Ratboy.Gb.Hdma) (k : Cart.Cart) (cy ins t : UInt64),
    g' = { g with cpu := c, wram := w, hram := h, hdma := hd, cart := k,
                  counters := { g.counters with cycles := cy, instructions := ins, ticks := t } }

def Side0 (g g' : Gb P A) : Prop := CpuSide0 g g' ∨ ∃ b, CpuSide0 (Stop.vr g b) g'

theorem CpuSide0.trans {g g' g'' : Gb P A} (a : CpuSide0 g g') (b : CpuSide0 g' g'') : CpuSide0 g g'' := by
  obtain ⟨c, w, h, hd, k, cy, ins, t, e⟩ := a
  obtain ⟨c', w', h', hd', k', cy', ins', t', e'⟩ := b
  subst e e'
  exact ⟨c', w', h', hd', k', cy', ins', t', rfl⟩

theorem CpuSide0.vr {g g' : Gb P A} (a : CpuSide0 g g') (b : ByteArray) : CpuSide0 (Stop.vr g b) (Stop.vr g' b) := by
  obtain ⟨c, w, h, hd, k, cy, ins, t, e⟩ := a
  subst e
  exact ⟨c, w, h, hd, k, cy, ins, t, rfl⟩

theorem Side0.trans {Good : Gb P A → Prop} (vl : Stop.VramLaws Good) {g g' g'' : Gb P A}
    (a : Side0 g g') (b : Side0 g' g'') : Side0 g g'' := by
  rcases a with a | ⟨b0, a⟩
  · rcases b with b | ⟨b1, b⟩
    · exact Or.inl (a.trans b)
    · exact Or.inr ⟨b1, (a.vr b1).trans b⟩
  · rcases b with b | ⟨b1, b⟩
    · exact Or.inr ⟨b0, a.trans b⟩
    · refine Or.inr ⟨b1, ?_⟩
      have := (a.vr b1).trans b
      rwa [Stop.vr_vr vl] at this

theorem side_of0 {g g' : Gb P A} (a : Side0 g g') (h1 : g'.cpu.phase ≠ .stopped)
    (h2 : g.cpu.phase ≠ .stopped) : Side g g' := by
  rcases a with ⟨c, w, h, hd, k, cy, ins, t, e⟩ | ⟨b, c, w, h, hd, k, cy, ins, t, e⟩
  · subst e; exact Or.inl ⟨c, w, h, hd, k, cy, ins, t, rfl, h1, h2⟩
  · subst e; exact Or.inr ⟨b, c, w, h, hd, k, cy, ins, t, rfl, h1, h2⟩

theorem mstep_side0 (q : Quick) (vbase : Nat) (g : Gb P A) : Side0 g (CaseBlock.mstep q vbase g) := by
  unfold CaseBlock.mstep CaseBlock.mem_next
  split
  · unfold CaseBlock.wr
    split
    · exact Or.inr ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    · split
      · exact Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩
      · exact Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩
  · exact Or.inl ⟨_, _, _, _, _, _, _, _, rfl⟩

theorem msteps_side0 {Good : Gb P A → Prop} (vl : Stop.VramLaws Good) (q : Quick) (vbase : Nat) :
    ∀ (j : Nat) (g : Gb P A), Side0 g (CaseBlock.msteps q vbase j g)
  | 0, g => Or.inl ⟨g.cpu, g.wram, g.hram, g.hdma, g.cart, g.counters.cycles, g.counters.instructions,
      g.counters.ticks, rfl⟩
  | j + 1, g => (mstep_side0 q vbase g).trans vl (msteps_side0 vl q vbase j (CaseBlock.mstep q vbase g))

/-- **A block run is a `Side` change.** -/
theorem blk_side {Good : Gb P A → Prop} (vl : Stop.VramLaws Good) (q : Quick) (gb : Gb P A)
    (limit room : UInt64) (single : Bool) (hfin : Block.finalize gb.cpu = gb.cpu) (k : Nat) (gb' : Gb P A)
    (hb : CaseBlock.blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb')) :
    Side gb gb' := by
  have e := (CaseBlock.blk_msteps q gb limit room single hfin k gb' hb).1
  have f := (CaseRunBlk.blk_keeps q gb limit room single hfin k gb' hb).2.1
  have p1 : gb'.cpu.phase = .fetch := by rw [← f]; rfl
  have p2 : gb.cpu.phase = .fetch := by rw [← hfin]; rfl
  refine side_of0 ?_ (by rw [p1]; exact fun e => Cpu.Phase.noConfusion e)
    (by rw [p2]; exact fun e => Cpu.Phase.noConfusion e)
  rw [e]
  exact msteps_side0 vl q (CaseBlock.vram_base gb) k gb

end Ratboy.Quick.RunSide
