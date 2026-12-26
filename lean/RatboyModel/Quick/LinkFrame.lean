/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.LinkGbStep
import RatboyModel.Quick.CaseBlock
import RatboyModel.Quick.BehindSyncLink
import RatboyModel.Machine.LinkPower
import RatboyModel.Machine.Frame
/-! # Frame lemmas: what a step of the quick loop leaves alone -/

namespace Ratboy.Quick.LinkFrame

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
open Ratboy.Quick.LinkStep (U)
open Ratboy.Machine.Link (Bounded bounded_of_eq)

/-! ## Small frames -/

theorem iter_tick_rom (n : Nat) (c : Cart.Cart) : (iter Cart.Cart.tick n c).rom = c.rom := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact (ih _).trans (Cart.Cart.tick_rom c)

theorem cart_sync_eq (l : Lag) (g : U) :
    (cart_sync l g).2 = { g with cart := (cart_sync l g).2.cart } := by
  unfold cart_sync; dsimp only; split <;> rfl

theorem cart_sync_rom (l : Lag) (g : U) : (cart_sync l g).2.cart.rom = g.cart.rom := by
  unfold cart_sync; dsimp only; split
  · rfl
  · exact iter_tick_rom _ _

theorem cart_sync_owed (l : Lag) (g : U) : (cart_sync l g).1.apu_owed = l.apu_owed := by
  unfold cart_sync; dsimp only; split <;> rfl

theorem halt_check_eq (g : U) : ∃ hd p,
    Hdma.halt_check g = { g with hdma := hd, ppu := p } ∧ (DmaPpu.hdma_enabled g.ppu = false → p = g.ppu) := by
  unfold Hdma.halt_check
  cases (g.hdma.request == .Hblank)
  · simp only [Bool.false_eq_true, if_false]
    unfold Hdma.enabled_in_period Hdma.hdma_period
    cases h : DmaPpu.hdma_enabled g.ppu
    · exact ⟨_, g.ppu, rfl, fun _ => rfl⟩
    · exact ⟨_, _, rfl, fun c => absurd c (by decide)⟩
  · exact ⟨_, g.ppu, rfl, fun _ => rfl⟩

/-- `complete` changes the CPU, the HDMA block and, with HBlank DMA on, the PPU. -/
theorem complete_eq (g : U) (d : UInt8) : ∃ c hd p,
    complete g d = { g with cpu := c, hdma := hd, ppu := p } ∧ (DmaPpu.hdma_enabled g.ppu = false → p = g.ppu) := by
  unfold complete
  dsimp only
  cases (g.cpu.phase == .exec && g.cpu.opcode == 0x76 && g.cpu.step == 1)
  · simp only [Bool.false_eq_true, if_false, Bool.false_and]
    exact ⟨_, g.hdma, g.ppu, rfl, fun _ => rfl⟩
  · simp only [if_true, Bool.true_and]
    obtain ⟨hd, p, e, k⟩ := halt_check_eq g
    rw [e]
    split
    · exact ⟨_, _, p, rfl, k⟩
    · exact ⟨_, hd, p, rfl, k⟩

theorem complete_serial (g : U) (d : UInt8) : (complete g d).serial = g.serial := by
  obtain ⟨c, hd, p, e, -⟩ := complete_eq g d; rw [e]

theorem complete_cart (g : U) (d : UInt8) : (complete g d).cart = g.cart := by
  obtain ⟨c, hd, p, e, -⟩ := complete_eq g d; rw [e]

theorem begin_keeps (g : U) : (Dma.«begin» g).serial = g.serial ∧ (Dma.«begin» g).cart = g.cart := by
  unfold Dma.«begin» Dma.step Dma.advance Dma.finish_dma
  dsimp only
  repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-! ## F1: `quick_cycle` -/

/-- What an access of `quick_cycle` leaves alone. -/
structure Fr (q : Loop.Quick) (g : U) (q' : Loop.Quick) (g' : U) : Prop where
  ne : q'.next_event = q.next_event
  owed : q'.lag.apu_owed = q.lag.apu_owed
  rom : g'.cart.rom = g.cart.rom
  ly : g'.ppu.ppu.ly_time = g.ppu.ppu.ly_time
  hdma : DmaPpu.hdma_enabled g'.ppu = DmaPpu.hdma_enabled g.ppu
  serial : g'.serial = g.serial
  map : (q'.rom_lo = q.rom_lo ∧ q'.rom_hi = q.rom_hi ∧ q'.wram_hi = q.wram_hi) ∨
    (q'.rom_lo = g'.cart.rom_offset 0 ∧ q'.rom_hi = g'.cart.rom_offset 0x4000 ∧
      q'.wram_hi = wram_index g' 0xD000)

theorem fr_refl (q : Loop.Quick) (g : U) : Fr q g q g :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩

theorem fr_read (q : Loop.Quick) (g : U) (a : UInt16) :
    Fr q g (quick_read_t q g a).2.1 (quick_read_t q g a).2.2 := by
  unfold quick_read_t
  split
  · split <;> exact fr_refl q g
  split
  · exact fr_refl q g
  split
  · exact fr_refl q g
  split
  · exact fr_refl q g
  split
  · dsimp only
    refine ⟨rfl, cart_sync_owed _ _, cart_sync_rom _ _, ?_, ?_, ?_, Or.inl ⟨rfl, rfl, rfl⟩⟩
    all_goals rw [cart_sync_eq]
  split
  · dsimp only
    cases q.if_valid
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact fr_refl q g
  split <;> exact fr_refl q g

theorem fr_write (q : Loop.Quick) (g : U) (a : UInt16) (v : UInt8) :
    Fr q g (quick_write_t q g a v).2.1 (quick_write_t q g a v).2.2 := by
  have key : ∀ q' g', quick_write q g a v = some (q', g') → Fr q g q' g' := by
    intro q' g' h
    unfold quick_write at h
    split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    split at h
    · cases h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
    split at h
    · dsimp only at h
      have r : ((cart_sync q.lag g).2.cart.write a v).rom = g.cart.rom :=
        (Cart.Cart.write_rom _ _ _).trans (cart_sync_rom _ _)
      have o := cart_sync_owed q.lag g
      have e := cart_sync_eq q.lag g
      generalize cart_sync q.lag g = s at h r o e
      obtain ⟨l, k⟩ := s
      dsimp only at h r o e
      have ks : k.serial = g.serial := by rw [e]
      have kp : k.ppu = g.ppu := by rw [e]
      split at h
      · cases h
        exact ⟨rfl, o, r, by show k.ppu.ppu.ly_time = _; rw [kp],
          by show DmaPpu.hdma_enabled k.ppu = _; rw [kp], ks, Or.inr ⟨rfl, rfl, rfl⟩⟩
      · cases h
        exact ⟨rfl, o, r, by show k.ppu.ppu.ly_time = _; rw [kp],
          by show DmaPpu.hdma_enabled k.ppu = _; rw [kp], ks, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · cases h
  unfold quick_write_t
  cases h : quick_write q g a v with
  | none => exact fr_refl q g
  | some r => exact key r.1 r.2 h

theorem fr_done {q q' : Loop.Quick} {g g' : U} (f : Fr q g q' g') (h : DmaPpu.hdma_enabled g.ppu = false)
    (fetch : Bool) (d : UInt8) (m : UInt64) : Fr q g q' (quick_done g' fetch d m) := by
  have h' : DmaPpu.hdma_enabled g'.ppu = false := f.hdma.trans h
  unfold quick_done
  dsimp only
  obtain ⟨c, hd, p, e, k⟩ := complete_eq { g' with counters := { g'.counters with
    cycles := g'.counters.cycles + 1,
    instructions := if fetch = true then g'.counters.instructions + 1 else g'.counters.instructions } } d
  rw [e, k h']
  exact ⟨f.ne, f.owed, f.rom, f.ly, f.hdma, f.serial, f.map⟩

/-- `quick_done` without any hypothesis on HBlank DMA: everything but the PPU. -/
theorem done_other (g : U) (fetch : Bool) (d : UInt8) (m : UInt64) :
    (quick_done g fetch d m).cart = g.cart ∧ (quick_done g fetch d m).serial = g.serial ∧
      wram_index (quick_done g fetch d m) 0xD000 = wram_index g 0xD000 := by
  unfold quick_done
  dsimp only
  obtain ⟨c, hd, p, e, -⟩ := complete_eq { g with counters := { g.counters with
    cycles := g.counters.cycles + 1,
    instructions := if fetch = true then g.counters.instructions + 1 else g.counters.instructions } } d
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

/-- Every exit of `quick_cycle` is an access's state, or `quick_done` of it. -/
theorem qc_cases (q : Loop.Quick) (g : U) (m : UInt64) (R : Loop.Quick → U → Prop)
    (acc : ∀ q' g', Fr q g q' g' → R q' g')
    (done : ∀ q' g' fetch d, Fr q g q' g' → R q' (quick_done g' fetch d m)) :
    R (Loop.quick_cycle q g m).2.1 (Loop.quick_cycle q g m).2.2 := by
  unfold Loop.quick_cycle
  split
  · exact acc _ _ (fr_refl q g)
  split
  · rename_i a _
    have f := fr_read q g a
    generalize quick_read_t q g a = s at f ⊢
    obtain ⟨r, q', g'⟩ := s
    dsimp only at f ⊢
    cases r with
    | none => exact acc _ _ f
    | some d =>
      dsimp only
      split
      · exact acc _ _ f
      · exact done _ _ _ _ f
  · rename_i a v _
    have f := fr_write q g a v
    generalize quick_write_t q g a v = s at f ⊢
    obtain ⟨ok, q', g'⟩ := s
    dsimp only at f ⊢
    cases ok
    · exact acc _ _ f
    · exact done _ _ _ _ f
  · exact done _ _ _ _ (fr_refl q g)

/-- F1, without a hypothesis: everything but the two PPU facts. -/
theorem qc_frame (q : Loop.Quick) (g : U) (m : UInt64) :
    let r := Loop.quick_cycle q g m
    r.2.1.next_event = q.next_event ∧ r.2.1.lag.apu_owed = q.lag.apu_owed ∧
    r.2.2.cart.rom = g.cart.rom ∧ r.2.2.serial = g.serial ∧
    ((r.2.1.rom_lo = q.rom_lo ∧ r.2.1.rom_hi = q.rom_hi ∧ r.2.1.wram_hi = q.wram_hi) ∨
     (r.2.1.rom_lo = r.2.2.cart.rom_offset 0 ∧ r.2.1.rom_hi = r.2.2.cart.rom_offset 0x4000 ∧
      r.2.1.wram_hi = wram_index r.2.2 0xD000)) := by
  refine qc_cases q g m (fun q' g' => q'.next_event = q.next_event ∧ q'.lag.apu_owed = q.lag.apu_owed ∧
    g'.cart.rom = g.cart.rom ∧ g'.serial = g.serial ∧
    ((q'.rom_lo = q.rom_lo ∧ q'.rom_hi = q.rom_hi ∧ q'.wram_hi = q.wram_hi) ∨
     (q'.rom_lo = g'.cart.rom_offset 0 ∧ q'.rom_hi = g'.cart.rom_offset 0x4000 ∧
      q'.wram_hi = wram_index g' 0xD000))) ?_ ?_
  · intro q' g' f
    exact ⟨f.ne, f.owed, f.rom, f.serial, f.map⟩
  · intro q' g' fetch d f
    obtain ⟨c, s, w⟩ := done_other g' fetch d m
    refine ⟨f.ne, f.owed, by rw [c]; exact f.rom, s.trans f.serial, ?_⟩
    rw [c, w]; exact f.map

/-- F1, the PPU facts: HBlank DMA off (else HALT's check may catch the LCD up). -/
theorem qc_frame_ppu (q : Loop.Quick) (g : U) (m : UInt64) (h : DmaPpu.hdma_enabled g.ppu = false) :
    (Loop.quick_cycle q g m).2.2.ppu.ppu.ly_time = g.ppu.ppu.ly_time ∧
    DmaPpu.hdma_enabled (Loop.quick_cycle q g m).2.2.ppu = DmaPpu.hdma_enabled g.ppu := by
  refine qc_cases q g m (fun _ g' => g'.ppu.ppu.ly_time = g.ppu.ppu.ly_time ∧
    DmaPpu.hdma_enabled g'.ppu = DmaPpu.hdma_enabled g.ppu) (fun _ _ f => ⟨f.ly, f.hdma⟩) ?_
  intro q' g' fetch d f
  have k := fr_done f h fetch d m
  exact ⟨k.ly, k.hdma⟩

/-! ## F2: `block::run` -/

theorem blk_frame (q : Loop.Quick) (g : U) (mt limit room : UInt64) (pending : UInt8) (single : Bool) :
    let g' := (CaseBlock.blk q g mt limit room pending single).2
    g'.cart.rom = g.cart.rom ∧ g'.ppu.ppu.ly_time = g.ppu.ppu.ly_time ∧
    DmaPpu.hdma_enabled g'.ppu = DmaPpu.hdma_enabled g.ppu ∧ g'.serial = g.serial := by
  have w : ∀ h : U, LinkGbStep.Wrote g h → h.cart.rom = g.cart.rom ∧ h.ppu.ppu.ly_time = g.ppu.ppu.ly_time ∧
      DmaPpu.hdma_enabled h.ppu = DmaPpu.hdma_enabled g.ppu ∧ h.serial = g.serial := by
    intro h e
    unfold LinkGbStep.Wrote at e
    rw [e]; exact ⟨rfl, rfl, rfl, rfl⟩
  have w0 : LinkGbStep.Wrote g g := by unfold LinkGbStep.Wrote; rfl
  unfold CaseBlock.blk
  dsimp only
  split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · have o := w _ (LinkGbStep.wrote_loop q (CaseBlock.vram_base g)
      (CaseBlock.env q g mt limit room pending single) g 100000 ⟨g.cpu, g, g.counters.ticks, 0, 0⟩ w0)
    generalize CaseBlock.run_loop q (CaseBlock.vram_base g)
      (CaseBlock.env q g mt limit room pending single) 100000 ⟨g.cpu, g, g.counters.ticks, 0, 0⟩ = s at o ⊢
    unfold CaseBlock.finish_run
    split <;> exact o

/-! ## F3: bounds -/

theorem rom_offset_lt (c : Cart.Cart) (a : UInt16) (h : Cart.BANK ≤ c.rom.size) :
    c.rom_offset a < c.rom.size := by
  unfold Cart.Cart.rom_offset
  dsimp only
  generalize (if a < 0x4000 then c.rom_bank_low else c.rom_bank_high) = b
  have ha : (a &&& 0x3FFF).toNat ≤ 0x3FFF := by
    rw [UInt16.toNat_and]; exact Nat.and_le_right
  have hB : Cart.BANK = 0x4000 := rfl
  rw [hB] at h ⊢
  have n1 : 0 < c.rom.size / 0x4000 := by omega
  have m := Nat.mod_lt b n1
  have d : c.rom.size / 0x4000 * 0x4000 ≤ c.rom.size := by omega
  omega

theorem wram_index_lt' (g : U) (a : UInt16) : wram_index g a < 0x8000 := by
  unfold wram_index
  dsimp only
  have ha : (a &&& 0x1FFF).toNat ≤ 0x1FFF := by
    rw [UInt16.toNat_and]; exact Nat.and_le_right
  have hs : (g.svbk &&& 7).toNat ≤ 7 := by
    rw [UInt8.toNat_and]; exact Nat.and_le_right
  split
  · omega
  · have hb : (if g.cgb_mode = true then (g.svbk &&& 7).toNat else 1) ≤ 7 := by
      split
      · exact hs
      · omega
    generalize (if g.cgb_mode = true then (g.svbk &&& 7).toNat else 1) = b at hb ⊢
    have hb' : (if (b == 0) = true then 1 else b) ≤ 7 := by
      split <;> omega
    generalize (if (b == 0) = true then 1 else b) = b' at hb' ⊢
    have hb'' : (if b' * 0x1000 ≥ g.wram.size then 1 else b') ≤ 7 := by
      cases Nat.decLe g.wram.size (b' * 0x1000) with
      | isTrue c => rw [if_pos c]; omega
      | isFalse c => rw [if_neg c]; exact hb'
    generalize (if b' * 0x1000 ≥ g.wram.size then 1 else b') = b'' at hb'' ⊢
    omega

theorem wram_index_lt (g : U) (a : UInt16) : wram_index g a < 0x10000 :=
  Nat.lt_trans (wram_index_lt' g a) (by decide)

theorem vram_base_lt (g : U) : CaseBlock.vram_base g < 0x4000 := by
  show (if (g.ppu.ppu.vram_bank != 0 && decide (g.ppu.ppu.vram.size > 0x2000)) = true then 0x2000 else 0)
    + ((0x8000 : UInt16) &&& 0x1FFF).toNat < 0x4000
  rw [show ((0x8000 : UInt16) &&& 0x1FFF).toNat = 0 by decide]
  split <;> omega

/-! ## F4: the jumps keep the serial port and the ROM -/

theorem dma_cycle_keeps (g g' : U) (h : Loop.dma_cycle g = some g') :
    g'.serial = g.serial ∧ g'.cart.rom = g.cart.rom := by
  unfold Loop.dma_cycle at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  · rename_i data store _
    cases h
    dsimp only
    rw [complete_serial, complete_cart]
    cases store with
    | none =>
      dsimp only
      refine ⟨(begin_keeps _).1.trans ?_, (congrArg Cart.Cart.rom (begin_keeps _).2).trans ?_⟩ <;> rfl
    | some s =>
      obtain ⟨a, v⟩ := s
      dsimp only
      refine ⟨(begin_keeps _).1.trans ?_, (congrArg Cart.Cart.rom (begin_keeps _).2).trans ?_⟩ <;> rfl

theorem skip_stall_keeps (g g' : U) (u : UInt64) (stop : Lib.Stop) (h : Lib.skip_stall g u stop = some g') :
    g'.serial = g.serial ∧ g'.cart.rom = g.cart.rom := by
  unfold Lib.skip_stall at h
  dsimp only at h
  split at h
  · cases h
  generalize (if cycles_to g u stop > g.stall.toNat then g.stall.toNat else cycles_to g u stop) = n at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem skip_halt_keeps (g g' : U) (u : UInt64) (stop : Lib.Stop) (h : Lib.skip_halt g u stop = some g') :
    g'.serial = g.serial ∧ g'.cart.rom = g.cart.rom := by
  unfold Lib.skip_halt at h
  dsimp only at h
  split at h
  · cases h
  generalize cycles_to g u stop = n at h
  split at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

theorem halted_cycle_keeps (g g' : U) (h : Lib.halted_cycle g = some g') :
    g'.serial = g.serial ∧ g'.cart.rom = g.cart.rom := by
  unfold Lib.halted_cycle at h
  dsimp only at h
  split at h
  · cases h
  · cases h
    dsimp only
    rw [complete_serial, complete_cart]
    cases g.hdma.was_halted <;> exact ⟨rfl, rfl⟩

theorem leave_halt_keeps (g g' : U) (h : Lib.leave_halt g = some g') :
    g'.serial = g.serial ∧ g'.cart.rom = g.cart.rom := by
  unfold Lib.leave_halt at h
  split at h
  · cases h
  split at h
  · cases h
  · cases h
    dsimp only
    cases g.hdma.was_halted <;> exact ⟨rfl, rfl⟩

/-! ## F5: the serial bound and the ROM through the catch-ups and whole cycles -/

/-! ## The HBlank-DMA M-cycle keeps the serial bound (private in `Machine/LinkCycle.lean`) -/

section

open Ratboy.Machine.Link (Bounded bounded_of_eq complete_cpu_bounded step_during_hdma_keeps run_t_serial_bound)

variable {P A : Type} [Machine.MachinePpu P] [Machine.MachineApu A]

private theorem begin_serial (g : Gb P A) : (Dma.«begin» g).serial = g.serial := by
  unfold Dma.«begin» Dma.step Dma.advance Dma.finish_dma
  dsimp only
  repeat' split
  all_goals rfl

private theorem count_fetch_serial (g : Gb P A) : (Clock.count_fetch g).serial = g.serial := by
  unfold Clock.count_fetch; split <;> rfl

private theorem read_plain_serial (g : Gb P A) (a : UInt16) :
    (read_plain g a).1.serial = g.serial := by
  unfold read_plain
  dsimp only
  repeat' split
  all_goals rfl

private theorem cpu_read_serial (g : Gb P A) (a : UInt16) :
    (cpu_read (Gb.Hdma.hooks) g a).1.serial = g.serial := by
  have c : (Dma.conflict_read g a).1.serial = g.serial := by
    unfold Dma.conflict_read Dma.set_oam_at
    dsimp only
    repeat' split
    all_goals rfl
  have u : cpu_read (Gb.Hdma.hooks) g a =
      (if (g.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)) then (g, 0xFF)
      else if (g.dma.busy && Dma.in_conflict_area g.dma.src g.config.is_cgb a) then
        Dma.conflict_read g a else read_plain g a) := rfl
  rw [u]
  repeat' split
  · rfl
  · exact c
  · exact read_plain_serial g a


private theorem finish_serial (g : Gb P A) : (Gb.Hdma.finish g).serial = g.serial := by
  unfold Gb.Hdma.finish Gb.Hdma.switch_off Gb.Hdma.take_request
  dsimp only
  repeat' split
  all_goals rfl

private theorem shorten_serial (g : Gb P A) : (Clock.shorten_pause g).serial = g.serial := by
  unfold Clock.shorten_pause; split <;> rfl

private theorem service_bounded (g : Gb P A) : Bounded g (Clock.service_fetch g).1 := by
  unfold Clock.service_fetch
  split
  · exact bounded_of_eq rfl
  · split
    · exact bounded_of_eq (cpu_read_serial g _)
    · exact bounded_of_eq rfl

private theorem copy_byte_keeps (g : Gb P A) (b : Bool) :
    (Gb.Hdma.copy_byte g b).serial = g.serial := by
  unfold Gb.Hdma.copy_byte
  dsimp only
  split
  · exact (step_during_hdma_keeps _ _ _).2
  · rfl

private theorem copy_if_keeps (g : Gb P A) (b : Bool) : (Gb.Hdma.copy_if g b).serial = g.serial := by
  unfold Gb.Hdma.copy_if
  split
  · exact copy_byte_keeps g b
  · rfl

private theorem run_bounded (n : Nat) (g : Gb P A) : Bounded g (Clock.run_t n g) :=
  run_t_serial_bound n g

private theorem copy_bounded (g : Gb P A) : Bounded g (Gb.Hdma.copy_cycle g).1 := by
  show Bounded g (Gb.Hdma.copy_window g)
  unfold Gb.Hdma.copy_window
  split
  · exact Bounded.trans (run_bounded _ g) (bounded_of_eq (copy_if_keeps _ _))
  · dsimp only
    exact Bounded.trans (run_bounded _ g) (Bounded.trans (bounded_of_eq (copy_if_keeps _ _))
      (Bounded.trans (run_bounded _ _) (bounded_of_eq (copy_if_keeps _ _))))

private theorem bytes_done_keeps (g : Gb P A) : (Clock.bytes_done g).serial = g.serial := by
  unfold Clock.bytes_done
  dsimp only
  split
  · show (Gb.Hdma.finish (Clock.shorten_pause g)).serial = _
    rw [finish_serial, shorten_serial]
  · exact shorten_serial g

private theorem window_bounded (g : Gb P A) : Bounded g (Clock.window g) := by
  have c := copy_bounded g
  unfold Clock.window
  generalize Gb.Hdma.copy_cycle g = q at c ⊢
  obtain ⟨h, done⟩ := q
  dsimp only at c ⊢
  split
  · exact Bounded.trans c (bounded_of_eq (bytes_done_keeps h))
  · exact c

private theorem hdma_cycle_bounded (g : Gb P A) : Bounded g (Clock.hdma_cycle g) := by
  unfold Clock.hdma_cycle
  split
  · unfold Clock.resume_cycle
    let h : Gb P A := { g with hdma := { g.hdma with resume := false, copying := false } }
    let h2 := if !h.hdma.no_irq then Dma.«begin» h else h
    have a : h2.serial = g.serial := by
      show (if !h.hdma.no_irq then Dma.«begin» h else h).serial = _
      split
      · exact begin_serial h
      · rfl
    show Bounded g (if h2.cpu.phase == .stopped then h2
      else Clock.run_t Clock.M_T (Clock.complete_cpu h2 h2.hdma.fetched))
    split
    · exact bounded_of_eq a
    · exact Bounded.trans (bounded_of_eq a)
        (Bounded.trans (complete_cpu_bounded h2 _) (run_bounded _ _))
  split
  · exact Bounded.trans (run_bounded _ g) (bounded_of_eq (finish_serial _))
  · exact window_bounded g

private theorem m_cycle_hdma_bounded (g : Gb P A) : Bounded g (Clock.m_cycle_hdma g) := by
  unfold Clock.m_cycle_hdma
  split
  · exact hdma_cycle_bounded g
  · let h := Dma.«begin» (Clock.count_fetch g)
    have a : h.serial = g.serial := (begin_serial _).trans (count_fetch_serial g)
    have s := service_bounded h
    show Bounded g (Clock.window (Gb.Hdma.start (Clock.service_fetch h).1 (Clock.service_fetch h).2))
    generalize Clock.service_fetch h = q at s ⊢
    obtain ⟨k, d⟩ := q
    dsimp only at s ⊢
    have t : (Gb.Hdma.start k d).serial = k.serial := rfl
    exact Bounded.trans (bounded_of_eq a) (Bounded.trans s
      (Bounded.trans (bounded_of_eq t) (window_bounded _)))

end

attribute [local irreducible] Behind.sync Behind.cart_sync Behind.apu_flush

def K (g g' : U) : Prop := Bounded g g' ∧ g'.cart.rom = g.cart.rom

theorem K.refl (g : U) : K g g := ⟨fun h => h, rfl⟩

theorem K.trans {a b c : U} (x : K a b) (y : K b c) : K a c :=
  ⟨x.1.trans y.1, y.2.trans x.2⟩

theorem k_of_eq {g g' : U} (s : g'.serial = g.serial) (r : g'.cart.rom = g.cart.rom) : K g g' :=
  ⟨bounded_of_eq s, r⟩

theorem cart_sync_k (l : Lag) (g : U) : K g (cart_sync l g).2 :=
  k_of_eq (by rw [cart_sync_eq]) (cart_sync_rom l g)

theorem apu_flush_k (l : Lag) (g : U) : K g (apu_flush l g).2 := by
  unfold apu_flush
  dsimp only
  split <;> exact k_of_eq rfl rfl

theorem sync_rom (chunk : Bool) (l : Lag) (g : U) : (sync chunk l g).2.cart.rom = g.cart.rom := by
  unfold sync
  dsimp only
  split
  · rfl
  · show (ppu_dots_loop chunk _ _ (counters_sync _ _)).cart.rom = _
    rw [ppu_dots_cart, counters_sync_cart]
    exact cart_sync_rom _ _

theorem sync_k (chunk : Bool) (l : Lag) (g : U) : K g (sync chunk l g).2 :=
  ⟨Behind.sync_serial_bound chunk l g, sync_rom chunk l g⟩

theorem catch_up_k (chunk : Bool) (q : Loop.Quick) (g : U) : K g (Loop.catch_up chunk q g).2 :=
  sync_k chunk q.lag g

theorem settle_k (chunk : Bool) (q : Loop.Quick) (g : U) : K g (Loop.settle chunk q g).2 :=
  ((sync_k chunk q.lag g).trans (cart_sync_k _ _)).trans ((apu_flush_k _ _).trans (k_of_eq rfl rfl))

theorem body_k (g : U) (out : Output) : K g (m_cycle_body g out).1 :=
  ⟨Machine.Link.body_bounded g out, (Machine.m_cycle_body_keeps g out).cart.rom⟩

theorem tail_k (g : U) : K g (m_cycle_tail g) := k_of_eq rfl rfl

theorem m_cycle_k (g : U) (out : Output) : K g (m_cycle g out).1 :=
  ⟨Machine.Link.m_cycle_bounded g out, (Machine.m_cycle_keeps g out).cart.rom⟩

/-- `behind_cycle` up to the access: caught up. -/
def bcA (chunk : Bool) (q : Loop.Quick) (g : U) : Lag × U :=
  let c := cart_sync (sync chunk q.lag g).1 (sync chunk q.lag g).2
  if touches_apu c.2 then apu_flush c.1 c.2 else c

/-- The console `m_cycle_body` gets. -/
def bcH (chunk : Bool) (q : Loop.Quick) (g : U) : U :=
  { (bcA chunk q g).2 with ppu := DmaPpu.set_halted (bcA chunk q g).2.ppu (held (bcA chunk q g).2) }

theorem bcH_k (chunk : Bool) (q : Loop.Quick) (g : U) : K g (bcH chunk q g) := by
  have k1 : K g (cart_sync (sync chunk q.lag g).1 (sync chunk q.lag g).2).2 :=
    K.trans (b := (sync chunk q.lag g).2) (sync_k chunk q.lag g) (cart_sync_k _ _)
  have k2 : K g (bcA chunk q g).2 := by
    unfold bcA
    dsimp only
    split
    · exact k1.trans (apu_flush_k _ _)
    · exact k1
  exact k2.trans (k_of_eq rfl rfl)

theorem ite_ind {α : Type} {c : Prop} [Decidable c] (P : α → Prop) (t e : α) (ht : P t) (he : P e) :
    P (if c then t else e) := by
  split
  · exact ht
  · exact he

attribute [local irreducible] Clock.m_cycle_body Clock.m_cycle_hdma Clock.m_cycle_tail bcA bcH in
theorem behind_cycle_eq_ite (chunk : Bool) (q : Loop.Quick) (g : U) (out : Output)
    (P : U → Prop)
    (ran : ∀ r4 : U, r4 = { (m_cycle_body (bcH chunk q g) out).1 with counters :=
        { (m_cycle_body (bcH chunk q g) out).1.counters with
          ticks := (m_cycle_body (bcH chunk q g) out).1.counters.ticks
            + m_ticks (m_cycle_body (bcH chunk q g) out).1 } } →
      P (m_cycle_tail (if held r4 != held (bcA chunk q g).2 then sync chunk (bcA chunk q g).1 r4
        else ((bcA chunk q g).1, r4)).2))
    (served : P (m_cycle_tail (m_cycle_hdma
      (apu_flush (bcA chunk q g).1 (m_cycle_body (bcH chunk q g) out).1).2))) :
    P (Loop.behind_cycle chunk q g out).2.1 := by
  have h := ran _ rfl
  unfold bcH bcA at h served
  unfold Loop.behind_cycle
  exact ite_ind (fun x : Loop.Quick × U × Output => P x.2.1) _ _ h served

theorem behind_cycle_k (chunk : Bool) (q : Loop.Quick) (g : U) (out : Output) :
    K g (Loop.behind_cycle chunk q g out).2.1 := by
  have k3 := bcH_k chunk q g
  have b := k3.trans (body_k (bcH chunk q g) out)
  refine behind_cycle_eq_ite chunk q g out (K g) ?_ ?_
  · intro r4 e
    have k4 : K g r4 := by rw [e]; exact b.trans (k_of_eq rfl rfl)
    refine K.trans (b := (if (held r4 != held (bcA chunk q g).2) = true
      then sync chunk (bcA chunk q g).1 r4 else ((bcA chunk q g).1, r4)).2) ?_ (tail_k _)
    split
    · exact k4.trans (sync_k _ _ _)
    · exact k4
  · refine b.trans ((apu_flush_k (bcA chunk q g).1 _).trans
      (K.trans (b := m_cycle_hdma (apu_flush (bcA chunk q g).1
        (m_cycle_body (bcH chunk q g) out).1).2) ?_ (tail_k _)))
    exact ⟨m_cycle_hdma_bounded _, (Machine.m_cycle_hdma_keeps _).cart.rom⟩

theorem whole_k (i : Input) (g : U) (out : Output) : K g (Loop.whole i g out).1 := by
  unfold Loop.whole Ratboy.Gb.cycle
  dsimp only
  have s : K g (Ratboy.Gb.settle { g with joypad := { g.joypad with buttons := i.buttons } } i.power).1
      ∨ i.power = false := by
    cases hp : i.power
    · exact Or.inr rfl
    · refine Or.inl ⟨?_, ?_⟩
      · intro b
        unfold Ratboy.Gb.settle
        cases hg : g.powered
        · simp only [Bool.false_eq_true, if_false, Bool.not_true]
          exact Machine.Link.power_up_bounded _
        · exact b
      · exact (Machine.settle_keeps_files _ _).2.2.2
  have run : (Ratboy.Gb.settle { g with joypad := { g.joypad with buttons := i.buttons } } i.power).2
      = i.power := by
    unfold Ratboy.Gb.settle
    cases g.powered <;> cases i.power <;> rfl
  have rom := (Machine.settle_keeps_files { g with joypad := { g.joypad with buttons := i.buttons } }
    i.power).2.2.2
  have off : i.power = false →
      (Ratboy.Gb.settle { g with joypad := { g.joypad with buttons := i.buttons } } i.power).1.serial
        = g.serial := by
    intro p
    rw [p]
    unfold Ratboy.Gb.settle
    cases g.powered <;> rfl
  generalize Ratboy.Gb.settle { g with joypad := { g.joypad with buttons := i.buttons } } i.power = r
    at s run rom off ⊢
  obtain ⟨h, b⟩ := r
  dsimp only at s run rom off ⊢
  subst run
  cases hb : i.power
  · simp only [Bool.false_eq_true, if_false]
    have k := Machine.off_cycle_keeps h
    have os : (off_cycle h).serial = h.serial := by
      obtain ⟨c8, o⟩ : ∃ c, off_ticks 8 h = { h with tick_phase := h.tick_phase + 8, cart := c } :=
        ⟨_, off_ticks_others 8 h⟩
      unfold off_cycle
      rw [o]
      dsimp only
      split <;> rfl
    exact k_of_eq (os.trans (off hb)) (k.cart.rom.trans rom)
  · simp only [if_true]
    have s' : K g h := by
      cases s with
      | inl x => exact x
      | inr x => rw [hb] at x; cases x
    exact s'.trans (m_cycle_k _ _)

/-- F5 in one place: each of the six keeps the serial bound and the ROM. -/
theorem serial_rom (chunk : Bool) (q : Loop.Quick) (g : U) (out : Output) (i : Input) (l : Lag) :
    K g (Loop.catch_up chunk q g).2 ∧ K g (Loop.settle chunk q g).2 ∧
    K g (Loop.behind_cycle chunk q g out).2.1 ∧ K g (Loop.whole i g out).1 ∧
    K g (cart_sync l g).2 ∧ K g (apu_flush l g).2 :=
  ⟨catch_up_k _ _ _, settle_k _ _ _, behind_cycle_k _ _ _ _, whole_k _ _ _, cart_sync_k _ _,
    apu_flush_k _ _⟩

end Ratboy.Quick.LinkFrame
