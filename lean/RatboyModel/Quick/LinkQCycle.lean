/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.LinkGbStep
import RatboyModel.Quick.LinkMachine
/-! `quick_cycle` and `dma_cycle` (`Quick/LinkMachine.lean`) over the real chips' specification
states (`Machine.Link.Real.absGS`), as `crates/quick/specs/QuickRun.antt` uses them. -/

namespace Ratboy.Quick.LinkQCycle

open Ratboy.Gb Ratboy.Machine Ratboy.Machine.Link Ratboy.Quick.Lib
open Ratboy.Machine.Link.Real (toPpu portS coreS oA absGS)
open Ratboy.Machine.Link (apu_real)
open Ratboy.Apu (absApu)
open Ratboy.Quick.LinkStep (U)
open Ratboy.Quick.LinkMachine (P portR view absQ Fits)
open RatboyModel.Spec

/-- The model-shaped state with both chips mapped to their specification states. -/
abbrev M (g : GbMachine.GbCore P Ratboy.Apu.Apu) :
    GbMachine.GbCore PpuState.PpuState ApuState.ApuCore :=
  Machine.Link.Nat.mapC toPpu absApu g

theorem absGS_eq (gb : U) : absGS gb = M (absG gb) := rfl

/-! ## The display operations used here -/

theorem bytes_toBytes (l : List Nat) : Cart.bytes (toBytes l) = l.map (fun x => x % 256) := by
  unfold Cart.bytes toBytes
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  show (UInt8.ofNat x).toNat = x % 256
  simp [UInt8.toNat_ofNat']

theorem u8_toNat (x : Nat) : x.toUInt8.toNat = x % 256 := by
  show (UInt8.ofNat x).toNat = _
  simp [UInt8.toNat_ofNat']

theorem toPpu_core (u v : Ppu.Unit) (x : PpuState.PpuCore)
    (hc : Ratboy.Ppu.PortLink.absCore v.ppu.toCore = x) (hf : v.ppu.fifo = u.ppu.fifo)
    (hr : v.ppu.render = u.ppu.render) : toPpu v = { toPpu u with core := x } := by
  unfold toPpu; rw [hc, hf, hr]

theorem vram_eq (u : Ppu.Unit) : portS.vram (toPpu u) = portR.vram u := rfl

theorem vram_bank_eq (u : Ppu.Unit) : portS.vram_bank (toPpu u) = portR.vram_bank u := rfl

theorem render_eq (u : Ppu.Unit) : portS.render (toPpu u) = portR.render u := rfl

theorem set_vram_eq (u : Ppu.Unit) (v : List Nat) :
    portS.set_vram (toPpu u) v = toPpu (portR.set_vram u v) := by
  refine (toPpu_core u (portR.set_vram u v) _ ?_ rfl rfl).symm
  show Ratboy.Ppu.PortLink.absCore { u.ppu.toCore with vram := toBytes v } = _
  rw [← bytes_toBytes]; rfl

theorem dma_write_eq (u : Ppu.Unit) (i v : Nat) :
    portS.dma_write (toPpu u) i v = toPpu (portR.dma_write u i v) := by
  have h := Ratboy.Ppu.PortLink.dma_write_abs u.ppu i.toUInt8 v.toUInt8
  rw [u8_toNat, u8_toNat] at h
  have e := Ratboy.Ppu.GoodPpu.dma_write_same u.ppu i.toUInt8 v.toUInt8
  exact (toPpu_core u (portR.dma_write u i v) _ h e.2.2 e.2.1).symm

theorem hdma_enabled_eq (u : Ppu.Unit) : portS.hdma_enabled (toPpu u) = DmaPpu.hdma_enabled u :=
  (Ratboy.Ppu.PortLink.hdma_enabled_abs u.ppu).symm

/-! ## `complete`, the display's HBlank DMA being off -/

theorem halt_check_eq (g : GbMachine.GbCore P Ratboy.Apu.Apu)
    (hd : DmaPpu.hdma_enabled g.ppu = false) :
    GbDmaMachine.halt_check portS coreS (M g)
      = M (GbDmaMachine.halt_check portR (coreOf P) g) := by
  have s : portS.hdma_enabled (M g).ppu = false := (hdma_enabled_eq g.ppu).trans hd
  have r : portR.hdma_enabled g.ppu = false := hd
  dsimp only [GbDmaMachine.halt_check, GbDmaMachine.enabled_period, GbDmaMachine.enabled_high]
  rw [s, r]
  have w : (M g).hdma = g.hdma := rfl
  rw [w]
  cases GbHdma.waits_hblank g.hdma.request <;> rfl

theorem complete_eq (g : GbMachine.GbCore P Ratboy.Apu.Apu) (d : Nat)
    (hd : DmaPpu.hdma_enabled g.ppu = false) :
    QuickMachine.complete portS coreS (M g) d
      = M (QuickMachine.complete portR (coreOf P) g d) := by
  have c : ∀ due, QuickMachine.checked_for portS coreS (M g) due
      = M (QuickMachine.checked_for portR (coreOf P) g due) := by
    intro due
    cases due
    · rfl
    · exact halt_check_eq g hd
  have k : ∀ (h : GbMachine.GbCore P Ratboy.Apu.Apu) (due : Bool),
      QuickMachine.kept_byte (QuickMachine.clocked (M h) d) due d
        = M (QuickMachine.kept_byte (QuickMachine.clocked h d) due d) := by
    intro h due
    have e : QuickMachine.clocked (M h) d = M (QuickMachine.clocked h d) := rfl
    rw [e]
    generalize QuickMachine.clocked h d = k
    dsimp only [QuickMachine.kept_byte]
    have p : (M k).cpu = k.cpu := rfl
    have r : (M k).hdma = k.hdma := rfl
    rw [p, r]
    cases (due && Step.is_halted k.cpu.phase && Nat.beq k.hdma.halt_snapshot 2) <;> rfl
  have due : QuickMachine.due_now (M g) = QuickMachine.due_now g := rfl
  dsimp only [QuickMachine.complete]
  rw [due, c]
  exact k _ _

/-! ## `quick_cycle` -/

def mapGot (r : QuickMachine.Got P Ratboy.Apu.Apu) :
    QuickMachine.Got PpuState.PpuState ApuState.ApuCore :=
  { ok := r.ok, data := r.data, q := r.q, gb := M r.gb }

def mapStep (r : QuickMachine.Step P Ratboy.Apu.Apu) :
    QuickMachine.Step PpuState.PpuState ApuState.ApuCore :=
  { ok := r.ok, q := r.q, gb := M r.gb }

/-- The access agrees, and leaves the HBlank DMA off. -/
def Good (s : QuickMachine.Got PpuState.PpuState ApuState.ApuCore)
    (r : QuickMachine.Got P Ratboy.Apu.Apu) : Prop :=
  s = mapGot r ∧ DmaPpu.hdma_enabled r.gb.ppu = false

theorem read_eq (q : QuickMachine.QState) (g : GbMachine.GbCore P Ratboy.Apu.Apu) (a : Nat)
    (hd : DmaPpu.hdma_enabled g.ppu = false) :
    Good (QuickMachine.quick_read (fun p => p.core) oA q (M g) a)
      (QuickMachine.quick_read view (apuOf Ratboy.Apu.Apu) q g a) := by
  have ro : GbBusMachine.read_other oA (M g) a
      = GbBusMachine.read_other (apuOf Ratboy.Apu.Apu) g a := by
    haveI := apu_real
    exact Machine.Link.Nat.GbBusMachine_read_other g a
  dsimp only [QuickMachine.quick_read]
  cases Nat.blt a 32768
  · dsimp only
    dsimp only [QuickMachine.read_high]
    cases (Nat.ble 49152 a && Nat.blt a 65024)
    · dsimp only
      cases (Nat.ble 65408 a && Nat.blt a 65535)
      · dsimp only
        cases Nat.beq a 65535
        · dsimp only
          cases (Nat.ble 40960 a && Nat.blt a 49152)
          · dsimp only
            dsimp only [QuickMachine.read_io]
            cases Nat.beq a 65295
            · dsimp only
              cases Nat.beq a 65348
              · exact ⟨rfl, hd⟩
              · dsimp only
                have e : QuickMachine.ly_read (fun p => p.core) q (M g)
                    = QuickMachine.ly_read view q g := rfl
                rw [e]
                cases QuickMachine.ly_read view q g <;> exact ⟨rfl, hd⟩
            · dsimp only
              have c : QuickMachine.cache_if (fun p => p.core) q (M g)
                  = QuickMachine.cache_if view q g := rfl
              have t : (M g).counters = g.counters := rfl
              rw [c, t]
              dsimp only [QuickMachine.if_answer]
              cases QuickLibStep.earlier_than g.counters.ticks
                  (QuickMachine.cache_if view q g).if_until <;> exact ⟨rfl, hd⟩
          · exact ⟨rfl, hd⟩
        · exact ⟨rfl, hd⟩
      · exact ⟨rfl, hd⟩
    · exact ⟨rfl, hd⟩
  · dsimp only
    cases q.boot
    · exact ⟨rfl, hd⟩
    · dsimp only
      rw [ro]
      exact ⟨rfl, hd⟩

theorem write_eq (q : QuickMachine.QState) (g : GbMachine.GbCore P Ratboy.Apu.Apu) (a v : Nat)
    (hd : DmaPpu.hdma_enabled g.ppu = false) :
    Good (QuickMachine.quick_write portS (fun p => p.core) q (M g) a v)
      (QuickMachine.quick_write portR view q g a v) := by
  have w : QuickMachine.writable_now portS (fun p => p.core) q (M g)
      = QuickMachine.writable_now portR view q g := rfl
  dsimp only [QuickMachine.quick_write]
  cases (Nat.ble 49152 a && Nat.blt a 65024)
  · dsimp only
    cases (Nat.ble 65408 a && Nat.blt a 65535)
    · dsimp only
      rw [w]
      dsimp only [QuickMachine.write_low]
      cases (Nat.ble 32768 a && Nat.blt a 40960 && QuickMachine.writable_now portR view q g)
      · dsimp only
        dsimp only [QuickMachine.write_other]
        cases (Nat.blt a 32768 || Nat.ble 40960 a && Nat.blt a 49152)
        · exact ⟨rfl, hd⟩
        · dsimp only
          dsimp only [QuickMachine.put_cart]
          cases Nat.blt a 32768 <;> exact ⟨rfl, hd⟩
      · dsimp only
        dsimp only [QuickMachine.put_vram]
        have e : portS.set_vram (M g).ppu (GbConsole.put_at (portS.vram (M g).ppu)
              (PpuLcd.vram_index (M g).ppu.core a) v)
            = toPpu (portR.set_vram g.ppu (GbConsole.put_at (portR.vram g.ppu)
              (PpuLcd.vram_index (view g.ppu) a) v)) := set_vram_eq _ _
        rw [e]
        exact ⟨rfl, hd⟩
    · exact ⟨rfl, hd⟩
  · exact ⟨rfl, hd⟩

theorem access_eq (q : QuickMachine.QState) (g : GbMachine.GbCore P Ratboy.Apu.Apu) (f : Bool)
    (x : State.Access) (hd : DmaPpu.hdma_enabled g.ppu = false) :
    Good (QuickMachine.quick_access portS (fun p => p.core) oA q (M g) f x)
      (QuickMachine.quick_access portR view (apuOf Ratboy.Apu.Apu) q g f x) := by
  cases x with
  | ARead a =>
    have r := read_eq q g a hd
    show Good (QuickMachine.not_stop _ f) (QuickMachine.not_stop _ f)
    obtain ⟨e, h⟩ := r
    rw [e]
    generalize QuickMachine.quick_read view (apuOf Ratboy.Apu.Apu) q g a = z at h ⊢
    dsimp only [QuickMachine.not_stop]
    show Good (match (z.ok && f && Nat.beq z.data 16) with | true => _ | false => _) _
    cases (z.ok && f && Nat.beq z.data 16) <;> exact ⟨rfl, h⟩
  | AWrite a v => exact write_eq q g a v hd
  | AIdle => exact ⟨rfl, hd⟩

/-- The specification's `quick_cycle` commutes with the change of the chips' states. -/
theorem quick_cycle_map (q : QuickMachine.QState) (g : GbMachine.GbCore P Ratboy.Apu.Apu) (m : Nat)
    (hd : DmaPpu.hdma_enabled g.ppu = false) :
    QuickMachine.quick_cycle portS coreS (fun p => p.core) oA q (M g) m
      = mapStep (QuickMachine.quick_cycle portR (coreOf P) view (apuOf Ratboy.Apu.Apu) q g m) := by
  have rf : QuickMachine.quick_refused (M g) = QuickMachine.quick_refused g := rfl
  dsimp only [QuickMachine.quick_cycle]
  rw [rf]
  cases QuickMachine.quick_refused g
  · dsimp only
    have fp : QuickMachine.fetch_phase (M g) = QuickMachine.fetch_phase g := rfl
    have nx : (M g).cpu.next = g.cpu.next := rfl
    rw [fp, nx]
    have a := access_eq q g (QuickMachine.fetch_phase g) g.cpu.next hd
    obtain ⟨e, h⟩ := a
    rw [e]
    generalize QuickMachine.quick_access portR view (apuOf Ratboy.Apu.Apu) q g
      (QuickMachine.fetch_phase g) g.cpu.next = z at h ⊢
    generalize QuickMachine.fetch_phase g = f
    obtain ⟨ok, d, q', g'⟩ := z
    cases ok
    · rfl
    · have c : QuickMachine.complete portS coreS (QuickMachine.counted (M g') f) d
          = M (QuickMachine.complete portR (coreOf P) (QuickMachine.counted g' f) d) :=
        complete_eq (QuickMachine.counted g' f) d h
      show QuickMachine.Step.mk true q'
          (QuickMachine.moved_on (QuickMachine.complete portS coreS (QuickMachine.counted (M g') f) d) m) = _
      rw [c]
      rfl
  · rfl

theorem quick_cycle_gs (q : Loop.Quick) (gb : U) (m : UInt64) (fits : Fits q gb)
    (hd : DmaPpu.hdma_enabled gb.ppu = false) :
    QuickMachine.quick_cycle portS coreS (fun p => p.core) oA (absQ q) (absGS gb) m.toNat
      = { ok := (Loop.quick_cycle q gb m).1, q := absQ (Loop.quick_cycle q gb m).2.1,
          gb := absGS (Loop.quick_cycle q gb m).2.2 } := by
  have l := Ratboy.Quick.LinkMachine.quick_cycle_link_loop q gb m fits
  rw [absGS_eq, quick_cycle_map (absQ q) (absG gb) m.toNat hd, l]
  rfl

/-! ## `dma_cycle` -/

theorem source_at_eq (s : GbDma.GbDmaSrc) (g : GbMachine.GbCore P Ratboy.Apu.Apu) (a : Nat) :
    GbDmaMachine.source_at s portS (M g) a = GbDmaMachine.source_at s portR g a := by
  cases s <;> rfl

theorem dma_begin_eq (g : GbMachine.GbCore P Ratboy.Apu.Apu) (s : Nat.beq g.dma.start_pos 0 = true)
    (p : Nat.ble 159 g.dma.pos = false) :
    GbDmaMachine.dma_begin portS coreS (M g)
      = M (GbDmaMachine.dma_begin portR (coreOf P) g) := by
  have s0 : g.dma.start_pos = 0 := Nat.eq_of_beq_eq_true s
  have p0 : g.dma.pos < 159 := by
    have := Nat.ble_eq (x := 159) (y := g.dma.pos)
    rw [p] at this
    exact Nat.lt_of_not_le (fun c => Bool.noConfusion (this.mpr c))
  have m1 : (g.dma.pos + 1) % 256 = g.dma.pos + 1 := Nat.mod_eq_of_lt (by omega)
  have sn : GbHdma.starts_now g.dma = false := by
    show Nat.beq ((g.dma.pos + 1) % 256) g.dma.start_pos = false
    rw [m1, s0]; rfl
  have lt : Nat.blt (g.dma.pos + 1) 160 = true := by
    unfold Nat.blt
    exact Nat.ble_eq_true_of_le (by omega)
  have step : ∀ h : GbMachine.GbCore P Ratboy.Apu.Apu, h.dma.pos = g.dma.pos →
      h.dma.start_pos = g.dma.start_pos →
      GbDmaMachine.dma_step portS coreS (M h) = M (GbDmaMachine.dma_step portR (coreOf P) h) := by
    intro h hp hs
    have sn' : GbHdma.starts_now h.dma = false := by
      show Nat.beq ((h.dma.pos + 1) % 256) h.dma.start_pos = false
      rw [hp, hs]; exact sn
    have adv : GbDmaMachine.advance_g coreS (M h) = M (GbDmaMachine.advance_g (coreOf P) h) := by
      dsimp only [GbDmaMachine.advance_g]
      have d : (M h).dma = h.dma := rfl
      rw [d, sn']
      rfl
    have pos : (GbDmaMachine.advance_g (coreOf P) h).dma.pos = g.dma.pos + 1 := by
      show (GbHdma.advanced_dma h.dma).pos = _
      dsimp only [GbHdma.advanced_dma]
      rw [sn']
      show (h.dma.pos + 1) % 256 = _
      rw [hp, m1]
    dsimp only [GbDmaMachine.dma_step]
    rw [adv]
    generalize GbDmaMachine.advance_g (coreOf P) h = k at pos ⊢
    dsimp only [GbDmaMachine.dma_stored]
    have d : (M k).dma = k.dma := rfl
    rw [d, pos, lt]
    dsimp only
    dsimp only [GbDmaMachine.dma_put]
    have sb : GbDmaMachine.source_byte portS (M k) (M k).dma.pos
        = GbDmaMachine.source_byte portR k k.dma.pos := source_at_eq _ _ _
    rw [sb]
    have e : portS.dma_write (M k).ppu (M k).dma.pos (GbDmaMachine.source_byte portR k k.dma.pos)
        = toPpu (portR.dma_write k.ppu k.dma.pos (GbDmaMachine.source_byte portR k k.dma.pos)) :=
      dma_write_eq _ _ _
    rw [e]
    rfl
  have nh : GbDmaMachine.noted_halt (M g) = M (GbDmaMachine.noted_halt g) := rfl
  dsimp only [GbDmaMachine.dma_begin]
  have d : (M g).dma = g.dma := rfl
  rw [d, nh]
  cases (!g.dma.running || g.dma.halted_before)
  · exact step (GbDmaMachine.noted_halt g) rfl rfl
  · rfl

/-- The DMA's one byte leaves the HBlank DMA's switch alone. -/
theorem dma_begin_hdma (g : GbMachine.GbCore P Ratboy.Apu.Apu) (s : Nat.beq g.dma.start_pos 0 = true)
    (p : Nat.ble 159 g.dma.pos = false) (hd : DmaPpu.hdma_enabled g.ppu = false) :
    DmaPpu.hdma_enabled (GbDmaMachine.dma_begin portR (coreOf P) g).ppu = false := by
  have h := congrArg (fun x => portS.hdma_enabled x.ppu) (dma_begin_eq g s p)
  change portS.hdma_enabled (GbDmaMachine.dma_begin portS coreS (M g)).ppu
    = portS.hdma_enabled (toPpu (GbDmaMachine.dma_begin portR (coreOf P) g).ppu) at h
  rw [hdma_enabled_eq] at h
  rw [← h]
  have s0 : g.dma.start_pos = 0 := Nat.eq_of_beq_eq_true s
  have p0 : g.dma.pos < 159 := by
    have := Nat.ble_eq (x := 159) (y := g.dma.pos)
    rw [p] at this
    exact Nat.lt_of_not_le (fun c => Bool.noConfusion (this.mpr c))
  have m1 : (g.dma.pos + 1) % 256 = g.dma.pos + 1 := Nat.mod_eq_of_lt (by omega)
  have sn : GbHdma.starts_now g.dma = false := by
    show Nat.beq ((g.dma.pos + 1) % 256) g.dma.start_pos = false
    rw [m1, s0]; rfl
  have lt : Nat.blt (g.dma.pos + 1) 160 = true := by
    unfold Nat.blt
    exact Nat.ble_eq_true_of_le (by omega)
  have base : portS.hdma_enabled (M g).ppu = false := (hdma_enabled_eq g.ppu).trans hd
  dsimp only [GbDmaMachine.dma_begin]
  have d : (M g).dma = g.dma := rfl
  rw [d]
  cases (!g.dma.running || g.dma.halted_before)
  · show portS.hdma_enabled (GbDmaMachine.dma_step portS coreS (GbDmaMachine.noted_halt (M g))).ppu
      = false
    have d' : (GbDmaMachine.noted_halt (M g)).dma.pos = g.dma.pos := rfl
    have sn' : GbHdma.starts_now (GbDmaMachine.noted_halt (M g)).dma = false := sn
    have adv : (GbDmaMachine.advance_g coreS (GbDmaMachine.noted_halt (M g))).ppu = (M g).ppu := by
      dsimp only [GbDmaMachine.advance_g]
      rw [sn']
      rfl
    have pos : (GbDmaMachine.advance_g coreS (GbDmaMachine.noted_halt (M g))).dma.pos
        = g.dma.pos + 1 := by
      show (GbHdma.advanced_dma (GbDmaMachine.noted_halt (M g)).dma).pos = _
      dsimp only [GbHdma.advanced_dma]
      rw [sn']
      show (g.dma.pos + 1) % 256 = _
      rw [m1]
    dsimp only [GbDmaMachine.dma_step]
    generalize GbDmaMachine.advance_g coreS (GbDmaMachine.noted_halt (M g)) = k at adv pos ⊢
    dsimp only [GbDmaMachine.dma_stored]
    rw [pos, lt]
    dsimp only
    show portS.hdma_enabled (portS.dma_write k.ppu _ _) = false
    rw [adv]
    exact (show ∀ i v, portS.hdma_enabled (portS.dma_write (M g).ppu i v)
        = portS.hdma_enabled (M g).ppu from fun i v => by
      show portS.hdma_enabled (portS.dma_write (toPpu g.ppu) i v) = _
      rw [dma_write_eq, hdma_enabled_eq]
      refine Eq.trans ?_ (hdma_enabled_eq g.ppu).symm
      show Ratboy.Ppu.Ppu.hdma_enabled (Ratboy.Ppu.Ppu.dma_write g.ppu.ppu i.toUInt8 v.toUInt8)
        = Ratboy.Ppu.Ppu.hdma_enabled g.ppu.ppu
      unfold Ratboy.Ppu.Ppu.dma_write
      split <;> rfl) _ _ |>.trans base
  · exact base

theorem dma_cycle_map (g : GbMachine.GbCore P Ratboy.Apu.Apu)
    (hd : DmaPpu.hdma_enabled g.ppu = false) :
    QuickMachine.dma_cycle portS coreS (M g)
      = { ok := (QuickMachine.dma_cycle portR (coreOf P) g).ok,
          gb := M (QuickMachine.dma_cycle portR (coreOf P) g).gb } := by
  have rf : QuickMachine.dma_refused portS (M g) = QuickMachine.dma_refused portR g := rfl
  have w : QuickMachine.dma_waits (M g) = QuickMachine.dma_waits g := rfl
  dsimp only [QuickMachine.dma_cycle]
  rw [rf, w]
  cases c : (QuickMachine.dma_refused portR g || QuickMachine.dma_waits g)
  · dsimp only
    have c1 : QuickMachine.dma_refused portR g = false := (Bool.or_eq_false_iff.mp c).1
    dsimp only [QuickMachine.dma_refused] at c1
    simp only [Bool.or_eq_false_iff] at c1
    have s : Nat.beq g.dma.start_pos 0 = true := by
      have := c1.1.1.1.1.1
      cases h : Nat.beq g.dma.start_pos 0
      · rw [h] at this; cases this
      · rfl
    have p : Nat.ble 159 g.dma.pos = false := c1.1.1.1.1.2
    have fp : QuickMachine.fetch_phase (M g) = QuickMachine.fetch_phase g := rfl
    have hr : (M g).hram = g.hram := rfl
    have nx : (M g).cpu.next = g.cpu.next := rfl
    rw [fp, hr, nx]
    generalize QuickMachine.dma_access (QuickMachine.fetch_phase g) g.hram g.cpu.next = acc
    dsimp only [QuickMachine.dma_tried]
    cases acc.ok
    · rfl
    · dsimp only
      dsimp only [QuickMachine.dma_done]
      have cn : QuickMachine.counted (M g) (QuickMachine.fetch_phase (M g))
          = M (QuickMachine.counted g (QuickMachine.fetch_phase g)) := rfl
      have s' : Nat.beq (QuickMachine.counted g (QuickMachine.fetch_phase g)).dma.start_pos 0 = true := s
      have p' : Nat.ble 159 (QuickMachine.counted g (QuickMachine.fetch_phase g)).dma.pos = false := p
      have hd' : DmaPpu.hdma_enabled (QuickMachine.counted g (QuickMachine.fetch_phase g)).ppu = false :=
        hd
      have b := dma_begin_eq _ s' p'
      have bh := dma_begin_hdma _ s' p' hd'
      rw [cn, b]
      generalize GbDmaMachine.dma_begin portR (coreOf P)
        (QuickMachine.counted g (QuickMachine.fetch_phase g)) = k at bh ⊢
      have st : QuickMachine.stored (M k) acc = M (QuickMachine.stored k acc) := by
        dsimp only [QuickMachine.stored]
        cases acc.store <;> rfl
      have sp : (QuickMachine.stored k acc).ppu = k.ppu := by
        dsimp only [QuickMachine.stored]
        cases acc.store <;> rfl
      have cp := complete_eq (QuickMachine.stored k acc) acc.data (by rw [sp]; exact bh)
      rw [st, cp]
      rfl
  · rfl

theorem dma_cycle_gs (gb : U) (hd : DmaPpu.hdma_enabled gb.ppu = false) :
    QuickMachine.dma_cycle portS coreS (absGS gb)
      = Ratboy.Quick.LinkGbStep.absTaken gb (Loop.dma_cycle gb) := by
  rw [absGS_eq, dma_cycle_map (absG gb) hd, Ratboy.Quick.LinkMachine.dma_cycle_link gb]
  cases h : Loop.dma_cycle gb <;> rfl

end Ratboy.Quick.LinkQCycle
