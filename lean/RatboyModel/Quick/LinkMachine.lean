/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Spec.QuickMachine
import RatboyModel.Quick.LinkLib
import RatboyModel.Machine.LinkDmaOps
import RatboyModel.Machine.LinkBus
import RatboyModel.Quick.BehindLink
import RatboyModel.Ppu.QuickAssembly
/-! The M-cycles the quick loop runs itself (`Quick/Loop.lean`) are the specification
`crates/quick/specs/QuickMachine.antt` over the whole console's record, for the concrete PPU. -/

namespace Ratboy.Quick.LinkMachine

open Ratboy.Gb RatboyModel.Spec Ratboy.Machine Ratboy.Machine.Link Ratboy.Quick.Lib
open Ratboy.Quick.LinkLib
open Ratboy.Cpu (absPhase absAccess)

variable {A : Type} [MachineApu A]

abbrev P := Ratboy.Ppu.Unit

/-- The port dictionary with the PPU's render switch (`GbMachineAbs.port`; `portOf`'s is
constant, and nothing here but `dma_cycle`'s refusal reads it). -/
def portR : GbMachine.GbPpuPort P := { portOf P with render := fun p => Lib.LibPpu.render p }

theorem halt_check_portR (g : GbMachine.GbCore P A) :
    GbDmaMachine.halt_check portR (coreOf P) g = GbDmaMachine.halt_check (portOf P) (coreOf P) g :=
  rfl

theorem dma_begin_render (port : GbMachine.GbPpuPort P) (r : P → Bool) (core : GbMachine.GbPpuCore P)
    (g : GbMachine.GbCore P A) :
    GbDmaMachine.dma_begin { port with render := r } core g
      = GbDmaMachine.dma_begin port core g := by
  have s : ∀ (src : GbDma.GbDmaSrc) (g : GbMachine.GbCore P A) (a : Nat),
      GbDmaMachine.source_at src { port with render := r } g a
        = GbDmaMachine.source_at src port g a := by
    intro src g a
    cases src <;> simp only [GbDmaMachine.source_at, GbDmaMachine.vram_source, GbDmaMachine.vram_window]
  simp only [GbDmaMachine.dma_begin, GbDmaMachine.dma_step, GbDmaMachine.dma_stored,
    GbDmaMachine.dma_put, GbDmaMachine.source_byte, s]

theorem dma_begin_portR (g : GbMachine.GbCore P A) :
    GbDmaMachine.dma_begin portR (coreOf P) g = GbDmaMachine.dma_begin (portOf P) (coreOf P) g :=
  dma_begin_render _ _ _ _

theorem due_link (gb : Gb P A) :
    QuickMachine.due_now (absG gb)
      = (gb.cpu.phase == .exec && gb.cpu.opcode == 0x76 && gb.cpu.step == 1) :=
  (halt_check_due_link gb.cpu).symm

theorem complete_link (gb : Gb P A) (data : UInt8) :
    absG (Lib.complete gb data) = QuickMachine.complete portR (coreOf P) (absG gb) data.toNat := by
  have clocked : ∀ g : Gb P A,
      QuickMachine.clocked (absG g) data.toNat
        = absG { g with cpu := Ratboy.Cpu.clock g.cpu data { pending := g.ie &&& g.iflag &&& 0x1F } } := by
    intro g
    have e := Ratboy.Cpu.clock_eq g.cpu data { pending := g.ie &&& g.iflag &&& 0x1F }
    rw [pending_link] at e
    rw [show absG { g with cpu := Ratboy.Cpu.clock g.cpu data { pending := g.ie &&& g.iflag &&& 0x1F } }
        = { absG g with cpu := Ratboy.Cpu.abs (Ratboy.Cpu.clock g.cpu data { pending := g.ie &&& g.iflag &&& 0x1F }) } from rfl, e]
    rfl
  have checked : QuickMachine.checked_for portR (coreOf P) (absG gb) (QuickMachine.due_now (absG gb))
      = absG (if (gb.cpu.phase == .exec && gb.cpu.opcode == 0x76 && gb.cpu.step == 1) = true
          then Gb.Hdma.halt_check gb else gb) := by
    rw [due_link]
    cases c : (gb.cpu.phase == .exec && gb.cpu.opcode == 0x76 && gb.cpu.step == 1)
    · rfl
    · show GbDmaMachine.halt_check portR (coreOf P) (absG gb) = absG (Gb.Hdma.halt_check gb)
      rw [halt_check_portR, halt_check_link]
  show _ = QuickMachine.kept_byte (QuickMachine.clocked
      (QuickMachine.checked_for portR (coreOf P) (absG gb) (QuickMachine.due_now (absG gb))) data.toNat)
    (QuickMachine.due_now (absG gb)) data.toNat
  rw [checked, clocked, due_link]
  unfold Lib.complete
  dsimp only
  generalize (if (gb.cpu.phase == .exec && gb.cpu.opcode == 0x76 && gb.cpu.step == 1) = true
    then Gb.Hdma.halt_check gb else gb) = g1
  generalize (gb.cpu.phase == .exec && gb.cpu.opcode == 0x76 && gb.cpu.step == 1) = c
  have h : Step.is_halted (Ratboy.Cpu.abs (Ratboy.Cpu.clock g1.cpu data { pending := g1.ie &&& g1.iflag &&& 0x1F })).phase
      = ((Ratboy.Cpu.clock g1.cpu data { pending := g1.ie &&& g1.iflag &&& 0x1F }).phase == .halted) :=
    (Ratboy.Cpu.halted_link _).symm
  have s : Nat.beq g1.hdma.halt_snapshot.toNat 2 = (g1.hdma.halt_snapshot == 2) :=
    Ratboy.Gb.Hdma.beq8_nat _ 2
  dsimp only [QuickMachine.kept_byte]
  show _ = (match (c && Step.is_halted (Ratboy.Cpu.abs (Ratboy.Cpu.clock g1.cpu data { pending := g1.ie &&& g1.iflag &&& 0x1F })).phase &&
      Nat.beq g1.hdma.halt_snapshot.toNat 2) with | true => _ | false => _)
  rw [h, s]
  cases (c && ((Ratboy.Cpu.clock g1.cpu data { pending := g1.ie &&& g1.iflag &&& 0x1F }).phase == .halted)
    && (g1.hdma.halt_snapshot == 2)) <;> rfl

/-! ## `dma_cycle` -/

theorem byte_at_link (b : ByteArray) (i : Nat) :
    GbConsole.byte_at (Cart.bytes b) i = (b.get! i).toNat := by
  rw [Cart.get_bang]
  have o : ∀ (l : List Nat) (i : Nat),
      GbConsole.opt_byte (RatboyModel.Prelude.listGetElem? l i) = l[i]?.getD 0 := by
    intro l
    induction l with
    | nil => intro i; rfl
    | cons x xs ih =>
      intro i
      cases i with
      | zero => rfl
      | succ n => exact ih n
  exact o _ _

/-- The model's access of an M-cycle during an OAM DMA. -/
def dmaAccess (gb : Gb P A) (fetch : Bool) : Option (UInt8 × Option (UInt16 × UInt8)) :=
  match gb.cpu.next with
  | .read a =>
    if a < 0xFF80 || a == 0xFFFF then none
    else
      let v := gb.hram.get! (a - 0xFF80).toNat
      if fetch && v == 0x10 then none else some (v, none)
  | .write a v => if a < 0xFF80 || a == 0xFFFF then none else some (0xFF, some (a, v))
  | .idle => some (0xFF, none)

def absAcc : Option (UInt8 × Option (UInt16 × UInt8)) → QuickMachine.DmaAccess
  | none => QuickMachine.no_access
  | some (d, none) => QuickMachine.plain_access d.toNat
  | some (d, some (a, v)) =>
    { ok := true, data := d.toNat, store := true, addr := a.toNat, value := v.toNat }

theorem outside_link (a : UInt16) :
    (decide (a < 0xFF80) || a == 0xFFFF) = QuickMachine.outside_hram a.toNat := by
  have l : decide (a < 0xFF80) = Nat.blt a.toNat 65408 := by
    rw [blt_dec]; exact decide_eq_decide.mpr UInt16.lt_iff_toNat_lt
  have e : (a == 0xFFFF) = Nat.beq a.toNat 65535 := by
    rw [beq_dec]
    by_cases h : a = 0xFFFF
    · rw [h]; rfl
    · have n : a.toNat ≠ 65535 := fun c => h (UInt16.toNat_inj.mp c)
      rw [beq_false_of_ne h, decide_eq_false n]
  unfold QuickMachine.outside_hram
  rw [l, e]

theorem access_link (gb : Gb P A) (fetch : Bool) :
    QuickMachine.dma_access fetch (Cart.bytes gb.hram) (absAccess gb.cpu.next)
      = absAcc (dmaAccess gb fetch) := by
  have off : ∀ a : UInt16, (decide (a < 0xFF80) || a == 0xFFFF) = false →
      (a - 0xFF80).toNat = a.toNat - 65408 := by
    intro a h
    rw [Bool.or_eq_false_iff] at h
    have n := of_decide_eq_false h.1
    exact UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.mpr (by
      rw [UInt16.lt_iff_toNat_lt] at n; exact Nat.le_of_not_lt n))
  unfold dmaAccess
  cases gb.cpu.next with
  | idle => rfl
  | read a =>
    show (match QuickMachine.outside_hram a.toNat with
      | true => QuickMachine.no_access
      | false => QuickMachine.read_byte fetch
          (GbConsole.byte_at (Cart.bytes gb.hram) (a.toNat - 65408))) = _
    dsimp only
    rw [← outside_link]
    cases c : (decide (a < 0xFF80) || a == 0xFFFF)
    · simp only [Bool.false_eq_true, if_false]
      rw [← off a c, byte_at_link]
      have v : Nat.beq (gb.hram.get! (a - 0xFF80).toNat).toNat 16
          = (gb.hram.get! (a - 0xFF80).toNat == 0x10) := Ratboy.Gb.Hdma.beq8_nat _ 0x10
      dsimp only [QuickMachine.read_byte]
      rw [v]
      cases (fetch && gb.hram.get! (a - 0xFF80).toNat == 0x10) <;> rfl
    · rfl
  | write a v =>
    show (match QuickMachine.outside_hram a.toNat with
      | true => QuickMachine.no_access
      | false => _) = _
    dsimp only
    rw [← outside_link]
    cases (decide (a < 0xFF80) || a == 0xFFFF) <;> rfl

def takenOf (gb : Gb P A) : Option (Gb P A) → QuickMachine.Taken P A
  | none => { ok := false, gb := absG gb }
  | some g => { ok := true, gb := absG g }

def countedG (gb : Gb P A) (fetch : Bool) : Gb P A :=
  let c := gb.counters
  let ins := if fetch then c.instructions + 1 else c.instructions
  { gb with counters := { c with cycles := c.cycles + 1, instructions := ins } }

def storedG (g : Gb P A) (s : Option (UInt16 × UInt8)) : Gb P A :=
  match s with
  | some (a, v) => { g with hram := g.hram.set! (a - 0xFF80).toNat v }
  | none => g

def tickedG (g : Gb P A) : Gb P A :=
  { g with counters := { g.counters with ticks := g.counters.ticks + m_ticks g } }

def dmaBody (gb : Gb P A) (d : UInt8) (s : Option (UInt16 × UInt8)) : Gb P A :=
  tickedG (Lib.complete (storedG (Dma.«begin» (countedG gb (gb.cpu.phase == .fetch))) s) d)

theorem dma_cycle_link (gb : Gb P A) :
    QuickMachine.dma_cycle portR (coreOf P) (absG gb) = takenOf gb (Loop.dma_cycle gb) := by
  have refused : QuickMachine.dma_refused portR (absG gb)
      = (gb.dma.start_pos != 0 || decide (gb.dma.pos ≥ 159) || gb.dma.src == .Sram || !runnable gb
          || gb.stall != 0 || Lib.LibPpu.render gb.ppu) := by
    have a : (gb.dma.start_pos != 0) = !(Nat.beq gb.dma.start_pos.toNat 0) := by
      show (!(gb.dma.start_pos == 0)) = _
      rw [← Ratboy.Gb.Hdma.beq8_nat]; rfl
    have b : decide (gb.dma.pos ≥ 159) = Nat.ble 159 gb.dma.pos.toNat := by
      rw [ble_dec]; exact decide_eq_decide.mpr UInt8.le_iff_toNat_le
    have c : (gb.dma.src == .Sram) = QuickMachine.is_sram (Dma.absSrc gb.dma.src) := by
      cases gb.dma.src <;> rfl
    have d : (gb.stall != 0) = !(Nat.beq gb.stall.toNat 0) := by
      show (!(gb.stall == 0)) = _
      rw [beq32]; rfl
    rw [a, b, c, d, runnable_link]
    rfl
  have waits : QuickMachine.dma_waits (absG gb)
      = ((gb.cpu.phase == .fetch && gb.cpu.ime && gb.ie &&& gb.iflag &&& 0x1F != 0)
          || (!(gb.cpu.phase == .fetch) && gb.cpu.opcode == 0x10)) := by
    have f : QuickMachine.fetch_phase (absG gb) = (gb.cpu.phase == .fetch) :=
      (Ratboy.Cpu.at_fetch_link gb.cpu).symm
    have p : (gb.ie &&& gb.iflag &&& 0x1F != 0)
        = !(Nat.beq (QuickLibStep.pending gb.ie.toNat gb.iflag.toNat) 0) := by
      rw [← pending_link]
      show (!(_ == (0 : UInt8))) = _
      rw [← Ratboy.Gb.Hdma.beq8_nat]; rfl
    have o : (gb.cpu.opcode == 0x10) = Nat.beq gb.cpu.opcode.toNat 16 :=
      (Ratboy.Gb.Hdma.beq8_nat _ 0x10).symm
    show (QuickMachine.fetch_phase (absG gb) && gb.cpu.ime
          && !(Nat.beq (QuickLibStep.pending gb.ie.toNat gb.iflag.toNat) 0)
        || !(QuickMachine.fetch_phase (absG gb)) && Nat.beq gb.cpu.opcode.toNat 16) = _
    rw [f, p, o]
  have f : QuickMachine.fetch_phase (absG gb) = (gb.cpu.phase == .fetch) :=
    (Ratboy.Cpu.at_fetch_link gb.cpu).symm
  show (match (QuickMachine.dma_refused portR (absG gb) || QuickMachine.dma_waits (absG gb)) with
    | true => QuickMachine.untaken (absG gb)
    | false => QuickMachine.dma_tried portR (coreOf P) (absG gb)
        (QuickMachine.dma_access (QuickMachine.fetch_phase (absG gb)) (Cart.bytes gb.hram)
          (absAccess gb.cpu.next))) = _
  rw [refused, waits, f, access_link]
  unfold Loop.dma_cycle
  dsimp only
  cases (gb.dma.start_pos != 0 || decide (gb.dma.pos ≥ 159) || gb.dma.src == .Sram || !runnable gb
    || gb.stall != 0 || Lib.LibPpu.render gb.ppu)
  · simp only [Bool.false_or, Bool.false_eq_true, if_false]
    cases ((gb.cpu.phase == .fetch && gb.cpu.ime && gb.ie &&& gb.iflag &&& 0x1F != 0)
      || (!(gb.cpu.phase == .fetch) && gb.cpu.opcode == 0x10))
    · simp only [Bool.false_eq_true, if_false]
      have done : ∀ (d : UInt8) (s : Option (UInt16 × UInt8)),
          (∀ a v, s = some (a, v) → (a - 0xFF80).toNat = a.toNat - 65408) →
          QuickMachine.dma_done portR (coreOf P) (absG gb) (absAcc (some (d, s)))
            = takenOf gb (some (dmaBody gb d s)) := by
        intro d s hs
        have counted : QuickMachine.counted (absG gb) (gb.cpu.phase == .fetch)
            = absG (countedG gb (gb.cpu.phase == .fetch)) := by
          have add : ∀ x : UInt64, (x + 1).toNat = QuickLibStep.wrap64 (x.toNat + 1) := by
            intro x; rw [UInt64.toNat_add]; rfl
          unfold countedG
          cases (gb.cpu.phase == .fetch)
          · simp only [Bool.false_eq_true, if_false]
            show _ = GbMachine.GbCore.mk ..
            dsimp only [QuickMachine.counted, absG, absCounters]
            rw [add]
          · simp only [if_true]
            show _ = GbMachine.GbCore.mk ..
            dsimp only [QuickMachine.counted, absG, absCounters]
            rw [add, add]
        have ticked : ∀ g : Gb P A, QuickMachine.ticked (absG g) = absG (tickedG g) := by
          intro g
          have t : (g.counters.ticks + m_ticks g).toNat
              = QuickLibStep.wrap64 (g.counters.ticks.toNat
                  + QuickLibStep.m_ticks g.double_speed) := by
            rw [UInt64.toNat_add, m_ticks_link]; rfl
          unfold tickedG
          show _ = GbMachine.GbCore.mk ..
          dsimp only [QuickMachine.ticked, absG, absCounters]
          rw [← t]
        have acc : (absAcc (some (d, s))).data = d.toNat := by
          cases s <;> rfl
        have stored : ∀ g : Gb P A, QuickMachine.stored (absG g) (absAcc (some (d, s)))
            = absG (storedG g s) := by
          intro g
          cases s with
          | none => rfl
          | some av =>
            obtain ⟨a, v⟩ := av
            show { absG g with hram := (Cart.bytes g.hram).set (a.toNat - 65408) v.toNat }
              = absG { g with hram := g.hram.set! (a - 0xFF80).toNat v }
            rw [← hs a v rfl, ← Cart.bytes_set]
            rfl
        show ({ ok := true, gb := _ } : QuickMachine.Taken P A) = { ok := true, gb := _ }
        have fp : QuickMachine.fetch_phase (absG gb) = (gb.cpu.phase == .fetch) := f
        rw [fp, counted, dma_begin_portR, ← dma_begin_link, stored, acc, ← complete_link, ticked]
        rfl
      unfold QuickMachine.dma_tried
      unfold dmaAccess
      cases hn : gb.cpu.next with
      | idle =>
        exact done 0xFF none (fun a v h => by cases h)
      | read a =>
        dsimp only
        cases c : (decide (a < 0xFF80) || a == 0xFFFF)
        · simp only [Bool.false_eq_true, if_false]
          cases (gb.cpu.phase == .fetch && gb.hram.get! (a - 0xFF80).toNat == 0x10)
          · exact done _ none (fun a v h => by cases h)
          · rfl
        · rfl
      | write a v =>
        dsimp only
        cases c : (decide (a < 0xFF80) || a == 0xFFFF)
        · simp only [Bool.false_eq_true, if_false]
          refine done 0xFF (some (a, v)) (fun a' v' h => ?_)
          cases h
          rw [Bool.or_eq_false_iff] at c
          have n := of_decide_eq_false c.1
          exact UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.mpr (by
            rw [UInt16.lt_iff_toNat_lt] at n; exact Nat.le_of_not_lt n))
        · rfl
    · rfl
  · rfl

/-! ## `quick_cycle`, with what lib.rt leaves behind when it refuses

`Loop.quick_cycle` answers `none` on refusal and drops the IF cache it may have filled and the
cartridge crystal it may have moved; lib.rt keeps both. `quickCycle` is lib.rt: it is
`Loop.quick_cycle` when it runs (`quickCycle_loop`), and the specification always
(`quick_cycle_link`). -/

section Model

variable {B : Type} [ApuPort B]

/-- lib.rt `quick_read`. -/
def quickRead (q : Loop.Quick) (gb : Gb P B) (a : UInt16) : Option UInt8 × Loop.Quick × Gb P B :=
  if a < 0x8000 then
    if q.boot then (some (read_other gb a), q, gb)
    else
      let base := if a < 0x4000 then q.rom_lo else q.rom_hi
      (some (gb.cart.rom.get! (base + (a &&& 0x3FFF).toNat)), q, gb)
  else if decide (a ≥ 0xC000) && decide (a < 0xFE00) then
    (some (gb.wram.get! (Loop.wram_at q a)), q, gb)
  else if decide (a ≥ 0xFF80) && decide (a < 0xFFFF) then
    (some (gb.hram.get! (a - 0xFF80).toNat), q, gb)
  else if a == 0xFFFF then (some gb.ie, q, gb)
  else if decide (a ≥ 0xA000) && decide (a < 0xC000) then
    let (lag, gb) := Behind.cart_sync q.lag gb
    (some (gb.cart.read a), { q with lag := lag }, gb)
  else if a == 0xFF0F then
    let q' := if !q.if_valid then
      { q with if_until := Behind.next_event_for gb q.lag 0x1F, if_valid := true } else q
    (if decide (gb.counters.ticks < q'.if_until) then some (0xE0 ||| gb.iflag) else none, q', gb)
  else if a == 0xFF44 then
    let cc := DmaPpu.cc gb.ppu + (if Behind.QuickPpu.ds gb.ppu then 2 else 1) *
      UInt64.ofNat (Behind.hits gb.tick_phase.toNat (gb.counters.ticks - q.lag.synced).toNat 2)
    (if Behind.QuickPpu.lcdc gb.ppu &&& 0x80 == 0 then some 0
      else if cc ≥ Lib.LibPpu.ly_time gb.ppu then none
      else some (Lib.LibPpu.ly_value gb.ppu cc), q, gb)
  else (none, q, gb)

/-- `Loop.vram_until`, over the PPU alone. -/
def vramUntil (q : Loop.Quick) (gb : Gb P B) : UInt64 :=
  let p := gb.ppu
  if Lib.LibPpu.render p then 0
  else if Behind.QuickPpu.lcdc p &&& 0x80 == 0 then 0xFFFFFFFFFFFFFFFF
  else
    let h := if Lib.LibPpu.ly_time p ≤ Lib.LibPpu.wake p then Lib.LibPpu.ly_time p
      else Lib.LibPpu.wake p
    if (Lib.LibPpu.ly p).toUInt64 < Loop.VRES || h ≤ DmaPpu.cc p then 0
    else
      let step : UInt64 := if Behind.QuickPpu.ds p then 2 else 1
      Behind.dot_tick q.lag.synced gb.tick_phase.toNat ((h - DmaPpu.cc p + step - 1) / step)

/-- lib.rt `quick_write`. -/
def quickWrite (q : Loop.Quick) (gb : Gb P B) (a : UInt16) (v : UInt8) :
    Bool × Loop.Quick × Gb P B :=
  if decide (a ≥ 0xC000) && decide (a < 0xFE00) then
    (true, q, { gb with wram := gb.wram.set! (Loop.wram_at q a) v })
  else if decide (a ≥ 0xFF80) && decide (a < 0xFFFF) then
    (true, q, { gb with hram := gb.hram.set! (a - 0xFF80).toNat v })
  else if decide (a ≥ 0x8000) && decide (a < 0xA000) &&
      decide (gb.counters.ticks < vramUntil q gb) then
    (true, q, { gb with ppu := PpuPort.set_vram gb.ppu ((PpuPort.vram gb.ppu).set! (Lib.LibPpu.vram_index gb.ppu a) v) })
  else if a < 0x8000 || (decide (a ≥ 0xA000) && decide (a < 0xC000)) then
    let (lag, gb) := Behind.cart_sync q.lag gb
    let gb := { gb with cart := gb.cart.write a v }
    let q := { q with lag := lag }
    (true, if a < 0x8000 then
      { q with boot := gb.boot_mapped, rom_lo := gb.cart.rom_offset 0x0000,
               rom_hi := gb.cart.rom_offset 0x4000, wram_hi := wram_index gb 0xD000 }
      else q, gb)
  else (false, q, gb)

/-- The refusals before the access. -/
def quickRefused (gb : Gb P B) : Bool :=
  (if gb.cpu.phase == .interrupt then decide (gb.cpu.step ≥ 4)
    else !(gb.cpu.phase == .fetch) && gb.cpu.opcode == 0x10) ||
  (match gb.cpu.idu_addr with
   | some a => !gb.config.is_cgb && decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)
   | none => false)

/-- The M-cycle once the access gave `d`. -/
def quickDone (gb : Gb P B) (fetch : Bool) (d : UInt8) (m : UInt64) : Gb P B :=
  let c := gb.counters
  let ins := if fetch then c.instructions + 1 else c.instructions
  let g := Lib.complete { gb with counters := { c with cycles := c.cycles + 1, instructions := ins } } d
  { g with counters := { g.counters with ticks := g.counters.ticks + m } }

/-- lib.rt `quick_cycle`. -/
def quickCycle (q : Loop.Quick) (gb : Gb P B) (m : UInt64) : Bool × Loop.Quick × Gb P B :=
  if quickRefused gb then (false, q, gb)
  else
    match gb.cpu.next with
    | .read a =>
      match quickRead q gb a with
      | (some d, q', gb') =>
        if gb.cpu.phase == .fetch && d == 0x10 then (false, q', gb')
        else (true, q', quickDone gb' (gb.cpu.phase == .fetch) d m)
      | (none, q', gb') => (false, q', gb')
    | .write a v =>
      match quickWrite q gb a v with
      | (true, q', gb') => (true, q', quickDone gb' (gb.cpu.phase == .fetch) 0xFF m)
      | (false, q', gb') => (false, q', gb')
    | .idle => (true, q, quickDone gb (gb.cpu.phase == .fetch) 0xFF m)

end Model

section Agree

variable {B : Type} [Behind.QuickApu B]

def asRead (r : Option UInt8 × Loop.Quick × Gb P B) : Option (UInt8 × Loop.Quick × Gb P B) :=
  r.1.map (fun d => (d, r.2))

theorem quickRead_loop (q : Loop.Quick) (gb : Gb P B) (a : UInt16) :
    Loop.quick_read q gb a = asRead (quickRead q gb a) := by
  unfold Loop.quick_read quickRead
  by_cases h1 : a < 0x8000
  · rw [if_pos h1, if_pos h1]
    cases q.boot <;> rfl
  rw [if_neg h1, if_neg h1]
  by_cases h2 : (decide (a ≥ 0xC000) && decide (a < 0xFE00)) = true
  · rw [if_pos h2, if_pos h2]; rfl
  rw [if_neg h2, if_neg h2]
  by_cases h3 : (decide (a ≥ 0xFF80) && decide (a < 0xFFFF)) = true
  · rw [if_pos h3, if_pos h3]; rfl
  rw [if_neg h3, if_neg h3]
  by_cases h4 : (a == 0xFFFF) = true
  · rw [if_pos h4, if_pos h4]; rfl
  rw [if_neg h4, if_neg h4]
  by_cases h5 : (decide (a ≥ 0xA000) && decide (a < 0xC000)) = true
  · rw [if_pos h5, if_pos h5]; rfl
  rw [if_neg h5, if_neg h5]
  by_cases h6 : (a == 0xFF0F) = true
  · rw [if_pos h6, if_pos h6]
    show (match Loop.if_exact q gb with
        | (ok, q) => if ok = true then some (0xE0 ||| gb.iflag, q, gb) else none) = _
    unfold Loop.if_exact
    generalize (if (!q.if_valid) = true then
      { q with if_until := Behind.next_event_for gb q.lag 0x1F, if_valid := true } else q) = q'
    show (if decide (gb.counters.ticks < q'.if_until) = true then some (0xE0 ||| gb.iflag, q', gb)
        else none)
      = asRead (if decide (gb.counters.ticks < q'.if_until) = true then some (0xE0 ||| gb.iflag)
          else none, q', gb)
    cases decide (gb.counters.ticks < q'.if_until) <;> rfl
  rw [if_neg h6, if_neg h6]
  by_cases h7 : (a == 0xFF44) = true
  · rw [if_pos h7, if_pos h7]
    show (match Loop.ly_now q gb with
        | some v => some (v, q, gb)
        | none => none) = asRead (Loop.ly_now q gb, q, gb)
    cases Loop.ly_now q gb <;> rfl
  rw [if_neg h7, if_neg h7]; rfl

theorem quickWrite_loop (q : Loop.Quick) (gb : Gb P B) (a : UInt16) (v : UInt8) :
    Loop.quick_write q gb a v
      = if (quickWrite q gb a v).1 then some (quickWrite q gb a v).2 else none := by
  have vu : vramUntil q gb = Loop.vram_until q gb := rfl
  unfold Loop.quick_write quickWrite
  rw [vu]
  split
  · rfl
  split
  · rfl
  split
  · rfl
  split <;> rfl

theorem quickRead_t (q : Loop.Quick) (gb : Gb P B) (a : UInt16) :
    quickRead q gb a = Loop.quick_read_t q gb a := by
  unfold quickRead Loop.quick_read_t
  rfl

theorem quickWrite_t (q : Loop.Quick) (gb : Gb P B) (a : UInt16) (v : UInt8) :
    quickWrite q gb a v = Loop.quick_write_t q gb a v := by
  have vu : vramUntil q gb = Loop.vram_until q gb := rfl
  unfold Loop.quick_write_t Loop.quick_write quickWrite
  rw [vu]
  by_cases h1 : (decide (a ≥ 0xC000) && decide (a < 0xFE00)) = true
  · rw [if_pos h1, if_pos h1]
  rw [if_neg h1, if_neg h1]
  by_cases h2 : (decide (a ≥ 0xFF80) && decide (a < 0xFFFF)) = true
  · rw [if_pos h2, if_pos h2]
  rw [if_neg h2, if_neg h2]
  by_cases h3 : (decide (a ≥ 0x8000) && decide (a < 0xA000) &&
      decide (gb.counters.ticks < Loop.vram_until q gb)) = true
  · rw [if_pos h3, if_pos h3]
  rw [if_neg h3, if_neg h3]
  by_cases h4 : (a < 0x8000 || (decide (a ≥ 0xA000) && decide (a < 0xC000))) = true
  · rw [if_pos h4, if_pos h4]
    generalize Behind.cart_sync q.lag gb = r
    obtain ⟨l, g⟩ := r
    rfl
  rw [if_neg h4, if_neg h4]

/-- `quickCycle` is the loop's `quick_cycle` (`Quick/Loop.lean`). -/
theorem quickCycle_eq (q : Loop.Quick) (gb : Gb P B) (m : UInt64) :
    quickCycle q gb m = Loop.quick_cycle q gb m := by
  unfold quickCycle Loop.quick_cycle
  have r : quickRefused gb = Loop.quick_refused gb := rfl
  have d : ∀ (g : Gb P B) (f : Bool) (x : UInt8), quickDone g f x m = Loop.quick_done g f x m :=
    fun _ _ _ => rfl
  simp only [r, d, quickRead_t, quickWrite_t]
  cases Loop.quick_refused gb
  · simp only [Bool.false_eq_true, if_false]
    cases gb.cpu.next with
    | idle => rfl
    | read a =>
      dsimp only
      rcases Loop.quick_read_t q gb a with ⟨r, q', g'⟩
      cases r with
      | none => rfl
      | some x => rfl
    | write a v =>
      dsimp only
      rcases Loop.quick_write_t q gb a v with ⟨ok, q', g'⟩
      cases ok <;> rfl
  · rfl

theorem quickCycle_loop (q : Loop.Quick) (gb : Gb P B) (m : UInt64) :
    Loop.quick_cycle_opt q gb m
      = if (quickCycle q gb m).1 then some (quickCycle q gb m).2 else none := by
  unfold Loop.quick_cycle_opt quickCycle
  show (if quickRefused gb then none else _) = _
  cases quickRefused gb
  · simp only [Bool.false_eq_true, if_false]
    cases hn : gb.cpu.next with
    | idle => rfl
    | read a =>
      dsimp only
      rw [quickRead_loop]
      rcases quickRead q gb a with ⟨r, q', gb'⟩
      cases r with
      | none => rfl
      | some d =>
        dsimp only [asRead, Option.map]
        cases (gb.cpu.phase == .fetch && d == 0x10) <;>
          simp only [Bool.false_eq_true, if_true, if_false] <;> rfl
    | write a v =>
      dsimp only
      rw [quickWrite_loop]
      rcases quickWrite q gb a v with ⟨ok, q', gb'⟩
      cases ok <;> simp only [Option.map, Bool.false_eq_true, if_true, if_false] <;> rfl
  · rfl

end Agree

/-! ### The specification is `quickCycle` -/

section Spec

open Ratboy.Ppu.PortLink (absCore)

/-- No function here runs the APU: any `run` does. -/
local instance : Behind.QuickApu A := { (inferInstance : ClockApu A) with run := fun a _ => a }

/-- The fields of the PPU quick reads. -/
def view (u : P) : PpuState.PpuCore := absCore u.ppu.toCore

def absQ (q : Loop.Quick) : QuickMachine.QState :=
  { synced := q.lag.synced.toNat, cart_at := q.lag.cart_at.toNat, rom_lo := q.rom_lo,
    rom_hi := q.rom_hi, wram_hi := q.wram_hi, boot := q.boot, if_until := q.if_until.toNat,
    if_valid := q.if_valid }

/-- The bounds under which no `usize` or clock sum wraps. -/
structure Fits (q : Loop.Quick) (gb : Gb P A) : Prop where
  rom_lo : q.rom_lo < 2 ^ 63
  rom_hi : q.rom_hi < 2 ^ 63
  wram_hi : q.wram_hi + 8192 < 18446744073709551616
  ly_time : Lib.LibPpu.render gb.ppu = false →
    (Behind.QuickPpu.lcdc gb.ppu &&& 0x80 == 0) = false → gb.ppu.ppu.ly_time.toNat < 2 ^ 63

def gotOf (r : Option UInt8 × Loop.Quick × Gb P A) : QuickMachine.Got P A :=
  QuickMachine.answered (absQ r.2.1) (absG r.2.2) (r.1.map UInt8.toNat)

theorem cart_synced (q : Loop.Quick) (gb : Gb P A) :
    absG (Behind.cart_sync q.lag gb).2 = QuickMachine.synced_cart (absQ q) (absG gb) ∧
    absQ { q with lag := (Behind.cart_sync q.lag gb).1 }
      = QuickMachine.cart_synced_q (absQ q) (absG gb) := by
  have h := Behind.cart_sync_abs gb q.lag
  have only : (Behind.cart_sync q.lag gb).2 = { gb with cart := (Behind.cart_sync q.lag gb).2.cart } := by
    unfold Behind.cart_sync
    dsimp only
    split <;> rfl
  constructor
  · rw [only]
    show { absG gb with cart := Cart.absCart (Behind.cart_sync q.lag gb).2.cart } = _
    rw [h.1]
    rfl
  · rw [h.2]
    rfl

theorem lt16 (a b : UInt16) : decide (a < b) = Nat.blt a.toNat b.toNat := by
  rw [blt_dec]; exact decide_eq_decide.mpr UInt16.lt_iff_toNat_lt

theorem le16 (a b : UInt16) : decide (a ≥ b) = Nat.ble b.toNat a.toNat := by
  rw [ble_dec]; exact decide_eq_decide.mpr UInt16.le_iff_toNat_le

theorem eq16 (a b : UInt16) : (a == b) = Nat.beq a.toNat b.toNat := by
  rw [beq_dec]
  by_cases h : a = b
  · subst h; rw [decide_eq_true rfl]; exact beq_iff_eq.mpr rfl
  · have n : a.toNat ≠ b.toNat := fun c => h (UInt16.toNat_inj.mp c)
    rw [beq_false_of_ne h, decide_eq_false n]

theorem read_link (q : Loop.Quick) (gb : Gb P A) (a : UInt16) (fits : Fits q gb) :
    QuickMachine.quick_read view (apuOf A) (absQ q) (absG gb) a.toNat
      = gotOf (quickRead q gb a) := by
  have c0 : Nat.blt a.toNat 32768 = decide (a < 0x8000) := (lt16 a 0x8000).symm
  have c1 : (Nat.ble 49152 a.toNat && Nat.blt a.toNat 65024)
      = (decide (a ≥ 0xC000) && decide (a < 0xFE00)) := by rw [lt16, le16]; rfl
  have c2 : (Nat.ble 65408 a.toNat && Nat.blt a.toNat 65535)
      = (decide (a ≥ 0xFF80) && decide (a < 0xFFFF)) := by rw [lt16, le16]; rfl
  have c3 : Nat.beq a.toNat 65535 = (a == 0xFFFF) := (eq16 a 0xFFFF).symm
  have c4 : (Nat.ble 40960 a.toNat && Nat.blt a.toNat 49152)
      = (decide (a ≥ 0xA000) && decide (a < 0xC000)) := by rw [lt16, le16]; rfl
  have c5 : Nat.beq a.toNat 65295 = (a == 0xFF0F) := (eq16 a 0xFF0F).symm
  have c6 : Nat.beq a.toNat 65348 = (a == 0xFF44) := (eq16 a 0xFF44).symm
  have top : QuickMachine.quick_read view (apuOf A) (absQ q) (absG gb) a.toNat
      = (match Nat.blt a.toNat 32768 with
        | true => (match q.boot with
          | true => QuickMachine.got (absQ q) (absG gb)
              (GbBusMachine.read_other (apuOf A) (absG gb) a.toNat)
          | false => QuickMachine.got (absQ q) (absG gb)
              (QuickMachine.rom_read (absQ q) (absG gb) a.toNat))
        | false => QuickMachine.read_high view (absQ q) (absG gb) a.toNat) := rfl
  have high : QuickMachine.read_high view (absQ q) (absG gb) a.toNat
      = (match (Nat.ble 49152 a.toNat && Nat.blt a.toNat 65024) with
        | true => QuickMachine.got (absQ q) (absG gb)
            (GbConsole.byte_at (Cart.bytes gb.wram) (QuickLib.wram_at q.wram_hi a.toNat))
        | false => match (Nat.ble 65408 a.toNat && Nat.blt a.toNat 65535) with
          | true => QuickMachine.got (absQ q) (absG gb)
              (GbConsole.byte_at (Cart.bytes gb.hram) (a.toNat - 65408))
          | false => match Nat.beq a.toNat 65535 with
            | true => QuickMachine.got (absQ q) (absG gb) gb.ie.toNat
            | false => match (Nat.ble 40960 a.toNat && Nat.blt a.toNat 49152) with
              | true => QuickMachine.got (QuickMachine.cart_synced_q (absQ q) (absG gb))
                  (QuickMachine.synced_cart (absQ q) (absG gb))
                  (CartBoard.or_open (CartBoard.read_driven
                    (QuickMachine.synced_cart (absQ q) (absG gb)).cart a.toNat))
              | false => QuickMachine.read_io view (absQ q) (absG gb) a.toNat) := rfl
  have got : ∀ (q' : Loop.Quick) (g : Gb P A) (d : UInt8),
      QuickMachine.got (absQ q') (absG g) d.toNat = gotOf (some d, q', g) := fun _ _ _ => rfl
  have missed : ∀ (q' : Loop.Quick) (g : Gb P A),
      QuickMachine.missed (absQ q') (absG g) = gotOf (none, q', g) := fun _ _ => rfl
  rw [top, c0]
  unfold quickRead
  by_cases h0 : a < 0x8000
  · rw [decide_eq_true h0, if_pos h0]
    cases hb : q.boot
    · dsimp only
      simp only [Bool.false_eq_true, if_false]
      rw [← got]
      congr 1
      show GbConsole.byte_at (Cart.bytes gb.cart.rom)
        (QuickBlock.wadd (match Nat.blt a.toNat 16384 with | true => q.rom_lo | false => q.rom_hi)
          (Nat.land a.toNat 16383)) = _
      have base : (match Nat.blt a.toNat 16384 with | true => q.rom_lo | false => q.rom_hi)
          = (if a < 0x4000 then q.rom_lo else q.rom_hi) := by
        have e : Nat.blt a.toNat 16384 = decide (a < 0x4000) := (lt16 a 0x4000).symm
        rw [e]
        by_cases h : a < 0x4000
        · rw [decide_eq_true h, if_pos h]
        · rw [decide_eq_false h, if_neg h]
      have off : Nat.land a.toNat 16383 = (a &&& 0x3FFF).toNat := by
        rw [UInt16.toNat_and]; rfl
      have small : (a &&& 0x3FFF).toNat ≤ 16383 := by
        rw [← off]; exact Nat.and_le_right
      have b : (if a < 0x4000 then q.rom_lo else q.rom_hi) < 2 ^ 63 := by
        split
        · exact fits.rom_lo
        · exact fits.rom_hi
      rw [base, off]
      dsimp only [QuickBlock.wadd]
      rw [Nat.mod_eq_of_lt (by omega), byte_at_link]
    · simp only [if_true]
      rw [read_other_link]
      exact got _ _ _
  rw [decide_eq_false h0, if_neg h0]
  dsimp only
  rw [high, c1]
  by_cases h1 : (decide (a ≥ 0xC000) && decide (a < 0xFE00)) = true
  · rw [h1, if_pos rfl]
    dsimp only
    rw [← wram_at_link q a fits.wram_hi, byte_at_link]
    exact got _ _ _
  rw [Bool.eq_false_iff.mpr h1, if_neg (by decide : ¬false = true)]
  dsimp only
  rw [c2]
  by_cases h2 : (decide (a ≥ 0xFF80) && decide (a < 0xFFFF)) = true
  · rw [h2, if_pos rfl]
    dsimp only
    have n : 65408 ≤ a.toNat := by
      rw [← c2] at h2
      rw [Bool.and_eq_true, ble_dec] at h2
      exact of_decide_eq_true h2.1
    have e : (a - 0xFF80).toNat = a.toNat - 65408 :=
      UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.mpr n)
    rw [← e, byte_at_link]
    exact got _ _ _
  rw [Bool.eq_false_iff.mpr h2, if_neg (by decide : ¬false = true)]
  dsimp only
  rw [c3]
  by_cases h3 : (a == 0xFFFF) = true
  · rw [h3, if_pos rfl]
    exact got _ _ _
  rw [Bool.eq_false_iff.mpr h3, if_neg (by decide : ¬false = true)]
  dsimp only
  rw [c4]
  by_cases h4 : (decide (a ≥ 0xA000) && decide (a < 0xC000)) = true
  · rw [h4, if_pos rfl]
    dsimp only
    have s := cart_synced q gb
    rw [← s.1, ← s.2]
    have rd : CartBoard.or_open (CartBoard.read_driven (absG (Behind.cart_sync q.lag gb).2).cart a.toNat)
        = ((Behind.cart_sync q.lag gb).2.cart.read a).toNat := (Ratboy.Cart.read_abs _ a).symm
    rw [rd]
    exact got _ _ _
  rw [Bool.eq_false_iff.mpr h4, if_neg (by decide : ¬false = true)]
  dsimp only
  have io : QuickMachine.read_io view (absQ q) (absG gb) a.toNat
      = (match Nat.beq a.toNat 65295 with
        | true => QuickMachine.if_answer (QuickMachine.cache_if view (absQ q) (absG gb)) (absG gb)
            (QuickLibStep.earlier_than gb.counters.ticks.toNat
              (QuickMachine.cache_if view (absQ q) (absG gb)).if_until)
        | false => match Nat.beq a.toNat 65348 with
          | true => QuickMachine.ly_answer (absQ q) (absG gb)
              (QuickMachine.ly_read view (absQ q) (absG gb))
          | false => QuickMachine.missed (absQ q) (absG gb)) := rfl
  rw [io, c5]
  by_cases h5 : (a == 0xFF0F) = true
  · rw [h5, if_pos rfl]
    dsimp only
    have cache : QuickMachine.cache_if view (absQ q) (absG gb)
        = absQ (if !q.if_valid then
            { q with if_until := Behind.next_event_for gb q.lag 0x1F, if_valid := true } else q) := by
      have ne : QuickBehind.next_event_for
            { ppu := view gb.ppu, hold := gb.ppu_irq_hold.toNat, due := gb.ppu_irq_due.toNat,
              timer := Timer.absTimer gb.timer, serial := absSerial gb.serial,
              double_speed := gb.double_speed, synced := q.lag.synced.toNat,
              phase := gb.tick_phase.toNat } 31
          = (Behind.next_event_for gb q.lag 0x1F).toNat :=
        Behind.next_event_for_abs gb q.lag 0x1F (absSerial gb.serial) rfl rfl
      show { absQ q with
          if_until := QuickLibStep.cached q.if_valid q.if_until.toNat
            (QuickBehind.next_event_for
              { ppu := view gb.ppu, hold := gb.ppu_irq_hold.toNat, due := gb.ppu_irq_due.toNat,
                timer := Timer.absTimer gb.timer, serial := absSerial gb.serial,
                double_speed := gb.double_speed, synced := q.lag.synced.toNat,
                phase := gb.tick_phase.toNat } 31), if_valid := true } = _
      rw [ne]
      cases h : q.if_valid
      · rfl
      · simp only [Bool.not_true, Bool.false_eq_true, if_false]
        show _ = absQ q
        unfold absQ QuickLibStep.cached
        rw [h]
    rw [cache]
    generalize (if !q.if_valid then
      { q with if_until := Behind.next_event_for gb q.lag 0x1F, if_valid := true } else q) = q'
    have lt : QuickLibStep.earlier_than gb.counters.ticks.toNat (absQ q').if_until
        = decide (gb.counters.ticks < q'.if_until) := by
      show Nat.blt gb.counters.ticks.toNat q'.if_until.toNat = _
      rw [blt_dec]; exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt.symm
    rw [lt]
    cases decide (gb.counters.ticks < q'.if_until)
    · exact missed _ _
    · have v : Nat.lor 224 gb.iflag.toNat = (0xE0 ||| gb.iflag).toNat := by
        rw [UInt8.toNat_or]; rfl
      show QuickMachine.got (absQ q') (absG gb) (Nat.lor 224 gb.iflag.toNat) = _
      rw [v]
      exact got _ _ _
  rw [Bool.eq_false_iff.mpr h5, if_neg (by decide : ¬false = true)]
  dsimp only
  rw [c6]
  by_cases h6 : (a == 0xFF44) = true
  · rw [h6, if_pos rfl]
    dsimp only
    have ly : QuickMachine.ly_read view (absQ q) (absG gb)
        = (Loop.ly_now q gb).map UInt8.toNat := by
      have cc := ppu_cc_now_link q gb
      have l := ly_now_link q gb (view gb.ppu) rfl rfl
        (fun cc => Ratboy.Ppu.LinkLcd.ly_value_link _ cc)
      rw [l]
      show QuickLibStep.ly_now (view gb.ppu) (QuickLibStep.ppu_cc_now (view gb.ppu).cc
        gb.tick_phase.toNat gb.counters.ticks.toNat q.lag.synced.toNat (view gb.ppu).ds) = _
      rw [cc]
      rfl
    rw [ly]
    show QuickMachine.ly_answer (absQ q) (absG gb) ((Loop.ly_now q gb).map UInt8.toNat)
      = gotOf (Loop.ly_now q gb, q, gb)
    cases Loop.ly_now q gb <;> rfl
  rw [Bool.eq_false_iff.mpr h6, if_neg (by decide : ¬false = true)]
  exact missed _ _

theorem write_link (q : Loop.Quick) (gb : Gb P A) (a : UInt16) (v : UInt8) (fits : Fits q gb) :
    QuickMachine.quick_write portR view (absQ q) (absG gb) a.toNat v.toNat
      = QuickMachine.answered (absQ (quickWrite q gb a v).2.1) (absG (quickWrite q gb a v).2.2)
          (QuickMachine.wrote (quickWrite q gb a v).1) := by
  have c1 : (Nat.ble 49152 a.toNat && Nat.blt a.toNat 65024)
      = (decide (a ≥ 0xC000) && decide (a < 0xFE00)) := by rw [lt16, le16]; rfl
  have c2 : (Nat.ble 65408 a.toNat && Nat.blt a.toNat 65535)
      = (decide (a ≥ 0xFF80) && decide (a < 0xFFFF)) := by rw [lt16, le16]; rfl
  have c3 : (Nat.ble 32768 a.toNat && Nat.blt a.toNat 40960)
      = (decide (a ≥ 0x8000) && decide (a < 0xA000)) := by rw [lt16, le16]; rfl
  have c4 : Nat.blt a.toNat 32768 = decide (a < 0x8000) := (lt16 a 0x8000).symm
  have c5 : (Nat.ble 40960 a.toNat && Nat.blt a.toNat 49152)
      = (decide (a ≥ 0xA000) && decide (a < 0xC000)) := by rw [lt16, le16]; rfl
  have writable : QuickMachine.writable_now portR view (absQ q) (absG gb)
      = decide (gb.counters.ticks < vramUntil q gb) := by
    have vu : vramUntil q gb = Loop.vram_until q gb := rfl
    have w := wake_link gb.ppu.ppu.toCore
    have u := vram_until_link q gb fits.ly_time
    have w' : QuickLib.wake (view gb.ppu).now (view gb.ppu).cycles (view gb.ppu).ds
        = (Lib.LibPpu.wake gb.ppu).toNat := w
    show Nat.blt gb.counters.ticks.toNat (QuickLib.vram_until q.lag.synced.toNat
      gb.tick_phase.toNat (Lib.LibPpu.render gb.ppu) (view gb.ppu).lcdc (view gb.ppu).ly
      (view gb.ppu).ly_time (view gb.ppu).cc (view gb.ppu).ds
      (QuickLib.wake (view gb.ppu).now (view gb.ppu).cycles (view gb.ppu).ds)) = _
    rw [w', vu, blt_dec]
    have e : QuickLib.vram_until q.lag.synced.toNat
        gb.tick_phase.toNat (Lib.LibPpu.render gb.ppu) (view gb.ppu).lcdc (view gb.ppu).ly
        (view gb.ppu).ly_time (view gb.ppu).cc (view gb.ppu).ds (Lib.LibPpu.wake gb.ppu).toNat
        = (Loop.vram_until q gb).toNat := u.symm
    rw [e]
    exact decide_eq_decide.mpr UInt64.lt_iff_toNat_lt.symm
  have top : QuickMachine.quick_write portR view (absQ q) (absG gb) a.toNat v.toNat
      = (match (Nat.ble 49152 a.toNat && Nat.blt a.toNat 65024) with
        | true => QuickMachine.put_wram (absQ q) (absG gb) a.toNat v.toNat
        | false => match (Nat.ble 65408 a.toNat && Nat.blt a.toNat 65535) with
          | true => QuickMachine.got (absQ q)
              { absG gb with hram := GbConsole.put_at (absG gb).hram (a.toNat - 65408) v.toNat } 255
          | false => QuickMachine.write_low portR view (absQ q) (absG gb) a.toNat v.toNat
              (Nat.ble 32768 a.toNat && Nat.blt a.toNat 40960
                && QuickMachine.writable_now portR view (absQ q) (absG gb))) := rfl
  have ok : ∀ (q' : Loop.Quick) (g : Gb P A),
      QuickMachine.got (absQ q') (absG g) 255
        = QuickMachine.answered (absQ q') (absG g) (QuickMachine.wrote true) := fun _ _ => rfl
  rw [top, c1]
  unfold quickWrite
  by_cases h1 : (decide (a ≥ 0xC000) && decide (a < 0xFE00)) = true
  · rw [h1, if_pos rfl]
    dsimp only
    have e : QuickMachine.put_wram (absQ q) (absG gb) a.toNat v.toNat
        = QuickMachine.got (absQ q)
            (absG { gb with wram := gb.wram.set! (Loop.wram_at q a) v }) 255 := by
      show QuickMachine.got (absQ q)
        { absG gb with wram := (Cart.bytes gb.wram).set (QuickLib.wram_at q.wram_hi a.toNat) v.toNat }
        255 = _
      rw [← wram_at_link q a fits.wram_hi, ← Cart.bytes_set]
      rfl
    rw [e]
    exact ok _ _
  rw [Bool.eq_false_iff.mpr h1, if_neg (by decide : ¬false = true)]
  dsimp only
  rw [c2]
  by_cases h2 : (decide (a ≥ 0xFF80) && decide (a < 0xFFFF)) = true
  · rw [h2, if_pos rfl]
    dsimp only
    have n : 65408 ≤ a.toNat := by
      rw [← c2] at h2
      rw [Bool.and_eq_true, ble_dec] at h2
      exact of_decide_eq_true h2.1
    have s : (a - 0xFF80).toNat = a.toNat - 65408 :=
      UInt16.toNat_sub_of_le _ _ (UInt16.le_iff_toNat_le.mpr n)
    have e : ({ absG gb with hram := GbConsole.put_at (absG gb).hram (a.toNat - 65408) v.toNat }
          : GbMachine.GbCore P A)
        = absG { gb with hram := gb.hram.set! (a - 0xFF80).toNat v } := by
      show { absG gb with hram := (Cart.bytes gb.hram).set (a.toNat - 65408) v.toNat } = _
      rw [← s, ← Cart.bytes_set]
      rfl
    rw [e]
    exact ok _ _
  rw [Bool.eq_false_iff.mpr h2, if_neg (by decide : ¬false = true)]
  dsimp only
  rw [c3, writable]
  by_cases h3 : (decide (a ≥ 0x8000) && decide (a < 0xA000)
      && decide (gb.counters.ticks < vramUntil q gb)) = true
  · rw [h3, if_pos rfl]
    have e : QuickMachine.put_vram portR view (absQ q) (absG gb) a.toNat v.toNat
        = QuickMachine.got (absQ q) (absG { gb with ppu := PpuPort.set_vram gb.ppu ((PpuPort.vram gb.ppu).set! (Lib.LibPpu.vram_index gb.ppu a) v) }) 255 := by
      have i : PpuLcd.vram_index (view gb.ppu) a.toNat = Lib.LibPpu.vram_index gb.ppu a :=
        (Ratboy.Ppu.LinkLcd.vram_index_link _ a).symm
      have b : toBytes (GbConsole.put_at (Cart.bytes (PpuPort.vram gb.ppu))
            (Lib.LibPpu.vram_index gb.ppu a) v.toNat)
          = (PpuPort.vram gb.ppu).set! (Lib.LibPpu.vram_index gb.ppu a) v := by
        show toBytes ((Cart.bytes _).set _ _) = _
        rw [← Cart.bytes_set, toBytes_bytes]
      show QuickMachine.got (absQ q)
        { absG gb with ppu := PpuPort.set_vram gb.ppu (toBytes (GbConsole.put_at
            (Cart.bytes (PpuPort.vram gb.ppu)) (PpuLcd.vram_index (view gb.ppu) a.toNat)
            v.toNat)) } 255 = _
      rw [i, b]
      rfl
    show QuickMachine.put_vram portR view (absQ q) (absG gb) a.toNat v.toNat = _
    rw [e]
    exact ok _ _
  rw [Bool.eq_false_iff.mpr h3, if_neg (by decide : ¬false = true)]
  show QuickMachine.write_other (absQ q) (absG gb) a.toNat v.toNat = _
  have other : QuickMachine.write_other (absQ q) (absG gb) a.toNat v.toNat
      = (match (Nat.blt a.toNat 32768 || (Nat.ble 40960 a.toNat && Nat.blt a.toNat 49152)) with
        | true => QuickMachine.put_cart (absQ q) (absG gb) a.toNat v.toNat
        | false => QuickMachine.missed (absQ q) (absG gb)) := rfl
  rw [other, c4, c5]
  by_cases h4 : (decide (a < 0x8000) || (decide (a ≥ 0xA000) && decide (a < 0xC000))) = true
  · have h4' : a < 0x8000 || (decide (a ≥ 0xA000) && decide (a < 0xC000)) := h4
    rw [h4, if_pos rfl]
    have s := cart_synced q gb
    have written : QuickMachine.written_cart (absQ q) (absG gb) a.toNat v.toNat
        = absG { (Behind.cart_sync q.lag gb).2 with
            cart := (Behind.cart_sync q.lag gb).2.cart.write a v } := by
      unfold QuickMachine.written_cart
      dsimp only
      rw [← s.1]
      show { absG (Behind.cart_sync q.lag gb).2 with
        cart := CartBoard.cart_write (Cart.absCart (Behind.cart_sync q.lag gb).2.cart)
          a.toNat v.toNat } = _
      rw [← Ratboy.Cart.write_abs]
      rfl
    have split : QuickMachine.put_cart (absQ q) (absG gb) a.toNat v.toNat
        = QuickMachine.got (match Nat.blt a.toNat 32768 with
            | true => QuickMachine.remapped (QuickMachine.cart_synced_q (absQ q) (absG gb))
                (QuickMachine.written_cart (absQ q) (absG gb) a.toNat v.toNat)
            | false => QuickMachine.cart_synced_q (absQ q) (absG gb))
          (QuickMachine.written_cart (absQ q) (absG gb) a.toNat v.toNat) 255 := rfl
    dsimp only
    rw [split, written, c4, ← s.2]
    by_cases h5 : a < 0x8000
    · rw [decide_eq_true h5, if_pos h5]
      have r : ∀ (q' : Loop.Quick) (g : Gb P A),
          QuickMachine.remapped (absQ q') (absG g)
            = absQ { q' with boot := g.boot_mapped, rom_lo := g.cart.rom_offset 0x0000, rom_hi := g.cart.rom_offset 0x4000, wram_hi := wram_index g 0xD000 } := by
        intro q' g
        have lo : CartBoard.rom_offset (Cart.absCart g.cart) 0 = g.cart.rom_offset 0x0000 :=
          (Ratboy.Cart.rom_offset_abs g.cart 0x0000).symm
        have hi : CartBoard.rom_offset (Cart.absCart g.cart) 16384 = g.cart.rom_offset 0x4000 :=
          (Ratboy.Cart.rom_offset_abs g.cart 0x4000).symm
        have w : GbConsole.wram_index 53248 g.cgb_mode g.svbk.toNat (Cart.bytes g.wram).length
            = wram_index g 0xD000 := by
          have l : (Cart.bytes g.wram).length = g.wram.size := by
            unfold Cart.bytes
            rw [List.length_map]
            rfl
          rw [l]
          exact (wram_index_eq g 0xD000).symm
        show { absQ q' with boot := g.boot_mapped, rom_lo := CartBoard.rom_offset (Cart.absCart g.cart) 0, rom_hi := CartBoard.rom_offset (Cart.absCart g.cart) 16384, wram_hi := GbConsole.wram_index 53248 g.cgb_mode g.svbk.toNat (Cart.bytes g.wram).length } = _
        rw [lo, hi, w]
        rfl
      dsimp only
      rw [r]
      exact ok _ _
    · rw [decide_eq_false h5, if_neg h5]
      exact ok _ _
  · have h4' : ¬(a < 0x8000 || (decide (a ≥ 0xA000) && decide (a < 0xC000))) := h4
    rw [Bool.eq_false_iff.mpr h4, if_neg (by decide : ¬false = true)]
    rfl

theorem refused_quick (gb : Gb P A) :
    QuickMachine.quick_refused (absG gb) = quickRefused gb := by
  have s : Nat.ble 4 gb.cpu.step.toNat = decide (gb.cpu.step ≥ 4) := by
    rw [ble_dec]
    exact decide_eq_decide.mpr (UInt8.le_iff_toNat_le (a := 4) (b := gb.cpu.step)).symm
  have f : QuickMachine.fetch_phase (absG gb) = (gb.cpu.phase == .fetch) :=
    (Ratboy.Cpu.at_fetch_link gb.cpu).symm
  have o : Nat.beq gb.cpu.opcode.toNat 16 = (gb.cpu.opcode == 0x10) :=
    Ratboy.Gb.Hdma.beq8_nat _ 0x10
  have idu : QuickMachine.oam_idu (gb.cpu.idu_addr.map UInt16.toNat) gb.config.is_cgb
      = (match gb.cpu.idu_addr with
         | some a => !gb.config.is_cgb && decide (a ≥ 0xFE00) && decide (a ≤ 0xFEFF)
         | none => false) := by
    cases gb.cpu.idu_addr with
    | none => rfl
    | some a =>
      have l : decide (a ≥ 0xFE00) = Nat.ble 65024 a.toNat := le16 a 0xFE00
      have h : decide (a ≤ 0xFEFF) = Nat.ble a.toNat 65279 := by
        rw [ble_dec]; exact decide_eq_decide.mpr UInt16.le_iff_toNat_le
      show (!gb.config.is_cgb && Nat.ble 65024 a.toNat && Nat.ble a.toNat 65279) = _
      dsimp only
      rw [l, h]
  have d : QuickMachine.dispatching (absPhase gb.cpu.phase) = (gb.cpu.phase == .interrupt) := by
    cases gb.cpu.phase <;> rfl
  show ((match QuickMachine.dispatching (absPhase gb.cpu.phase) with
      | true => Nat.ble 4 gb.cpu.step.toNat
      | false => !(QuickMachine.fetch_phase (absG gb)) && Nat.beq gb.cpu.opcode.toNat 16)
    || QuickMachine.oam_idu (gb.cpu.idu_addr.map UInt16.toNat) gb.config.is_cgb) = _
  rw [d, s, f, o, idu]
  unfold quickRefused
  cases (gb.cpu.phase == .interrupt) <;> rfl

theorem done_link (gb : Gb P A) (fetch : Bool) (d : UInt8) (m : UInt64) :
    QuickMachine.moved_on (QuickMachine.complete portR (coreOf P)
        (QuickMachine.counted (absG gb) fetch) d.toNat) m.toNat
      = absG (quickDone gb fetch d m) := by
  have add : ∀ x : UInt64, (x + 1).toNat = QuickLibStep.wrap64 (x.toNat + 1) := by
    intro x; rw [UInt64.toNat_add]; rfl
  have counted : QuickMachine.counted (absG gb) fetch = absG (countedG gb fetch) := by
    unfold countedG
    cases fetch
    · simp only [Bool.false_eq_true, if_false]
      show _ = GbMachine.GbCore.mk ..
      dsimp only [QuickMachine.counted, absG, absCounters]
      rw [add]
    · simp only [if_true]
      show _ = GbMachine.GbCore.mk ..
      dsimp only [QuickMachine.counted, absG, absCounters]
      rw [add, add]
  have moved : ∀ g : Gb P A, QuickMachine.moved_on (absG g) m.toNat
      = absG { g with counters := { g.counters with ticks := g.counters.ticks + m } } := by
    intro g
    have t : (g.counters.ticks + m).toNat
        = QuickLibStep.wrap64 (g.counters.ticks.toNat + m.toNat) := by
      rw [UInt64.toNat_add]; rfl
    show _ = GbMachine.GbCore.mk ..
    dsimp only [QuickMachine.moved_on, absG, absCounters]
    rw [← t]
  rw [counted, ← complete_link, moved]
  rfl

theorem quick_cycle_link (q : Loop.Quick) (gb : Gb P A) (m : UInt64) (fits : Fits q gb) :
    QuickMachine.quick_cycle portR (coreOf P) view (apuOf A) (absQ q) (absG gb) m.toNat
      = { ok := (quickCycle q gb m).1, q := absQ (quickCycle q gb m).2.1,
          gb := absG (quickCycle q gb m).2.2 } := by
  have f : QuickMachine.fetch_phase (absG gb) = (gb.cpu.phase == .fetch) :=
    (Ratboy.Cpu.at_fetch_link gb.cpu).symm
  show (match QuickMachine.quick_refused (absG gb) with
    | true => _
    | false => QuickMachine.quick_finish portR (coreOf P)
        (QuickMachine.quick_access portR view (apuOf A) (absQ q) (absG gb)
          (QuickMachine.fetch_phase (absG gb)) (absAccess gb.cpu.next))
        (QuickMachine.fetch_phase (absG gb)) m.toNat) = _
  rw [refused_quick, f]
  unfold quickCycle
  cases quickRefused gb
  · have done : ∀ (q' : Loop.Quick) (g : Gb P A) (d : UInt8),
        QuickMachine.quick_finish portR (coreOf P) (QuickMachine.got (absQ q') (absG g) d.toNat)
            (gb.cpu.phase == .fetch) m.toNat
          = { ok := true, q := absQ q',
              gb := absG (quickDone g (gb.cpu.phase == .fetch) d m) } := by
      intro q' g d
      show ({ ok := true, q := absQ q', gb := _ } : QuickMachine.Step P A) = _
      rw [← done_link]
      rfl
    simp only [Bool.false_eq_true, if_false]
    cases gb.cpu.next with
    | idle => exact done q gb 0xFF
    | read a =>
      show QuickMachine.quick_finish portR (coreOf P)
        (QuickMachine.not_stop (QuickMachine.quick_read view (apuOf A) (absQ q) (absG gb) a.toNat)
          (gb.cpu.phase == .fetch)) (gb.cpu.phase == .fetch) m.toNat = _
      rw [read_link q gb a fits]
      dsimp only
      generalize quickRead q gb a = res
      obtain ⟨r, q', g'⟩ := res
      cases r with
      | none => rfl
      | some d =>
        have s : Nat.beq d.toNat 16 = (d == 0x10) := Ratboy.Gb.Hdma.beq8_nat d 0x10
        show QuickMachine.quick_finish portR (coreOf P)
          (match (true && (gb.cpu.phase == .fetch) && Nat.beq d.toNat 16) with
            | true => QuickMachine.missed (absQ q') (absG g')
            | false => QuickMachine.got (absQ q') (absG g') d.toNat)
          (gb.cpu.phase == .fetch) m.toNat = _
        rw [s, Bool.true_and]
        dsimp only
        cases (gb.cpu.phase == .fetch && d == 0x10)
        · exact done q' g' d
        · rfl
    | write a v =>
      show QuickMachine.quick_finish portR (coreOf P)
        (QuickMachine.quick_write portR view (absQ q) (absG gb) a.toNat v.toNat)
        (gb.cpu.phase == .fetch) m.toNat = _
      rw [write_link q gb a v fits]
      dsimp only
      generalize quickWrite q gb a v = res
      obtain ⟨ok, q', g'⟩ := res
      cases ok
      · rfl
      · exact done q' g' 0xFF
  · rfl

/-- **lib.rt `quick_cycle`** is the loop's `quick_cycle`. -/
theorem quick_cycle_link_loop (q : Loop.Quick) (gb : Gb P A) (m : UInt64) (fits : Fits q gb) :
    QuickMachine.quick_cycle portR (coreOf P) view (apuOf A) (absQ q) (absG gb) m.toNat
      = { ok := (Loop.quick_cycle q gb m).1, q := absQ (Loop.quick_cycle q gb m).2.1,
          gb := absG (Loop.quick_cycle q gb m).2.2 } := by
  rw [← quickCycle_eq]
  exact quick_cycle_link q gb m fits

end Spec

end Ratboy.Quick.LinkMachine
