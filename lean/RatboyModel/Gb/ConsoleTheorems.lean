/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Gb.Power
import RatboyModel.Cart.Theorems
/-! What the bus, power and hard reset keep, for the whole console (`Gb/{Bus,Power}.lean`).

The PPU and APU are arbitrary (`PpuPort`, `ApuPort`). The functions of `dma.rt`, `hdma.rt` and
`clock.rt` that the bus calls are arbitrary `BusHooks` that satisfy `BusHooks.Frame`. -/

namespace Ratboy.Gb

open Ratboy.Cart

variable {P A : Type} [PpuPort P] [ApuPort A]
set_option linter.unusedSectionVars false

/-- What no bus hook may touch. -/
def fixed (gb : Gb P A) : Cart × ByteArray × InitData × PowerOn × Bool × Bool × UInt8 × UInt64 :=
  (gb.cart, gb.boot, gb.init, gb.config, gb.boot_mapped, gb.powered, gb.tick_phase,
    gb.counters.ticks)

/-- What the functions behind the hooks do: none of them writes the cartridge, the boot ROM, the
power-on data, the boot ROM latch, the power latch, the tick phase or the tick count, and the OAM DMA conflict area lies below $FE00. To be proved
of the Lean `dma.rt` / `hdma.rt` / `clock.rt` functions. -/
structure BusHooks.Frame (h : BusHooks P A) : Prop where
  area : ∀ s c a, h.in_conflict_area s c a = true → a < 0xFE00
  conflict_read : ∀ g a, fixed (h.conflict_read g a).1 = fixed g
  conflict_write : ∀ g a v, fixed (h.conflict_write g a v) = fixed g
  dma_write : ∀ g v, fixed (h.dma_write g v) = fixed g
  hdma_write : ∀ g a v, fixed (h.hdma_write g a v) = fixed g
  lcd_turned_on : ∀ g, fixed (h.lcd_turned_on g) = fixed g
  take_ppu_irqs : ∀ g, fixed (h.take_ppu_irqs g) = fixed g

/-! ## Writes and reads -/

/-- What a write may change of `fixed`: the cartridge as given, and the boot latch only off. -/
structure Wrote (gb g : Gb P A) (cart : Cart) : Prop where
  cart : g.cart = cart
  boot : g.boot = gb.boot
  init : g.init = gb.init
  config : g.config = gb.config
  powered : g.powered = gb.powered
  latch : g.boot_mapped = true → gb.boot_mapped = true
  phase : g.tick_phase = gb.tick_phase
  ticks : g.counters.ticks = gb.counters.ticks

theorem Wrote.of_fixed {gb g : Gb P A} (e : fixed g = fixed gb) : Wrote gb g gb.cart := by
  simp only [fixed, Prod.mk.injEq] at e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := e
  exact ⟨h1, h2, h3, h4, h6, fun h => h5 ▸ h, h7, h8⟩

variable (h : BusHooks P A)

theorem write_if_serial_fixed (gb : Gb P A) (n : UInt32) :
    fixed (write_if_serial gb n) = fixed gb := by
  unfold write_if_serial
  split <;> rfl

theorem write_if_timer_fixed (gb : Gb P A) (n : UInt32) :
    fixed (write_if_timer gb n) = fixed gb := by
  unfold write_if_timer
  dsimp only
  split <;> rfl

theorem write_if_fixed (hf : h.Frame) (gb : Gb P A) (v : UInt8) :
    fixed (write_if h gb v) = fixed gb := by
  unfold write_if
  dsimp only
  generalize (if gb.double_speed = true then (2 : UInt32) else 1) = n
  have e := (write_if_timer_fixed (write_if_serial gb n) n).trans (write_if_serial_fixed gb n)
  generalize write_if_timer (write_if_serial gb n) n = g at e
  exact Eq.trans (b := fixed (h.take_ppu_irqs { g with ppu := PpuPort.sync_ahead g.ppu n.toUInt8 }))
    rfl ((hf.take_ppu_irqs _).trans e)

theorem write_ff50_wrote (gb : Gb P A) (v : UInt8) : Wrote gb (write_ff50 gb v) gb.cart := by
  unfold write_ff50
  split
  · exact .of_fixed rfl
  · split
    · exact .of_fixed rfl
    · exact ⟨rfl, rfl, rfl, rfl, rfl, fun h => by simp at h, rfl, rfl⟩

section
attribute [local irreducible] write_if joypad_write write_div write_ff50

theorem write_io_low_fixed (hf : h.Frame) (gb : Gb P A) (a : UInt16) (v : UInt8) (out : Output) :
    fixed (write_io_low h gb a v out).1 = fixed gb := by
  have j : fixed (joypad_write gb v) = fixed gb := by
    unfold joypad_write joypad_update; rfl
  have d : fixed (write_div gb) = fixed gb := by
    unfold write_div; rfl
  have i : fixed (write_if h gb v) = fixed gb := write_if_fixed h hf gb v
  unfold write_io_low
  split
  · exact j
  · rfl
  · rfl
  · exact d
  · rfl
  · rfl
  · dsimp only; rfl
  · exact i

theorem write_io_high_wrote (hf : h.Frame) (gb : Gb P A) (a : UInt16) (v : UInt8) :
    Wrote gb (write_io_high h gb a v) gb.cart := by
  have d : Wrote gb (h.dma_write gb v) gb.cart := .of_fixed (hf.dma_write _ _)
  have u : Wrote gb (write_ff50 gb v) gb.cart := write_ff50_wrote gb v
  have e : Wrote gb (h.hdma_write gb a v) gb.cart := .of_fixed (hf.hdma_write _ _ _)
  have r : Wrote gb gb gb.cart := .of_fixed rfl
  unfold write_io_high
  dsimp only
  split
  all_goals first
    | exact d
    | exact u
    | exact r
    | (split
       · first | exact e | exact .of_fixed rfl
       · exact r)

end

theorem write_io_wrote (hf : h.Frame) (gb : Gb P A) (a : UInt16) (v : UInt8) (out : Output) :
    Wrote gb (write_io h gb a v out).1 gb.cart := by
  unfold write_io
  split
  · exact .of_fixed (write_io_low_fixed h hf _ _ _ _)
  · exact write_io_high_wrote h hf _ _ _

/-- The addresses a write passes to the cartridge. -/
def cart_address (a : UInt16) : Bool := a < 0x8000 || (0xA000 ≤ a && a < 0xC000)

theorem write_plain_wrote (hf : h.Frame) (gb : Gb P A) (a : UInt16) (v : UInt8) (out : Output) :
    Wrote gb (write_plain h gb a v out).1
      (if cart_address a then gb.cart.write a v else gb.cart) := by
  unfold write_plain
  by_cases h1 : a < 0x8000
  · have c : cart_address a = true := by simp [cart_address, h1]
    rw [if_pos h1, c]
    exact ⟨rfl, rfl, rfl, rfl, rfl, id, rfl, rfl⟩
  rw [if_neg h1]
  by_cases h2 : a < 0xA000
  · have c : cart_address a = false := by
      simp only [cart_address, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨h1, Or.inl ?_⟩
      simp only [UInt16.lt_iff_toNat_lt, UInt16.le_iff_toNat_le, UInt16.reduceToNat] at h2 ⊢
      omega
    rw [if_pos h2, c]
    exact .of_fixed rfl
  rw [if_neg h2]
  by_cases h3 : a < 0xC000
  · have c : cart_address a = true := by
      simp only [cart_address, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      refine Or.inr ⟨?_, h3⟩
      simp only [UInt16.lt_iff_toNat_lt, UInt16.le_iff_toNat_le, UInt16.reduceToNat] at h2 ⊢
      omega
    rw [if_pos h3, c]
    exact ⟨rfl, rfl, rfl, rfl, rfl, id, rfl, rfl⟩
  have c : cart_address a = false := by
    simp only [cart_address, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨h1, Or.inr h3⟩
  rw [if_neg h3, c]
  simp only [Bool.false_eq_true, if_false]
  have unusable : fixed (write_unusable gb a v) = fixed gb := by
    unfold write_unusable
    split
    · dsimp only
      split <;> rfl
    · rfl
  split
  · exact .of_fixed rfl
  split
  · exact .of_fixed rfl
  split
  · exact .of_fixed unusable
  split
  · exact .of_fixed rfl
  split
  · exact .of_fixed rfl
  split
  · exact .of_fixed rfl
  split
  · dsimp only
    split
    · exact .of_fixed ((hf.lcd_turned_on _).trans rfl)
    · exact .of_fixed rfl
  · exact write_io_wrote h hf _ _ _ _

/-- The cartridge operations of a CPU write: the write itself, unless it is not the cartridge's
address or an OAM DMA conflict takes it. -/
def bus_ops (gb : Gb P A) (a : UInt16) (v : UInt8) : List Op :=
  if gb.dma.busy && h.in_conflict_area gb.dma.src gb.config.is_cgb a then []
  else if cart_address a then [.write a v] else []

theorem cpu_write_wrote (hf : h.Frame) (gb : Gb P A) (a : UInt16) (v : UInt8) (out : Output) :
    Wrote gb (cpu_write h gb a v out).1 (run gb.cart (bus_ops h gb a v)) := by
  unfold cpu_write bus_ops
  cases c : gb.dma.busy && decide (a ≥ 0xFE00) && decide (a < 0xFF00)
  · rw [if_neg Bool.false_ne_true]
    cases d : gb.dma.busy && h.in_conflict_area gb.dma.src gb.config.is_cgb a
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
      have w := write_plain_wrote h hf gb a v out
      have e : run gb.cart (if cart_address a then [Op.write a v] else []) =
          if cart_address a then gb.cart.write a v else gb.cart := by
        cases cart_address a <;> rfl
      rw [e]
      exact w
    · rw [if_pos rfl, if_pos rfl]
      exact .of_fixed (hf.conflict_write _ _ _)
  · rw [if_pos rfl]
    simp only [Bool.and_eq_true, decide_eq_true_eq] at c
    have na : h.in_conflict_area gb.dma.src gb.config.is_cgb a = false := by
      cases e : h.in_conflict_area gb.dma.src gb.config.is_cgb a
      · rfl
      · have l := hf.area _ _ _ e
        have u := c.1.2
        simp only [ge_iff_le, UInt16.lt_iff_toNat_lt, UInt16.le_iff_toNat_le,
          UInt16.reduceToNat] at l u
        omega
    have nc : cart_address a = false := by
      have u := c.1.2
      simp only [ge_iff_le, UInt16.le_iff_toNat_le, UInt16.reduceToNat] at u
      have x : ¬ a < 0x8000 := by
        simp only [UInt16.lt_iff_toNat_lt, UInt16.reduceToNat]; omega
      have y : ¬ a < 0xC000 := by
        simp only [UInt16.lt_iff_toNat_lt, UInt16.reduceToNat]; omega
      simp [cart_address, x, y]
    rw [na, nc, Bool.and_false, if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]
    exact .of_fixed rfl

theorem read_plain_fixed (gb : Gb P A) (a : UInt16) : fixed (read_plain gb a).1 = fixed gb := by
  unfold read_plain
  split
  · rfl
  split
  · rfl
  split
  · dsimp only
    split <;> rfl
  · rfl

theorem cpu_read_fixed (hf : h.Frame) (gb : Gb P A) (a : UInt16) :
    fixed (cpu_read h gb a).1 = fixed gb := by
  unfold cpu_read
  split
  · rfl
  split
  · exact hf.conflict_read _ _
  · exact read_plain_fixed _ _

/-! ## Any bus traffic: ROM and the boot latch -/

inductive Traffic where
  | read (a : UInt16)
  | write (a : UInt16) (v : UInt8)

def traffic (gb : Gb P A) : Traffic → Gb P A
  | .read a => (cpu_read h gb a).1
  | .write a v => (cpu_write h gb a v {}).1

theorem run_rom (c : Cart) (ops : List Op) : (run c ops).rom = c.rom := by
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih =>
    rw [run_cons, ih]
    cases op with
    | write a v => exact Cart.write_rom _ _ _
    | tick => exact Cart.tick_rom _
    | advance n => exact Cart.advance_rom _ _

/-- One access: the ROM, the boot ROM image and the power-on data are never written, and an
unmapped boot ROM stays unmapped. -/
theorem traffic_keeps (hf : h.Frame) (gb : Gb P A) (t : Traffic) :
    (traffic h gb t).cart.rom = gb.cart.rom ∧ (traffic h gb t).boot = gb.boot ∧
      (traffic h gb t).init = gb.init ∧
      (gb.boot_mapped = false → (traffic h gb t).boot_mapped = false) := by
  have key : ∀ g c, Wrote gb g c → c.rom = gb.cart.rom →
      g.cart.rom = gb.cart.rom ∧ g.boot = gb.boot ∧ g.init = gb.init ∧
        (gb.boot_mapped = false → g.boot_mapped = false) := by
    intro g c w r
    refine ⟨by rw [w.cart, r], w.boot, w.init, fun u => ?_⟩
    cases e : g.boot_mapped
    · rfl
    · rw [w.latch e] at u; cases u
  cases t with
  | read a => exact key _ _ (.of_fixed (cpu_read_fixed h hf gb a)) rfl
  | write a v => exact key _ _ (cpu_write_wrote h hf gb a v {}) (run_rom _ _)

/-- **The bus never maps a write onto ROM**: no sequence of CPU accesses changes the cartridge
ROM or the boot ROM. -/
theorem traffic_rom (hf : h.Frame) (ts : List Traffic) (gb : Gb P A) :
    (ts.foldl (traffic h) gb).cart.rom = gb.cart.rom ∧
      (ts.foldl (traffic h) gb).boot = gb.boot := by
  induction ts generalizing gb with
  | nil => exact ⟨rfl, rfl⟩
  | cons t ts ih =>
    have k := traffic_keeps h hf gb t
    obtain ⟨r, b⟩ := ih (traffic h gb t)
    exact ⟨r.trans k.1, b.trans k.2.1⟩

/-- A $FF50 write with bit 0 set unmaps the boot ROM, DMA or not. -/
theorem ff50_unmaps (hf : h.Frame) (gb : Gb P A) (v : UInt8) (out : Output) (hv : v &&& 1 ≠ 0) :
    (cpu_write h gb 0xFF50 v out).1.boot_mapped = false := by
  have na : h.in_conflict_area gb.dma.src gb.config.is_cgb 0xFF50 = false := by
    cases e : h.in_conflict_area gb.dma.src gb.config.is_cgb 0xFF50
    · rfl
    · exact absurd (hf.area _ _ _ e) (by decide)
  have e : cpu_write h gb 0xFF50 v out = (write_ff50 gb v, out) := by
    unfold cpu_write
    rw [na]
    simp only [Bool.and_false, Bool.false_eq_true, if_false,
      show (decide ((0xFF50 : UInt16) < 0xFF00)) = false from by decide, Bool.and_false]
    rfl
  rw [e]
  show (write_ff50 gb v).boot_mapped = false
  unfold write_ff50
  split
  · rename_i c; simpa using c
  · split
    · rename_i c; exact absurd (by simpa using c) hv
    · rfl

/-- **The boot ROM is unmapped for good**: after that write, no accesses map it again (only a
power-up does, `hard_reset_eq`), and ROM addresses read the cartridge. -/
theorem boot_stays_unmapped (hf : h.Frame) (gb : Gb P A) (v : UInt8) (hv : v &&& 1 ≠ 0)
    (ts : List Traffic) (a : UInt16) (ha : a < 0x8000) :
    let g := ts.foldl (traffic h) (cpu_write h gb 0xFF50 v {}).1
    g.boot_mapped = false ∧ read_other g a = gb.cart.rom.get! (g.cart.rom_offset a) := by
  intro g
  have stays : ∀ (ts : List Traffic) (g0 : Gb P A), g0.boot_mapped = false →
      (ts.foldl (traffic h) g0).boot_mapped = false := by
    intro ts
    induction ts with
    | nil => exact fun _ u => u
    | cons t ts ih => exact fun g0 u => ih _ ((traffic_keeps h hf g0 t).2.2.2 u)
  have u : g.boot_mapped = false := stays ts _ (ff50_unmaps h hf gb v {} hv)
  have r : g.cart.rom = gb.cart.rom :=
    ((traffic_rom h hf ts _).1).trans (traffic_keeps h hf gb (.write 0xFF50 v)).1
  refine ⟨u, ?_⟩
  simp [read_other, boot_read, u, ha, Cart.read, Cart.read_driven, r]

/-! ## Hard reset -/

/-- What the steps of `post_boot` leave alone. -/
def kept (gb : Gb P A) : Cart × Bool × ByteArray × InitData × PowerOn :=
  (gb.cart, gb.powered, gb.boot, gb.init, gb.config)

theorem kept_start (gb : Gb P A) (d : Bool) (c : BootChoice) : kept (boot_start gb d c) = kept gb := by
  unfold boot_start kept
  cases gb.config.is_cgb <;> rfl

theorem kept_clear (gb : Gb P A) (b : Bool) : kept (if b then boot_clear gb else gb) = kept gb := by
  cases b <;> rfl

theorem kept_memory (gb : Gb P A) (d : Bool) (t : UInt8) : kept (boot_memory gb d t) = kept gb := rfl

theorem kept_ppu (gb : Gb P A) (c : BootChoice) (d : Bool) : kept (boot_ppu gb c d) = kept gb := rfl

theorem kept_finish (gb : Gb P A) (d : Bool) (c : BootChoice) : kept (boot_finish gb d c) = kept gb := by
  unfold boot_finish kept
  cases gb.config.is_cgb <;> cases d <;> rfl

/-- `post_boot` leaves the cartridge, the power latch and the files alone. -/
theorem post_boot_keeps (gb : Gb P A) : kept (post_boot gb) = kept gb :=
  (kept_finish _ _ _).trans ((kept_ppu _ _ _).trans ((kept_memory _ _ _).trans
    ((kept_clear _ _).trans (kept_start _ _ _))))

theorem post_boot_cart (gb : Gb P A) : (post_boot gb).cart = gb.cart :=
  congrArg (·.1) (post_boot_keeps gb)

theorem post_boot_powered (gb : Gb P A) : (post_boot gb).powered = gb.powered :=
  congrArg (·.2.1) (post_boot_keeps gb)

theorem post_boot_boot (gb : Gb P A) : (post_boot gb).boot = gb.boot :=
  congrArg (·.2.2.1) (post_boot_keeps gb)

theorem post_boot_init (gb : Gb P A) : (post_boot gb).init = gb.init :=
  congrArg (·.2.2.2.1) (post_boot_keeps gb)

theorem post_boot_config (gb : Gb P A) : (post_boot gb).config = gb.config :=
  congrArg (·.2.2.2.2) (post_boot_keeps gb)

theorem fresh_cart (c : Cart) (boot : ByteArray) (init : InitData) (cfg : PowerOn) (n : Counters) :
    (fresh c boot init cfg n : Gb P A).cart = c := by
  unfold fresh
  dsimp only
  split
  · exact post_boot_cart _
  · rfl

theorem fresh_powered (c : Cart) (boot : ByteArray) (init : InitData) (cfg : PowerOn)
    (n : Counters) : (fresh c boot init cfg n : Gb P A).powered = true := by
  unfold fresh
  dsimp only
  split
  · exact post_boot_powered _
  · rfl

/-- **A hard reset is a cartridge power cycle and a fresh console.** Besides the cartridge, the
ROM images, the power-on data and the configuration, only the tick phase, `blank_lcd` (which
decides what the picture shows), the picture itself (`PpuPort.carry_output`) and the host's
counters carry over. -/
theorem hard_reset_eq (gb : Gb P A) :
    hard_reset gb =
      (let next : Gb P A := fresh gb.cart.power_cycle gb.boot gb.init gb.config
          { gb.counters with resets := gb.counters.resets + 1 }
       { next with
         tick_phase := gb.tick_phase, blank_lcd := gb.blank_lcd,
         ppu := PpuPort.carry_output next.ppu gb.ppu }) := by
  simp only [hard_reset, power_up, Cart.power_cycle_idem]

theorem hard_reset_cart (gb : Gb P A) : (hard_reset gb).cart = gb.cart.power_cycle := by
  rw [hard_reset_eq]
  exact fresh_cart _ _ _ _ _

/-- Two consoles that differ only in volatile state (and whose PPUs carry the same picture over)
are the same after a hard reset. -/
theorem hard_reset_forgets (g1 g2 : Gb P A) (hc : g1.cart.power_cycle = g2.cart.power_cycle)
    (hb : g1.boot = g2.boot) (hi : g1.init = g2.init) (hg : g1.config = g2.config)
    (hn : g1.counters = g2.counters) (ht : g1.tick_phase = g2.tick_phase)
    (hl : g1.blank_lcd = g2.blank_lcd)
    (hv : ∀ p : P, PpuPort.carry_output p g1.ppu = PpuPort.carry_output p g2.ppu) :
    hard_reset g1 = hard_reset g2 := by
  rw [hard_reset_eq, hard_reset_eq, hc, hb, hi, hg, hn, ht, hl]
  simp only [hv]

theorem hard_reset_keeps_battery_ram (gb : Gb P A) (hb : gb.cart.battery = true) :
    (hard_reset gb).cart.ram = gb.cart.ram := by
  rw [hard_reset_cart, Cart.power_cycle_keeps_battery_ram _ hb]

/-! ## Power off by the input line -/

/-- While off, the cartridge only gets crystal ticks. -/
def CartTicked (c d : Cart) : Prop := ∃ n, d = run c (List.replicate n .tick)

theorem CartTicked.refl (c : Cart) : CartTicked c c := ⟨0, rfl⟩

theorem CartTicked.trans {c d e : Cart} (h1 : CartTicked c d) (h2 : CartTicked d e) : CartTicked c e := by
  obtain ⟨n, rfl⟩ := h1
  obtain ⟨m, rfl⟩ := h2
  exact ⟨n + m, by rw [← List.replicate_append_replicate, run_append]⟩

theorem CartTicked.ram {c d : Cart} (h : CartTicked c d) : d.ram = c.ram ∧ d.battery = c.battery := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨?_, run_battery _ _⟩
  induction n generalizing c with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, run_cons, ih, step_ram]; rfl

/-- What stays through the time the power is off. -/
structure Off (gb g : Gb P A) : Prop where
  cart : CartTicked gb.cart g.cart
  boot : g.boot = gb.boot
  init : g.init = gb.init
  config : g.config = gb.config
  powered : g.powered = gb.powered
  ppu : g.ppu = gb.ppu

theorem Off.refl (gb : Gb P A) : Off gb gb := ⟨.refl _, rfl, rfl, rfl, rfl, rfl⟩

theorem Off.trans {a b c : Gb P A} (x : Off a b) (y : Off b c) : Off a c :=
  ⟨x.cart.trans y.cart, y.boot.trans x.boot, y.init.trans x.init, y.config.trans x.config,
    y.powered.trans x.powered, y.ppu.trans x.ppu⟩

theorem off_tick_off (gb : Gb P A) : Off gb (off_tick gb) := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  unfold off_tick
  dsimp only
  split
  · exact ⟨1, rfl⟩
  · exact .refl _

theorem off_ticks_off (n : Nat) (gb : Gb P A) : Off gb (off_ticks n gb) := by
  induction n generalizing gb with
  | zero => exact .refl _
  | succ n ih => exact (off_tick_off gb).trans (ih _)

theorem off_cycle_off (gb : Gb P A) : Off gb (off_cycle gb) := by
  have k := off_ticks_off 8 gb
  unfold off_cycle
  generalize off_ticks 8 gb = g at k
  dsimp only
  split <;> exact ⟨k.cart, k.boot, k.init, k.config, k.powered, k.ppu⟩

variable (m : Gb P A → Output → Gb P A × Output)

/-- `n` calls of `Gb::cycle` with the power line low. -/
def run_off (b : UInt8) : Nat → Gb P A → Gb P A
  | 0, gb => gb
  | n + 1, gb => run_off b n (cycle m gb { buttons := b, power := false } {}).1

theorem run_off_off (b : UInt8) (n : Nat) (gb : Gb P A) (hp : gb.powered = false) :
    Off gb (run_off m b n gb) := by
  induction n generalizing gb with
  | zero => exact .refl _
  | succ n ih =>
    have e : (cycle m gb { buttons := b, power := false } {}).1 =
        off_cycle { gb with joypad := { gb.joypad with buttons := b } } := by
      simp [cycle, settle, hp]
    have s : Off gb (cycle m gb { buttons := b, power := false } {}).1 := by
      rw [e]
      have k := off_cycle_off ({ gb with joypad := { gb.joypad with buttons := b } })
      exact ⟨k.cart, k.boot, k.init, k.config, k.powered, k.ppu⟩
    exact s.trans (ih _ (s.powered.trans hp))

/-- Power off for `n + 1` M-cycles, then the line rises: the state `settle` leaves, before the
first M-cycle of the new run. -/
def off_and_on (b : UInt8) (n : Nat) (gb : Gb P A) : Gb P A :=
  (settle (run_off m b (n + 1) gb) true).1

/-- After any length of time off: a fresh console on a cartridge that was power-cycled and
ticked. -/
theorem off_and_on_cart (b : UInt8) (n : Nat) (gb : Gb P A) (hp : gb.powered = true) :
    ∃ c, CartTicked gb.cart.power_cycle c ∧ (off_and_on m b n gb).cart = c.power_cycle := by
  have e : (cycle m gb { buttons := b, power := false } {}).1 =
      off_cycle { gb with
        joypad := { gb.joypad with buttons := b }, powered := false,
        cart := gb.cart.power_cycle, lcd_off_dots := 0 } := by
    simp [cycle, settle, hp]
  have k := off_cycle_off ({ gb with
    joypad := { gb.joypad with buttons := b }, powered := false,
    cart := gb.cart.power_cycle, lcd_off_dots := 0 } : Gb P A)
  have r := run_off_off m b n (cycle m gb { buttons := b, power := false } {}).1
    (by rw [e]; exact k.powered)
  have t : CartTicked gb.cart.power_cycle (run_off m b (n + 1) gb).cart := by
    refine CartTicked.trans ?_ r.cart
    rw [e]; exact k.cart
  have off : (run_off m b (n + 1) gb).powered = false := by
    show (run_off m b n _).powered = false
    rw [r.powered, e]; exact k.powered
  refine ⟨_, t, ?_⟩
  unfold off_and_on
  generalize run_off m b (n + 1) gb = g at off
  simp only [settle, off, Bool.false_eq_true, if_false, Bool.not_true, power_up]
  exact fresh_cart _ _ _ _ _

theorem off_and_on_ram (b : UInt8) (n : Nat) (gb : Gb P A) (hp : gb.powered = true)
    (hb : gb.cart.battery = true) : (off_and_on m b n gb).cart.ram = gb.cart.ram := by
  obtain ⟨c, t, e⟩ := off_and_on_cart m b n gb hp
  have b1 : gb.cart.power_cycle.battery = true := by
    unfold Cart.power_cycle
    simp [hb, Cart.reset_registers]
  obtain ⟨r, bt⟩ := t.ram
  rw [e, Cart.power_cycle_keeps_battery_ram _ (bt.trans b1), r,
    Cart.power_cycle_keeps_battery_ram _ hb]

/-! ## The save theorem -/

/-- What the save theorem needs of a powered M-cycle (`clock::m_cycle`): it reaches the
cartridge only by the operations `ops` (its write, then its crystal ticks), and it leaves the
power line's latch alone. -/
def CartSteps (ops : Gb P A → List Op) : Prop :=
  ∀ gb o, gb.powered = true →
    (m gb o).1.cart = run gb.cart (ops gb) ∧ (m gb o).1.powered = true

/-- `Gb::cycle` with the power on, once for each input byte. -/
def run_on : List UInt8 → Gb P A → Gb P A
  | [], gb => gb
  | b :: bs, gb => run_on bs (cycle m gb { buttons := b, power := true } {}).1

def with_buttons (gb : Gb P A) (b : UInt8) : Gb P A :=
  { gb with joypad := { gb.joypad with buttons := b } }

/-- The cartridge operations of each M-cycle of that run. -/
def cycle_ops (ops : Gb P A → List Op) : List UInt8 → Gb P A → List (List Op)
  | [], _ => []
  | b :: bs, gb =>
    ops (with_buttons gb b) :: cycle_ops ops bs (cycle m gb { buttons := b, power := true } {}).1

theorem cycle_on (gb : Gb P A) (b : UInt8) (hp : gb.powered = true) :
    cycle m gb { buttons := b, power := true } {} = m (with_buttons gb b) {} := by
  simp [cycle, settle, hp, with_buttons]

theorem run_on_cart (ops : Gb P A → List Op) (hm : CartSteps m ops) (bs : List UInt8)
    (gb : Gb P A) (hp : gb.powered = true) :
    (run_on m bs gb).cart = run gb.cart (cycle_ops m ops bs gb).flatten ∧
      (run_on m bs gb).powered = true := by
  induction bs generalizing gb with
  | nil => exact ⟨rfl, hp⟩
  | cons b bs ih =>
    have s := hm (with_buttons gb b) {} hp
    rw [← cycle_on m gb b hp] at s
    obtain ⟨c, p⟩ := ih _ s.2
    refine ⟨?_, p⟩
    simp only [run_on, cycle_ops, List.flatten_cons, run_append]
    rw [c, s.1]
    rfl

theorem cycle_ops_take (ops : Gb P A → List Op) (bs : List UInt8) (gb : Gb P A) (k : Nat) :
    cycle_ops m ops (bs.take k) gb = (cycle_ops m ops bs gb).take k := by
  induction bs generalizing gb k with
  | nil => simp [cycle_ops]
  | cons b bs ih =>
    cases k with
    | zero => simp [cycle_ops]
    | succ k => simp [cycle_ops, ih]

/-- **The save theorem.** A console runs, and its M-cycle number `before.length` writes `v` to
the battery RAM cell `j` (`a`, `target`), a cell no other operation of the run touches and that
held something else. The power goes off after `k` M-cycles, stays off for any time, and comes
back. The cell holds the new value iff the writing M-cycle was run: `before.length < k`. -/
theorem save_survives_iff (ops : Gb P A → List Op) (hm : CartSteps m ops) (gb : Gb P A)
    (bs : List UInt8) (before after : List (List Op)) (pre post : List Op)
    (a : UInt16) (v : UInt8) (j : Nat) (w : UInt8) (k n : Nat) (b : UInt8)
    (hp : gb.powered = true) (hb : gb.cart.battery = true)
    (hrun : cycle_ops m ops bs gb = before ++ (pre ++ .write a v :: post) :: after)
    (ht : target (run gb.cart (before.flatten ++ pre)) (.write a v) = some (j, w))
    (hj : j < gb.cart.ram.size) (h0 : gb.cart.ram.get! j ≠ w)
    (hpre : Untouched j gb.cart (before.flatten ++ pre))
    (hpost : Untouched j (step (run gb.cart (before.flatten ++ pre)) (.write a v))
      (post ++ after.flatten)) :
    (off_and_on m b n (run_on m (bs.take k) gb)).cart.ram.get! j = w ↔ before.length < k := by
  obtain ⟨c, p⟩ := run_on_cart m ops hm (bs.take k) gb hp
  have bat : (run_on m (bs.take k) gb).cart.battery = true := by rw [c, run_battery]; exact hb
  rw [off_and_on_ram m b n _ p bat, c, cycle_ops_take, hrun]
  -- the operations of the first `k` cycles are a prefix of all the operations
  generalize hL : before ++ (pre ++ Op.write a v :: post) :: after = L
  have split : (L.take k).flatten = L.flatten.take (L.take k).flatten.length := by
    have e : L.flatten = (L.take k).flatten ++ (L.drop k).flatten := by
      rw [← List.flatten_append, List.take_append_drop]
    rw [e, List.take_left]
  have all : L.flatten =
      (before.flatten ++ pre) ++ .write a v :: (post ++ after.flatten) := by
    subst hL
    simp
  have iff : (before.flatten ++ pre).length < (L.take k).flatten.length ↔ before.length < k := by
    subst hL
    by_cases hk : before.length < k
    · have e : k = before.length + (k - before.length - 1 + 1) := by omega
      refine ⟨fun _ => hk, fun _ => ?_⟩
      rw [e, List.take_length_add_append, List.take_succ_cons]
      simp
    · refine ⟨fun x => ?_, fun x => absurd x hk⟩
      rw [List.take_append_of_le_length (by omega)] at x
      have : (before.take k).flatten.length ≤ before.flatten.length := by
        have e : before.flatten = (before.take k).flatten ++ (before.drop k).flatten := by
          rw [← List.flatten_append, List.take_append_drop]
        rw [e, List.length_append]; omega
      simp only [List.length_append] at x
      omega
  rw [← iff]
  have k0 := write_survives_iff gb.cart (before.flatten ++ pre) (post ++ after.flatten) a v j w
    ((L.take k).flatten.length) hb ht hj h0 hpre hpost
  rw [Ratboy.Cart.cut_ram _ _ _ hb, ← all, ← split] at k0
  exact k0

/-! ## The bus meets `CartSteps` -/

/-- How many of the next `n` ticks from `phase` are crystal ticks. -/
def crystal (phase : UInt8) : Nat → Nat
  | 0 => 0
  | n + 1 => (if phase + 1 == 0 then 1 else 0) + crystal (phase + 1) n

theorem off_ticks_cart (n : Nat) (gb : Gb P A) :
    (off_ticks n gb).cart = run gb.cart (List.replicate (crystal gb.tick_phase n) .tick) := by
  induction n generalizing gb with
  | zero => rfl
  | succ n ih =>
    show (off_ticks n (off_tick gb)).cart = _
    rw [ih]
    have e : (off_tick gb).tick_phase = gb.tick_phase + 1 := rfl
    rw [e, crystal]
    by_cases z : gb.tick_phase + 1 == 0
    · have c : (off_tick gb).cart = gb.cart.tick := by simp [off_tick, z]
      rw [c, if_pos z, Nat.add_comm, List.replicate_succ, run_cons]
      rfl
    · have c : (off_tick gb).cart = gb.cart := by simp [off_tick, z]
      rw [c, if_neg z, Nat.zero_add]

/-- A cut-down M-cycle on this console: the CPU's access through `cpu_read` / `cpu_write`, its
clock, and the eight ticks of a normal-speed M-cycle. It shows that `CartSteps` is what the real
bus does; `clock::m_cycle` itself (DMA steps, HDMA, interrupts, double speed) is `lean-dma`'s. -/
def bus_access (gb : Gb P A) (out : Output) : Gb P A :=
  match Cpu.pins gb.cpu with
  | .read a => (cpu_read h gb a).1
  | .write a v => (cpu_write h gb a v out).1
  | .idle => gb

def bus_data (gb : Gb P A) : UInt8 :=
  match Cpu.pins gb.cpu with
  | .read a => (cpu_read h gb a).2
  | _ => 0xFF

def bus_output (gb : Gb P A) (out : Output) : Output :=
  match Cpu.pins gb.cpu with
  | .write a v => (cpu_write h gb a v out).2
  | _ => out

def bus_cycle (gb : Gb P A) (out : Output) : Gb P A × Output :=
  let g := bus_access h gb out
  (off_ticks 8 { g with
      cpu := Cpu.clock g.cpu (bus_data h gb) { pending := g.ie &&& g.iflag &&& 0x1F } },
    bus_output h gb out)

def bus_cycle_ops (gb : Gb P A) : List Op :=
  (match Cpu.pins gb.cpu with
    | .write a v => bus_ops h gb a v
    | _ => []) ++ List.replicate (crystal gb.tick_phase 8) .tick

theorem bus_cycle_cartSteps (hf : h.Frame) : CartSteps (bus_cycle h) (bus_cycle_ops h) := by
  intro gb o hp
  -- after the access: the cartridge has taken `first`, the latches are as before
  have finish : ∀ (g : Gb P A) (first : List Op), g.cart = run gb.cart first →
      g.powered = gb.powered → g.tick_phase = gb.tick_phase → ∀ (c : Cpu.Cpu),
      (off_ticks 8 { g with cpu := c }).cart =
          run gb.cart (first ++ List.replicate (crystal gb.tick_phase 8) .tick) ∧
        (off_ticks 8 { g with cpu := c }).powered = true := by
    intro g first e1 e2 e3 c
    constructor
    · rw [off_ticks_cart, run_append, ← e1, ← e3]
    · exact (off_ticks_off 8 _).powered.trans (e2.trans hp)
  unfold bus_cycle bus_access bus_cycle_ops
  cases Cpu.pins gb.cpu with
  | idle => exact finish gb [] rfl rfl rfl _
  | read a =>
    have w : Wrote gb (cpu_read h gb a).1 gb.cart := .of_fixed (cpu_read_fixed h hf gb a)
    exact finish _ [] w.cart w.powered w.phase _
  | write a v =>
    have w := cpu_write_wrote h hf gb a v o
    exact finish _ _ w.cart w.powered w.phase _

end Ratboy.Gb
