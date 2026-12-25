/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Mem
import RatboyModel.Cart.Save
/-! Facts about every board: the ROM is never written, and what losing power keeps. -/

namespace Ratboy.Cart

/-! ## The ROM never changes -/

theorem Cart.write_window_rom (c : Cart) (w : Window) (v : UInt8) :
    (c.write_window w v).rom = c.rom := by
  unfold Cart.write_window
  cases w <;> (try rfl) <;> cases c.mbc <;> rfl

/-- No bus write, to a mapper register or to RAM, changes the ROM. -/
theorem Cart.write_rom (c : Cart) (addr : UInt16) (v : UInt8) : (c.write addr v).rom = c.rom := by
  unfold Cart.write
  split
  · rfl
  · split
    · exact Cart.write_window_rom _ _ _
    · rfl

theorem Cart.tick_rom (c : Cart) : c.tick.rom = c.rom := by
  unfold Cart.tick
  cases c.mbc <;> (try rfl)
  dsimp only
  split <;> rfl

theorem Cart.advance_rom (c : Cart) (n : Nat) : (c.advance n).rom = c.rom := by
  unfold Cart.advance
  cases c.mbc <;> (try rfl)
  dsimp only
  split <;> rfl

theorem Cart.power_cycle_rom (c : Cart) : c.power_cycle.rom = c.rom := by
  unfold Cart.power_cycle
  dsimp only
  split <;> rfl

theorem Cart.load_sram_rom (c : Cart) (data : ByteArray) : (c.load_sram data).rom = c.rom := by
  unfold Cart.load_sram
  split <;> rfl

theorem Cart.load_rtc_r717_rom (c : Cart) (data : ByteArray) (now : UInt64) :
    (c.load_rtc_r717 data now).rom = c.rom := by
  unfold Cart.load_rtc_r717
  split
  · rfl
  · cases c.mbc <;> (try rfl)
    dsimp only
    split <;> rfl

theorem Cart.load_rtc_rom (c : Cart) (data : ByteArray) : (c.load_rtc data).rom = c.rom := by
  unfold Cart.load_rtc
  split
  · rfl
  · split
    · exact Cart.load_rtc_r717_rom _ _ _
    · cases c.mbc <;> (try rfl) <;> dsimp only <;> split <;> rfl

/-- A write to $0000-$7FFF never changes the RAM. -/
theorem Cart.register_write_keeps_ram (c : Cart) (addr : UInt16) (v : UInt8) (h : addr < 0x8000) :
    (c.write addr v).ram = c.ram := by
  simp [Cart.write, h, Cart.write_register]

theorem Cart.write_window_ram_size (c : Cart) (w : Window) (v : UInt8) :
    (c.write_window w v).ram.size = c.ram.size := by
  unfold Cart.write_window
  cases w <;> (try rfl) <;> (try exact Ratboy.Mem.size_set! _ _ _) <;> cases c.mbc <;> rfl

theorem Cart.write_ram_size (c : Cart) (addr : UInt16) (v : UInt8) :
    (c.write addr v).ram.size = c.ram.size := by
  unfold Cart.write
  split
  · rfl
  · split
    · exact Cart.write_window_ram_size _ _ _
    · rfl

/-! ## Losing power (a hard reset is this) -/

/-- Battery RAM is untouched, on every board. -/
theorem Cart.power_cycle_keeps_battery_ram (c : Cart) (h : c.battery = true) :
    c.power_cycle.ram = c.ram := by
  simp [Cart.power_cycle, h, Cart.reset_registers]

theorem Cart.power_cycle_mbc (c : Cart) : c.power_cycle.mbc = c.reset_registers.mbc := by
  unfold Cart.power_cycle
  dsimp only
  split <;> rfl

/-- The MBC3 clock survives, latched registers included; the latch sequence starts over. -/
theorem Cart.power_cycle_keeps_mbc3_clock (c : Cart) (m : Mbc3) (h : c.mbc = .Mbc3 m) :
    ∃ m', c.power_cycle.mbc = .Mbc3 m' ∧ m'.rtc = { m.rtc with armed := false } ∧ m'.has_rtc = m.has_rtc := by
  refine ⟨m.power_cycle, ?_, rfl, rfl⟩
  rw [Cart.power_cycle_mbc]
  simp [Cart.reset_registers, h]

/-- The HuC3 clock and its nibble memory survive. -/
theorem Cart.power_cycle_keeps_huc3_clock (c : Cart) (m : Huc3) (h : c.mbc = .Huc3 m) :
    ∃ m', c.power_cycle.mbc = .Huc3 m' ∧ m'.io = m.io ∧ m'.sub = m.sub := by
  refine ⟨m.power_cycle, ?_, rfl, rfl⟩
  rw [Cart.power_cycle_mbc]
  simp [Cart.reset_registers, h]

/-- Boards whose RAM does not answer writes right after power-up. -/
def Cart.Gated (c : Cart) : Prop :=
  match c.mbc with
  | .Plain _ | .Huc1 _ => False
  | _ => True

/-- On a gated board a RAM write before any register write after power-up is lost: a stray write
cannot reach the save. (A plain cartridge and HuC1 have no RAM enable.) -/
theorem Cart.write_after_power_cycle_keeps_ram (c : Cart) (addr : UInt16) (v : UInt8)
    (h : c.Gated) : (c.power_cycle.write addr v).ram = c.power_cycle.ram := by
  unfold Cart.write
  split
  · rfl
  · split
    · have hm := Cart.power_cycle_mbc c
      unfold Cart.Gated at h
      cases hc : c.mbc <;> simp only [hc] at h <;> simp only [Cart.reset_registers, hc] at hm
      case Mbc1 => simp [Cart.window, hm, Mbc1.window, Mbc1.power_cycle, Cart.write_window]
      case Mbc2 => simp [Cart.window, hm, Mbc2.window, Cart.write_window]
      case Mbc3 => simp [Cart.window, hm, Mbc3.window, Mbc3.power_cycle, Cart.write_window]
      case Mbc5 => simp [Cart.window, hm, Mbc5.window, Mbc5.new, Cart.write_window]
      case Mmm01 => simp [Cart.window, hm, Mmm01.window, Cart.write_window]
      case Huc3 m =>
        have e : ∀ len : Nat, m.power_cycle.window len addr =
            match ram_window len 0 addr with
            | .Ram i => .RamRo i
            | _ => .Open := fun _ => rfl
        have hw : ∀ len : Nat, (∃ i, m.power_cycle.window len addr = .RamRo i) ∨
            m.power_cycle.window len addr = .Open := by
          intro len
          rw [e]
          cases ram_window len 0 addr <;> simp
        rcases hw c.power_cycle.ram.size with ⟨i, hi⟩ | hi <;>
          simp [Cart.window, hm, hi, Cart.write_window]
    · rfl

/-- Losing power twice is losing it once. -/
theorem Cart.power_cycle_idem (c : Cart) : c.power_cycle.power_cycle = c.power_cycle := by
  cases hb : c.battery <;> cases hm : c.mbc <;>
    simp [Cart.power_cycle, Cart.reset_registers, hb, hm, Mbc1.power_cycle, Mbc3.power_cycle,
      Huc3.power_cycle, Mbc5.new, ram_shape, ByteArray.size]

/-- MBC5 with RAM disabled: no write of any kind changes RAM. -/
theorem Cart.write_disabled_keeps_ram (c : Cart) (m : Mbc5) (addr : UInt16) (v : UInt8)
    (hm : c.mbc = .Mbc5 m) (h : m.ram_enable = false) : (c.write addr v).ram = c.ram := by
  unfold Cart.write
  split
  · rfl
  · split
    · simp [Cart.window, hm, Mbc5.window, h, Cart.write_window]
    · rfl

/-! ## A RAM write survives the cut iff it was made before it

A run of the cartridge is a list of bus writes and clock ticks, one per write point. Cutting the
power after the first `k` of them is `cut`. -/

inductive Op where
  | write (addr : UInt16) (v : UInt8)
  | tick
  | advance (n : Nat)

def step (c : Cart) : Op → Cart
  | .write a v => c.write a v
  | .tick => c.tick
  | .advance n => c.advance n

def run (c : Cart) (ops : List Op) : Cart := ops.foldl step c

/-- Power is lost after `k` operations. -/
def cut (c : Cart) (ops : List Op) (k : Nat) : Cart := (run c (ops.take k)).power_cycle

/-- The RAM cell an operation writes, and the byte it stores there. -/
def target (c : Cart) : Op → Option (Nat × UInt8)
  | .write a v =>
    if a < 0x8000 then none
    else if 0xA000 ≤ a && a < 0xC000 then
      match c.window a with
      | .Ram i => some (i, v)
      | .Nibble i => some (i, v &&& 0x0F)
      | _ => none
    else none
  | _ => none

theorem step_ram (c : Cart) (op : Op) :
    (step c op).ram = match target c op with
      | some (i, w) => c.ram.set! i w
      | none => c.ram := by
  cases op with
  | tick =>
    simp only [step, target, Cart.tick]
    cases c.mbc <;> (try rfl)
    dsimp only
    split <;> rfl
  | advance n =>
    simp only [step, target, Cart.advance]
    cases c.mbc <;> (try rfl)
    dsimp only
    split <;> rfl
  | write a v =>
    simp only [step, target, Cart.write]
    split
    · rfl
    · split
      · unfold Cart.write_window
        cases c.window a <;> (try rfl) <;> cases c.mbc <;> rfl
      · rfl

theorem step_ram_size (c : Cart) (op : Op) : (step c op).ram.size = c.ram.size := by
  rw [step_ram]
  split
  · exact Ratboy.Mem.size_set! _ _ _
  · rfl

theorem step_battery (c : Cart) (op : Op) : (step c op).battery = c.battery := by
  cases op with
  | tick =>
    simp only [step, Cart.tick]
    cases c.mbc <;> (try rfl)
    dsimp only
    split <;> rfl
  | advance n =>
    simp only [step, Cart.advance]
    cases c.mbc <;> (try rfl)
    dsimp only
    split <;> rfl
  | write a v =>
    simp only [step, Cart.write]
    split
    · rfl
    · split
      · unfold Cart.write_window
        cases c.window a <;> (try rfl) <;> cases c.mbc <;> rfl
      · rfl

theorem run_cons (c : Cart) (op : Op) (ops : List Op) : run c (op :: ops) = run (step c op) ops :=
  rfl

theorem run_append (c : Cart) (a b : List Op) : run c (a ++ b) = run (run c a) b := by
  simp [run, List.foldl_append]

theorem run_battery (c : Cart) (ops : List Op) : (run c ops).battery = c.battery := by
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih => rw [run_cons, ih, step_battery]

theorem run_ram_size (c : Cart) (ops : List Op) : (run c ops).ram.size = c.ram.size := by
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih => rw [run_cons, ih, step_ram_size]

/-- Nothing after the cut can matter. -/
theorem cut_ignores_later (c : Cart) (ops : List Op) (k : Nat) :
    cut c ops k = cut c (ops.take k) k := by
  simp [cut, List.take_take]

/-- After the cut the battery RAM is what the first `k` operations left. -/
theorem cut_ram (c : Cart) (ops : List Op) (k : Nat) (h : c.battery = true) :
    (cut c ops k).ram = (run c (ops.take k)).ram :=
  Cart.power_cycle_keeps_battery_ram _ (by rw [run_battery]; exact h)

/-- No operation of `ops`, run from `c`, writes cell `j`. -/
def Untouched (j : Nat) : Cart → List Op → Prop
  | _, [] => True
  | c, op :: ops => (∀ w, target c op ≠ some (j, w)) ∧ Untouched j (step c op) ops

theorem untouched_take (j : Nat) (c : Cart) (ops : List Op) (n : Nat) (h : Untouched j c ops) :
    Untouched j c (ops.take n) := by
  induction ops generalizing c n with
  | nil => simp [Untouched]
  | cons op ops ih =>
    cases n with
    | zero => simp [Untouched]
    | succ n => exact ⟨h.1, ih _ _ h.2⟩

theorem run_untouched (j : Nat) (c : Cart) (ops : List Op) (h : Untouched j c ops) :
    (run c ops).ram.get! j = c.ram.get! j := by
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih =>
    rw [run_cons, ih _ h.2, step_ram]
    split
    · rename_i i w ht
      have : i ≠ j := fun e => h.1 w (by rw [ht, e])
      exact Ratboy.Mem.get!_set!_ne _ _ _ _ this
    · rfl

/-- A write that lands in cell `j` (and is the only one that does, of a value the cell did not
hold) is in the battery RAM after the cut exactly when its write point precedes the cut. -/
theorem write_survives_iff (c : Cart) (pre post : List Op) (a : UInt16) (v : UInt8)
    (j : Nat) (w : UInt8) (k : Nat)
    (hb : c.battery = true)
    (ht : target (run c pre) (.write a v) = some (j, w))
    (hj : j < c.ram.size) (h0 : c.ram.get! j ≠ w)
    (hpre : Untouched j c pre)
    (hpost : Untouched j (step (run c pre) (.write a v)) post) :
    (cut c (pre ++ .write a v :: post) k).ram.get! j = w ↔ pre.length < k := by
  rw [cut_ram _ _ _ hb]
  by_cases hk : pre.length < k
  · have e : (pre ++ .write a v :: post).take k
        = pre ++ .write a v :: post.take (k - pre.length - 1) := by
      rw [List.take_append, List.take_of_length_le (Nat.le_of_lt hk)]
      have : k - pre.length = (k - pre.length - 1) + 1 := by omega
      rw [this, List.take_succ_cons]
      simp
    rw [e, run_append, run_cons, run_untouched _ _ _ (untouched_take _ _ _ _ hpost), step_ram, ht]
    simp only [hk, iff_true]
    exact Ratboy.Mem.get!_set!_eq _ _ _ (by rw [run_ram_size]; exact hj)
  · have e : (pre ++ .write a v :: post).take k = pre.take k := by
      rw [List.take_append]
      have : k - pre.length = 0 := by omega
      simp [this]
    rw [e, run_untouched _ _ _ (untouched_take _ _ _ _ hpre)]
    simp [h0, hk]

end Ratboy.Cart
