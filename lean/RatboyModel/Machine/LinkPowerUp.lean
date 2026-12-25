/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Spec.GbPower
import RatboyModel.Machine.LinkRun
import RatboyModel.Machine.LinkBoot
/-! `power.rt` `fresh` and `power_up` are the specification (`crates/gb/specs/GbPower.antt`), on
the boot state's `apply_io` and `post_boot` (`LinkBoot`); with them the whole of `Gb::cycle`
(`cycle_link_power`) and a movie (`run_link`) are the specification, with no hypothesis but the
serial port's bound. -/

namespace Ratboy.Machine.Link

open Ratboy.Gb RatboyModel.Spec

variable {P A : Type} [MachinePpu P] [MachineApu A]

theorem bytes_zeros (n : Nat) : Cart.bytes (zeros n) = GbPower.zeros n := by
  have r : ∀ k, (List.replicate k (0 : UInt8)).map UInt8.toNat = GbPower.zeros k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show 0 :: (List.replicate k (0 : UInt8)).map UInt8.toNat = 0 :: GbPower.zeros k
      rw [ih]
  unfold Cart.bytes Gb.zeros
  simp only [Array.toList_replicate]
  exact r n

/-- A counted copy loop is `put_from`, whatever gives the bytes. -/
theorem bytes_fill (dst : ByteArray) (f : Nat → UInt8) (g : Nat → Nat) :
    ∀ n, (∀ i, i < n → (f i).toNat = g i) →
      Cart.bytes ((List.range n).foldl (fun d i => d.set! i (f i)) dst) =
        GbBoot.put_from (Cart.bytes dst) 0 g n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [Cart.bytes_set, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]
    show _ = List.set (GbBoot.put_from (Cart.bytes dst) 0 g n) (0 + n) (g n)
    rw [Nat.zero_add]

private theorem least_eq (a b : Nat) : GbPower.least a b = if a < b then a else b := by
  show (match Nat.blt a b with | true => a | false => b) = _
  cases h : Nat.blt a b
  · have : ¬ a < b := fun k => by
      have := Nat.blt_eq.mpr k
      rw [h] at this; exact Bool.false_ne_true this
    rw [if_neg this]
  · rw [if_pos (Nat.blt_eq.mp h)]

private theorem byte_of (b : ByteArray) (i : Nat) :
    CartHuc3.byte_at (Cart.bytes b) i = (b.get! i).toNat := Cart.byte_at_bytes b i

theorem bytes_copy_into (dst src : ByteArray) :
    Cart.bytes (copy_into dst src) = GbPower.copy_into (Cart.bytes dst) (Cart.bytes src) := by
  unfold copy_into
  dsimp only
  rw [bytes_fill dst (fun i => src.get! i) (fun i => CartHuc3.byte_at (Cart.bytes src) i) _
    (fun i _ => (byte_of src i).symm)]
  show _ = GbBoot.put_from (Cart.bytes dst) 0 (fun i => CartHuc3.byte_at (Cart.bytes src) i)
    (GbPower.least (Cart.bytes dst).length (Cart.bytes src).length)
  rw [least_eq, Cart.bytes_length, Cart.bytes_length]

theorem extract_data (b : ByteArray) : (b.extract 160 256).data = b.data.extract 160 256 := by
  unfold ByteArray.extract ByteArray.copySlice
  simp [ByteArray.empty, ByteArray.emptyWithCapacity]

theorem extract_size (b : ByteArray) : (b.extract 160 256).size = min 256 b.size - 160 := by
  show (b.extract 160 256).data.size = min 256 b.data.size - 160
  rw [extract_data, Array.size_extract]

/-- `Array.extract` as `drop` and `take`; the library's lemmas use `Classical.choice`. -/
theorem loop_list {α} (a : Array α) (n i : Nat) (acc : Array α) (h : i + n ≤ a.size) :
    (Array.extract.loop a n i acc).toList = acc.toList ++ (a.toList.drop i).take n := by
  induction n generalizing i acc with
  | zero => simp [Array.extract.loop]
  | succ n ih =>
    have hi : i < a.size := by omega
    have hl : i < a.toList.length := by rw [Array.length_toList]; exact hi
    rw [Array.extract.loop, dif_pos hi, ih (i+1) _ (by omega), Array.toList_push,
      List.drop_eq_getElem_cons hl, List.take_succ_cons, List.append_assoc]
    rfl
theorem extract_list (d : Array UInt8) (h : 160 < d.size) :
    (d.extract 160 256).toList = (d.toList.drop 160).take (min 256 d.size - 160) := by
  have e : d.extract 160 256 =
      Array.extract.loop d (min 256 d.size - 160) 160 (Array.emptyWithCapacity (min 256 d.size - 160)) := by
    simp only [Array.extract]
    rfl
  have k : 160 + (min 256 d.size - 160) ≤ d.size := by omega
  rw [e, loop_list d _ 160 _ k]
  simp only [Array.emptyWithCapacity, List.nil_append]
theorem extract_get (b : ByteArray) (i : Nat) (h : i < (b.extract 160 256).size) :
    (b.extract 160 256).get! i = b.get! (160 + i) := by
  have hs : i < min 256 b.data.size - 160 := by
    rw [extract_size] at h; exact h
  have h0 : 160 < b.data.size := by omega
  have g : ∀ c : ByteArray, c.get! i = c.data[i]! := fun c => by cases c; rfl
  have g2 : b.get! (160 + i) = b.data[160 + i]! := by cases b; rfl
  rw [g, g2, extract_data, getElem!_def, getElem!_def, ← Array.getElem?_toList,
    ← Array.getElem?_toList, extract_list _ h0, List.getElem?_take_of_lt hs, List.getElem?_drop]

theorem bytes_unusable (fe00 : ByteArray) :
    Cart.bytes (copy_into (zeros 96) (fe00.extract 160 256)) =
      GbPower.unusable_init (Cart.bytes fe00) := by
  have z : (zeros 96).size = 96 := by
    simp [Gb.zeros, ByteArray.size]
  have e := extract_size fe00
  have n : (if (zeros 96).size < (fe00.extract 160 256).size then (zeros 96).size
        else (fe00.extract 160 256).size) =
      GbPower.least 96 (GbPower.least (Cart.bytes fe00).length 256 - 160) := by
    rw [least_eq, least_eq, Cart.bytes_length, z, e]
    have m : (if fe00.size < 256 then fe00.size else 256) = min 256 fe00.size := by
      split <;> omega
    rw [m]
  unfold copy_into
  dsimp only
  rw [bytes_fill (zeros 96) (fun i => (fe00.extract 160 256).get! i)
      (fun i => CartHuc3.byte_at (Cart.bytes fe00) (160 + i)), bytes_zeros, n]
  · rfl
  intro i hi
  have : i < (fe00.extract 160 256).size := by
    revert hi
    split
    · intro hi; omega
    · exact id
  rw [extract_get fe00 i this, byte_of]

/-- The model's `fresh`, before `apply_io`. -/
def fresh0 (g : Gb P A) (p : P) (a : A) : Gb P A :=
  { config := g.config, init := g.init, boot := g.boot
    counters := { g.counters with resets := g.counters.resets + 1 }
    cpu := { Cpu.power_on with gambatte_halt := true }
    ppu := p
    apu := a
    cart := g.cart.power_cycle
    wram := copy_into (zeros (if g.config.is_cgb then 0x8000 else 0x2000)) g.init.wram
    hram := zeros 127
    fea0 := copy_into (zeros 96) (g.init.fe00.extract 160 256)
    timer := Timer.Timer.power_on g.config.counter
    joypad := Joypad.power_on
    serial := Serial.idle
    boot_mapped := decide (g.boot.size > 0)
    cgb_mode := g.config.is_cgb }

theorem fresh_link (g : Gb P A) (p : P) (a : A) :
    absG (fresh0 g p a) = GbPower.fresh (absG g) p a := by
  have rs : (g.counters.resets + 1).toNat = GbConsole.resets_after g.counters.resets.toNat := by
    rw [UInt64.toNat_add]; rfl
  have w : Cart.bytes (copy_into (zeros (if g.config.is_cgb then 0x8000 else 0x2000)) g.init.wram) =
      GbPower.copy_into (GbPower.zeros (GbPower.wram_size (absG g).config.cgb)) (absG g).init.wram := by
    rw [bytes_copy_into, bytes_zeros]
    have s : (if g.config.is_cgb then 0x8000 else 0x2000) = GbPower.wram_size (absG g).config.cgb := by
      show _ = GbPower.wram_size (g.config.model == .Cgb)
      unfold PowerOn.is_cgb
      cases (g.config.model == .Cgb) <;> rfl
    rw [s]; rfl
  have h : Cart.bytes (zeros 127) = GbPower.zeros 127 := bytes_zeros 127
  have f := bytes_unusable g.init.fe00
  have c : Cart.absCart g.cart.power_cycle = CartBoard.power_cycle (absG g).cart :=
    Cart.power_cycle_abs g.cart
  have bm : decide (g.boot.size > 0) = !Nat.beq (List.length (absG g).boot) 0 := by
    have l : List.length (absG g).boot = g.boot.size := Cart.bytes_length _
    rw [l]
    cases n : g.boot.size
    · rfl
    · exact decide_eq_true (Nat.succ_pos _)
  unfold fresh0 absG GbPower.fresh
  dsimp only [absConfig, absCounters, absInit]
  rw [rs, w, h, f, c, bm]
  rfl

theorem fresh_eq (g : Gb P A) :
    (fresh g.cart.power_cycle g.boot g.init g.config
        { g.counters with resets := g.counters.resets + 1 } : Gb P A) =
      (let k := apply_io (fresh0 g (fresh_ppu g.config.is_cgb g.init)
          (ApuPort.power_on g.config (g.init.io.extract 0x30 0x40))) g.init
       if !(decide (g.boot.size > 0)) then post_boot k else k) := rfl

/-! Facts about the specifications' records, for any state: the proof below must not evaluate the
memory lists. -/

private theorem apply_io_chips (s : GbMachine.GbCore P A) (io : List Nat) (x z : P) (y : A) :
    GbBoot.apply_io { s with ppu := x, apu := y } io x =
      { GbBoot.apply_io s io z with ppu := x, apu := y } := by
  have k : ∀ h : List Nat, GbBoot.apply_io_regs { s with ppu := x, apu := y } io x h =
      { GbBoot.apply_io_regs s io z h with ppu := x, apu := y } := fun h => rfl
  simp only [GbBoot.apply_io]
  exact k _

private theorem fresh_chips (s : GbMachine.GbCore P A) (p q : P) (a b : A) :
    GbPower.fresh s p a = { GbPower.fresh s q b with ppu := p, apu := a } := by
  simp only [GbPower.fresh]

private theorem post_boot_chips (s : GbMachine.GbCore P A) (x : P) (y : A) (p : P) (a : A) :
    GbBoot.post_boot { s with ppu := x, apu := y } p a = GbBoot.post_boot s p a := rfl

private theorem post_boot_out (s : GbMachine.GbCore P A) (p r : P) (a : A) :
    GbBoot.post_boot s p a = { GbBoot.post_boot s r a with ppu := p } := rfl

private theorem post_boot_apu (s : GbMachine.GbCore P A) (p : P) (a : A) :
    (GbBoot.post_boot s p a).apu = a := rfl

private theorem kept (s : GbMachine.GbCore P A) (q : P) (a : A) (t : Nat) (b : Bool)
    (h : s.apu = a) :
    ({ s with tick_phase := t, blank_lcd := b, ppu := q } : GbMachine.GbCore P A) =
      { ({ s with ppu := q } : GbMachine.GbCore P A) with
        tick_phase := t, blank_lcd := b, ppu := q, apu := a } := by
  subst h; rfl

private theorem kept' (s : GbMachine.GbCore P A) (q : P) (a : A) (t : Nat) (b : Bool)
    (h : s.apu = a) :
    ({ s with tick_phase := t, blank_lcd := b, ppu := q } : GbMachine.GbCore P A) =
      { ({ s with ppu := q } : GbMachine.GbCore P A) with
        tick_phase := t, blank_lcd := b, ppu := q, apu := a } := kept s q a t b h

/-- **`power_up` is the specification**, given `apply_io` and `post_boot`. -/
theorem power_up_link_of
    (hio : ∀ (g : Gb P A) (init : InitData),
      absG (apply_io g init) =
        GbBoot.apply_io (absG g) (Cart.bytes init.io) (absG (apply_io g init)).ppu)
    (hpb : ∀ g : Gb P A,
      absG (post_boot g) = GbBoot.post_boot (absG g) (post_boot g).ppu (post_boot g).apu)
    (g : Gb P A) :
    absG (power_up g) = GbPower.power_up (absG g) (power_up g).ppu (power_up g).apu := by
  have u : power_up g =
      (let next : Gb P A := fresh g.cart.power_cycle g.boot g.init g.config
          { g.counters with resets := g.counters.resets + 1 }
       { next with tick_phase := g.tick_phase, blank_lcd := g.blank_lcd,
                   ppu := PpuPort.carry_output next.ppu g.ppu }) := rfl
  rw [u, fresh_eq]
  have bz : Nat.beq (List.length (absG g).boot) 0 = !(decide (g.boot.size > 0)) := by
    have l : List.length (absG g).boot = g.boot.size := Cart.bytes_length _
    rw [l]
    cases g.boot.size with
    | zero => rfl
    | succ m =>
      have t : decide (m + 1 > 0) = true := decide_eq_true (Nat.succ_pos _)
      rw [t]; rfl
  have e : ∀ (p : P) (a : A), GbPower.power_up (absG g) p a =
      { GbPower.booted_up (absG g) p a with
        tick_phase := g.tick_phase.toNat, blank_lcd := g.blank_lcd, ppu := p, apu := a } :=
    fun _ _ => rfl
  have b : ∀ (p : P) (a : A), GbPower.booted_up (absG g) p a =
      (match Nat.beq (List.length (absG g).boot) 0 with
        | true => GbBoot.post_boot (GbPower.started (absG g) p a) p a
        | false => GbPower.started (absG g) p a) := fun _ _ => rfl
  have st : ∀ (p : P) (a : A), GbPower.started (absG g) p a =
      GbBoot.apply_io (GbPower.fresh (absG g) p a) (Cart.bytes g.init.io) p := fun _ _ => rfl
  have out : ∀ (n : Gb P A) (q : P),
      absG { n with tick_phase := g.tick_phase, blank_lcd := g.blank_lcd, ppu := q }
      = { absG n with tick_phase := g.tick_phase.toNat, blank_lcd := g.blank_lcd, ppu := q } :=
    fun _ _ => rfl
  let fp : P := fresh_ppu g.config.is_cgb g.init
  let fa : A := ApuPort.power_on g.config (g.init.io.extract 0x30 0x40)
  have io0 := hio (fresh0 g fp fa) g.init
  rw [fresh_link] at io0
  have ak0 : (apply_io (fresh0 g fp fa) g.init).apu = fa := by
    unfold apply_io apply_io_ppu
    rfl
  change absG (let k := apply_io (fresh0 g fp fa) g.init
      let n := if !(decide (g.boot.size > 0)) then post_boot k else k
      { n with tick_phase := g.tick_phase, blank_lcd := g.blank_lcd,
               ppu := PpuPort.carry_output n.ppu g.ppu }) = _
  change _ = GbPower.power_up (absG g)
      (let k := apply_io (fresh0 g fp fa) g.init
       let n := if !(decide (g.boot.size > 0)) then post_boot k else k
       PpuPort.carry_output n.ppu g.ppu)
      (let k := apply_io (fresh0 g fp fa) g.init
       let n := if !(decide (g.boot.size > 0)) then post_boot k else k
       n.apu)
  generalize apply_io (fresh0 g fp fa) g.init = k at io0 ak0 ⊢
  dsimp only
  generalize PpuPort.carry_output (if !(decide (g.boot.size > 0)) then post_boot k else k).ppu g.ppu = q
  rw [out, e, b, bz]
  have ioa : (absG k).apu = fa := ak0
  have io : absG k = GbBoot.apply_io (GbPower.fresh (absG g) fp fa) (Cart.bytes g.init.io) k.ppu := io0
  cases h : !(decide (g.boot.size > 0))
  · simp only [Bool.false_eq_true, if_false]
    have r : GbPower.started (absG g) q k.apu = { absG k with ppu := q } := by
      rw [st, fresh_chips (absG g) q fp k.apu fa, ak0, apply_io_chips _ _ q k.ppu, ← io, ← ioa]
    rw [r]
    exact kept _ _ _ _ _ rfl
  · simp only [if_true]
    have x := hpb k
    have y : GbBoot.post_boot (GbPower.started (absG g) q (post_boot k).apu) q (post_boot k).apu =
        { absG (post_boot k) with ppu := q } := by
      rw [st, fresh_chips (absG g) q fp (post_boot k).apu fa, apply_io_chips _ _ q k.ppu, ← io,
        post_boot_chips, x]
      exact post_boot_out _ _ _ _
    rw [y]
    exact kept _ _ _ _ _ rfl

/-! ## The whole cycle and a movie, powering up included -/

/-- What powering up means for the specification: the model's chips as `power_up` leaves them from
`h`, the rest as `GbPower.power_up` says. -/
def upFrom (h : Gb P A) (s : GbMachine.GbCore P A) : GbMachine.GbCore P A :=
  GbPower.power_up s (power_up h).ppu (power_up h).apu

/-- The state `Gb::cycle` powers up from: the buttons already set. -/
def pressed (g : Gb P A) (i : Input) : Gb P A :=
  { g with joypad := { g.joypad with buttons := i.buttons } }

/-- **`Gb::cycle` is the specification**, power-up included, given `apply_io` and `post_boot`. -/
theorem cycle_link_power_of
    (hio : ∀ (g : Gb P A) (init : InitData),
      absG (apply_io g init) =
        GbBoot.apply_io (absG g) (Cart.bytes init.io) (absG (apply_io g init)).ppu)
    (hpb : ∀ g : Gb P A,
      absG (post_boot g) = GbBoot.post_boot (absG g) (post_boot g).ppu (post_boot g).apu)
    (g : Gb P A) (i : Input) (inv : SerialBound g.serial) :
    absG (Machine.cycle g i).1 =
        GbCycle.cycle (portOf P) (coreOf P) (apuOf A) (upFrom (pressed g i)) (absG g)
          i.buttons.toNat i.power ∧
      (Machine.cycle g i).2.serial.map UInt8.toNat =
        (GbCycle.cycle_sent (portOf P) (coreOf P) (upFrom (pressed g i)) (absG g)
          i.buttons.toNat i.power).toList :=
  cycle_link g i inv _ (power_up_link_of hio hpb (pressed g i)).symm

/-- **A movie**: `Machine.run` beside the specification's cycle, input after input. -/
theorem run_link_of
    (hio : ∀ (g : Gb P A) (init : InitData),
      absG (apply_io g init) =
        GbBoot.apply_io (absG g) (Cart.bytes init.io) (absG (apply_io g init)).ppu)
    (hpb : ∀ g : Gb P A,
      absG (post_boot g) = GbBoot.post_boot (absG g) (post_boot g).ppu (post_boot g).apu)
    (inputs : List Input) (g : Gb P A) (b : SerialBound g.serial) :
    absG (Machine.run g inputs) =
      (inputs.foldl (fun (m : Gb P A × GbMachine.GbCore P A) i =>
        ((Machine.cycle m.1 i).1,
          GbCycle.cycle (portOf P) (coreOf P) (apuOf A) (upFrom (pressed m.1 i)) m.2
            i.buttons.toNat i.power)) (g, absG g)).2 := by
  induction inputs generalizing g with
  | nil => rfl
  | cons i is ih =>
    show absG (Machine.run (Machine.cycle g i).1 is) = _
    rw [ih _ (cycle_bounded g i b), List.foldl_cons]
    dsimp only
    rw [(cycle_link_power_of hio hpb g i b).1]

/-- **`power_up` is the specification.** -/
theorem power_up_link (g : Gb P A) :
    absG (power_up g) = GbPower.power_up (absG g) (power_up g).ppu (power_up g).apu :=
  power_up_link_of apply_io_link post_boot_link g

/-- **`Gb::cycle` is the specification**, for every PPU and APU. -/
theorem cycle_link_power (g : Gb P A) (i : Input) (inv : SerialBound g.serial) :
    absG (Machine.cycle g i).1 =
        GbCycle.cycle (portOf P) (coreOf P) (apuOf A) (upFrom (pressed g i)) (absG g)
          i.buttons.toNat i.power ∧
      (Machine.cycle g i).2.serial.map UInt8.toNat =
        (GbCycle.cycle_sent (portOf P) (coreOf P) (upFrom (pressed g i)) (absG g)
          i.buttons.toNat i.power).toList :=
  cycle_link_power_of apply_io_link post_boot_link g i inv

/-- **A movie is the specification's cycle, input after input.** -/
theorem run_link (inputs : List Input) (g : Gb P A) (b : SerialBound g.serial) :
    absG (Machine.run g inputs) =
      (inputs.foldl (fun (m : Gb P A × GbMachine.GbCore P A) i =>
        ((Machine.cycle m.1 i).1,
          GbCycle.cycle (portOf P) (coreOf P) (apuOf A) (upFrom (pressed m.1 i)) m.2
            i.buttons.toNat i.power)) (g, absG g)).2 :=
  run_link_of apply_io_link post_boot_link inputs g b

/-- The serial port's bound holds at power-on. -/
theorem power_on_bounded (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    SerialBound (Gb.power_on cart boot init config : Gb P A).serial := by
  have a : ∀ (h : Gb P A) (i : InitData), (apply_io h i).serial.active = h.serial.active :=
    fun h i => by unfold apply_io apply_io_ppu; dsimp only
  have k : (Gb.power_on cart boot init config : Gb P A).serial.active = false := by
    unfold Gb.power_on fresh
    dsimp only
    split
    · rw [post_boot_serial, a]; rfl
    · rw [a]; rfl
  intro h
  rw [k] at h
  exact absurd h Bool.false_ne_true

#print axioms power_on_bounded
#print axioms cycle_link_power
#print axioms run_link

end Ratboy.Machine.Link
