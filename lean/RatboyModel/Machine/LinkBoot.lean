/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.LinkLemmas
import RatboyModel.Spec.GbBoot
import RatboyModel.Machine.LinkAbs
/-! The model's `apply_io`, `post_boot` and `boot_choice` are the specification
(`crates/gb/specs/GbBoot.antt`) through `absG`, for every PPU and APU. The display and sound units
are inputs of the specification: the states the model's own operations leave. -/

namespace Ratboy.Machine.Link

open Ratboy.Gb RatboyModel.Spec

variable {P A : Type}

theorem header_byte_link (c : Cart.Cart) (a : UInt16) :
    CartBoard.header_byte (Cart.absCart c) a.toNat = (Cart_header_byte c a).toNat := by
  show CartHuc3.byte_at (Cart.bytes c.rom) (a.toNat % (Cart.bytes c.rom).length) = _
  rw [Cart.bytes_length, Cart.byte_at_bytes]
  rfl

theorem jump_to_link (c : Cpu.Cpu) (pc : UInt16) :
    Step.jump_to (Cpu.abs c) pc.toNat = Cpu.abs (Cpu.jump_to c pc) := rfl

theorem with_regs_link (r : Cpu.Cpu) :
    Step.with_regs r.a.toNat r.f.toNat r.b.toNat r.c.toNat r.d.toNat r.e.toNat r.h.toNat r.l.toNat
        r.sp.toNat r.pc.toNat r.ime = Cpu.abs (cpu_with_regs r) := by
  have f : Nat.land r.f.toNat 240 = (r.f &&& 0xF0).toNat := by rw [UInt8.toNat_and]; rfl
  unfold Step.with_regs cpu_with_regs
  dsimp only
  rw [f]
  rfl

/-! ## The header's path (init.rt) -/

theorem beqw (x y : UInt16) : Nat.beq x.toNat y.toNat = (x == y) := by
  rw [Bool.eq_iff_iff, Nat.beq_eq, beq_iff_eq, UInt16.toNat_inj]

theorem licensee_link (old new0 new1 : UInt8) :
    GbBoot.licensee_t old.toNat new0.toNat new1.toNat = (licensee_t old new0 new1).toNat := by
  have a : Nat.beq old.toNat 1 = (old == 1) := Ratboy.nbeq8 old 1
  have b : Nat.beq old.toNat 51 = (old == 0x33) := Ratboy.nbeq8 old 0x33
  have c : Nat.beq new0.toNat 48 = (new0 == 0x30) := Ratboy.nbeq8 new0 0x30
  have d : Nat.beq new1.toNat 49 = (new1 == 0x31) := Ratboy.nbeq8 new1 0x31
  unfold GbBoot.licensee_t licensee_t
  dsimp only
  rw [a, b, c, d]
  by_cases h1 : (old == 1) = true <;> by_cases h2 : (old == 0x33) = true <;>
    by_cases h3 : (new0 == 0x30) = true <;> by_cases h4 : (new1 == 0x31) = true <;>
    simp [h1, h2, h3, h4, bne]

theorem at8 (a : Array UInt8) (i : Nat) :
    CartHuc3.byte_at (a.toList.map UInt8.toNat) i = a[i]!.toNat := by
  rw [Cart.byte_at_eq, List.getElem?_map, Array.getElem?_toList, getElem!_def]
  cases a[i]? <;> rfl

theorem at16 (a : Array UInt16) (i : Nat) :
    CartHuc3.byte_at (a.toList.map UInt16.toNat) i = a[i]!.toNat := by
  rw [Cart.byte_at_eq, List.getElem?_map, Array.getElem?_toList, getElem!_def]
  cases a[i]? <;> rfl

theorem at32 (a : Array UInt32) (i : Nat) :
    CartHuc3.byte_at (a.toList.map UInt32.toNat) i = a[i]!.toNat := by
  rw [Cart.byte_at_eq, List.getElem?_map, Array.getElem?_toList, getElem!_def]
  cases a[i]? <;> rfl

set_option maxRecDepth 20000 in
theorem row_sum_table : GbBoot.row_sum = ROW_SUM.toList.map UInt8.toNat := by rfl
set_option maxRecDepth 20000 in
theorem row_letter_table : GbBoot.row_letter = ROW_LETTER.toList.map UInt16.toNat := by rfl
set_option maxRecDepth 20000 in
theorem row_palettes_table : GbBoot.row_palettes = ROW_PALETTES.toList.map UInt8.toNat := by rfl
set_option maxRecDepth 20000 in
theorem row_extra_table : GbBoot.row_extra = ROW_EXTRA.toList.map UInt32.toNat := by rfl
set_option maxRecDepth 20000 in
theorem row_lcd_table : GbBoot.row_lcd = ROW_LCD.toList.map UInt32.toNat := by rfl
set_option maxRecDepth 100000 in
theorem palettes_table : GbBoot.palettes = PALETTES.toList.map UInt16.toNat := by rfl

theorem row_scan_link (sum letter : UInt8) (n : Nat) : ∀ (i any : Nat),
    GbBoot.row_scan n i any sum.toNat letter.toNat = title_row_go sum letter n i any := by
  induction n with
  | zero => intro i any; rfl
  | succ n ih =>
    intro i any
    have s : Nat.beq (CartHuc3.byte_at GbBoot.row_sum i) sum.toNat = (ROW_SUM[i]! == sum) := by
      rw [row_sum_table, at8, Ratboy.nbeq8]
    have l : Nat.beq (CartHuc3.byte_at GbBoot.row_letter i) letter.toNat
        = (ROW_LETTER[i]! == letter.toUInt16) := by
      rw [row_letter_table, at16, ← UInt8.toNat_toUInt16 letter, beqw]
    have e : Nat.beq (CartHuc3.byte_at GbBoot.row_letter i) 256
        = (ROW_LETTER[i]! == ANY_LETTER) := by
      rw [row_letter_table, at16, show (256 : Nat) = ANY_LETTER.toNat from rfl, beqw]
    simp only [GbBoot.row_scan, title_row_go, s, l, e, ih]
    cases h1 : ROW_SUM[i]! == sum <;> cases h2 : ROW_LETTER[i]! == letter.toUInt16 <;>
      cases h3 : ROW_LETTER[i]! == ANY_LETTER <;> simp_all

theorem title_row_link (sum letter : UInt8) :
    GbBoot.title_row sum.toNat letter.toNat = title_row sum letter := by
  have n : ROW_SUM.size = 108 := by rfl
  unfold GbBoot.title_row title_row
  dsimp only
  rw [row_scan_link, n]

theorem palette_link (set part : Nat) :
    GbBoot.palette set part = (palette set part).map UInt16.toNat := by
  unfold GbBoot.palette GbBoot.four_from palette
  dsimp only
  rw [palettes_table]
  simp only [at16]
  rfl

def absChoice (c : BootChoice) : GbBoot.GbBootChoice :=
  { extra_t := c.extra_t.toNat, chime_t := c.chime_t.toNat, lcd_dots := c.lcd_dots.toNat,
    title_b := c.title_b.toNat, bg := c.bg.map UInt16.toNat, obj0 := c.obj0.map UInt16.toNat,
    obj1 := c.obj1.map UInt16.toNat }

theorem boot_choice_link (sum letter old new0 new1 : UInt8) (cgb dmg_cart : Bool) :
    GbBoot.boot_choice sum.toNat letter.toNat old.toNat new0.toNat new1.toNat cgb dmg_cart
      = absChoice (boot_choice sum letter old new0 new1 cgb dmg_cart) := by
  have nin : GbBoot.nintendo old.toNat new0.toNat new1.toNat
      = (old == 0x01 || (old == 0x33 && new0 == 0x30 && new1 == 0x31)) := by
    have a : Nat.beq old.toNat 1 = (old == 1) := Ratboy.nbeq8 old 1
    have b : Nat.beq old.toNat 51 = (old == 0x33) := Ratboy.nbeq8 old 0x33
    have c : Nat.beq new0.toNat 48 = (new0 == 0x30) := Ratboy.nbeq8 new0 0x30
    have d : Nat.beq new1.toNat 49 = (new1 == 0x31) := Ratboy.nbeq8 new1 0x31
    unfold GbBoot.nintendo
    dsimp only
    rw [a, b, c, d]
  have n : ROW_SUM.size = 108 := by rfl
  have z : ∀ row, row ≥ 108 → ∀ c, GbBoot.of_row c row = 0 := by
    intro row h c
    have : Nat.blt row 108 = false := by
      rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; omega
    simp only [GbBoot.of_row, this]
  have v : ∀ row, row < 108 → ∀ c, GbBoot.of_row c row = CartHuc3.byte_at c row := by
    intro row h c
    have : Nat.blt row 108 = true := by rw [Nat.blt_eq]; exact h
    simp only [GbBoot.of_row, this]
  unfold GbBoot.boot_choice boot_choice
  dsimp only
  rw [nin]
  generalize (old == 0x01 || (old == 0x33 && new0 == 0x30 && new1 == 0x31)) = k
  have lic := licensee_link old new0 new1
  unfold GbBoot.choice_of
  dsimp only
  cases hu : (dmg_cart && k)
  · dsimp only
    simp only [Bool.false_and, Bool.false_eq_true, if_false, z 108 (Nat.le_refl _), lic,
      palette_link]
    unfold absChoice
    cases cgb <;> cases dmg_cart <;> simp [UInt32.toNat_add, Nat.add_mod]
  · dsimp only
    simp only [Bool.true_and, if_true, n]
    have d1 : dmg_cart = true := by
      cases dmg_cart
      · simp at hu
      · rfl
    subst d1
    rw [title_row_link] at *
    generalize title_row sum letter = row
    by_cases h : row < 108
    · simp only [decide_eq_true h, if_true, v row h, lic, row_palettes_table, row_extra_table,
        row_lcd_table, at8, at32, palette_link]
      unfold absChoice
      cases cgb <;> simp [UInt32.toNat_add, Nat.add_mod]
    · simp only [decide_eq_false h, Bool.false_eq_true, if_false, z row (Nat.le_of_not_lt h), lic,
        palette_link]
      unfold absChoice
      cases cgb <;> simp [UInt32.toNat_add, Nat.add_mod]

/-! ## Byte loops -/

theorem put_from_congr (l : List Nat) (at_ : Nat) (f g : Nat → Nat) (n : Nat)
    (h : ∀ i, i < n → f i = g i) :
    GbBoot.put_from l at_ f n = GbBoot.put_from l at_ g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [GbBoot.put_from]
    rw [ih (fun i hi => h i (by omega)), h n (by omega)]

theorem set_bytes_snoc (b : ByteArray) (at_ : Nat) (l : List UInt8) (x : UInt8) :
    set_bytes b at_ (l ++ [x]) = (set_bytes b at_ l).set! (at_ + l.length) x := by
  simp only [set_bytes, List.zipIdx_append, List.foldl_append, List.zipIdx_cons, List.zipIdx_nil,
    List.foldl_cons, List.foldl_nil, Nat.zero_add]

theorem set_bytes_range (b : ByteArray) (at_ : Nat) (f : Nat → UInt8) (n : Nat) :
    Cart.bytes (set_bytes b at_ ((List.range n).map f))
      = GbBoot.put_from (Cart.bytes b) at_ (fun i => (f i).toNat) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, set_bytes_snoc,
      Cart.bytes_set, ih, List.length_map, List.length_range]
    rfl

theorem list_range (l : List UInt8) :
    l = (List.range l.length).map (fun i => l[i]?.getD 0) := by
  apply List.ext_getElem
  · simp
  · intro i h _
    simp [List.getElem?_eq_getElem h]

theorem set_bytes_list (b : ByteArray) (at_ : Nat) (l : List UInt8) :
    Cart.bytes (set_bytes b at_ l)
      = GbBoot.put_from (Cart.bytes b) at_ (fun i => CartHuc3.byte_at (l.map UInt8.toNat) i)
          l.length := by
  conv => lhs; rw [list_range l]
  rw [set_bytes_range]
  apply put_from_congr
  intro i _
  rw [Cart.byte_at_eq, List.getElem?_map]
  cases l[i]? <;> rfl

theorem zero_bank_link (w : ByteArray) (n : Nat) :
    Cart.bytes ((List.range n).foldl
        (fun w i => if 0x2000 + i < w.size then w.set! (0x2000 + i) 0 else w) w)
      = GbBoot.zero_bank2 (Cart.bytes w) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range n).foldl
      (fun w i => if 0x2000 + i < w.size then w.set! (0x2000 + i) 0 else w) w = w' at ih ⊢
    simp only [GbBoot.zero_bank2]
    rw [← ih, Cart.bytes_length]
    by_cases h : 0x2000 + n < w'.size
    · have t : Nat.blt (8192 + n) w'.size = true := by rw [Nat.blt_eq]; exact h
      rw [if_pos h, t, Cart.bytes_set]
      rfl
    · have f : Nat.blt (8192 + n) w'.size = false := by
        rw [Bool.eq_false_iff, Ne, Nat.blt_eq]; exact h
      rw [if_neg h, f]

/-! ## `post_boot` -/

theorem title_sum_link (c : Cart.Cart) :
    GbBoot.title_sum (Cart.absCart c) 16 = (header_sum c).toNat := by
  have go : ∀ n, n ≤ 16 → GbBoot.title_sum (Cart.absCart c) n
      = ((List.range n).foldl
          (fun s i => s + Cart_header_byte c (0x0134 + i.toUInt16)) (0 : UInt8)).toNat := by
    intro n
    induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro h
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, UInt8.toNat_add]
      simp only [GbBoot.title_sum]
      have a : (0x0134 + n.toUInt16 : UInt16).toNat = 308 + n := by
        rw [UInt16.toNat_add]
        have : n.toUInt16.toNat = n := by
          show (UInt16.ofNat n).toNat = n
          rw [UInt16.toNat_ofNat']; omega
        rw [this]
        show (308 + n) % 65536 = 308 + n
        omega
      rw [ih (by omega), ← a, header_byte_link]
  exact go 16 (Nat.le_refl _)

def cartByte (g : Gb P A) (a : UInt16) : UInt8 := Cart_header_byte g.cart a

def dmgCart (g : Gb P A) : Bool := g.config.is_cgb && cartByte g 0x0143 &&& 0x80 == 0

def choiceOf (g : Gb P A) : BootChoice :=
  boot_choice (header_sum g.cart) (cartByte g 0x0137) (cartByte g 0x014B) (cartByte g 0x0144)
    (cartByte g 0x0145) g.config.is_cgb (dmgCart g)

theorem cgb_abs (g : Gb P A) : (absG g).config.cgb = g.config.is_cgb := by
  show (g.config.model == Model.Cgb) = g.config.is_cgb
  unfold PowerOn.is_cgb
  rfl

theorem agb_abs (g : Gb P A) : (absG g).config.agb = g.config.is_agb := rfl

theorem hb (g : Gb P A) (n : Nat) (a : UInt16) (h : a.toNat = n) :
    CartBoard.header_byte (absG g).cart n = (cartByte g a).toNat := by
  subst h; exact header_byte_link _ _

theorem dmg_link (g : Gb P A) : GbBoot.dmg_cartridge (absG g) = dmgCart g := by
  unfold GbBoot.dmg_cartridge dmgCart
  dsimp only
  rw [cgb_abs, hb g 323 0x0143 rfl]
  have e : Nat.beq (Nat.land (cartByte g 0x0143).toNat 128) 0
      = (cartByte g 0x0143 &&& 0x80 == 0) := by
    rw [show Nat.land (cartByte g 0x0143).toNat 128 = (cartByte g 0x0143 &&& 0x80).toNat from by
      rw [UInt8.toNat_and]; rfl]
    exact Ratboy.nbeq8 _ 0
  rw [e]

theorem choice_link (g : Gb P A) : GbBoot.header_choice (absG g) = absChoice (choiceOf g) := by
  unfold GbBoot.header_choice choiceOf
  dsimp only
  rw [dmg_link, cgb_abs, hb g 311 0x0137 rfl, hb g 331 0x014B rfl, hb g 324 0x0144 rfl,
    hb g 325 0x0145 rfl, show GbBoot.title_sum (absG g).cart 16 = (header_sum g.cart).toNat from
      title_sum_link _]
  exact boot_choice_link _ _ _ _ _ _ _

variable [PpuPort P] [ApuPort A]

theorem post_boot_eq (g : Gb P A) :
    post_boot g
      = boot_finish
          (boot_ppu (boot_memory (if g.config.is_cgb then
              boot_clear (boot_start g (dmgCart g) (choiceOf g))
            else boot_start g (dmgCart g) (choiceOf g)) (dmgCart g) (choiceOf g).title_b)
            (choiceOf g) (dmgCart g))
          (dmgCart g) (choiceOf g) := rfl

theorem boot_start_link (g : Gb P A) (d : Bool) (c : BootChoice) :
    GbBoot.started (absG g) d (absChoice c) = absG (boot_start g d c) := by
  have k : GbBoot.mode_byte (absG g) d
      = (if g.config.is_cgb then (boot_start g d c).key0 else g.key0).toNat
      ∧ (boot_start g d c).key0 =
        (if g.config.is_cgb then (if d then 0x04 else cartByte g 0x0143) else g.key0) := by
    have e : (boot_start g d c).key0 =
        (if g.config.is_cgb then (if d then 0x04 else cartByte g 0x0143) else g.key0) := by
      unfold boot_start cartByte
      cases g.config.is_cgb <;> rfl
    refine ⟨?_, e⟩
    unfold GbBoot.mode_byte
    dsimp only
    rw [cgb_abs, hb g 323 0x0143 rfl, e]
    cases g.config.is_cgb
    · rfl
    · cases d <;> rfl
  have m : GbBoot.mode_byte (absG g) d = (boot_start g d c).key0.toNat := by
    rw [k.1, k.2]; cases g.config.is_cgb <;> rfl
  have compat : ∀ (cgb : Bool) (x : UInt8), GbBoot.compat_mode cgb x.toNat
      = (cgb && x &&& 0x04 != 0) := by
    intro cgb x
    unfold GbBoot.compat_mode
    dsimp only
    have e : Nat.beq (Nat.land x.toNat 4) 0 = (x &&& 0x04 == 0) := by
      rw [show Nat.land x.toNat 4 = (x &&& 0x04).toNat from by rw [UInt8.toNat_and]; rfl]
      exact Ratboy.nbeq8 _ 0
    rw [e]; rfl
  have regs : GbBoot.boot_cpu (GbConsole.post_boot_regs g.config.is_cgb g.config.is_agb d
        (cartByte g 0x014D).toNat c.title_b.toNat)
      = Cpu.abs { cpu_with_regs (post_boot_regs g.config.model g.config.is_agb d (cartByte g 0x014D)
          c.title_b) with gambatte_halt := true } := by
    have r := post_boot_regs_eq g.config.model g.config.is_agb d (cartByte g 0x014D) c.title_b
    have i : g.config.is_cgb = (g.config.model == .Cgb) := by unfold PowerOn.is_cgb; rfl
    rw [i, ← r]
    unfold GbBoot.boot_cpu
    dsimp only [absRegs]
    rw [with_regs_link]
    rfl
  unfold GbBoot.started
  dsimp only
  rw [cgb_abs, agb_abs, hb g 333 0x014D rfl, m, compat]
  show _ = absG (boot_start g d c)
  have t : (absChoice c).title_b = c.title_b.toNat := rfl
  have x : (absChoice c).extra_t = c.extra_t.toNat := rfl
  rw [t, x, regs]
  have counter : ∀ (base : UInt16) (a : Bool),
      ((base.toNat + c.extra_t.toNat % 65536) % 65536 + GbBoot.agb_t a) % 65536
        = (base + c.extra_t.toUInt16 + (agb_t a).toUInt16).toNat := by
    intro base a
    rw [UInt16.toNat_add, UInt16.toNat_add, UInt32.toNat_toUInt16]
    cases a <;> rfl
  unfold boot_start cartByte
  cases g.config.is_cgb
  · dsimp only
    rw [show (43980 : Nat) = (0xABCC : UInt16).toNat from rfl, counter]
    rfl
  · dsimp only
    rw [show (7840 : Nat) = (0x1EA0 : UInt16).toNat from rfl, counter]
    rfl

theorem boot_clear_eq (g : Gb P A) :
    boot_clear g = { g with ppu := (boot_clear g).ppu, wram := ((List.range 4096).foldl
      (fun w i => if 0x2000 + i < w.size then w.set! (0x2000 + i) 0 else w) g.wram) } := by
  simp only [boot_clear]

theorem boot_memory_eq (g : Gb P A) (d : Bool) (tb : UInt8) :
    boot_memory g d tb
      = { g with hram := (boot_memory g d tb).hram, ppu := (boot_memory g d tb).ppu } := by
  simp only [boot_memory]

theorem boot_wram_link (g : Gb P A) (d : Bool) (tb : UInt8) :
    Cart.bytes (boot_memory (if g.config.is_cgb then boot_clear g else g) d tb).wram
      = GbBoot.boot_wram g.config.is_cgb (Cart.bytes g.wram) := by
  rw [boot_memory_eq]
  cases g.config.is_cgb
  · simp only [Bool.false_eq_true, if_false, GbBoot.boot_wram]
  · simp only [if_true, GbBoot.boot_wram]
    rw [boot_clear_eq]
    dsimp only
    exact zero_bank_link g.wram 4096

theorem boot_hram_link (g : Gb P A) (d : Bool) (tb : UInt8) :
    Cart.bytes (boot_memory g d tb).hram
      = GbBoot.boot_hram g.config.is_cgb d (GbBoot.logo_title_b tb.toNat) (Cart.absCart g.cart)
          (Cart.bytes g.hram) := by
  have logo : GbBoot.logo_title_b tb.toNat = (tb == 0x43 || tb == 0x58) := by
    have a : Nat.beq tb.toNat 67 = (tb == 0x43) := Ratboy.nbeq8 tb 0x43
    have b : Nat.beq tb.toNat 88 = (tb == 0x58) := Ratboy.nbeq8 tb 0x58
    unfold GbBoot.logo_title_b
    dsimp only
    rw [a, b]
  rw [logo]
  unfold boot_memory GbBoot.boot_hram
  dsimp only
  cases g.config.is_cgb
  · simp only [Bool.false_eq_true, if_false]
    rw [set_bytes_list]
    rfl
  · simp only [if_true]
    rw [set_bytes_list, set_bytes_range]
    have first : GbBoot.put_from (Cart.bytes g.hram) 0
          (fun i => (Cart_header_byte g.cart (0x0104 + i.toUInt16)).toNat) 48
        = GbBoot.logo_hram (Cart.bytes g.hram) (Cart.absCart g.cart) 48 := by
      unfold GbBoot.logo_hram
      apply put_from_congr
      intro i hi
      have a : (0x0104 + i.toUInt16 : UInt16).toNat = 260 + i := by
        rw [UInt16.toNat_add]
        have : i.toUInt16.toNat = i := by
          show (UInt16.ofNat i).toNat = i
          rw [UInt16.toNat_ofNat']; omega
        rw [this]
        show (260 + i) % 65536 = 260 + i
        omega
      rw [← a, header_byte_link]
    rw [first]
    unfold GbBoot.stack_hram GbBoot.stack_tail
    dsimp only
    cases d <;> cases tb == 0x43 <;> cases tb == 0x58 <;> rfl

set_option maxRecDepth 10000 in
/-- Outside the PPU, the model's `post_boot` is the specification's. -/
theorem post_boot_link (g : Gb P A) :
    absG (post_boot g)
      = GbBoot.post_boot (absG g) (absG (post_boot g)).ppu (absG (post_boot g)).apu := by
  have s := boot_start_link g (dmgCart g) (choiceOf g)
  unfold GbBoot.post_boot
  dsimp only
  rw [dmg_link, choice_link, s, post_boot_eq]
  generalize e : boot_start g (dmgCart g) (choiceOf g) = g1
  have cfg : g1.config = g.config := by
    rw [← e]; unfold boot_start; cases g.config.is_cgb <;> rfl
  have cart : g1.cart = g.cart := by
    rw [← e]; unfold boot_start; cases g.config.is_cgb <;> rfl
  rw [← cfg]
  generalize choiceOf g = c
  generalize dmgCart g = d
  generalize hm : boot_memory (if g1.config.is_cgb then boot_clear g1 else g1) d c.title_b = g2
  have w : Cart.bytes g2.wram = GbBoot.boot_wram g1.config.is_cgb (Cart.bytes g1.wram) := by
    rw [← hm]; exact boot_wram_link g1 d c.title_b
  have h : Cart.bytes g2.hram = GbBoot.boot_hram g1.config.is_cgb d
      (GbBoot.logo_title_b c.title_b.toNat) (Cart.absCart g1.cart) (Cart.bytes g1.hram) := by
    rw [← hm]
    cases q : g1.config.is_cgb
    · simp only [Bool.false_eq_true, if_false]
      rw [boot_hram_link, q]
    · simp only [if_true]
      rw [boot_hram_link]
      show GbBoot.boot_hram g1.config.is_cgb _ _ _ _ = _
      rw [q]
      rfl
  have o : g2 = { g1 with wram := g2.wram, hram := g2.hram, ppu := g2.ppu } := by
    rw [← hm]
    cases g1.config.is_cgb
    · exact boot_memory_eq g1 d c.title_b
    · simp only [if_true]
      rw [boot_clear_eq g1]
      generalize (List.range 4096).foldl
        (fun w i => if 0x2000 + i < w.size then w.set! (0x2000 + i) 0 else w) g1.wram = w'
      have wm : ∀ y : Gb P A, (boot_memory y d c.title_b).wram = y.wram := fun y => by
        simp only [boot_memory]
      refine (boot_memory_eq _ d c.title_b).trans ?_
      rw [wm]
  have filled : GbBoot.filled (absG g1) d (absChoice c) (boot_ppu g2 c d).ppu
      = absG (boot_ppu g2 c d) := by
    unfold GbBoot.filled
    dsimp only
    rw [cgb_abs, show (absG g1).wram = Cart.bytes g1.wram from rfl,
      show (absG g1).hram = Cart.bytes g1.hram from rfl,
      show (absG g1).cart = Cart.absCart g1.cart from rfl,
      show (absChoice c).title_b = c.title_b.toNat from rfl, ← w, ← h]
    have bp : boot_ppu g2 c d = { g2 with ppu := (boot_ppu g2 c d).ppu } := rfl
    rw [bp, o]
    rfl
  have f : ∀ (x : Gb P A), GbBoot.finished (absG x) d (absG (boot_finish x d c)).ppu
      (absG (boot_finish x d c)).apu = absG (boot_finish x d c) := by
    intro x
    unfold GbBoot.finished GbBoot.agb_hram
    dsimp only
    rw [cgb_abs, agb_abs]
    unfold boot_finish
    cases x.config.is_cgb <;> cases d <;> cases x.config.is_agb <;>
      simp only [Bool.false_eq_true, if_false, if_true] <;> unfold absG <;>
      (try rw [Cart.bytes_set]) <;> rfl
  have cc : ∀ (x : Gb P A) (p q : P) (a : A),
      GbBoot.finished { (absG x) with ppu := p } d q a = GbBoot.finished (absG x) d q a :=
    fun _ _ _ _ => rfl
  have same : ∀ p, GbBoot.filled (absG g1) d (absChoice c) p
      = { GbBoot.filled (absG g1) d (absChoice c) (boot_ppu g2 c d).ppu with ppu := p } :=
    fun _ => rfl
  rw [same, filled, cc, f]

/-! ## `apply_io` -/

theorem io_byte (b : ByteArray) (n : Nat) :
    CartHuc3.byte_at (Cart.bytes b) n = (b.get! n).toNat := Cart.byte_at_bytes b n

/-- The HRAM loop of `apply_io`. -/
theorem io_hram_link (hram io : ByteArray) (n : Nat) :
    Cart.bytes ((List.range n).foldl (fun h i => h.set! i (io.get! (0x80 + i))) hram)
      = GbBoot.io_hram (Cart.bytes hram) (Cart.bytes io) n := by
  unfold GbBoot.io_hram
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Cart.bytes_set, ih]
    simp only [GbBoot.put_from, Nat.zero_add, io_byte]

/-- Outside the PPU, the model's `apply_io` is the specification's. -/
theorem apply_io_link (g : Gb P A) (init : InitData) :
    absG (apply_io g init)
      = GbBoot.apply_io (absG g) (Cart.bytes init.io) (absG (apply_io g init)).ppu := by
  have byte : ∀ n : Nat, CartHuc3.byte_at (Cart.bytes init.io) n = (init.io.get! n).toNat :=
    io_byte init.io
  have m : ∀ (x : UInt8) (k : UInt8), Nat.land x.toNat k.toNat = (x &&& k).toNat := fun x k => by
    rw [UInt8.toNat_and]; rfl
  have m48 : ∀ x : UInt8, Nat.land x.toNat 48 = (x &&& 0x30).toNat := fun x => m x 0x30
  have m131 : ∀ x : UInt8, Nat.land x.toNat 131 = (x &&& 0x83).toNat := fun x => m x 0x83
  have m7 : ∀ x : UInt8, Nat.land x.toNat 7 = (x &&& 7).toNat := fun x => m x 7
  have m31 : ∀ x : UInt8, Nat.land x.toNat 31 = (x &&& 0x1F).toNat := fun x => m x 0x1F
  have m193 : ∀ x : UInt8, Nat.land x.toNat 193 = (x &&& 0xC1).toNat := fun x => m x 0xC1
  have m112 : ∀ x : UInt8, Nat.land x.toNat 112 = (x &&& 0x70).toNat := fun x => m x 0x70
  have armed : (!Nat.beq (Nat.land (init.io.get! 0x4D).toNat 1) 0)
      = (init.io.get! 0x4D &&& 1 != 0) := by
    rw [show Nat.land (init.io.get! 0x4D).toNat 1 = (init.io.get! 0x4D &&& 1).toNat from m _ 1]
    show (!Nat.beq _ (0 : UInt8).toNat) = _
    rw [Ratboy.nbeq8]; rfl
  have hr : GbBoot.io_hram (absG g).hram (Cart.bytes init.io) 127
      = Cart.bytes ((List.range 127).foldl (fun h i => h.set! i (init.io.get! (0x80 + i))) g.hram) :=
    (io_hram_link _ _ _).symm
  unfold GbBoot.apply_io GbBoot.apply_io_regs
  dsimp only
  rw [hr, cgb_abs]
  simp only [byte, m48, m131, m7, m31, m193, m112, armed]
  unfold apply_io apply_io_ppu
  dsimp only
  generalize (List.range 127).foldl (fun h i => h.set! i (init.io.get! (0x80 + i))) g.hram = h
  rfl

end Ratboy.Machine.Link
