/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.ReachRun
import RatboyModel.Machine.ReachFin
import RatboyModel.Machine.ReachUnit
import RatboyModel.Ppu.GoodPower
/-! **A console as power comes up is `Young`**, with and without a boot ROM. -/

namespace Ratboy.Machine.ReachRun

open Ratboy.Gb Ratboy.Ppu Ratboy.Machine Ratboy.Machine.Link

variable {A : Type} [MachineApu A]

private theorem pu_phase (g : Gb Ppu.Unit A) : (post_boot g).cpu.phase = .fetch := by
  have s : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_start x b c).cpu.phase = .fetch :=
    fun x b c => by
      unfold boot_start cpu_with_regs post_boot_regs
      dsimp only
      repeat' split
      all_goals rfl
  have cl : ∀ x : Gb Ppu.Unit A, (boot_clear x).cpu = x.cpu := fun x => by unfold boot_clear; rfl
  have m : ∀ (x : Gb Ppu.Unit A) (b : Bool) (t : UInt8), (boot_memory x b t).cpu = x.cpu :=
    fun x b t => by unfold boot_memory; rfl
  have p : ∀ (x : Gb Ppu.Unit A) (c : BootChoice) (d : Bool), (boot_ppu x c d).cpu = x.cpu :=
    fun x c d => by unfold boot_ppu; dsimp only; repeat' split
                    all_goals rfl
  have f : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_finish x b c).cpu = x.cpu :=
    fun x b c => by unfold boot_finish; dsimp only; repeat' split
                    all_goals rfl
  unfold post_boot
  dsimp only
  rw [f, p, m]
  split
  · rw [cl]; exact s _ _ _
  · exact s _ _ _

/-- `post_boot` keeps the stall, STOP mode, and an idle transfer (the CGB boot ROM's last VRAM DMA
leaves only its addresses behind). -/
private theorem pu_rest (g : Gb Ppu.Unit A) (h : g.hdma = { src := g.hdma.src, dst := g.hdma.dst }) :
    (post_boot g).stall = g.stall ∧ (post_boot g).stop_mode = g.stop_mode ∧
      (post_boot g).hdma = { src := (post_boot g).hdma.src, dst := (post_boot g).hdma.dst } := by
  have s : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice),
      (boot_start x b c).stall = x.stall ∧ (boot_start x b c).stop_mode = x.stop_mode ∧
        (boot_start x b c).hdma = x.hdma :=
    fun x b c => by unfold boot_start; dsimp only; repeat' split
                    all_goals exact ⟨rfl, rfl, rfl⟩
  have cl : ∀ x : Gb Ppu.Unit A, (boot_clear x).stall = x.stall ∧
      (boot_clear x).stop_mode = x.stop_mode ∧ (boot_clear x).hdma = x.hdma :=
    fun x => by unfold boot_clear; exact ⟨rfl, rfl, rfl⟩
  have m : ∀ (x : Gb Ppu.Unit A) (b : Bool) (t : UInt8), (boot_memory x b t).stall = x.stall ∧
      (boot_memory x b t).stop_mode = x.stop_mode ∧ (boot_memory x b t).hdma = x.hdma :=
    fun x b t => by unfold boot_memory; exact ⟨rfl, rfl, rfl⟩
  have p : ∀ (x : Gb Ppu.Unit A) (c : BootChoice) (d : Bool), (boot_ppu x c d).stall = x.stall ∧
      (boot_ppu x c d).stop_mode = x.stop_mode ∧ (boot_ppu x c d).hdma = x.hdma :=
    fun x c d => by unfold boot_ppu; dsimp only; repeat' split
                    all_goals exact ⟨rfl, rfl, rfl⟩
  have f : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice),
      x.hdma = { src := x.hdma.src, dst := x.hdma.dst } →
      (boot_finish x b c).stall = x.stall ∧ (boot_finish x b c).stop_mode = x.stop_mode ∧
        (boot_finish x b c).hdma =
          { src := (boot_finish x b c).hdma.src, dst := (boot_finish x b c).hdma.dst } :=
    fun x b c hx => by
      unfold boot_finish
      dsimp only
      repeat' split
      all_goals refine ⟨rfl, rfl, ?_⟩
      all_goals first
        | exact hx
        | exact congrArg (fun q : Gb.Hdma => { q with src := 0xD430, dst := 0x99D0 }) hx
  have k : ∀ (y z : Gb Ppu.Unit A),
      y.stall = z.stall ∧ y.stop_mode = z.stop_mode ∧ y.hdma = z.hdma →
      z.stall = g.stall ∧ z.stop_mode = g.stop_mode ∧ z.hdma = g.hdma →
      y.stall = g.stall ∧ y.stop_mode = g.stop_mode ∧ y.hdma = g.hdma :=
    fun _ _ a b => ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩
  have refl : g.stall = g.stall ∧ g.stop_mode = g.stop_mode ∧ g.hdma = g.hdma := ⟨rfl, rfl, rfl⟩
  have fin : ∀ (y : Gb Ppu.Unit A) (b : Bool) (c : BootChoice),
      y.stall = g.stall ∧ y.stop_mode = g.stop_mode ∧ y.hdma = g.hdma →
      (boot_finish y b c).stall = g.stall ∧ (boot_finish y b c).stop_mode = g.stop_mode ∧
        (boot_finish y b c).hdma =
          { src := (boot_finish y b c).hdma.src, dst := (boot_finish y b c).hdma.dst } :=
    fun y b c w => by
      have r := f y b c (by rw [w.2.2]; exact h)
      exact ⟨r.1.trans w.1, r.2.1.trans w.2.1, r.2.2⟩
  unfold post_boot
  dsimp only
  refine fin _ _ _ (k _ _ (p _ _ _) (k _ _ (m _ _ _) ?_))
  split
  · exact k _ _ (cl _) (k _ _ (s _ _ _) refl)
  · exact k _ _ (s _ _ _) refl

private theorem pu_copy_bg (n i : Nat) (p : Core) :
    (Palette.copy_bg n i p).hdma_request = p.hdma_request := by
  induction n generalizing i p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_bg
    split
    · exact ih _ _
    · rfl

private theorem pu_copy_obj (n k : Nat) (p : Core) :
    (Palette.copy_obj n k p).hdma_request = p.hdma_request := by
  induction n generalizing k p with
  | zero => rfl
  | succ n ih =>
    unfold Palette.copy_obj
    split
    · exact ih _ _
    · rfl

private theorem pu_compat (p : Ppu.Ppu) (on : Bool) :
    (Ppu.set_compat p on).hdma_request = p.hdma_request := by
  unfold Ppu.set_compat
  split
  · show (Palette.copy_cgb_palettes_to_dmg p.toCore).hdma_request = p.toCore.hdma_request
    unfold Palette.copy_cgb_palettes_to_dmg
    rw [pu_copy_obj, pu_copy_bg]
  · rfl

private theorem pu_render (p : Ppu.Ppu) (on : Bool) :
    (Ppu.set_render p on).hdma_request = p.hdma_request := by
  unfold Ppu.set_render
  dsimp only
  split <;> rfl

private theorem pu_lcd (u : Ppu.Unit) (n : Nat) : (u.boot_lcd n).ppu.hdma_request = false := by
  unfold Ppu.Unit.boot_lcd
  exact (pu_render _ _).trans rfl

private theorem pu_request (g : Gb Ppu.Unit A) : (post_boot g).ppu.ppu.hdma_request = false := by
  have p : ∀ (x : Gb Ppu.Unit A) (c : BootChoice) (d : Bool),
      (boot_ppu x c d).ppu.ppu.hdma_request = false :=
    fun x c d => by unfold boot_ppu; exact pu_lcd _ _
  have f : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice),
      (boot_finish x b c).ppu.ppu.hdma_request = x.ppu.ppu.hdma_request :=
    fun x b c => by
      have e : (boot_finish x b c).ppu =
          PpuPort.set_compat x.ppu (x.config.is_cgb && x.key0 &&& 0x04 != 0) := by
        unfold boot_finish; dsimp only; repeat' split
        all_goals rfl
      rw [e]
      exact pu_compat _ _
  unfold post_boot
  dsimp only
  rw [f]
  exact p _ _ _

theorem young_fresh (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) : Young (fresh cart boot init config counters : Gb Ppu.Unit A) := by
  have ack := (Reach.fresh_inv (P := Ppu.Unit) (A := A) cart boot init config counters).ack
  have base : ∀ k : Gb Ppu.Unit A, k.stall = 0 → k.hdma = {} → k.stop_mode = false →
      k.cpu.phase = .fetch → Reach.Off k.ppu → ∀ b : Bool,
      let y := if !b then post_boot (apply_io k init) else apply_io k init
      y.cpu.irq_ack = none → Young y := by
    intro k h1 h2 h3 h4 h5 b y a
    have q := Reach.apply_io_keeps k init
    have hd : (apply_io k init).hdma =
        { src := (apply_io k init).hdma.src, dst := (apply_io k init).hdma.dst } := by
      rw [q.2.1, h2]
    cases b
    · have r := pu_rest _ hd
      exact ⟨pu_phase _, a, r.1.trans (q.1.trans h1), r.2.2, r.2.1.trans (q.2.2.1.trans h3),
        pu_request _⟩
    · refine ⟨?_, a, q.1.trans h1, hd, q.2.2.1.trans h3, (Reach.off_apply k init h5).2⟩
      show (apply_io k init).cpu.phase = .fetch
      rw [q.2.2.2]; exact h4
  unfold fresh at ack ⊢
  dsimp only at ack ⊢
  refine base _ ?_ ?_ ?_ ?_ ?_ _ ack
  · rfl
  · rfl
  · rfl
  · rfl
  · exact Reach.off_fresh _ init

omit [MachineApu A] in
/-- `Young` reads the CPU, the stall, the transfer, STOP mode and the PPU's request only. -/
private theorem young_keep {g g' : Gb Ppu.Unit A} (h : Young g) (a : g'.cpu = g.cpu)
    (b : g'.stall = g.stall) (c : g'.hdma = g.hdma) (d : g'.stop_mode = g.stop_mode)
    (e : (DmaPpu.take_hdma_request g'.ppu).2 = (DmaPpu.take_hdma_request g.ppu).2) : Young g' := by
  unfold Young at h ⊢
  rw [a, b, c, d, e]
  exact h

theorem young_power_up (g : Gb Ppu.Unit A) : Young (power_up g) := by
  have k := young_fresh (A := A) g.cart.power_cycle g.boot g.init g.config
    { g.counters with resets := g.counters.resets + 1 }
  unfold power_up
  dsimp only
  exact young_keep k rfl rfl rfl rfl rfl

theorem young_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    Young (Gb.power_on cart boot init config : Gb Ppu.Unit A) :=
  young_fresh cart (prepare_boot boot config) init config {}

/-- The same with another display unit that has no HBlank DMA request: a headless console. -/
theorem young_power_on_with (cart : Cart.Cart) (boot : ByteArray) (init : InitData)
    (config : PowerOn) (p : Ppu.Unit) (hp : (DmaPpu.take_hdma_request p).2 = false) :
    Young { (Gb.power_on cart boot init config : Gb Ppu.Unit A) with ppu := p } := by
  have k := young_power_on (A := A) cart boot init config
  exact ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2.1, hp⟩

/-! ### Single speed

Only `set_double_speed` moves the PPU's `ds`, and power-up does not call it. -/

private theorem pu_ds_write (u : Ppu.Unit) (a : UInt16) (v : UInt8) (h : u.ppu.ds = false) :
    (PpuPort.write u a v).ppu.ds = false :=
  (Ppu_write_ds u.ppu a v).trans h

private theorem pu_ds_fold {α : Type} (g : Ppu.Unit → α → Ppu.Unit)
    (hg : ∀ p a, p.ppu.ds = false → (g p a).ppu.ds = false) :
    ∀ (l : List α) (p : Ppu.Unit), p.ppu.ds = false → (l.foldl g p).ppu.ds = false
  | [], _, h => h
  | a :: l, p, h => pu_ds_fold g hg l (g p a) (hg p a h)

private theorem pu_ds_palette (u : Ppu.Unit) (spec : UInt16) (index : UInt8) (colours : List UInt16)
    (h : u.ppu.ds = false) : (write_palette u spec index colours).ppu.ds = false := by
  unfold write_palette
  dsimp only
  exact pu_ds_fold _ (fun p _ hp => pu_ds_write _ _ _ (pu_ds_write _ _ _
    (pu_ds_write _ _ _ (pu_ds_write _ _ _ hp)))) _ _ h

private theorem pu_ds_load (u : Ppu.Unit) (bg obj : ByteArray) (h : u.ppu.ds = false) :
    (PpuPort.load_palettes u bg obj).ppu.ds = false :=
  (GoodPpu.load_palettes_same u.ppu bg obj).ds.trans h

private theorem pu_ds_lcd (u : Ppu.Unit) (n : Nat) (h : u.ppu.ds = false) :
    (u.boot_lcd n).ppu.ds = false := by
  unfold Ppu.Unit.boot_lcd
  refine (GoodPpu.set_render_ds _ true).trans ?_
  exact (Reach.p_dots n _ Video.new
    ((Ppu_write_ds _ 0xFF40 0x91).trans ((GoodPpu.set_render_ds u.ppu false).trans h))).2

private theorem pu_ds_boot (g : Gb Ppu.Unit A) (h : g.ppu.ppu.ds = false) :
    (post_boot g).ppu.ppu.ds = false := by
  have s : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), (boot_start x b c).ppu = x.ppu :=
    fun x b c => by unfold boot_start; dsimp only; repeat' split
                    all_goals rfl
  have cl : ∀ x : Gb Ppu.Unit A, x.ppu.ppu.ds = false → (boot_clear x).ppu.ppu.ds = false :=
    fun x hx => by unfold boot_clear; exact pu_ds_load _ _ _ hx
  have m : ∀ (x : Gb Ppu.Unit A) (b : Bool) (t : UInt8), x.ppu.ppu.ds = false →
      (boot_memory x b t).ppu.ppu.ds = false :=
    fun x b t hx => by unfold boot_memory; exact hx
  have p : ∀ (x : Gb Ppu.Unit A) (c : BootChoice) (d : Bool), x.ppu.ppu.ds = false →
      (boot_ppu x c d).ppu.ppu.ds = false :=
    fun x c d hx => by
      unfold boot_ppu
      dsimp only
      refine pu_ds_lcd _ _ ?_
      split
      · exact pu_ds_write _ _ _ (pu_ds_write _ _ _ (pu_ds_palette _ _ _ _ (pu_ds_palette _ _ _ _
          (pu_ds_palette _ _ _ _ (pu_ds_write _ _ _ (pu_ds_write _ _ _ hx))))))
      · exact pu_ds_write _ _ _ hx
  have f : ∀ (x : Gb Ppu.Unit A) (b : Bool) (c : BootChoice), x.ppu.ppu.ds = false →
      (boot_finish x b c).ppu.ppu.ds = false :=
    fun x b c hx => by
      have e : (boot_finish x b c).ppu =
          PpuPort.set_compat x.ppu (x.config.is_cgb && x.key0 &&& 0x04 != 0) := by
        unfold boot_finish; dsimp only; repeat' split
        all_goals rfl
      rw [e]
      exact (GoodPpu.set_compat_same x.ppu.ppu _).ds.trans hx
  unfold post_boot
  dsimp only
  refine f _ _ _ (p _ _ _ (m _ _ _ ?_))
  split
  · exact cl _ (by rw [s]; exact h)
  · rw [s]; exact h

omit [MachineApu A] in
private theorem pu_ds_apply (g : Gb Ppu.Unit A) (init : InitData) (h : g.ppu.ppu.ds = false) :
    (apply_io g init).ppu.ppu.ds = false := by
  have io : ∀ x : Gb Ppu.Unit A, x.ppu.ppu.ds = false → (apply_io_ppu x init).ppu.ppu.ds = false := by
    intro x hx
    have f := pu_ds_fold (fun p a => PpuPort.write p a (init.io.get! (a &&& 0xFF).toNat))
      (fun p a hp => pu_ds_write p a _ hp) ppu_regs x.ppu hx
    unfold apply_io_ppu
    dsimp only
    split
    · exact pu_ds_load _ _ _ f
    · exact f
  unfold apply_io
  dsimp only
  exact io _ h

private theorem pu_ds_ppu (cgb : Bool) (init : InitData) :
    (fresh_ppu cgb init : Ppu.Unit).ppu.ds = false :=
  GoodPpu.Pre0.ds (GoodPpu.pre0_fresh_ppu cgb init)

theorem ds_fresh (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn)
    (counters : Counters) : (fresh cart boot init config counters : Gb Ppu.Unit A).ppu.ppu.ds = false := by
  have h := pu_ds_ppu config.is_cgb init
  unfold fresh
  dsimp only
  generalize (fresh_ppu config.is_cgb init : Ppu.Unit) = q at h ⊢
  split
  · apply pu_ds_boot
    apply pu_ds_apply
    exact h
  · apply pu_ds_apply
    exact h

theorem ds_power_up (g : Gb Ppu.Unit A) : (power_up g).ppu.ppu.ds = false := by
  have k := ds_fresh (A := A) g.cart.power_cycle g.boot g.init g.config
    { g.counters with resets := g.counters.resets + 1 }
  unfold power_up
  dsimp only
  exact k

theorem ds_power_on (cart : Cart.Cart) (boot : ByteArray) (init : InitData) (config : PowerOn) :
    (Gb.power_on cart boot init config : Gb Ppu.Unit A).ppu.ppu.ds = false :=
  ds_fresh cart (prepare_boot boot config) init config {}

end Ratboy.Machine.ReachRun

#print axioms Ratboy.Machine.ReachRun.young_power_up
#print axioms Ratboy.Machine.ReachRun.young_power_on
#print axioms Ratboy.Machine.ReachRun.young_power_on_with
#print axioms Ratboy.Machine.ReachRun.ds_power_up
#print axioms Ratboy.Machine.ReachRun.ds_power_on
