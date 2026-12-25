/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.Ppu
/-! # Rendering feeds nothing back

`set_render` switches the pixel pipeline (`fifo.rt`) on and off. The machine must behave the same
either way (docs/semantics-ppu.md, "Headless"): the quick engine runs headless, the picture is output
only.

The machine-visible state of the PPU is `Ppu.toCore`: every field except `render` and `fifo`. In the
model the timing core's functions take and return `Core`, and the pixel pipeline's functions return
only a `Fifo` (`Ppu/Types.lean`), so most of this is a matter of types; what is left to prove is
that the operations of `impl Ppu` (lib.rt) compose them that way and that no core result depends on
the picture (`Video`) handed in.

- `Op`, `exec`: every operation the console performs on the PPU, with its result as a number.
- `exec_core`: an operation's core result and its value depend only on the core of the PPU it is
  applied to: not on `render`, the pixel pipeline or the picture.
- `run_core`: the same for any sequence of operations, where the two sequences may also differ in
  the arguments of their `set_render` operations. In particular (`render_irrelevant`), a run with
  rendering on and the same run headless give the same machine-visible state and the same values. -/

namespace Ratboy.Ppu

open Ppu

/-! ## The picture is never read -/

theorem flush_go_fst (n i : Nat) (p : Core) (v w : Video) :
    (flush_go n i p v).1 = (flush_go n i p w).1 := by
  induction n generalizing i p v w with
  | zero => rfl
  | succ n ih =>
    simp only [flush_go]
    split
    · exact ih _ _ _ _
    · rfl

theorem flush_fst (p : Core) (v w : Video) : (flush p v).1 = (flush p w).1 := by
  simp only [flush, flush_go_fst 256 0 p v w]

theorem dot_core_fst (p : Core) (v w : Video) : (dot_core p v).1 = (dot_core p w).1 := by
  simp only [dot_core, apply_ite Prod.fst, flush_fst _ v w]

/-! ## Each operation of `impl Ppu` on the core -/

theorem dot_toCore (p : Ppu) (v : Video) : (Ppu.dot p v).1.toCore = (dot_core p.toCore v).1 := by
  simp only [Ppu.dot]
  split <;> rfl

theorem set_render_toCore (p : Ppu) (b : Bool) : (set_render p b).toCore = p.toCore := by
  simp only [set_render]
  split <;> rfl

theorem write_toCore (p : Ppu) (a : UInt16) (v : UInt8) :
    (Ppu.write p a v).toCore = refresh_ev_next (Lcd.cpu_write p.toCore a v) := by
  simp only [Ppu.write]
  split <;> rfl

theorem set_oam_dma_toCore (p q : Ppu) (b : Bool) (h : p.toCore = q.toCore) :
    (set_oam_dma p b).toCore = (set_oam_dma q b).toCore := by
  simp only [set_oam_dma, h]

theorem set_double_speed_toCore (p : Ppu) (b : Bool) :
    (set_double_speed p b).toCore =
      if b == p.ds then p.toCore
      else refresh_ev_next (Lcd.speed_change p.toCore (if p.ds then p.cc else p.cc + 8)) := by
  simp only [set_double_speed]
  split <;> rfl

theorem catch_up_toCore (p q : Ppu) (n : UInt64) (v w : Video) (h : p.toCore = q.toCore) :
    (catch_up p n v).1.toCore = (catch_up q n w).1.toCore := by
  simp only [catch_up]
  split
  · exact h
  · rw [dot_toCore, dot_toCore]
    simp only [h]
    exact dot_core_fst _ _ _

/-! ## Every operation -/

/-- An operation of the console on the PPU (`impl Ppu`, lib.rt): the methods with an effect or a
value. -/
inductive Op where
  | write (addr : UInt16) (v : UInt8)
  | read (addr : UInt16)
  | peek (addr : UInt16)
  | dot
  | catch_up (n : UInt64)
  | set_render (on : Bool)
  | set_oam_dma (on : Bool)
  | dma_write (index v : UInt8)
  | vram_dma_write (offset : UInt16) (v : UInt8)
  | set_compat (on : Bool)
  | set_double_speed (on : Bool)
  | set_halted (on : Bool)
  | enable_hdma
  | disable_hdma
  | oam_bug (addr : UInt16) (kind : UInt8)
  | sync_ahead (ahead : UInt8)
  | irq_lines
  | take_hdma_request
  | hdma_period
  | stat_mode
  | oam_read_blocked
  | oam_write_blocked
  | load_palettes (bg obj : ByteArray)
  | load_extra_oam (b : ByteArray)
  /-- The values the console reads between operations. -/
  | signals

def b2n (b : Bool) : UInt64 := if b then 1 else 0

/-- What the console reads between operations: `irq_cc`, `hblank_started`, `vblank_started`,
`hdma_enabled`, `lcd_on`, `next_event_cc`, `next_mode1_irq_time`, `cc`, packed in a list. -/
def signals (p : Ppu) : List UInt64 :=
  [p.irq.toUInt64, irq_cc p, b2n (hblank_started p), b2n (vblank_started p), b2n (hdma_enabled p),
   b2n (lcd_on p), next_event_cc p, next_mode1_irq_time p, p.cc]

/-- An operation: the new PPU and picture, and the values it returns. -/
def exec : Op → Ppu → Video → Ppu × Video × List UInt64
  | .write a x, p, v => (Ppu.write p a x, v, [])
  | .read a, p, v => let r := Ppu.read p a; (r.1, v, [r.2.toUInt64])
  | .peek a, p, v => (p, v, [(Ppu.peek p a).toUInt64])
  | .dot, p, v => let r := Ppu.dot p v; (r.1, r.2, [])
  | .catch_up n, p, v => let r := Ppu.catch_up p n v; (r.1, r.2, [])
  | .set_render b, p, v => (set_render p b, v, [])
  | .set_oam_dma b, p, v => (set_oam_dma p b, v, [])
  | .dma_write i x, p, v => (dma_write p i x, v, [])
  | .vram_dma_write o x, p, v => (vram_dma_write p o x, v, [])
  | .set_compat b, p, v => (set_compat p b, v, [])
  | .set_double_speed b, p, v => (set_double_speed p b, v, [])
  | .set_halted b, p, v => (set_halted p b, v, [])
  | .enable_hdma, p, v => (enable_hdma p, v, [])
  | .disable_hdma, p, v => (disable_hdma p, v, [])
  | .oam_bug a k, p, v => (oam_bug p a k, v, [])
  | .sync_ahead n, p, v => let r := sync_ahead p n v; (r.1, r.2, [])
  | .irq_lines, p, v => let r := irq_lines p; (r.1, v, [r.2.toUInt64])
  | .take_hdma_request, p, v => let r := take_hdma_request p; (r.1, v, [b2n r.2])
  | .hdma_period, p, v => let r := hdma_period p; (r.1, v, [b2n r.2])
  | .stat_mode, p, v => let r := stat_mode p; (r.1, v, [r.2.toUInt64])
  | .oam_read_blocked, p, v => let r := oam_read_blocked p; (r.1, v, [b2n r.2])
  | .oam_write_blocked, p, v => let r := oam_write_blocked p; (r.1, v, [b2n r.2])
  | .load_palettes bg obj, p, v => (load_palettes p bg obj, v, [])
  | .load_extra_oam b, p, v => (load_extra_oam p b, v, [])
  | .signals, p, v => (p, v, signals p)

theorem load_palettes_go_toCore (bg obj : ByteArray) (n i : Nat) (p q : Ppu) (h : p.toCore = q.toCore) :
    (load_palettes_go bg obj n i p).toCore = (load_palettes_go bg obj n i q).toCore := by
  induction n generalizing i p q with
  | zero => exact h
  | succ n ih =>
    simp only [load_palettes_go]
    apply ih
    split <;> split <;> simp only [h]

theorem load_extra_oam_go_toCore (b : ByteArray) (n i : Nat) (p q : Ppu) (h : p.toCore = q.toCore) :
    (load_extra_oam_go b n i p).toCore = (load_extra_oam_go b n i q).toCore := by
  induction n generalizing i p q with
  | zero => exact h
  | succ n ih =>
    simp only [load_extra_oam_go]
    split
    · apply ih
      simp only [h]
    · exact h

/-- An operation's core result and values depend only on the core it is applied to. -/
theorem exec_core (o : Op) (p q : Ppu) (v w : Video) (h : p.toCore = q.toCore) :
    (exec o p v).1.toCore = (exec o q w).1.toCore ∧ (exec o p v).2.2 = (exec o q w).2.2 := by
  cases o with
  | write a x => exact ⟨by simp only [exec, write_toCore, h], by simp only [exec]⟩
  | read a => exact ⟨by simp only [exec, Ppu.read, h], by simp only [exec, Ppu.read, h]⟩
  | peek a => exact ⟨by simp only [exec, h], by simp only [exec, Ppu.peek, h]⟩
  | dot =>
    refine ⟨?_, by simp only [exec]⟩
    simp only [exec, dot_toCore, h]
    exact dot_core_fst _ _ _
  | catch_up n => exact ⟨by simp only [exec]; exact catch_up_toCore p q n v w h, by simp only [exec]⟩
  | set_render b => exact ⟨by simp only [exec, set_render_toCore, h], by simp only [exec]⟩
  | set_oam_dma b => exact ⟨by simp only [exec]; exact set_oam_dma_toCore p q b h, by simp only [exec]⟩
  | dma_write i x => exact ⟨by simp only [exec, dma_write, h]; split <;> simp only [h], by simp only [exec]⟩
  | vram_dma_write o x => exact ⟨by simp only [exec, vram_dma_write, h], by simp only [exec]⟩
  | set_compat b =>
    refine ⟨?_, by simp only [exec]⟩
    simp only [exec, set_compat]
    have h1 : p.cgb = q.cgb := congrArg Core.cgb h
    simp only [h1]
    split
    · simp only [h]
    · exact h
  | set_double_speed b =>
    refine ⟨?_, by simp only [exec]⟩
    simp only [exec, set_double_speed_toCore]
    have h1 : p.ds = q.ds := congrArg Core.ds h
    have h2 : p.cc = q.cc := congrArg Core.cc h
    simp only [h1, h2, h]
  | set_halted b => exact ⟨by simp only [exec, set_halted, h], by simp only [exec]⟩
  | enable_hdma => exact ⟨by simp only [exec, enable_hdma, h], by simp only [exec]⟩
  | disable_hdma => exact ⟨by simp only [exec, disable_hdma, h], by simp only [exec]⟩
  | oam_bug a k => exact ⟨by simp only [exec, oam_bug, h], by simp only [exec]⟩
  | sync_ahead n =>
    refine ⟨?_, by simp only [exec]⟩
    simp only [exec, sync_ahead]
    have h2 : p.cc = q.cc := congrArg Core.cc h
    simp only [h, h2]
    exact flush_fst _ _ _
  | irq_lines => exact ⟨by simp only [exec, irq_lines, h], by simp only [exec, irq_lines, h]⟩
  | take_hdma_request =>
    exact ⟨by simp only [exec, take_hdma_request, h], by simp only [exec, take_hdma_request, h]⟩
  | hdma_period =>
    have h2 : p.cc = q.cc := congrArg Core.cc h
    exact ⟨by simp only [exec, hdma_period, h, h2], by simp only [exec, hdma_period, h, h2]⟩
  | stat_mode =>
    have h2 : p.cc = q.cc := congrArg Core.cc h
    have h3 : p.io_lyc = q.io_lyc := congrArg Core.io_lyc h
    exact ⟨by simp only [exec, stat_mode, h, h2, h3], by simp only [exec, stat_mode, h, h2, h3]⟩
  | oam_read_blocked =>
    have h2 : p.cc = q.cc := congrArg Core.cc h
    exact ⟨by simp only [exec, oam_read_blocked, h, h2], by simp only [exec, oam_read_blocked, h, h2]⟩
  | oam_write_blocked =>
    have h2 : p.cc = q.cc := congrArg Core.cc h
    exact ⟨by simp only [exec, oam_write_blocked, h, h2], by simp only [exec, oam_write_blocked, h, h2]⟩
  | load_palettes bg obj =>
    refine ⟨?_, by simp only [exec]⟩
    simp only [exec, load_palettes]
    rw [load_palettes_go_toCore bg obj 64 0 p q h]
  | load_extra_oam b => exact ⟨by simp only [exec, load_extra_oam]; exact load_extra_oam_go_toCore b 96 0 p q h, by simp only [exec]⟩
  | signals =>
    exact ⟨by simp only [exec, h], by simp only [exec, signals, irq_cc, hblank_started, vblank_started, hdma_enabled,
      lcd_on, next_event_cc, next_mode1_irq_time, h]⟩

/-! ## Runs -/

/-- A run of operations: the final PPU and picture, and every value returned, in order. -/
def run : List Op → Ppu → Video → Ppu × Video × List UInt64
  | [], p, v => (p, v, [])
  | o :: os, p, v =>
    let r := exec o p v
    let s := run os r.1 r.2.1
    (s.1, s.2.1, r.2.2 ++ s.2.2)

/-- Two sequences of operations that differ at most in the arguments of their `set_render`s. -/
inductive SameButRender : List Op → List Op → Prop
  | nil : SameButRender [] []
  | render (b c : Bool) {os os' : List Op} :
      SameButRender os os' → SameButRender (.set_render b :: os) (.set_render c :: os')
  | other (o : Op) {os os' : List Op} : SameButRender os os' → SameButRender (o :: os) (o :: os')

/-- Runs from PPUs with the same core, of operations that differ at most in their `set_render`s,
end with the same core and return the same values, whatever the render switches, pixel pipelines
and pictures. -/
theorem run_core {os os' : List Op} (hs : SameButRender os os') :
    ∀ (p q : Ppu) (v w : Video), p.toCore = q.toCore →
      (run os p v).1.toCore = (run os' q w).1.toCore ∧ (run os p v).2.2 = (run os' q w).2.2 := by
  induction hs with
  | nil => intro p q v w h; exact ⟨h, rfl⟩
  | render b c _ ih =>
    intro p q v w h
    have h' : (set_render p b).toCore = (set_render q c).toCore := by
      rw [set_render_toCore, set_render_toCore, h]
    have r := ih (set_render p b) (set_render q c) v w h'
    simp only [run, exec]
    exact ⟨r.1, by simp only [List.nil_append]; exact r.2⟩
  | other o _ ih =>
    intro p q v w h
    have e := exec_core o p q v w h
    have r := ih (exec o p v).1 (exec o q w).1 (exec o p v).2.1 (exec o q w).2.1 e.1
    simp only [run]
    exact ⟨r.1, by rw [e.2, r.2]⟩

/-- `set_render` with the switch decided by `f`. -/
def Op.mapRender (f : Bool → Bool) : Op → Op
  | .set_render b => .set_render (f b)
  | o => o

theorem sameButRender_map (f : Bool → Bool) : ∀ os : List Op, SameButRender os (os.map (Op.mapRender f))
  | [] => .nil
  | o :: os => by
    cases o with
    | set_render b => exact .render b (f b) (sameButRender_map f os)
    | _ => exact .other _ (sameButRender_map f os)

/-- Rendering is irrelevant to the machine: a run, and the same run with the render switch of the
start state and of every `set_render` chosen otherwise (for instance all off: headless), end with
the same machine-visible state and return the same values. -/
theorem render_irrelevant (os : List Op) (f : Bool → Bool) (p : Ppu) (r : Bool) (v w : Video) :
    (run os p v).1.toCore = (run (os.map (Op.mapRender f)) { p with render := r } w).1.toCore ∧
    (run os p v).2.2 = (run (os.map (Op.mapRender f)) { p with render := r } w).2.2 :=
  run_core (sameButRender_map f os) p _ v w rfl

end Ratboy.Ppu
