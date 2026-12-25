/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.HaltLcd
import RatboyModel.Ppu.FlagLcd
import RatboyModel.Ppu.Port
/-! **`peek` does not read the halt flag**, with the HDMA event live: `Ppu.peek_halted`.
`cpu_halted` only decides whether `flag_hdma_video` raises the two HBlank flags, and the timing
core never reads those. -/

namespace Ratboy.Ppu
set_option maxHeartbeats 400000
attribute [local irreducible] Render.update Lcd.mem_event Lcd.update_loop Lcd.update
  Predict.predicted_next_xpos_time Lcd.next_mem_event Lycnt.ly_event

/-- `q` is `p` up to the halt flag and the two HBlank flags. -/
def Sim (p q : Core) : Prop := ∃ (b : Bool) (h : HF), q = setF h (setH b p)

namespace Sim

variable {p q : Core}

theorem of_setH (b : Bool) (p : Core) : Sim p (setH b p) := ⟨b, ⟨p.hdma_request, p.hblank_edge⟩, rfl⟩

theorem setF_both (s : Sim p q) (x y : HF) : Sim (setF x p) (setF y q) := by
  obtain ⟨b, h, rfl⟩ := s
  exact ⟨b, y, rfl⟩

theorem lcdc (s : Sim p q) : q.lcdc = p.lcdc := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem ly (s : Sim p q) : q.ly = p.ly := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem cc (s : Sim p q) : q.cc = p.cc := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem cgb (s : Sim p q) : q.cgb = p.cgb := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem ds (s : Sim p q) : q.ds = p.ds := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem ev_ly (s : Sim p q) : q.ev_ly = p.ev_ly := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem next_m0_time (s : Sim p q) : q.next_m0_time = p.next_m0_time := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem last_m0_time (s : Sim p q) : q.last_m0_time = p.last_m0_time := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem ly_time (s : Sim p q) : q.ly_time = p.ly_time := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem vram (s : Sim p q) : q.vram = p.vram := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem vram_bank (s : Sim p q) : q.vram_bank = p.vram_bank := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem oam (s : Sim p q) : q.oam = p.oam := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem extra_oam (s : Sim p q) : q.extra_oam = p.extra_oam := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem oam_dma (s : Sim p q) : q.oam_dma = p.oam_dma := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem bg_pal (s : Sim p q) : q.bg_pal = p.bg_pal := by obtain ⟨b, h, rfl⟩ := s; rfl
theorem obj_pal (s : Sim p q) : q.obj_pal = p.obj_pal := by obtain ⟨b, h, rfl⟩ := s; rfl

theorem render (s : Sim p q) (t : UInt64) : Sim (Render.update p t) (Render.update q t) := by
  obtain ⟨b, h, rfl⟩ := s
  rw [Render.update_hf, Render.update_halt]
  exact ⟨b, h, rfl⟩

theorem predict (s : Sim p q) (x : UInt32) :
    Sim (Predict.predicted_next_xpos_time p x).1 (Predict.predicted_next_xpos_time q x).1 ∧
    (Predict.predicted_next_xpos_time q x).2 = (Predict.predicted_next_xpos_time p x).2 := by
  obtain ⟨b, h, rfl⟩ := s
  rw [Predict.predicted_next_xpos_time_hf, Predict.predicted_next_xpos_time_halt]
  exact ⟨⟨b, h, rfl⟩, rfl⟩

theorem next_mem_event (s : Sim p q) : Lcd.next_mem_event q = Lcd.next_mem_event p := by
  obtain ⟨b, h, rfl⟩ := s
  rw [Lcd.next_mem_event_hf, Lcd.next_mem_event_halt]

theorem ly_event (s : Sim p q) : Sim (Lycnt.ly_event p) (Lycnt.ly_event q) := by
  obtain ⟨b, h, rfl⟩ := s
  rw [Lycnt.ly_event_hf, Lycnt.ly_event_halt]
  exact ⟨b, h, rfl⟩

theorem set_ev (s : Sim p q) (i : Nat) (v : UInt64) : Sim (Lcd.set_ev p i v) (Lcd.set_ev q i v) := by
  obtain ⟨b, h, rfl⟩ := s
  exact ⟨b, h, rfl⟩

theorem with_next_m0 (s : Sim p q) (t : UInt64) :
    Sim { p with next_m0_time := t } { q with next_m0_time := t } := by
  obtain ⟨b, h, rfl⟩ := s
  exact ⟨b, h, rfl⟩

theorem with_ev_ly (s : Sim p q) : Sim { p with ev_ly := p.ly_time } { q with ev_ly := q.ly_time } := by
  obtain ⟨b, h, rfl⟩ := s
  exact ⟨b, h, rfl⟩

theorem flag_hdma_video (s : Sim p q) : Sim (Lcd.flag_hdma_video p) (Lcd.flag_hdma_video q) := by
  have key : ∀ x : Core, ∃ h : HF, Lcd.flag_hdma_video x = setF h x := by
    intro x
    unfold Lcd.flag_hdma_video
    split
    · exact ⟨⟨true, true⟩, rfl⟩
    · exact ⟨⟨x.hdma_request, x.hblank_edge⟩, rfl⟩
  obtain ⟨x, ex⟩ := key p
  obtain ⟨y, ey⟩ := key q
  rw [ex, ey]
  exact s.setF_both x y

theorem mem_event (s : Sim p q) (idx : Nat) (t : UInt64) :
    Sim (Lcd.mem_event p idx t) (Lcd.mem_event q idx t) := by
  by_cases hi : idx = 5
  · subst hi
    have e : ∀ x : Core, Lcd.mem_event x 5 t =
        Lcd.set_ev { (Predict.predicted_next_xpos_time (Lcd.flag_hdma_video x) 167).1 with
          next_m0_time := (Predict.predicted_next_xpos_time (Lcd.flag_hdma_video x) 167).2 } EV_HDMA
          (Predict.predicted_next_xpos_time (Lcd.flag_hdma_video x) 167).2 := by
      intro x
      with_unfolding_all rfl
    rw [e, e]
    obtain ⟨s1, v1⟩ := s.flag_hdma_video.predict 167
    rw [v1]
    exact (s1.with_next_m0 _).set_ev _ _
  · obtain ⟨b, h, rfl⟩ := s
    rw [Lcd.mem_event_hf _ _ _ _ hi, Lcd.mem_event_halt _ _ _ _ hi]
    exact ⟨b, h, rfl⟩

theorem update_loop (cc : UInt64) (fuel : Nat) {p q : Core} (s : Sim p q) :
    Sim (Lcd.update_loop fuel p cc) (Lcd.update_loop fuel q cc) := by
  induction fuel generalizing p q with
  | zero => simp only [Lcd.update_loop]; exact s
  | succ fuel ih =>
    unfold Lcd.update_loop
    simp only [s.next_mem_event, s.ev_ly]
    generalize Lcd.next_mem_event p = me
    by_cases h1 : p.ev_ly ≤ me.1
    · simp only [h1, if_true]
      split
      · exact s
      · have s1 := (s.render p.ev_ly).ly_event
        exact ih s1.with_ev_ly
    · simp only [h1, if_false]
      split
      · exact s
      · exact ih ((s.render me.1).mem_event me.2 me.1)

theorem update (s : Sim p q) (cc : UInt64) : Sim (Lcd.update p cc) (Lcd.update q cc) := by
  unfold Lcd.update
  rw [s.lcdc]
  split
  · exact s
  · exact (update_loop cc 10000 s).render cc

end Sim

/-- Results that agree: related states, equal values. -/
def SimR {α : Type} (r s : Core × α) : Prop := Sim r.1 s.1 ∧ s.2 = r.2

theorem SimR.mk {α : Type} {p q : Core} (s : Sim p q) {a b : α} (h : b = a) : SimR (p, a) (q, b) := ⟨s, h⟩

theorem SimR.ite {α : Type} {c : Prop} [Decidable c] {x y x' y' : Core × α}
    (hx : SimR x x') (hy : SimR y y') : SimR (if c then x else y) (if c then x' else y') := by
  split <;> assumption

section
variable {p q : Core}

theorem m0_time_sim (s : Sim p q) (cc : UInt64) :
    SimR (Lcd.m0_time_of_current_line p cc) (Lcd.m0_time_of_current_line q cc) := by
  have key : ∀ x : Core, Lcd.m0_time_of_current_line x cc =
      (let y := if cc ≥ x.next_m0_time then
          { (Predict.predicted_next_xpos_time (Lcd.update x cc) 167).1 with
            next_m0_time := (Predict.predicted_next_xpos_time (Lcd.update x cc) 167).2 }
        else x
       (y, if y.next_m0_time < y.ly_time then y.next_m0_time else y.last_m0_time)) := fun _ => rfl
  have s' : Sim (if cc ≥ p.next_m0_time then
        { (Predict.predicted_next_xpos_time (Lcd.update p cc) 167).1 with
          next_m0_time := (Predict.predicted_next_xpos_time (Lcd.update p cc) 167).2 }
      else p)
      (if cc ≥ q.next_m0_time then
        { (Predict.predicted_next_xpos_time (Lcd.update q cc) 167).1 with
          next_m0_time := (Predict.predicted_next_xpos_time (Lcd.update q cc) 167).2 }
      else q) := by
    rw [s.next_m0_time]
    split
    · obtain ⟨s1, v1⟩ := (s.update cc).predict 167
      rw [v1]
      exact s1.with_next_m0 _
    · exact s
  rw [key p, key q]
  refine ⟨s', ?_⟩
  dsimp only
  rw [s'.next_m0_time, s'.ly_time, s'.last_m0_time]

theorem vram_readable_sim (s : Sim p q) (cc : UInt64) :
    SimR (Lcd.vram_readable p cc) (Lcd.vram_readable q cc) := by
  have u := s.update cc
  unfold Lcd.vram_readable
  dsimp only
  generalize Lcd.update p cc = x at u ⊢
  generalize Lcd.update q cc = y at u ⊢
  have e1 : Lcd.inactive y = Lcd.inactive x := by obtain ⟨b, h, rfl⟩ := u; rfl
  have e2 : Lycnt.line_cycles y cc = Lycnt.line_cycles x cc := by obtain ⟨b, h, rfl⟩ := u; rfl
  have e3 : Lcd.dsu y = Lcd.dsu x := by obtain ⟨b, h, rfl⟩ := u; rfl
  have e4 : Lcd.cgbu y = Lcd.cgbu x := by obtain ⟨b, h, rfl⟩ := u; rfl
  have m := m0_time_sim u cc
  simp only [u.lcdc, u.ly, e1, e2, e3, e4]
  refine SimR.ite (.mk u rfl) (SimR.ite (.mk u rfl) (SimR.ite (.mk u rfl) (.mk m.1 ?_)))
  rw [m.2]

theorem oam_readable_sim (s : Sim p q) (cc : UInt64) :
    SimR (Lcd.oam_readable p cc) (Lcd.oam_readable q cc) := by
  have u := s.update cc
  have e0 : Lcd.inactive q = Lcd.inactive p := by obtain ⟨b, h, rfl⟩ := s; rfl
  unfold Lcd.oam_readable
  dsimp only
  simp only [s.lcdc, e0]
  refine SimR.ite (.mk s rfl) ?_
  generalize Lcd.update p cc = x at u ⊢
  generalize Lcd.update q cc = y at u ⊢
  have e2 : Lycnt.line_cycles y cc = Lycnt.line_cycles x cc := by obtain ⟨b, h, rfl⟩ := u; rfl
  have e3 : Lcd.dsu y = Lcd.dsu x := by obtain ⟨b, h, rfl⟩ := u; rfl
  have m := m0_time_sim u cc
  simp only [u.ly, e2, e3]
  refine SimR.ite (.mk u rfl) (SimR.ite (.mk u rfl) (.mk m.1 ?_))
  rw [m.2]

theorem cgbp_sim (s : Sim p q) (cc : UInt64) :
    SimR (Lcd.cgbp_accessible p cc) (Lcd.cgbp_accessible q cc) := by
  have u := s.update cc
  unfold Lcd.cgbp_accessible
  dsimp only
  generalize Lcd.update p cc = x at u ⊢
  generalize Lcd.update q cc = y at u ⊢
  have e1 : Lcd.inactive y = Lcd.inactive x := by obtain ⟨b, h, rfl⟩ := u; rfl
  have e2 : Lycnt.line_cycles y cc = Lycnt.line_cycles x cc := by obtain ⟨b, h, rfl⟩ := u; rfl
  have e3 : Lcd.dsu y = Lcd.dsu x := by obtain ⟨b, h, rfl⟩ := u; rfl
  have m := m0_time_sim u cc
  simp only [u.lcdc, u.ly, e1, e2, e3]
  refine SimR.ite (.mk u rfl) (SimR.ite (.mk u rfl) (.mk m.1 ?_))
  rw [m.2]

/-- The part of `get_stat` after the catch-up: `x` the caught-up state, `r` the mode 0 time. -/
def statOf (x : Core) (lyc : UInt8) (cc : UInt64) (r : Core × UInt64) : Core × UInt8 :=
  let t := Lcd.time_to_next_ly x cc
  let line : Int64 := 456 - (if x.ds then t >>> (1 : Int64) else t)
  let frame : Int64 := x.ly.toUInt64.toInt64 * 456 + line
  let vstart : Int64 := (VRES * 456).toInt64
  let fend : Int64 := FRAME_CYCLES.toInt64
  let in_vblank := frame ≥ vstart - 3 && frame < fend - 3
  let in_m2 := line < 77 || line ≥ 456 - 3
  let p := r.1
  let stat : UInt8 :=
    if in_vblank then
      if frame ≥ vstart - 2 && frame < fend - 4 + (Lcd.dsu p).toInt64 then 1 else 0
    else if in_m2 then
      if !Sprites.inactive_after_enable p (cc + 1) then 2 else 0
    else if cc + 2 < r.2 && !Sprites.inactive_after_enable p (cc + 1) then 3 else 0
  let c := Lcd.lyc_cmp_ly p cc
  (p, if lyc == c.1 && c.2 > 2 then stat ||| 0x04 else stat)

/-- Whether `get_stat` needs the mode 0 time. -/
def statNeedsM0 (x : Core) (cc : UInt64) : Bool :=
  let t := Lcd.time_to_next_ly x cc
  let line : Int64 := 456 - (if x.ds then t >>> (1 : Int64) else t)
  let frame : Int64 := x.ly.toUInt64.toInt64 * 456 + line
  let vstart : Int64 := (VRES * 456).toInt64
  let fend : Int64 := FRAME_CYCLES.toInt64
  let in_vblank := frame ≥ vstart - 3 && frame < fend - 3
  let in_m2 := line < 77 || line ≥ 456 - 3
  !in_vblank && !in_m2

theorem get_stat_eq (p : Core) (lyc : UInt8) (cc : UInt64) :
    Lcd.get_stat p lyc cc =
      if (p.lcdc &&& 0x80 == 0) = true then (p, 0)
      else statOf (Lcd.update p cc) lyc cc
        (if statNeedsM0 (Lcd.update p cc) cc = true then Lcd.m0_time_of_current_line (Lcd.update p cc) cc
          else (Lcd.update p cc, 0)) := by
  with_unfolding_all rfl

theorem statOf_sim {x y : Core} (u : Sim x y) (lyc : UInt8) (cc : UInt64) {r s : Core × UInt64}
    (m : SimR r s) : SimR (statOf x lyc cc r) (statOf y lyc cc s) := by
  obtain ⟨x1, x2⟩ := r
  obtain ⟨y1, y2⟩ := s
  obtain ⟨⟨b, h, e⟩, e2⟩ := m
  dsimp only at e e2
  subst e e2
  obtain ⟨b', h', rfl⟩ := u
  exact ⟨⟨b, h, rfl⟩, rfl⟩

theorem get_stat_sim (s : Sim p q) (lyc : UInt8) (cc : UInt64) :
    SimR (Lcd.get_stat p lyc cc) (Lcd.get_stat q lyc cc) := by
  have u := s.update cc
  rw [get_stat_eq, get_stat_eq]
  simp only [s.lcdc]
  refine SimR.ite (.mk s rfl) (statOf_sim u lyc cc ?_)
  have e : statNeedsM0 (Lcd.update q cc) cc = statNeedsM0 (Lcd.update p cc) cc := by
    generalize Lcd.update p cc = x at u ⊢
    generalize Lcd.update q cc = y at u ⊢
    obtain ⟨b, h, rfl⟩ := u
    rfl
  rw [e]
  exact SimR.ite (m0_time_sim u cc) (.mk u rfl)

theorem get_ly_sim (s : Sim p q) (cc : UInt64) :
    SimR (Lcd.get_ly_reg p cc) (Lcd.get_ly_reg q cc) := by
  unfold Lcd.get_ly_reg
  dsimp only
  simp only [s.lcdc, s.ly_time]
  refine SimR.ite (.mk s rfl) ?_
  have u : Sim (if cc ≥ p.ly_time then Lcd.update p cc else p)
      (if cc ≥ p.ly_time then Lcd.update q cc else q) := by
    split
    · exact s.update cc
    · exact s
  refine .mk u ?_
  generalize (if cc ≥ p.ly_time then Lcd.update p cc else p) = x at u ⊢
  generalize (if cc ≥ p.ly_time then Lcd.update q cc else q) = y at u ⊢
  obtain ⟨b, h, rfl⟩ := u
  rfl

theorem read_color_sim (s : Sim p q) (bg : Bool) (cc : UInt64) :
    SimR (Lcd.read_color p bg cc) (Lcd.read_color q bg cc) := by
  have m := cgbp_sim s cc
  unfold Lcd.read_color
  dsimp only
  simp only [s.cgb, m.2]
  refine SimR.ite (.mk s rfl) (SimR.ite (.mk m.1 rfl) (SimR.ite (.mk m.1 ?_) (.mk m.1 ?_)))
  · have e : (Lcd.cgbp_accessible q cc).1.io_bcps = (Lcd.cgbp_accessible p cc).1.io_bcps := by
      obtain ⟨b, h, e⟩ := m.1; rw [e]; rfl
    rw [m.1.bg_pal, e]
  · have e : (Lcd.cgbp_accessible q cc).1.io_ocps = (Lcd.cgbp_accessible p cc).1.io_ocps := by
      obtain ⟨b, h, e⟩ := m.1; rw [e]; rfl
    rw [m.1.obj_pal, e]

theorem read_reg_sim (s : Sim p q) (addr : UInt16) (cc : UInt64) :
    (Lcd.read_reg q addr cc).2 = (Lcd.read_reg p addr cc).2 := by
  have g : (Lcd.get_stat q q.io_lyc cc).2 = (Lcd.get_stat p p.io_lyc cc).2 ∧ q.io_stat = p.io_stat := by
    have e : q.io_lyc = p.io_lyc := by obtain ⟨b, h, rfl⟩ := s; rfl
    rw [e]
    exact ⟨(get_stat_sim s _ cc).2, by obtain ⟨b, h, rfl⟩ := s; rfl⟩
  by_cases h0 : addr = 0xFF40
  · subst h0
    show q.io_lcdc = p.io_lcdc
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h1 : addr = 0xFF41
  · subst h1
    show q.io_stat ||| (Lcd.get_stat q q.io_lyc cc).2 = p.io_stat ||| (Lcd.get_stat p p.io_lyc cc).2
    rw [g.1, g.2]
  by_cases h2 : addr = 0xFF42
  · subst h2
    show q.io_scy = p.io_scy
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h3 : addr = 0xFF43
  · subst h3
    show q.io_scx = p.io_scx
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h4 : addr = 0xFF44
  · subst h4
    exact (get_ly_sim s cc).2
  by_cases h5 : addr = 0xFF45
  · subst h5
    show q.io_lyc = p.io_lyc
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h6 : addr = 0xFF46
  · subst h6
    show q.io_dma = p.io_dma
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h7 : addr = 0xFF47
  · subst h7
    show q.io_bgp = p.io_bgp
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h8 : addr = 0xFF48
  · subst h8
    show q.io_obp0 = p.io_obp0
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h9 : addr = 0xFF49
  · subst h9
    show q.io_obp1 = p.io_obp1
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h10 : addr = 0xFF4A
  · subst h10
    show q.io_wy = p.io_wy
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h11 : addr = 0xFF4B
  · subst h11
    show q.io_wx = p.io_wx
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h12 : addr = 0xFF4F
  · subst h12
    show q.io_vbk = p.io_vbk
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h13 : addr = 0xFF68
  · subst h13
    show q.io_bcps = p.io_bcps
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h14 : addr = 0xFF6A
  · subst h14
    show q.io_ocps = p.io_ocps
    obtain ⟨b, h, rfl⟩ := s; rfl
  by_cases h15 : addr = 0xFF69
  · subst h15
    exact (read_color_sim s true cc).2
  by_cases h16 : addr = 0xFF6B
  · subst h16
    exact (read_color_sim s false cc).2
  by_cases h17 : addr = 0xFF6C
  · subst h17
    show q.io_opri = p.io_opri
    obtain ⟨b, h, rfl⟩ := s; rfl
  have d : ∀ x : Core, Lcd.read_reg x addr cc = (x, 0xFF) := by
    intro x
    unfold Lcd.read_reg Lcd.read_reg.match_1
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, dite_false]
  rw [d q, d p]

theorem cpu_read_sim (s : Sim p q) (addr : UInt16) :
    (Lcd.cpu_read q addr).2 = (Lcd.cpu_read p addr).2 := by
  unfold Lcd.cpu_read
  dsimp only
  rw [s.cc]
  split
  · have m := vram_readable_sim s p.cc
    rw [m.2]
    split
    · rfl
    · have e : Lcd.vram_index (Lcd.vram_readable q p.cc).1 addr =
          Lcd.vram_index (Lcd.vram_readable p p.cc).1 addr := by
        simp only [Lcd.vram_index, m.1.vram_bank, m.1.vram]
      dsimp only
      rw [e, m.1.vram]
  · split
    · have m := oam_readable_sim s p.cc
      rw [m.2, m.1.oam_dma]
      split
      · rfl
      · dsimp only
        rw [m.1.oam, m.1.extra_oam]
    · exact read_reg_sim s addr p.cc

end

/-- **`peek` does not read the halt flag.** -/
theorem peek_halted (p : Ppu) (b : Bool) (a : UInt16) :
    Ppu.peek (Ppu.set_halted p b) a = Ppu.peek p a :=
  cpu_read_sim (Sim.of_setH b p.toCore) a

/-- `peek_halted` through the console's port. -/
theorem peek_halted_unit (u : Unit) (b : Bool) (a : UInt16) :
    Ratboy.Gb.PpuPort.peek (Ratboy.Gb.DmaPpu.set_halted u b) a = Ratboy.Gb.PpuPort.peek u a :=
  peek_halted u.ppu b a

end Ratboy.Ppu
