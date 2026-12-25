/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.GoodPpu
/-! The renderer timing after `Lcd.update p c` with `c` at most 2 ahead of the clock (`sync_ahead`, and
the LCD reads and writes at the clock): `Tm` holds again at the unchanged clock. -/

namespace Ratboy.Ppu.GoodDot
open Ratboy.Ppu Ratboy.Ppu.CatchUp

theorem tm_sync {c : UInt64} {B : Nat} {q : Core} (L : LI c B q) (hB : B ≤ q.cc.toNat + 456 * stepN q + 8)
    (hds2 : q.ds = true → 2 ≤ c.toNat) (hc1 : q.cc.toNat ≤ c.toNat) (hc2 : c.toNat ≤ q.cc.toNat + 2) (hly : c.toNat < q.ly_time.toNat)
    (hev : ∀ i < NUM_EVENTS, c.toNat < (q.evAt i).toNat) (x : Core)
    (x1 : x.now = (Render.update q c).now) (x2 : x.cycles = (Render.update q c).cycles)
    (x3 : x.cc = (Render.update q c).cc) (x4 : x.ly_time = (Render.update q c).ly_time)
    (x5 : x.ev = (Render.update q c).ev) (x6 : x.ds = (Render.update q c).ds)
    (x7 : x.lyc_time = (Render.update q c).lyc_time) : Tm x := by
  obtain ⟨hk, h1, h2, h3, h4, _, h6⟩ := li_final L hds2 hly hev
  obtain ⟨_, e2, _, e4, e5, e6, _, _⟩ := kept_fields hk
  have hlyc : x.evAt 3 = x.lyc_time := by
    rw [evAt_of_ev (x5.trans e4), x7, kept_lyc hk]; exact L.lyc
  have hsz : x.ev.size = 8 := by rw [x5, e4]; exact L.sz
  have hxs : stepN x = stepN q := by unfold stepN; rw [x6, e5]
  have hline : x.ly_time.toNat ≤ (x.evAt 3).toNat + 456 * stepN x := by
    rw [x4, e2, evAt_of_ev (x5.trans e4), hxs]; exact L.lyev
  have hcy : (x.now.toNat : Int) - stepN x * x.cycles.toInt ≤ x.cc.toNat + 2 ^ 18 * stepN x := by
    rw [x1, x2, x3, hxs, e6]; exact li_final_cyc L hds2 hly hev
  generalize hr : Render.update q c = r0 at hk h1 h2 h3 h4 h6 e2 e4 e5 e6 x1 x2 x3 x4 x5 x6
  rw [← x2] at h3 h4; rw [← x1] at h1 h2 h6 h4; rw [← x3] at e6; rw [← x4] at e2; rw [← x5] at e4
  rw [← x6] at e5
  have hs : stepN x = stepN q := by unfold stepN; rw [e5]
  have hss := stepN_cases q
  have hro := L.room
  have hsn := L.soon; have hbg := L.big
  refine ⟨by show x.cycles.toInt < 0; exact h3, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun i hi => ?_, ?_, hlyc, hsz, hline,
    fun hd => ?_, hcy, fun hd => ?_⟩
  · show (x.now.toNat : Int) - stepN x * x.cycles.toInt ≤ x.cc.toNat + 2 ^ 20
    rw [hs, e6]; omega
  · show x.now.toNat ≤ x.cc.toNat + 8; rw [e6]; omega
  · show x.cc.toNat ≤ x.now.toNat + 2; rw [e6]; rcases hss with y | y <;> rw [y] at h2 <;> omega
  · show x.cc.toNat ≤ x.ly_time.toNat; rw [e6, e2]; omega
  · show x.now.toNat < x.ly_time.toNat; rw [e2]; omega
  · show x.ly_time.toNat ≤ x.cc.toNat + 456 * stepN x + 8; rw [e6, e2, hs]; omega
  · show 6 * CatchUp.stepN x ≤ x.ly_time.toNat; rw [hs, e2]; exact hbg
  · intro hd; show x.now.toNat % 2 = x.ly_time.toNat % 2
    rw [e2]; exact h6 (by rw [← e5]; exact hd)
  · show x.now.toNat ≤ (x.evAt i).toNat
    rw [evAt_of_ev e4]; have := hev i hi; omega
  · intro _; show x.now.toNat ≤ x.cc.toNat + 8; rw [e6]; omega
  · have hq : q.ds = false := by rw [← e5]; exact hd
    have h1 : stepN q = 1 := by unfold stepN; rw [hq]; rfl
    have := L.soon1 hq
    show x.ly_time.toNat ≤ x.cc.toNat + 456 + 2; rw [e6, e2]; rw [h1] at hB; omega
  · show x.cc.toNat % 2 = x.ly_time.toNat % 2
    rw [e6, e2]; exact L.cpar (by rw [← e5]; exact hd)

end Ratboy.Ppu.GoodDot
