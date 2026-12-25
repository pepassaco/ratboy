/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BodyLaws
import RatboyModel.Machine.ReachReady
import RatboyModel.Quick.LeaveHalt
/-! # good-body's `Pre` on reachable consoles

`pre_of`: machine-link's `Reach.Sane`, run-thm's `RunInv`, the LY event within 4 dots and clock room
give `BodyLaws.Pre` (its `young` and `near` are `Link.Real.ready_of`'s). The fields of `Pre`
do not read the sound unit or the tick phase (`pre_swap`). -/

namespace Ratboy.Quick.QuickPre

open Ratboy.Gb Ratboy.Machine Ratboy.Ppu

abbrev A := Ratboy.Apu.Apu

theorem pre_of (g : Gb Ppu.Unit A) (s : Reach.Sane g) (r : ReachRun.RunInv g)
    (ly : GoodLy.G 4 g.ppu) (room : g.ppu.ppu.cc.toNat + 8 < Behind.ROOM) : BodyLaws.Pre g :=
  have rd := Link.Real.ready_of g s r
  { room := room, ly := ly, inv := s.inv, young := rd.young,
    near := fun h => rd.near (by rw [Link.Real.body_ds_real]; exact h) }

theorem sane_swap (g : Gb Ppu.Unit A) (a : A) (ph : UInt8) (s : Reach.Sane g) :
    Reach.Sane { g with apu := a, tick_phase := ph } :=
  { inv := ⟨s.inv.halted, s.inv.ack, s.inv.rom, s.inv.step, s.inv.fetch⟩, flag := s.flag, idle := s.idle, pending := s.pending, serial := s.serial, clock := s.clock }

theorem run_swap (g : Gb Ppu.Unit A) (a : A) (ph : UInt8) (s : ReachRun.RunInv g) :
    ReachRun.RunInv { g with apu := a, tick_phase := ph } :=
  { stp := s.stp, cpy := s.cpy, yng := s.yng, hst := s.hst }

/-- On a console whose PPU halt flag is the CPU's (`FlagOk`), `tail` changes nothing. -/
theorem tail_eq (g : Gb Ppu.Unit A) (f : Reach.FlagOk g) : Assembly.tail g = g := by
  unfold Assembly.tail
  unfold Reach.FlagOk at f
  rw [← f]
  rfl

/-- **`Pre` for the behind M-cycle**: on a reachable console below the tick bound, with the sound unit
and the tick phase replaced. -/
theorem pre_ok (g : Gb Ppu.Unit A) (a : A) (ph : UInt8) (s : Reach.Sane g) (r : ReachRun.RunInv g)
    (ly : GoodLy.G 4 g.ppu) (ht : g.counters.ticks.toNat < 2 ^ 59 - 2 ^ 18) :
    BodyLaws.Pre (Assembly.tail { g with apu := a, tick_phase := ph }) := by
  have s' := sane_swap g a ph s
  rw [tail_eq _ s'.flag]
  have c : (DmaPpu.cc g.ppu).toNat ≤ 2 * g.counters.ticks.toNat + 300000 := s.clock
  have c' : g.ppu.ppu.cc.toNat ≤ 2 * g.counters.ticks.toNat + 300000 := c
  exact pre_of _ s' (run_swap g a ph r) ly (by show g.ppu.ppu.cc.toNat + 8 < 2 ^ 60; omega)

/-- `leave_halt`'s clearing keeps `RunInv`. -/
theorem run_cleared (g : Gb Ppu.Unit A) (r : ReachRun.RunInv g) : ReachRun.RunInv (LeaveHalt.cleared g) := by
  unfold LeaveHalt.cleared
  cases hw : g.hdma.was_halted
  · exact ⟨r.stp, r.cpy, r.yng, r.hst⟩
  · refine ⟨r.stp, r.cpy, fun c => ?_, r.hst⟩
    have e := congrArg Hdma.was_halted (r.yng c).2.2.2.1
    rw [hw] at e
    simp at e

end Ratboy.Quick.QuickPre
