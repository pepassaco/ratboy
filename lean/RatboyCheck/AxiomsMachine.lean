/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Machine.Run
import RatboyModel.Machine.Save
import RatboyModel.Machine.Key
import RatboyModel.Machine.FrameStructure
import RatboyModel.Machine.Apu
import RatboyModel.Machine.Init
import RatboyModel.Machine.Frame
import RatboyModel.Machine.ConsoleFrame
/-! Axiom audit of the whole-machine theorems (`RatboyModel/Machine*.lean`), printed by
`lake build`. Only `propext` and `Quot.sound` may appear. -/

#print axioms Ratboy.Machine.cycle
#print axioms Ratboy.Machine.steps_congr
#print axioms Ratboy.Machine.outputs_congr
#print axioms Ratboy.Machine.steps_add
#print axioms Ratboy.Machine.run_append
#print axioms Ratboy.Machine.run_eq_steps
#print axioms Ratboy.Machine.off_and_on_eq
#print axioms Ratboy.Machine.power_cycle_eq
#print axioms Ratboy.Machine.power_cycle_forgets
#print axioms Ratboy.Machine.power_cycle_keeps_battery_ram
#print axioms Ratboy.Machine.run_powered
#print axioms Ratboy.Machine.cut_keeps_ram
#print axioms Ratboy.Machine.save_survives_iff
#print axioms Ratboy.Machine.key_sound
#print axioms Ratboy.Machine.key_sound_steps
#print axioms Ratboy.Machine.tick_dot
#print axioms Ratboy.Machine.tick_no_dot
#print axioms Ratboy.Machine.dot_frames
#print axioms Ratboy.Machine.vblanks_eq
#print axioms Ratboy.Machine.vblank_once
#print axioms Ratboy.Machine.cycle_ticks
#print axioms Ratboy.Machine.m_cycle_blind
#print axioms Ratboy.Machine.cycle_blind
#print axioms Ratboy.Machine.blind_holds
#print axioms Ratboy.Machine.equal_keys_same_future
#print axioms Ratboy.Machine.m_cycle_powered
#print axioms Ratboy.Machine.m_cycle_fixed
#print axioms Ratboy.Machine.cycle_powered
#print axioms Ratboy.Machine.cycle_files
#print axioms Ratboy.Machine.unit_vblank_once_quiet
#print axioms Ratboy.Machine.unit_vblank_once
#print axioms Ratboy.Machine.post_boot_vblank_once
