/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Load.LoadCheck
/-! Loaded save states (`Quick/LoadState.lean`, `Load/*.lean`): the loader's reachable-state check
is exactly the invariant of a loaded state, every state a run reaches passes it, and quick = cycle
and the whole-machine link hold from every accepted state. -/

#print axioms Ratboy.Load.wf_ok_iff
#print axioms Ratboy.Load.ly_near_iff
#print axioms Ratboy.Load.good_ok_iff
#print axioms Ratboy.Load.console_ok_iff
#print axioms Ratboy.Load.load_ok_iff
#print axioms Ratboy.Load.saved_passes
#print axioms Ratboy.Load.quick_eq_cycle_loaded
#print axioms Ratboy.Load.cycle_eq_quick_loaded
#print axioms Ratboy.Load.run_link_loaded
#print axioms Ratboy.Quick.LoadState.load_inv_start
#print axioms Ratboy.Quick.LoadState.load_inv_cycle
#print axioms Ratboy.Quick.LoadState.load_inv_run
#print axioms Ratboy.Quick.LoadState.sane_first_load
#print axioms Ratboy.Quick.LoadState.quick_eq_cycle_load
#print axioms Ratboy.Quick.LoadState.cycle_eq_quick_load
#print axioms Ratboy.Quick.LoadState.run_link_load
