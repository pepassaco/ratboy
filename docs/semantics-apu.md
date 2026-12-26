# APU semantics

Code: `crates/apu`. One behaviour. The sound core is derived from Gambatte-Speedrun r717
(`libgambatte/src/sound*`, GPL-2.0-only), which matches the CGB-C / DMG measurements of Gambatte's
hwtests; where hardware research says otherwise, ratboy follows the hardware (below, and
docs/oracle.md "Known expected differences").

## The model

- One step per 2 dots (2^21 Hz). The APU keeps its own clock `cc` modulo $8000; length, envelope
  and sweep events are times on it (r717 `PSG::accumulateChannels`, the units' `counter_`).
- There is no frame sequencer stepped by DIV: `div_reset` moves `cc` (r717 `PSG::divReset`).
- Speed switches follow `PSG::speedChange` and memory.cpp `stop` step for step (`set_double_speed`),
  including the parity of `lastUpdate_` (`lu_odd`). The console must call `div_reset` and then
  `set_double_speed` right after the access of STOP's second byte, before that M-cycle's ticks.
- `Apu::run(dots)` (`gsr/run.rt`) equals `dots` calls of `tick`.
- NR52 off writes 0 to NR10-NR51 (duty bits included). On a CGB the length counters end at their
  zero (gbdev wiki "Gameboy sound hardware", "Differences"; r717 refills them). On a DMG they keep their values and can still be written while off (Pan Docs
  NR52; gbdev wiki "Gameboy sound hardware"); this differs from r717 and no test ROM decides it.
  NR52 on resets `cc`'s upper bits and the generators (`PSG::reset`).
- The noise generator follows the DMG-CPU B netlist (https://github.com/msinger/dmg-sim), not r717:
  a prescaler loaded from NR43 bits 0-2 steps a free-running 14-bit counter that only APU power resets,
  and the register shifts when the counter bit NR43 bits 4-7 select rises (none for 14 and 15). A
  trigger reloads the prescaler, not the counter; an NR43 write does not restart it. The CGB is modelled
  the same; the extra clocks reported on CGB-C (SameBoy issue 397) are UNPINNED and not modelled.
- Revisions are not modelled: only DMG and CGB differ.
- PCM12/PCM34 do not exist in r717; `pcm12`/`pcm34` give the generators' digital outputs, except
  for the pulse glitch below.
- Where SameSuite's CGB-C test differs from r717 (pulse channels):
  - A frequency the CPU writes (NR13/NR14, NR23/NR24) up to two APU steps after the duty counter
    reloaded still goes into that reload.
  - PCM12 reads a pulse channel as 0 for two APU steps (one 1 MHz period) after its output rises.
    SameSuite's apu/README says CGB-C and older glitch channels 4 too; that is not modelled
    (no applicable test).
- `Levels::mix` sums as r717 does: each routed channel with its DAC on adds (2d - 15)(volume + 1).

### Post-boot state

r717 requires a boot ROM. `post_boot` (`gsr/boot.rt`, `boot_handover`) takes a power-on unit to the
state a run of the real DMG-B or CGB boot ROM leaves at $0100: the chime's registers, its envelope
faded to volume 0 with channel 1 still on, channel 1's phase, the noise counter, `cc`, and on a CGB
the boot ROM's wave RAM (tests/test_apu_handover.py compares the two states). `boot_handover_after`
adds the extra time a boot takes with some cartridge headers.

On the Game Boy Advance family (`ApuModel::Agb`, `--model agb`) wave RAM cannot be reached while
channel 3 plays: reads return $FF and writes are ignored (`Gsr::wave_ram_index`; Pan Docs "Audio
Registers", from SameSuite apu/channel_3/channel_3_wave_ram_locked_write.asm). No measurement of an
AGB on disk pins it (UNPINNED); tests/test_hw_agb.py checks the documented behaviour.

## Tests

Unit tests: `src/tests.rt`. The pinned Rattle
build does not run them; they were run by compiling a copy with `rustc --test` with the dialect
attributes removed.

Hardware: Gambatte hwtests `sound/` and `speedchange/`, blargg `dmg_sound` / `cgb_sound`,
SameSuite `apu/`.

Directed tests: tests/test_hw_apu.py, test_apulength.py, test_apu_handover.py.

Every applicable case passes (tests/expected/{gambatte,blargg,samesuite,age}.txt is the list).

SameSuite's apu/README: CPU CGB C passes the channel 3 tests and the non-channel-specific ones and
fails most channel 1, 2 and 4 tests, without saying which. Of those, only
`channel_1_freq_change_timing-cgb0BC` is written for this revision, so it is the only one that
applies (tests/applicability.txt). On the DMG, `div_write_trigger` and `div_write_trigger_10` apply.

## Unpinned or not modelled

- The two pulse rules above on channel 2, and the frequency rule on the DMG.
- Where two of a channel's events fall on the same step as a CPU access, r717 handles only one before
  the access; here both happen. These event times cannot coincide in normal running.
- DAC fade, high-pass filter, VIN: analog.
