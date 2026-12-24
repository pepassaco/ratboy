# APU semantics

Code: `crates/apu`. Two cores behind `apu::Apu`:

| Core | Where | Follows | Licence of origin |
|---|---|---|---|
| `Apu::Gambatte` (default) | `src/gsr*` | Gambatte-Speedrun r717 `libgambatte/src/sound*` | GPL-2.0-only |
| `Apu::Hardware` | `src/hw*` | SameBoy `Core/apu.c`; passes more of SameSuite | MIT |

r717 is the reference emulator, so it is the default. The hardware core exists because
SameSuite (measured on real CGBs) shows behaviour r717 does not have. It is selected with
`Apu::hardware(model, wave_ram)` / `Apu::hardware_post_boot(cgb)`; the console has no `PowerOn`
field for it yet (docs/interfaces.md, Requests).

## The default core

- One step per 2 dots (2^21 Hz). The APU keeps its own clock `cc` modulo $8000; length, envelope
  and sweep events are times on it (r717 `PSG::accumulateChannels`, the units' `counter_`).
- There is no frame sequencer stepped by DIV: `div_reset` moves `cc` (r717 `PSG::divReset`).
- Speed switches follow `PSG::speedChange` and memory.cpp `stop` step for step (`set_double_speed`),
  including the parity of `lastUpdate_` (`lu_odd`). The console must call `div_reset` and then
  `set_double_speed` right after the access of STOP's second byte, before that M-cycle's ticks.
- `Apu::run(dots)` (`gsr/run.rt`) equals `dots` calls of `tick`.
- NR52 off writes 0 to NR10-NR51, so length counters end at their maximum, on the DMG too.
  NR52 on resets `cc`'s upper bits and the generators (`PSG::reset`).
- NR43 writes clock the noise generator at once (r717's "Mickey fix", PR 27). After such a write the
  register shifts even while the channel is off.
- Revisions are not modelled: only DMG and CGB differ.
- PCM12/PCM34 do not exist in r717; `pcm12`/`pcm34` give the generators' digital outputs.
- `Levels::mix` sums as r717 does: each routed channel with its DAC on adds (2d - 15)(volume + 1).

### Post-boot state

r717 requires a boot ROM. `post_boot` replays the boot ROM's sound writes on a power-on APU; the
generators' phase and `cc` after the real boot are not reproduced (UNPINNED).

## Tests

Unit tests: `src/tests.rt` (default core), `src/hw/tests.rt` (hardware core). The pinned Rattle
build does not run them; they were run by compiling a copy with `rustc --test` with the dialect
attributes removed.

Hardware: Gambatte hwtests `sound/` and `speedchange/`, blargg `dmg_sound` / `cgb_sound`,
SameSuite `apu/`.

## Unpinned or not modelled

- Where two of a channel's events fall on the same step as a CPU access, r717 handles only one before
  the access; here both happen. These event times cannot coincide in normal running.
- DAC fade, high-pass filter, VIN: analog.

## Hardware core

Ported from SameBoy before the reference policy changed. Its unit tests name their sources.
Unpinned there: the wave RAM byte picked by the CPU address bus or PC in two CGB cases,
revision-specific NR43 glitch patterns, `NR10_CORRUPTION` (instance specific).
