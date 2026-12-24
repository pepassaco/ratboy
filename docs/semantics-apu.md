# APU semantics

Code: `crates/apu`. One `Apu::tick` is a dot (2^22 Hz); the model steps at 2^21 Hz. Console
interface: docs/interfaces.md.

## Sources

- Pan Docs: https://gbdev.io/pandocs/Audio.html, /Audio_Registers.html, /Audio_details.html
- gbdev wiki, "Game Boy sound hardware": https://gbdev.gg8.se/wiki/articles/Gameboy_sound_hardware
- SameBoy `Core/apu.c`, `Core/timing.c`, `Core/memory.c` (MIT, Copyright (c) Lior Halphon):
  https://github.com/LIJI32/SameBoy. The sub-instruction timing (countdowns, delays, sweep adder,
  noise counter) is ported from it.
- Test ROMs: blargg `dmg_sound`, `cgb_sound`; SameSuite `apu/`.

## Behaviours and the unit test that pins each (`crates/apu/src/tests.rt`)

| Behaviour | Source | Unit test | Test ROM |
|---|---|---|---|
| Read masks, $FF27-$FF2F = $FF | wiki "Register Reading" | `read_masks` | dmg_sound 01 |
| Power off clears NR10-NR51, keeps wave RAM, ignores writes | Pan Docs NR52 | `power_off_clears_and_ignores_writes` | dmg_sound 11 |
| DMG keeps and can load length counters while off; CGB clears | wiki "Differences" | `dmg_keeps_length_counters_over_power_cgb_does_not` | dmg_sound 08 |
| Length expiry | Pan Docs | `length_counter_turns_channel_off` | dmg_sound 02 |
| Extra length clock; trigger with length 0 gives 63/255 | wiki "Obscure Behavior" | `extra_length_clock_and_trigger_with_zero_length` | dmg_sound 03, 07 |
| DAC off disables | Pan Docs "DACs" | `dac_off_disables_and_blocks_trigger` | |
| Sweep overflow on trigger | Pan Docs "Sweep" | `sweep_overflow_on_trigger_turns_channel_off` | dmg_sound 06 |
| Clearing negate after use disables | wiki | `clearing_negate_after_use_turns_channel_off` | dmg_sound 05 |
| Wave RAM access while playing (DMG window, CGB redirect) | wiki | `wave_ram_while_playing` | dmg_sound 09, cgb_sound 09 |
| Zombie mode ($08 writes) | wiki, SameBoy | `zombie_mode_increments_volume` | |
| Envelope at 64 Hz | Pan Docs "DIV-APU" | `envelope_decays` | |
| Noise shifts 14/15 stop the LFSR | Pan Docs | `noise_shift_14_never_clocks` | |
| PCM12 | Pan Docs "PCM registers" | `pcm12_follows_the_duty_wave` | SameSuite apu/channel_1 |
| Power on with DIV bit high skips an event | SameBoy `GB_apu_init` | `power_on_with_div_bit_high_skips_an_event` | SameSuite apu/div_* |
| Post-boot registers | Pan Docs "Power Up Sequence" | `post_boot_registers` | |

## Implemented, not pinned by a test here (all from SameBoy unless noted)

- Square start-up delays, first duty step silent, low timer bits kept on retrigger, CGB D/E phantom
  duty step (SameSuite channel_1/channel_2).
- Sweep adder delays, restart hold, NR10 write glitches. `NR10_CORRUPTION` is instance specific:
  UNPINNED.
- DMG wave RAM corruption on retrigger (dmg_sound 10). The plain block copy of the wiki is used;
  SameBoy reports that some units also alter the source byte.
- Wave start delay (3 steps), sample buffer not refilled on trigger, late buffer reads of a stopped
  channel (dmg_sound 12).
- Envelope arming on the DIV bit's rising edge, delayed tick on CGB D/E in double speed, zombie mode
  beyond the $08 writes (the revision differences are non-deterministic on hardware: UNPINNED).
- Noise counter alignment at start, DMG delayed start and feedback latch, NR43 write steps
  (SameSuite channel_4).
- CGB C and older PCM read glitch mask.

## Unpinned or not modelled

- Wave RAM byte picked by the CPU address bus / PC: CGB late reads of a stopped channel keep the
  buffer; the PC-dependent case of turning the DAC off at a read is omitted.
- Revision-specific NR43 glitch patterns beyond one extra shift (SameBoy's tables for CGB D/E).
- The extra sweep timing SameBoy applies to DIV writes (`during_div_write`).
- Phase of the generators in `post_boot` (not the result of running the boot chime).
- Default DMG wave RAM is one unit's pattern (wiki "Power Control").
- DAC fade, high-pass filter, VIN: analog, not part of the machine.
- MGB's wave corruption differences; AGB.
