# Are the test suites consistent with each other?

> **Note: historical.** The matrix below was measured under the former policy, in which ratboy's
> default profile was Gambatte-Speedrun r717's behaviour (`--preset r717`, with the Game Boy Player
> boot patch). That preset and its flags are gone. ratboy now has one behaviour, the most
> hardware-accurate one. Expectations are per hardware revision: a CGB is CPU CGB-C and a DMG is
> DMG-B (docs/nondeterminism.md). Test ROMs written for other revisions are not applicable, so the
> "e" class below is not a list of failures to fix. The tables are kept as a record of the earlier
> measurements; rerun the suites to get current verdicts.

No. The suites target different consoles and chip revisions, some tests contradict each other, and
some contradict Gambatte-Speedrun r717, the reference emulator. Under the former policy this page
fixed what "correct" meant as **do what r717 does**; that is no longer ratboy's rule. The list of cases
under that policy is in [`tests/expected/r717/`](../tests/expected/r717/) (historical).

## Method (historical)

**Default profile.** CPU CGB with the AGB boot-ROM patch (what `--preset r717` selects), started
through the boot ROM with r717's power-on data. The DMG cases use the same core in DMG mode with the
DMG boot ROM. r717's CGB behaviour is that of CPU CGB C.

**r717 verdicts.** Every non-Gambatte ROM of game-boy-test-roms v7.0 that has a runner was run on
r717's unmodified core, behind a small wrapper (kept outside the repository, as the core is GPL) that
accepts the runners' command line. The runners in `tests/` therefore applied their own verdict rules
to both emulators. Frame counts start when the boot ROM hands over, and a `LD B,B` breakpoint stops
the run. A second, independent headless build of r717 agreed on all 606 register verdicts it
re-checked (mooneye, SameSuite and AGE, both CGB flavours). The Gambatte hwtests were run on r717
earlier: all 5225 checks pass.

**ratboy verdicts.** One optimised build of the working tree of 2026-12-24, 19:29 (copied aside, so that
the whole run used the same binary; it included unfinished work), run in the default profile. This is
a snapshot: rerun the suites for the current state.

**Classes.** Each case (ROM x console model) is one of:

| Class | r717 | ratboy | Meaning |
| --- | --- | --- | --- |
| a | pass | pass | correct |
| b | pass | fail | **ratboy bug** |
| c | fail | pass | **ratboy differs from r717**: a bug unless it happens only under a hardware option |
| d | fail | fail | hardware behaviour r717 lacks: candidate `PowerOn` option |
| e | | | not applicable to the default profile |

**Not applicable (e)** means one of:

- another console: mooneye `-dmg0 -mgb -sgb -sgb2 -S -cgb0`, SameSuite `sgb/` and `-cgb0`;
- a revision other than CGB C: SameSuite `-cgbB -cgb0B -cgbDE -A` (AGB APU), AGE ROMs named only
  `cgbE` or `ncmE`;
- plain CGB register values under the AGB default: `boot_regs-cgb`, `boot_div-cgbABCDE`
  (see "Contradictions");
- GBMicrotest ROMs that never write a verdict to `$FF82` on r717 (testbenches and probes meant to be
  read by eye or on a logic analyser).

## Summary (historical)

| Suite | a | b | c | d | e | must pass (a+b) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| blargg | 74 | 0 | 0 | 6 | 0 | 74 |
| mooneye | 157 | 0 | 20 | 3 | 2 + 10 ROMs | 157 |
| samesuite | 11 | 0 | 0 | 58 | 6 + 3 ROMs | 11 |
| gambatte | 5110 | 115 | 0 | 0 | 0 | 5225 |
| acid2 | 2 | 0 | 0 | 2 | 0 | 2 |
| mealybug | 22 | 0 | 0 | 29 | 0 | 22 |
| age | 33 | 2 | 0 | 14 | 9 | 35 |
| gbmicrotest | 462 | 0 | 0 | 20 | 31 | 462 |
| screens-misc | 5 | 0 | 1 | 3 | 0 | 5 |
| **total** | 5876 | 117 | 21 | 135 | 48 + 13 ROMs | 5993 |

## Contradictions

Two cases contradict each other when no single machine can pass both.

### Between consoles and revisions (by design)

| Tests | What differs | Default follows |
| --- | --- | --- |
| mooneye `boot_regs-dmg0`, `-dmgABC`, `-mgb`, `-sgb`, `-sgb2`, `-cgb`, `-A` | registers left by the boot ROM | `dmgABC` (DMG mode), `A` (CGB mode) |
| mooneye `boot_div-*`, `boot_div2-S`, `boot_hwio-*` | divider phase and IO values after boot | `dmgABCmgb`, `A` |
| mooneye `boot_regs-cgb` / `boot_div-cgbABCDE` and `boot_regs-A` / `boot_div-A` | CGB against AGB. r717 passes the first pair without its AGB flag and the second pair with it | `-A`. The `-A` ROMs are not in the runner's list yet |
| AGE `lcd-align-ly-cgbBC` / `-cgbE` | LY while the LCD is realigned | CGB C (r717 passes neither) |
| AGE `ly-dmgC-cgbBC` / `ly-cgbE`, `ly-ncmBC` / `ly-ncmE` | LY read timing | `cgbBC`, `ncmBC` |
| AGE `oam-read-dmgC-cgbBC` / `-cgbE`, `-ncmBC` / `-ncmE` | OAM read blocking | `cgbBC`, `ncmBC` |
| AGE `stat-mode-dmgC-cgbBC` / `-cgbE`, `-ncmBC` / `-ncmE` | STAT mode timing | `cgbBC`, `ncmBC` |
| AGE `spsw-tima-cgbBC` / `-cgbE` | TIMA across a speed switch | `cgbBC` |
| AGE `spsw-interrupts-cgbBC` / `-cgbE` | interrupts across a speed switch | CGB C (r717 passes neither) |
| AGE `oam-write-dmgC` / `-cgbBCE` | OAM write blocking, DMG against CGB | per model (r717 fails the DMG one) |
| SameSuite `channel_1_freq_change_timing-cgb0BC` / `-cgbDE` / `-A` | APU frequency change timing | CGB C (r717 passes none) |
| SameSuite `channel_3_extra_length_clocking-cgb0` / `-cgbB`, and the `-cgb0B` tests of channels 1, 2, 4 | extra length clocking | none applies to CGB C |
| mealybug `_cgb_c` / `_cgb_d` pictures of `m3_bgp_change`, `m3_bgp_change_sprites`, `m3_lcdc_obj_en_change_variant`, `m3_obp0_change`, `m3_scy_change`, `m3_window_timing`, `m3_window_timing_wx_0` | the same ROM, two revisions | `_cgb_c` (the runner's first choice) |
| mealybug `_dmg_blob` / `_dmg_b` pictures of `m3_lcdc_bg_en_change`, `m3_lcdc_win_en_change_multiple_wx` | the same ROM, two DMG chips | `_dmg_blob` |

AGE's `-dmgC` / `-cgbBCE` pairs of `stat-mode-window` are model differences, not contradictions.

SameSuite's documentation says some of its APU tests only work on CPU CGB E, without saying which.
Those are counted in (d) here and may belong in (e).

### Against r717

These tests are reported to hold on hardware, and r717 fails them. They are all class c or d above.

- **mooneye `emulator-only/mbc1` and `mbc2`** (ROM banking with large MBC1 ROMs, MBC1 multicart,
  MBC2 registers and RAM): 20 cases fail on r717.
- **GBMicrotest `sprite_0_b`, `sprite_1_b`, `sprite4_*_b`, `ppu_sprite0_scx*_b`**: r717 reports a
  failure for these 18 sprite timing probes, while it passes all the Gambatte sprite hwtests (measured
  on CGB C and DMG-08). Either the DMG chips differ or one of the two measurements is off; not
  resolved here.
- **mealybug, AGE, cgb-acid-hell, dmg-acid2 on CGB, strikethrough, blargg `oam_bug`, most SameSuite
  APU tests**: behaviour r717 does not model.

## (b) r717 passes, ratboy fails

### Gambatte hwtests

**115** of 5225 fail (CPU/timer/interrupts 52, PPU 5, APU 7, DMA 51). By folder: `speedchange` 50, `dma` 45, `sound` 7, `oamdma` 6, `m2int_m0irq` 5, `irq_precedence` 2. All are ratboy bugs, since r717 passes every one.
Each entry is `file:model` under `gambatte/`; `:png` marks a picture check.

- `dma/` (45): `hdma_late_if_and_ie_halt_2_cgb04c_out02.gbc:cgb`, `hdma_late_m0halt_1_cgb04c_out00.gbc:cgb`, `hdma_late_m0halt_ds_1_cgb04c_out00.gbc:cgb`, `hdma_late_m0halt_ds_lcdoffset1_1_cgb04c_out00.gbc:cgb`, `hdma_late_m0halt_lcdoffset3_1_cgb04c_out00.gbc:cgb`, `hdma_late_m3halt_m0unhalt_scx1_2_cgb04c_outFF.gbc:cgb`, `hdma_late_m3halt_m0unhalt_scx2_2_cgb04c_outFF.gbc:cgb`, `hdma_late_m3halt_m2unhalt_inc_scx1_2_cgb04c_out02.gbc:cgb`, `hdma_late_m3halt_m2unhalt_inc_scx2_2_cgb04c_out02.gbc:cgb`, `hdma_late_m3speedchange_hdma5_scx1_1_cgb04c_out00.gbc:cgb`, `hdma_late_m3speedchange_hdma5_scx1_2_cgb04c_out80.gbc:cgb`, `hdma_late_m3speedchange_hdma5_scx1_ds_1_cgb04c_out00.gbc:cgb`, `hdma_late_m3speedchange_hdma5_scx2_1_cgb04c_out00.gbc:cgb`, `hdma_late_m3speedchange_hdma5_scx2_2_cgb04c_out80.gbc:cgb`, `hdma_late_m3speedchange_hdma5_scx2_ds_1_cgb04c_out00.gbc:cgb`, `hdma_late_m3speedchange_inc_scx1_2_cgb04c_out02.gbc:cgb`, `hdma_late_m3speedchange_ly_scx1_1_cgb04c_out92.gbc:cgb`, `hdma_late_m3speedchange_ly_scx1_3_cgb04c_out92.gbc:cgb`, `hdma_late_m3speedchange_ly_scx1_6_cgb04c_out93.gbc:cgb`, `hdma_late_m3speedchange_read_hdmadst00_scx1_1_cgb04c_out00.gbc:cgb`, `hdma_late_m3speedchange_read_hdmadst00_scx1_ds_1_cgb04c_out00.gbc:cgb`, `hdma_late_m3speedchange_read_hdmadst00_scx2_1_cgb04c_out00.gbc:cgb`, `hdma_late_m3speedchange_read_hdmadst00_scx2_ds_1_cgb04c_out00.gbc:cgb`, `hdma_late_m3speedchange_tima_scx1_ds_1_cgb04c_outF3.gbc:cgb`, `hdma_late_m3speedchange_tima_scx1_ds_2_cgb04c_outF4.gbc:cgb`, `hdma_late_speedchange_inc_scx1_ds_2_cgb04c_out02.gbc:cgb`, `hdma_m0speedchange_late_m3wakeup_scx1_2_cgb04c_out00.gbc:cgb`, `hdma_m0speedchange_late_m3wakeup_scx2_2_cgb04c_out00.gbc:cgb`, `hdma_m3speedchange_late_m0wakeup_2_cgb04c_out00.gbc:cgb`, `hdma_transition_7fffhalt_inc_m3unhalt_cgb04c_out01.gbc:cgb`, `hdma_transition_ei_halt_late_unhalt_ldaaimm_hdma_scx1_1_cgb04c_out00.gbc:cgb`, `hdma_transition_ei_halt_late_unhalt_ldaaimm_hdma_scx1_2_cgb04c_out02.gbc:cgb`, `hdma_transition_halt_hdmadst_unhalt_cgb04c_out01.gbc:cgb`, `hdma_transition_halt_late_unhalt_ldaaimm_hdma_scx1_1_cgb04c_out00.gbc:cgb`, `hdma_transition_halt_m0unhalt_ldaaimm_scx1_cgb04c_out02.gbc:cgb`, `hdma_transition_oamdma_2_cgb04c_out67.gbc:cgb`, `hdma_transition_speedchange_7fffstop_inc_cgb04c_out02.gbc:cgb`, `hdma_transition_speedchange_hdmalen00_hdma5_scx1_cgb04c_out80.gbc:cgb`, `hdma_transition_speedchange_hdmalen01_hdma5_scx1_cgb04c_out81.gbc:cgb`, `hdma_transition_speedchange_hdmalen01_hdmadst10_scx1_cgb04c_out00.gbc:cgb`, `hdma_transition_speedchange_hdmalen7f_hdma5_scx1_cgb04c_outFF.gbc:cgb`, `hdma_transition_speedchange_hdmalen7f_hdmadst10_scx1_cgb04c_out00.gbc:cgb`, `hdma_transition_speedchange_ldaaimm_scx1_cgb04c_outFF.gbc:cgb`, `hdma_transition_speedchange_ldaaimm_scx1_ds_cgb04c_out03.gbc:cgb`, `hdma_transition_speedchange_oamdma_cgb04c_out71.gbc:cgb`
- `irq_precedence/` (2): `if_and_ie_0_vector_4_dmg08_cgb04c_out50.gbc:dmg`, `if_and_ie_0_vector_4_dmg08_cgb04c_out50.gbc:cgb`
- `m2int_m0irq/` (5): `m2int_m0irq_scx3_ifw_2_dmg08_cgb04c_out0.gbc:dmg`, `m2int_m0irq_scx3_ifw_2_dmg08_cgb04c_out0.gbc:cgb`, `m2int_m0irq_scx3_ifw_4_dmg08_cgb04c_out0.gbc:dmg`, `m2int_m0irq_scx3_ifw_4_dmg08_cgb04c_out0.gbc:cgb`, `m2int_m0irq_scx3_ifw_ds_2_cgb04c_out0.gbc:cgb`
- `oamdma/` (6): `oamdma_late_speedchange_stat_1_cgb04c_out0.gbc:cgb`, `oamdmasrc80_halt_lycirq_read8000_dmg08_cgb04c_out81.gbc:dmg`, `oamdmasrc80_halt_lycirq_read8000_dmg08_cgb04c_out81.gbc:cgb`, `oamdmasrc80_halt_m2irq_read8000_dmg08_cgb04c_out81.gbc:dmg`, `oamdmasrc80_halt_m2irq_read8000_dmg08_cgb04c_out81.gbc:cgb`, `oamdmasrcC0_speedchange_readC000_cgb04c_out11.gbc:cgb`
- `sound/` (7): `ch1_duty0_pos6_to_pos7_timing_ds_1_cgb04c_outaudio0.gbc:cgb`, `ch1_duty0_pos6_to_pos7_timing_ds_3_cgb04c_outaudio0.gbc:cgb`, `ch1_duty0_pos6_to_pos7_timing_ds_6_cgb04c_outaudio1.gbc:cgb`, `ch2_late_div_write_nr52_ds_1a_cgb04c_outF2.gbc:cgb`, `ch2_late_reset_nr52_ds_1a_cgb04c_out2.gbc:cgb`, `ch2_late_reset_nr52_ds_2a_cgb04c_out2.gbc:cgb`, `ch2_reset_length_counter_timing_nr52_ds_1_cgb04c_outF2.gbc:cgb`
- `speedchange/` (50): `speedchange2_ch2_nr52_1a_cgb04c_outF2.gbc:cgb`, `speedchange2_ch2_nr52_2a_cgb04c_outF2.gbc:cgb`, `speedchange2_ch2_nr52_ds_1a_cgb04c_outF2.gbc:cgb`, `speedchange2_ch2_nr52_ds_2a_cgb04c_outF2.gbc:cgb`, `speedchange2_lcdoff_m2int_m3stat_scx2_2_cgb04c_out0.gbc:cgb`, `speedchange2_lcdoff_nop_m2int_m3stat_scx1_1_cgb04c_out3.gbc:cgb`, `speedchange2_lcdoff_nopx2_m2int_m3stat_scx2_2_cgb04c_out0.gbc:cgb`, `speedchange2_nop_lcdoff_m2int_m3stat_scx2_2_cgb04c_out0.gbc:cgb`, `speedchange2_nop_lcdoff_nop_m2int_m3stat_scx1_1_cgb04c_out3.gbc:cgb`, `speedchange2_nop_lcdoff_nopx2_m2int_m3stat_scx2_2_cgb04c_out0.gbc:cgb`, `speedchange3_ch1_duty0_pos6_to_pos7_timing_2_cgb04c_outaudio1.gbc:cgb`, `speedchange3_ch1_duty0_pos6_to_pos7_timing_nop_2_cgb04c_outaudio1.gbc:cgb`, `speedchange3_ch2_nr52_1a_cgb04c_outF2.gbc:cgb`, `speedchange3_ly44_m3_m3stat_scx1_2_cgb04c_outC0.gbc:cgb`, `speedchange3_ly44_m3_m3stat_scx2_2_cgb04c_outC0.gbc:cgb`, `speedchange3_ly44_m3_nop_m3stat_scx1_2_cgb04c_outC0.gbc:cgb`, `speedchange3_ly44_m3_nop_m3stat_scx2_2_cgb04c_outC0.gbc:cgb`, `speedchange3_nop_ch1_duty0_pos6_to_pos7_timing_2_cgb04c_outaudio1.gbc:cgb`, `speedchange3_nop_ly44_m3_m3stat_scx1_2_cgb04c_outC0.gbc:cgb`, `speedchange3_nop_ly44_m3_m3stat_scx2_2_cgb04c_outC0.gbc:cgb`, `speedchange4_ch1_duty0_pos6_to_pos7_timing_nop_1_cgb04c_outaudio0.gbc:cgb`, `speedchange4_ch2_nr52_1a_cgb04c_outF2.gbc:cgb`, `speedchange4_ch2_nr52_2a_cgb04c_outF2.gbc:cgb`, `speedchange5_ch2_nr52_1a_cgb04c_outF2.gbc:cgb`, `speedchange5_ch2_nr52_2a_cgb04c_outF2.gbc:cgb`, `speedchange5_ly44_m3_m3stat_scx1_2_cgb04c_outC0.gbc:cgb`, `speedchange5_ly44_m3_m3stat_scx2_2_cgb04c_outC0.gbc:cgb`, `speedchange5_ly44_m3_nop_m3stat_scx1_2_cgb04c_outC0.gbc:cgb`, `speedchange5_ly44_m3_nop_m3stat_scx2_2_cgb04c_outC0.gbc:cgb`, `speedchange5_nop_ly44_m3_m3stat_scx1_2_cgb04c_outC0.gbc:cgb`, `speedchange5_nop_ly44_m3_m3stat_scx2_2_cgb04c_outC0.gbc:cgb`, `speedchange_ch1_duty0_pos6_to_pos7_timing_2_cgb04c_outaudio1.gbc:cgb`, `speedchange_ch1_duty0_pos6_to_pos7_timing_nop_2_cgb04c_outaudio1.gbc:cgb`, `speedchange_ch1_duty0_pos6_to_pos7_timing_nop_ds_1_cgb04c_outaudio0.gbc:cgb`, `speedchange_ch1_nr4init_duty0_pos6_to_pos7_timing_2_cgb04c_outaudio1.gbc:cgb`, `speedchange_ch2_nr52_1a_cgb04c_outF2.gbc:cgb`, `speedchange_ch2_nr52_2a_cgb04c_outF2.gbc:cgb`, `speedchange_ch2_nr52_ds_1a_cgb04c_outF2.gbc:cgb`, `speedchange_ch2_nr52_ds_2a_cgb04c_outF2.gbc:cgb`, `speedchange_ly44_m3_m3stat_2_cgb04c_outC0.gbc:cgb`, `speedchange_ly44_m3_m3stat_scx1_2_cgb04c_outC0.gbc:cgb`, `speedchange_ly44_m3_nop_m3stat_2_cgb04c_outC0.gbc:cgb`, `speedchange_ly44_m3_nop_m3stat_scx1_2_cgb04c_outC0.gbc:cgb`, `speedchange_ly44_m3_nopx2_m3stat_2_cgb04c_outC0.gbc:cgb`, `speedchange_ly44_m3_nopx2_m3stat_scx1_2_cgb04c_outC0.gbc:cgb`, `speedchange_ly44_m3_nopx3_m3stat_2_cgb04c_outC0.gbc:cgb`, `speedchange_ly44_m3_nopx3_m3stat_scx1_2_cgb04c_outC0.gbc:cgb`, `speedchange_ly44_m3_nopx4_m3stat_2_cgb04c_outC0.gbc:cgb`, `speedchange_ly44_m3_nopx4_m3stat_scx1_2_cgb04c_outC0.gbc:cgb`, `speedchange_ly44_m3_stat_2_cgb04c_outC2.gbc:cgb`

## (b), other suites

### PPU (1)

- **age**: `speed-switch/spsw-mode0-cgbBCE.gb` (cgb)

### APU (1)

- **age**: `speed-switch/spsw-ch2-lc-delay-cgbBCE.gb` (cgb)

## (c) r717 fails, ratboy passes

ratboy must be changed to fail these in the default profile, or the hardware behaviour must move
behind a `PowerOn` option. All are cartridge behaviour. Places to look in r717's
`mem/cartridge.cpp`: MBC2 decodes writes with `address & 0x6100` (RAM enable at `0x0000`, ROM bank
at `0x2100`); MBC1 keeps only the low five bank bits on a bank write in mode 1, and treats a cart as
a multicart only when a frontend option asks for it; MBC3 masks the ROM bank to seven bits.

### MBC (21)

- **mooneye**: `emulator-only/mbc1/multicart_rom_8Mb.gb` (cgb+dmg), `emulator-only/mbc1/ram_256kb.gb` (cgb+dmg), `emulator-only/mbc1/rom_16Mb.gb` (cgb+dmg), `emulator-only/mbc1/rom_8Mb.gb` (cgb+dmg), `emulator-only/mbc2/bits_ramg.gb` (cgb+dmg), `emulator-only/mbc2/bits_romb.gb` (cgb+dmg), `emulator-only/mbc2/ram.gb` (cgb+dmg), `emulator-only/mbc2/rom_1Mb.gb` (cgb+dmg), `emulator-only/mbc2/rom_2Mb.gb` (cgb+dmg), `emulator-only/mbc2/rom_512kb.gb` (cgb+dmg)
- **screens-misc**: `mbc3-tester.gb` (dmg)

## (d) Both fail: candidate `PowerOn` options

`mbc3-tester` on CGB differs from the reference picture in colour values only, so it is a palette
question rather than a cartridge one.


### CPU/timer/interrupts (4)

- **mooneye**: `misc/bits/unused_hwio-C.gb` (cgb), `misc/boot_hwio-C.gb` (cgb)
- **age**: `speed-switch/caution/spsw-interrupts-cgbBC.gb` (cgb)
- **gbmicrotest**: `halt_op_dupe_delay.gb` (dmg)

### PPU (72)

- **blargg**: `oam_bug/oam_bug.gb` (dmg), `oam_bug/rom_singles/2-causes.gb` (dmg), `oam_bug/rom_singles/4-scanline_timing.gb` (dmg), `oam_bug/rom_singles/5-timing_bug.gb` (dmg), `oam_bug/rom_singles/7-timing_effect.gb` (dmg), `oam_bug/rom_singles/8-instr_effect.gb` (dmg)
- **mooneye**: `manual-only/sprite_priority.gb` (cgb)
- **acid2**: `cgb-acid-hell.gbc` (cgb), `dmg-acid2.gb` (cgb)
- **mealybug**: `ppu/m3_bgp_change.gb` (cgb+dmg), `ppu/m3_bgp_change_sprites.gb` (cgb+dmg), `ppu/m3_lcdc_bg_en_change.gb` (cgb+dmg), `ppu/m3_lcdc_bg_en_change2.gb` (cgb), `ppu/m3_lcdc_bg_map_change2.gb` (cgb), `ppu/m3_lcdc_obj_en_change.gb` (dmg), `ppu/m3_lcdc_obj_en_change_variant.gb` (cgb+dmg), `ppu/m3_lcdc_obj_size_change.gb` (dmg), `ppu/m3_lcdc_obj_size_change_scx.gb` (dmg), `ppu/m3_lcdc_tile_sel_change.gb` (cgb), `ppu/m3_lcdc_tile_sel_change2.gb` (cgb), `ppu/m3_lcdc_tile_sel_win_change.gb` (cgb), `ppu/m3_lcdc_tile_sel_win_change2.gb` (cgb), `ppu/m3_lcdc_win_en_change_multiple_wx.gb` (dmg), `ppu/m3_lcdc_win_map_change2.gb` (cgb), `ppu/m3_obp0_change.gb` (cgb), `ppu/m3_scx_high_5_bits_change2.gb` (cgb), `ppu/m3_scy_change2.gb` (cgb), `ppu/m3_window_timing.gb` (cgb), `ppu/m3_window_timing_wx_0.gb` (cgb+dmg), `ppu/m3_wx_4_change.gb` (dmg), `ppu/m3_wx_4_change_sprites.gb` (cgb+dmg), `ppu/m3_wx_5_change.gb` (dmg)
- **age**: `lcd-align-ly/lcd-align-ly-cgbBC.gb` (cgb), `m3-bg-bgp/m3-bg-bgp.gb` (dmg), `m3-bg-lcdc/m3-bg-lcdc-nocgb.gb` (cgb), `m3-bg-lcdc/m3-bg-lcdc.gb` (cgb), `m3-bg-scx/m3-bg-scx-nocgb.gb` (cgb), `oam/oam-write-dmgC.gb` (dmg), `stat-mode-sprites/stat-mode-sprites-dmgC-cgbBCE.gb` (cgb+dmg), `stat-mode-sprites/stat-mode-sprites-ds-cgbBCE.gb` (cgb), `stat-mode-window/stat-mode-window-cgbBCE.gb` (cgb), `stat-mode-window/stat-mode-window-dmgC.gb` (dmg), `stat-mode-window/stat-mode-window-ds-cgbBCE.gb` (cgb), `stat-mode-window/stat-mode-window-ncmBCE.gb` (cgb)
- **screens-misc**: `strikethrough.gb` (cgb+dmg)
- **gbmicrotest**: `ppu_sprite0_scx0_b.gb` (dmg), `ppu_sprite0_scx1_b.gb` (dmg), `ppu_sprite0_scx2_b.gb` (dmg), `ppu_sprite0_scx3_b.gb` (dmg), `ppu_sprite0_scx4_b.gb` (dmg), `ppu_sprite0_scx5_b.gb` (dmg), `ppu_sprite0_scx6_b.gb` (dmg), `ppu_sprite0_scx7_b.gb` (dmg), `sprite4_0_b.gb` (dmg), `sprite4_1_b.gb` (dmg), `sprite4_2_b.gb` (dmg), `sprite4_3_b.gb` (dmg), `sprite4_4_b.gb` (dmg), `sprite4_5_b.gb` (dmg), `sprite4_6_b.gb` (dmg), `sprite4_7_b.gb` (dmg), `sprite_0_b.gb` (dmg), `sprite_1_b.gb` (dmg), `stat_write_glitch_l154_d.gb` (dmg)

### APU (57)

- **samesuite**: `apu/channel_1/channel_1_align.gb` (cgb), `apu/channel_1/channel_1_align_cpu.gb` (cgb), `apu/channel_1/channel_1_delay.gb` (cgb), `apu/channel_1/channel_1_duty.gb` (cgb), `apu/channel_1/channel_1_duty_delay.gb` (cgb), `apu/channel_1/channel_1_freq_change.gb` (cgb), `apu/channel_1/channel_1_freq_change_timing-cgb0BC.gb` (cgb), `apu/channel_1/channel_1_nrx2_glitch.gb` (cgb), `apu/channel_1/channel_1_nrx2_speed_change.gb` (cgb), `apu/channel_1/channel_1_restart.gb` (cgb), `apu/channel_1/channel_1_restart_nrx2_glitch.gb` (cgb), `apu/channel_1/channel_1_stop_div.gb` (cgb), `apu/channel_1/channel_1_stop_restart.gb` (cgb), `apu/channel_1/channel_1_sweep.gb` (cgb), `apu/channel_1/channel_1_sweep_restart.gb` (cgb), `apu/channel_1/channel_1_volume.gb` (cgb), `apu/channel_1/channel_1_volume_div.gb` (cgb), `apu/channel_2/channel_2_align.gb` (cgb), `apu/channel_2/channel_2_align_cpu.gb` (cgb), `apu/channel_2/channel_2_delay.gb` (cgb), `apu/channel_2/channel_2_duty.gb` (cgb), `apu/channel_2/channel_2_duty_delay.gb` (cgb), `apu/channel_2/channel_2_freq_change.gb` (cgb), `apu/channel_2/channel_2_nrx2_glitch.gb` (cgb), `apu/channel_2/channel_2_nrx2_speed_change.gb` (cgb), `apu/channel_2/channel_2_restart.gb` (cgb), `apu/channel_2/channel_2_restart_nrx2_glitch.gb` (cgb), `apu/channel_2/channel_2_stop_div.gb` (cgb), `apu/channel_2/channel_2_stop_restart.gb` (cgb), `apu/channel_2/channel_2_volume.gb` (cgb), `apu/channel_2/channel_2_volume_div.gb` (cgb), `apu/channel_3/channel_3_and_glitch.gb` (cgb), `apu/channel_3/channel_3_delay.gb` (cgb), `apu/channel_3/channel_3_first_sample.gb` (cgb), `apu/channel_3/channel_3_freq_change_delay.gb` (cgb), `apu/channel_3/channel_3_restart_delay.gb` (cgb), `apu/channel_3/channel_3_restart_during_delay.gb` (cgb), `apu/channel_3/channel_3_restart_stop_delay.gb` (cgb), `apu/channel_3/channel_3_shift_delay.gb` (cgb), `apu/channel_3/channel_3_shift_skip_delay.gb` (cgb), `apu/channel_3/channel_3_stop_div.gb` (cgb), `apu/channel_3/channel_3_wave_ram_sync.gb` (cgb), `apu/channel_4/channel_4_align.gb` (cgb), `apu/channel_4/channel_4_delay.gb` (cgb), `apu/channel_4/channel_4_equivalent_frequencies.gb` (cgb), `apu/channel_4/channel_4_freq_change.gb` (cgb), `apu/channel_4/channel_4_frequency_alignment.gb` (cgb), `apu/channel_4/channel_4_lfsr.gb` (cgb), `apu/channel_4/channel_4_lfsr15.gb` (cgb), `apu/channel_4/channel_4_lfsr_15_7.gb` (cgb), `apu/channel_4/channel_4_lfsr_7_15.gb` (cgb), `apu/channel_4/channel_4_lfsr_restart.gb` (cgb), `apu/channel_4/channel_4_lfsr_restart_fast.gb` (cgb), `apu/channel_4/channel_4_volume_div.gb` (cgb), `apu/div_trigger_volume_10.gb` (cgb), `apu/div_write_trigger_volume.gb` (cgb), `apu/div_write_trigger_volume_10.gb` (cgb)

### DMA (1)

- **samesuite**: `dma/hdma_lcd_off.gb` (cgb)

### MBC (1)

- **screens-misc**: `mbc3-tester.gb` (cgb)

## Not covered by a runner

- **mooneye-test-suite-wilbertpol** (ends on opcode `$ED`): run on r717 with the AGB default,
  168 cases pass, 21 fail and 6 logic-analysis cases give no verdict. The failures are the sprite
  `intr_2_mode0_timing_sprites_scx1..4_nops`, the CGB `ly_lyc*-C`, `ly00_mode1_2-C`,
  `ly_new_frame-C`, `stat_irq_blocking`, `sprite_priority`, `unused_hwio-C`, `boot_hwio-C`, and the
  plain-CGB `boot_regs` tests.
- **mooneye `-A` ROMs** `misc/boot_regs-A` and `misc/boot_div-A`: r717 passes both with the AGB flag.
  They should be added to the runner for the default profile.
- mealybug `dma/` (no reference pictures) and `mbc/mbc3_rtc`, `rtc3test`, `tellinglys`
  (need button input), `scribbltests` (informal).

## Using `tests/expected/r717/`

The lists hold exactly r717's passing cases among the applicable ones, in the runners' id format.
They are valid **only for the default profile**: `--preset r717 --boot FILE --poweron FILE`, with
frame counts starting after the boot ROM. When this was written, the Gambatte runner did that, but
the other runners ran `--model dmg|cgb` alone, which selects the *plain* preset from the post-boot
state (no AGB flag, `PCM12`/`PCM34` readable, other power-on values). Changes needed, in `tests/`:

1. run every suite in the default profile and count `--frames` from the boot ROM's hand-over
   (or give `ratboy` an option that does);
2. compare against `tests/expected/r717/`;
3. keep any plain or hardware-option run as a separate profile with its own lists.

The profile matters. With the plain preset, 21 SameSuite APU cases pass only because `PCM12`/`PCM34`
are readable, and about ten mealybug cases fail that pass in the default profile. Both are
differences between profiles, not bugs.
