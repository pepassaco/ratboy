# The console (`crates/gb`)

What the console part of the machine does, with sources. Reference order (AGENTS.md): Gambatte-
Speedrun r717 (`F:\ratboy-ref\gsr-r717`, GPL: read, never copied) is the default behaviour;
hardware tests pin it; Pan Docs and gbctr explain. Timing inside an M-cycle: docs/timing.md.

## Bus decode (`bus.rt`)

| Range | Read | Write |
|---|---|---|
| $0000-$7FFF | boot ROM while mapped (DMG $0000-$00FF; CGB $0000-$00FF and $0200-$08FF), else cartridge | cartridge (MBC) |
| $8000-$9FFF | PPU (VRAM, blocking) | PPU |
| $A000-$BFFF | cartridge ($FF where nothing drives) | cartridge |
| $C000-$CFFF | WRAM bank 0 | same |
| $D000-$DFFF | WRAM bank SVBK (0 → 1; always 1 outside CGB mode) | same |
| $E000-$FDFF | echo of $C000-$DDFF | same |
| $FE00-$FE9F | PPU (OAM, blocking) | PPU |
| $FEA0-$FEFF | $FF if OAM is blocked; DMG $00; CGB-C a RAM that ignores address bits 3-4 (24 bytes; cgb-acid-hell; r717 has 96 without the aliasing); Game Boy Advance family: the high nibble of the address's low byte twice ($FEAx reads $AA), writes (and OAM DMA's writes there) ignored (Pan Docs "Memory Map"; gbc-hw-tests memory/oam_echo_ram_read*, Game Boy Advance dump) | CGB only |
| $FF00 | P1 (`joypad.rt`) | select bits |
| $FF01/$FF02 | SB/SC (`serial.rt`); SC bit 1 reads 1 outside CGB mode (mooneye `unused_hwio-C`) | |
| $FF04-$FF07 | DIV/TIMA/TMA/TAC (`timer.rt`) | |
| $FF0F | $E0 \| IF | IF, after flagging the requests due within 1 (2 at double speed) T-cycles (r717; Gambatte `m2int_m0irq/*_ifw_*`) |
| $FF10-$FF3F | APU | APU |
| $FF40-$FF4B (not $FF46), $FF4F, $FF68-$FF6C | PPU | PPU (at `write_timing`) |
| $FF46 | last written | OAM DMA (`dma.rt`) |
| $FF4C | CGB mode: the last value written while the boot ROM was mapped (power-on: the IO dump, $FF) — r717; $FF in DMG compatibility mode (mooneye `boot_hwio-C`) | stored only while the boot ROM is mapped |
| $FF4D | CGB mode: $7E \| speed<<7 \| armed; $FF otherwise (mooneye `boot_hwio-C`) | armed bit (CGB mode) |
| $FF50 | $FF | unmap the boot ROM (r717: any value; `ff50_any_value`), latch DMG compatibility from KEY0 bit 2 |
| $FF51-$FF55 | FF55 in CGB mode, else $FF (mooneye `unused_hwio-C`; r717 also in compatibility mode) | HDMA (`hdma.rt`), CGB mode only |
| $FF56 | CGB mode: (RP & $C1) \| $3E, else $FF; bit 1 (read data) always reads 1, which is also the Game Boy Advance family's read (no infrared port: Pan Docs "CGB Registers"; gbc-hw-tests memory/misc_rw_registers_gbc_mode, Game Boy Advance SP dump). The CGB-D dump reads bit 1 = 0 after writes of $80-$BF; unmeasured on CGB-C | RP (CGB mode) |
| $FF6B/$FF6C | PPU; $FF in DMG compatibility mode (mooneye `unused_hwio-C`; hidden by the console) | PPU |
| $FF70 | CGB mode: $F8 \| SVBK as stored, else $FF | SVBK (CGB mode only) |
| $FF72/$FF73 | CGB: as written | |
| $FF74 | CGB mode: as written, else $FF (mooneye `unused_hwio-C`; r717 also in compatibility mode) | CGB mode |
| $FF75 | CGB: $8F \| bits 4-6 | bits 4-6 |
| $FF76/$FF77 | r717: the power-on IO dump ($00); with `PowerOn::pcm_registers` (the `plain` preset) PCM12/PCM34 | — |
| $FF80-$FFFE | HRAM | HRAM |
| $FFFF | IE | IE |
| other IO | $FF | ignored |

Sources: Pan Docs "Memory Map", "CGB Registers"; r717 `memory.cpp` `nontrivial_ff_read/write`.

## Timer (`timer.rt`)

The counter, TAC bit selection, cycle A/B of an overflow, and r717's write rules: TIMA writes cancel
a reload in cycle A and are ignored in cycle B; TMA writes in cycle B reach TIMA; a DIV write ticks
TIMA if the selected bit is 1, and requests a pending overflow's interrupt at once; a TAC change
with the timer on ticks TIMA when the old bit is 1 and the new detector input 0 (DMG and CGB alike
in r717), and cancels a pending reload. Overflows caused by those writes reload at once. (r717's
Game Boy Player mode adds its own "timer quirk", a bare tick when enabling with old bit 1 and new
bit 0; ratboy's Game Boy Advance rule follows.)

**Game Boy Advance family (`--model agb`).** A TAC write that enables the timer ticks TIMA exactly
once in total when the old select's counter bit (o) is 1 and the new one's (n) is 0; from select 01
to 10 (the select lines pass through 00) when o && !(n && counter bit 9). This holds whether or not
the timer was on before, so over the CGB rule it adds: timer off before, that whole condition; on
before, only 01 -> 10 with o && n && !bit 9 (`timer.rt` `agb_tac_tick`). The tick is an ordinary
increment: an overflow reloads TMA and requests the interrupt through the usual sequence. Fitted to
AntonioND's gbc-hw-tests (https://github.com/AntonioND/gbc-hw-tests, MIT, commit 631e600),
`real_gba.sav`: 0 of 32,768 cells unexplained in timers/tac_set_everything, 0 of 7,168 in
tac_set_enabled, 2 of 7,168 in tac_set_disabled; r717's Game Boy Player rule leaves 1,664, 616 and
54. The two cells (01 -> 10 with TIMA = $FF at counter 60, at both speeds) are UNPINNED: the
hardware loses the ordinary bit-5 tick at counter 64, at the end of the overflow's reload M-cycle,
and ratboy counts it (`tests/test_gbchw.py` lists them). Limits: one Game Boy Advance unit; the
Game Boy Advance SP dump ticks on fewer pairs; there is no Game Boy Player dump. Tests:
`tests/test_gbchw.py` (the three ROMs against the dump), `tests/test_hw_agb.py` (directed).

Hardware differences not modelled by default: Pan Docs says a CGB does not tick when the timer is
disabled (r717 does). Speed switch: r717 shifts the timer phase by 4 T-cycles for TAC >= 5
(`Tima::speedChange`): not modelled yet.

## OAM DMA (`dma.rt`), HDMA (`hdma.rt`)

See the module comments: both follow r717 step for step (positions, restart two steps after a
write, source chosen at the write, halted CPU freezes OAM DMA, conflict areas per source and model,
HDMA served at instruction boundaries). One departure from r717: an HBlank DMA started with the
LCD off moves one block at once and stays active with the rest (SameSuite `dma/hdma_lcd_off`);
r717 drops the rest. It goes on at the HBlanks once the LCD is on (UNPINNED).

## Serial (`serial.rt`), joypad (`joypad.rt`)

Serial: r717's end time (counter aligned down to 256, + 8 × 512 T), bits shifted in as 1s, DIV writes
realign. Joypad: P1 as Pan Docs; IF bit 4 on a falling line.

## STOP and speed switch (`speed.rt`)

KEY1 armed in CGB mode: speed toggles, DIV is written (r717 `Memory::stop`), the CPU waits
`SWITCH_PAUSE_M` M-cycles or until an interrupt is pending. With an interrupt already pending at
the switch, the counter reset comes `RESET_AFTER_WAKE_M` M-cycles after the wake-up instead (AGE
`spsw-interrupts-cgbBC`, which r717 fails). An HBlank DMA served inside the pause takes its byte
windows and extra M-cycle out of the pause, so the first fetch stays at r717's STOP + $20004
(Gambatte `dma/hdma_late_m3speedchange_*`). Otherwise STOP mode, which a selected joypad line going low ends. The system clock stops (Pan Docs
"Timer and Divider Registers": DIV is reset and ticks again only when STOP ends): the counter, the
timer, the internal serial clock, OAM DMA, HBlank DMA and the sound unit (channels, length counters
and frame sequencer, Pan Docs "Audio Details", DIV-APU) stand still (`tests/test_hw_apu.py`
`FrameSequencerInStop`). The cartridge has its own crystal: its clock runs on. UNPINNED: the PPU
keeps running here. Pan Docs "Reducing Power Consumption" describes only the picture (CGB with the
LCD on: black, or the frame goes on if STOP came in mode 3; DMG: a dark line), which is not
modelled either.

## Power (`power.rt`)

docs/semantics-power.md. `Input::power = false` takes effect at the next instruction boundary with
`cut_at_instruction` (r717), then the machine is off (only the cartridge crystal runs, 8 ticks per
`cycle`). Power coming back rebuilds everything from `PowerOn` + `InitData` except the cartridge
(`Cart::power_cycle`: MBC registers reset, battery RAM and RTC kept), then holds the CPU
`reset_stall_t` T-cycles. GSE keeps WRAM/VRAM (`keep_ram_on_reset`).

Power-on memory: `InitData` (crates/gb/src/init.rt), loaded from a file made by
`tools/extract-poweron.py` (never in the repo); without it the documented algorithmic part only.

Without a boot ROM: Pan Docs post-boot CPU registers; GSE's post-boot counter and PPU position; the
CGB compatibility palettes for a DMG cartridge.

## HALT (with crates/cpu)

`PowerOn::gambatte_halt` (default true) sets `Cpu::gambatte_halt`: r717's HALT (cpu.cpp case $76),
whose second M-cycle reads the next opcode; with an interrupt pending that read is the next fetch
(IME clear: the HALT bug; IME set: the fetch the dispatch discards, returning to the HALT). The CPU
default (false) is the SingleStepTests model, one M-cycle longer in those two cases. Wake-up:
r717 resumes 4 T-cycles after its first check at or after the interrupt; on DMG not when the
interrupt came at least 2 T-cycles before that check (`clock::dmg_early_wake`, using the PPU's
interrupt time). Pinned by Gambatte hwtests halt/* (158/158 with the boot ROMs).

## Headless

`Output::want_video = false` skips the console's frame painting and the PPU's pixel output
(`Ppu::set_render`). Machine state is identical (checked against the r717 oracle over the target
game's boot/save/reset movie: every sample equal but `frame`).
