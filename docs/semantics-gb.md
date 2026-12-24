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
| $FEA0-$FEFF | $FF if OAM is blocked; DMG $00; CGB rev E the nibble pattern; CGB 0-D a 96-byte RAM (r717 keeps it in its OAM/IO array) | CGB 0-D only |
| $FF00 | P1 (`joypad.rt`) | select bits |
| $FF01/$FF02 | SB/SC (`serial.rt`) | |
| $FF04-$FF07 | DIV/TIMA/TMA/TAC (`timer.rt`) | |
| $FF0F | $E0 \| IF | IF |
| $FF10-$FF3F | APU | APU |
| $FF40-$FF4B (not $FF46), $FF4F, $FF68-$FF6C | PPU | PPU (at `write_timing`) |
| $FF46 | last written | OAM DMA (`dma.rt`) |
| $FF4C | the last value written while the boot ROM was mapped (power-on: the IO dump, $FF) — r717 | stored only while the boot ROM is mapped |
| $FF4D | CGB mode: $7E \| speed<<7 \| armed; else $FF | armed bit |
| $FF50 | $FF | unmap the boot ROM (r717: any value; `ff50_any_value`), latch DMG compatibility from KEY0 bit 2 |
| $FF51-$FF55 | FF55 only (CGB mode) | HDMA (`hdma.rt`) |
| $FF56 | CGB mode: (RP & $C1) \| $3E | RP |
| $FF70 | CGB mode: $F8 \| SVBK | SVBK |
| $FF72/$FF73 | CGB: as written | |
| $FF74 | CGB mode: as written | |
| $FF75 | CGB: $8F \| bits 4-6 | bits 4-6 |
| $FF76/$FF77 | CGB: PCM12/PCM34 | — |
| $FF80-$FFFE | HRAM | HRAM |
| $FFFF | IE | IE |
| other IO | $FF | ignored |

Sources: Pan Docs "Memory Map", "CGB Registers"; r717 `memory.cpp` `nontrivial_ff_read/write`.

## Timer (`timer.rt`)

The counter, TAC bit selection, cycle A/B of an overflow, and r717's write rules: TIMA writes cancel
a reload in cycle A and are ignored in cycle B; TMA writes in cycle B reach TIMA; a DIV write ticks
TIMA if the selected bit is 1, and requests a pending overflow's interrupt at once; a TAC change
with the timer on ticks TIMA when the old bit is 1 and the new detector input 0 (DMG and CGB alike
in r717), cancels a pending reload, and in Game Boy Player mode r717's "timer quirk" adds a tick
when enabling with old bit 1 and new bit 0. Overflows caused by those writes reload at once.

Hardware differences not modelled by default: Pan Docs says a CGB does not tick when the timer is
disabled (r717 does). Speed switch: r717 shifts the timer phase by 4 T-cycles for TAC >= 5
(`Tima::speedChange`): not modelled yet.

## OAM DMA (`dma.rt`), HDMA (`hdma.rt`)

See the module comments: both follow r717 step for step (positions, restart two steps after a
write, source chosen at the write, halted CPU freezes OAM DMA, conflict areas per source and model,
HDMA served at instruction boundaries).

## Serial (`serial.rt`), joypad (`joypad.rt`)

Serial: r717's end time (counter aligned down to 256, + 8 × 512 T), bits shifted in as 1s, DIV writes
realign. Joypad: P1 as Pan Docs; IF bit 4 on a falling line.

## STOP and speed switch (`speed.rt`)

KEY1 armed in CGB mode: speed toggles, DIV is written (r717 `Memory::stop`), the CPU waits
`SWITCH_PAUSE_M` M-cycles or until an interrupt is pending. Otherwise STOP mode: the counter stops,
a selected joypad line going low wakes the CPU.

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
