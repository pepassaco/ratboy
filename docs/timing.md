# Timing inside one `Gb::cycle` (crates/gb)

The authority is `crates/gb/src/clock.rt`; this file explains it. Reference order (AGENTS.md):
Gambatte-Speedrun r717 first, hardware tests second.

## Units

- tick = 1/2^23 s. A PPU dot is 2 ticks. A CPU T-cycle is 2 ticks (normal speed) or 1 tick (CGB
  double speed); an M-cycle is 4 T-cycles.
- The 16-bit system counter advances once per CPU T-cycle (r717: DIV = `(cc - divLastUpdate) >> 8`,
  `cc` in CPU T-cycles). At power-on it reads 8 at the first opcode fetch (`PowerOn::counter`).
- Every CPU access happens at an *access point*; consecutive access points are 4 T-cycles apart.
  r717's `READ`/`WRITE` macros access at `cycleCounter` and then add 4, which is this grid.

## Order inside one M-cycle

| # | What | Where | Pinned by |
|---|---|---|---|
| 1 | Joypad lines from `Input::buttons` (IF bit 4 when they stop being all high, r717); STOP wake (hardware STOP only); HBlank-DMA request polling and HALT bookkeeping | `joypad::update`, `speed::stop_wake`, `hdma::track_halt` | Gambatte `dma/*`, `halt/*` |
| 2 | OAM DMA step | `dma::begin` | mooneye `oam_dma_*`, Gambatte `oamdma/*` |
| 3 | The CPU's access (`ACCESS_T = 0`): reads sample now, writes land now; the PPU applies r717's per-register offsets internally | `bus::cpu_read` / `cpu_write` | all timing suites |
| 4 | `IE & IF` sampled (`IRQ_SAMPLE`: right after the access) and `cpu.clock(data, irq)`; on `cpu.ack()` r717's `ackIrq` latching (serial ≤ 3+CGB T ahead, timer ≤ 2+CGB, PPU `sync_ahead(2)`) then the bit clears; STOP's outcome | `complete_cpu`, `ack_irq`, `speed::after_clock` | mooneye `intr_timing`, `ie_push`, `ei_*`, `halt_*` |
| 5 | The M-cycle's 4 T-cycles: system counter → timer, TIMA reload, APU frame sequencer, serial; every second tick of absolute time a PPU dot (IF bits — those flagged ahead wait for `irq_cc` —, HDMA request, frame boundary and r717's blank/stall frame painting) and an APU tick; every 256th tick the cartridge crystal | `run_t` | — |

So `counters.ticks` at the start of a `cycle` is that M-cycle's access time = r717's `cycleCounter`
(×2). The first M-cycle after power-on accesses at tick 0 with the counter at 8 (r717
`setInitState`). A held M-cycle (power-on/reset stall) runs 2 and 5 only. An HDMA/GDMA request is
served at an opcode fetch: the fetch's read happens, its T-cycles become the first byte window
(2 T per byte at single speed, bytes at T2 and T4; 4 T at double speed), more byte windows follow,
then one empty M-cycle (r717 `cc += 4`), then a zero-length step at which the CPU completes the
fetch — the instruction boundary (r717 `intevent_dma`: `prefetch`, `dma`).

Verified bit-exact against the r717 oracle on the target game (a commercial MBC5 game: boot, new
game, save, hard reset, continue; 10535 frames, docs/oracle.md).

## Named constants

| Constant | Value | Source | Status |
|---|---|---|---|
| `clock::M_T` | 4 | SM83 | — |
| `clock::ACCESS_T` | 0 | r717 `cpu.cpp` READ/WRITE | as a whole: mooneye acceptance, blargg instr/mem timing, r717 oracle on the target game |
| `clock::IRQ_SAMPLE` | after the access | r717 `CPU::process` (interrupt events at `cc >= t` before a fetch), mooneye-gb | passes mooneye `intr_timing`, `ie_push`, `ei_sequence`, `ei_timing` |
| `clock::FRAME_DOTS` | 70224 | Pan Docs | — |
| `timer::RELOAD_T` | 4 | r717 `tmatime = lastUpdate + 3` (reload visible at the next access point) | mooneye `tima_reload`, `tima_write_reloading`, `tma_write_reloading` |
| `timer::tac_bit` | bits 9, 3, 5, 7 | r717 `timaClock = {10,4,6,8}` | mooneye `tim00..tim11` |
| `timer::apu_bit` | bit 12 (13 at double speed) | Pan Docs DIV-APU | blargg sound |
| serial period | 512 T (16 fast), end aligned to counter & ~$FF (~7) | r717 `nontrivial_ff_write` $02 | mooneye `boot_sclk_align` (fails), Gambatte `serial/*` |
| `speed::SWITCH_PAUSE_M` | 32768 M-cycles (fetch 0x20004 T after STOP's 2nd byte; an HDMA inside the pause does not move it) | r717 `Memory::stop` (`0x20000 + 4`); Pan Docs says 2050 M-cycles | Gambatte `speedchange/*`, `dma/hdma_late_m3speedchange_*` |
| `speed::RESET_AFTER_WAKE_M` | 2 M-cycles: with an interrupt pending at the switch, the counter reset comes 2 M-cycles after the wake-up, not at the STOP | AGE `spsw-interrupts-cgbBC` (CPU CGB C); r717 resets at the STOP | AGE `spsw-interrupts-cgbBC` |
| `PowerOn::counter` | 8 | r717 `setInitState` | oracle tick 0 |
| `PowerOn::reset_stall_t` | 6619136 | r717 `psrdata.h` | oracle `--reset-at` |
| OAM DMA start | 2 steps after the write | r717 `oamDmaStartPos = pos + 2` | mooneye `oam_dma_start` |
| HDMA byte | 2 T (4 at double speed), + 1 M-cycle after | r717 `Memory::dma` | Gambatte `dma/*` |
