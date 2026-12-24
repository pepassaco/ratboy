# PPU semantics (`crates/ppu`)

The PPU reproduces **Gambatte-Speedrun r717** (`F:\ratboy-ref\gsr-r717\libgambatte\src`:
`video.cpp`, `video.h`, `video/ppu.cpp`, `video/sprite_mapper.cpp`, `video/ly_counter.cpp`,
`video/lyc_irq.cpp`, `video/mstat_irq.h`, `video/next_m0_time.cpp`, and the PPU register paths of
`memory.cpp`), per AGENTS.md "Reference order". Gambatte is GPL: ratboy's code is our own, written
from reading it; no code or data table is copied. Where real hardware is proven to differ, r717
stays the default and the hardware behaviour is a `PowerOn` option.

**Pinned status:** a rule counts as pinned when ratboy itself passes the named test ROM. At the
time of writing `crates/gb` has not yet been switched to this PPU, so nothing below is pinned by
ratboy yet; each rule names the tests (under `F:\ratboy-roms\game-boy-test-roms`) that should pin
it. Gambatte's own hwtests (`gambatte/`) pass on r717, so every one of them is a pinning test for
the default behaviour: the `_dmg08_` results for DMG and the `_cgb04c_` results for CGB.
`crates/ppu/check/main.rt` is a trace driver for the crate on its own (mode-3 lengths
172/173/177/179 for SCX 0/1/5/7; one object adds 11/10/7/6 dots at X = 0/9/12/167; ten objects at
one X add 65; checked, matching r717's formulas).

## Model

| r717 | ratboy | file |
|---|---|---|
| CPU cycle counter `cc` | `Ppu::cc`: +1 per dot, +2 per dot at double speed | lib.rt |
| `LyCounter` | `ly`, `ly_time`, `ds` | lycnt.rt |
| `PPUPriv` + state functions (`nextCallPtr`, `cycles`) | `PState` enum, `cycles` budget, `now` | render.rt |
| `predictCyclesUntilXpos_*` | `predict::predicted_next_xpos_time` | predict.rt |
| `SpriteMapper`/`OamReader` | `oam_buf`, `oam_lsbuf`, `oam_lu`, `sprite_map`, `sprite_num` | sprites.rt |
| `LycIrq`, `MStatIrqEvent` | `lyc_*`, `ms_*` | irqs.rt |
| `LCD` events (MinKeeper) | `ev[8]`, `ev_ly` | lcd.rt |
| `bgPalette`/`spPalette`, `dmgColorsBgr15` | `bg_palette`, `sp_palette`, `dmg_colors` | palette.rt |

- r717 updates the LCD lazily, up to the cycle of each access; ratboy calls the same `update(cc)`
  every dot (`Ppu::dot`; the quick path calls it with larger strides). The PPU state machine is
  designed to give the same result however the updates are split (r717 itself updates at
  arbitrary access points). In place of r717's `doFullTilesUnrolled`, `render::whole_tile` runs
  `Tile::f0..f5` back to back when the budget covers a whole tile with no sprite, window start or
  line end in it; nothing outside the PPU can change inside one update, so its result equals the
  per-cycle states'. `dot` skips the event scan while the clock is before `ev_next` (the earliest
  event; refreshed after every call that can move an event).
- Events due at the same time run in r717's MinKeeper order: `event_ly` first, then the memory
  event with the highest index (m0irq, m2irq, hdma, spritemap, lycirq, m1irq, updatewy2,
  oneshot_statirq).
- Writes apply r717's own offsets inside `write` (e.g. WX lands after `update(cc + 1 + cgb)`, SCX
  and SCY after `cc + 2*cgb`, CGB LCDC in two steps at `cc + 1` and `cc + 2`, WY's in-mode-3 copy
  6 cycles later on CGB); the console must make every PPU write land at the access point.
- Interrupts are reported with their due time (`irq_cc`) for r717's `flagIrq(bit, cc)`.
  `sync_ahead(2)` reproduces `Memory::ackIrq`'s `lcd_.update(cc + 2)`.
- `disabled_time` is `u64::MAX` (ratboy's clock never wraps; r717 resets its counter instead).

## Timing rules (all r717; tests that pin them)

- **LCD on** (`PPU::setLcdc`, `LCD::lcdcChange`): line 0 starts at the write, PPU state
  `M3Start` after `83 + cgb + 2` cycles; the sprite mapper is inactive for `80 << ds` + 1 cycles
  (no objects on that line; OAM/VRAM/STAT treat that period as unblocked/mode 0). Writing LCDC.7 =
  1 with LYC = 0, LYC interrupt enabled and the stored LYC flag clear raises a STAT interrupt at
  once (memory.cpp). GHW `enable_display/*`, `lcdirq_precedence/*`; MTS `lcdon_timing-GS`,
  `lcdon_write_timing-GS`.
- **LCD off:** all events disabled; STAT keeps the LYC flag it had; LY reads 0; HBlank DMA, if
  enabled, gets a request. GHW `enable_display/*`, `lycEnable/*`.
- **LY** (`getLyReg`): reads the next line 6 cycles (10 at double speed) before the LY counter
  moves on, with `ly & (ly + 1)` exactly at 6 (10); reads 0 for all of line 153. GHW `ly0/*`,
  `lycint_ly/*`, `lywrite/*`.
- **STAT mode** (`getStat`): mode 1 from frame cycle 144*456 - 2 to 70224 - 4 (+ds); mode 2 for
  line cycles < 77 or >= 453; mode 3 until 2 cycles before the predicted x = 167 time; mode 0
  otherwise; 0 during the inactive period after LCD-on. LYC flag from the comparator's LY
  (`getLycCmpLy`: LY + 2 (+2 ds) cycles late, line 153 → 0 at 6 cycles). GHW `m0int_m3stat/*`,
  `m2int_m3stat/*`, `lycint_lycflag/*`, `display_startstate/*`.
- **Interrupts:** VBlank at frame cycle 144*456 - 2 (with mode-1 STAT unless mode 2/0 sources
  were on); mode 2 at line cycle 452 (line 0 at 153*456 + 454); mode 0 at the predicted x = 166
  time; LYC at LYC*456 - 2 (LYC 0 at 153*456 + 6); blocking between sources per `MStatIrqEvent`
  and `LycIrq`; STAT writes and LYC writes can raise an interrupt at once under r717's
  `statChangeTriggers*` / `lycRegChangeTriggersStatIrq` rules (CGB normal speed: LYC-write
  interrupt 5 cycles later). GHW `m0int_m0irq`, `m1/*`, `m2int_m2irq`, `lycint_lycirq`,
  `lyc0int_m0irq`, `lyc153int_m2irq`, `miscmstatirq`, `m2enable`, `m0enable`, `lycEnable`;
  MTS `stat_irq_blocking`, `vblank_stat_intr-GS`, `intr_2_*`.
- **Mode 3** (render.rt): `M3Start` fetches the first tile while waiting SCX & 7 cycles, then the
  tile loop: 6 states per tile, a sprite at the current x costs the `LoadSprites` states (6
  cycles, plus waiting for the tile), the window costs `StartWindowDraw` (6 cycles); mode 3 ends
  at x = 168 (`xposEnd`). DMG with LCDC.1 = 0 skips sprites; CGB fetches them. GHW `sprites/*`,
  `window/*`, `scx_during_m3/*`, `bgtiledata/*`, `bgtilemap/*`, `scy/*`; MTS
  `intr_2_mode0_timing_sprites`, `hblank_ly_scx_timing-GS`; dmg-acid2, cgb-acid2.
- **Window:** `weMaster` (WY matched at line cycles 450/454, line 0 at 1 + cgb), or WY2 == LY in
  mode 3; starts where WX = x; WX = 166 DMG quirks; LCDC.5 changes mid-line per `setLcdc`.
  GHW `window/*`.
- **Sprites:** the scan copies Y/X of entry i as it passes (line cycle 2i - 1); line lists built
  at line cycle 80 (first 10 entries in OAM order), sorted by X (stable). Priority: CGB (both
  modes) lowest OAM index; DMG first in the X-sorted list. BG priority: CGB `(oam | tile attr)
  bit 7` against non-zero BG unless LCDC.0 = 0; DMG oam bit 7 against non-zero BG (BG index is 0
  when LCDC.0 = 0). GHW `sprites/*`, `oam_access/*`; cgb-acid2, dmg-acid2.
  *Hardware option not yet implemented:* real CGBs in DMG compatibility mode order objects by X
  (OPRI); r717 uses OAM index (Gambatte ignores OPRI).
- **OAM DMA:** the PPU reads a 0xFF page while it runs (`oamChange(rdisabledRam)`); CPU OAM
  access gives 0xFF / is lost. GHW `oamdma/*`; MTS `oam_dma*`.
- **Blocking** (`vramReadable`, `vramWritable`, `oamReadable`, `oamWritable`, `cgbpAccessible`):
  r717's line-cycle formulas (VRAM reads blocked from line cycle 76 + 3*cgb, writes from 79,
  palettes from 80, until 2 cycles before the predicted mode-0 time, etc.). GHW `vram_m3/*`,
  `vramw_m3end/*`, `oam_access/*`, `cgbpal_m3/*`.
- **Palettes:** DMG/compat mode: BGP/OBP0/OBP1 select among `dmg_colors` (shades on DMG; on CGB
  compat mode the colours copied from CGB palettes 0/0-1 at FF50). They have no effect in CGB
  mode (value still stored). BCPD/OCPD: written only if accessible and different; index
  auto-increments regardless; readable on CGB in both modes (r717). In compat mode a BGP write
  also overwrites palette RAM byte 0 (r717 stores BGP there). GHW `dmgpalette_during_m3/*`,
  `cgb_bgp_dumper`, `cgb_objp_dumper`; cgb-acid2.
- **Registers as read:** FF41 = stored (bit 7 + bits 3-6 + LYC flag while off) | mode | LYC flag;
  FF4F `0xFE | written` (CGB mode only); FF68/FF6A `| 0x40`; FF6C `| 0xFE`; FEA0-FEFF plain RAM on
  CGB (writes ignored on DMG). Power-on values per r717 initstate (FF41 $80, FF47 $FC, FF4F $FE,
  FF68 $C0, FF6A $C1, FF6C $FE; BG palette RAM $7FFF; OBJ palette RAM and FEA0-FEFF are power-on
  dumps the console must load). GHW `ioregs_reset_dumper.gbc`, `fexx_ffxx_dumper.gbc`.
- **HBlank DMA:** request at the predicted x = 167 time of each line (`memevent_hdma`), only while
  the CPU is not halted; `enableHdma` requests at once if in the HBlank period (`isHdmaPeriod`:
  LY < 144, at least 3 (+3 ds) cycles before the next LY, after this line's mode 0). GHW
  `dma/*` (hdma tests), `halt/*`.
- **Speed switch** (`PPU::speedChange`): video cycle kept, `now` decremented by 1 when leaving
  double speed, everything rescheduled; applied at `stop_cc + 8` from normal speed and at
  `stop_cc` from double speed, where `stop_cc` is the access cycle of STOP's second byte. The
  console reports the switch 4 cycles after that, so leaving double speed is applied in the past:
  the PPU rewinds its budget (signed, rounding down) so the cycles since then count at normal
  speed, as in r717. GHW `speedchange/*`, `lcd_offset/*`, every `*_lcdoffset*` test (101/103 of
  the 103 pass after this fix).
- **Post-boot without a boot ROM** (`post_boot`): positioned like r717's `PPU::loadState` for a
  state outside mode 3 at the given video cycle. UNPINNED (r717 needs a boot ROM).

## Headless mode

`set_render(false)` skips colour lookup and pixel output only; the sprite-word shifts, window
start checks and every timing path still run, so the machine state's timing is identical.

## Hardware options (not r717)

- DMG OAM corruption bug (`oam_bug_enabled`, off): formulas from SameBoy `memory.c` (MIT, ported;
  THIRD_PARTY_NOTICES.md must list `crates/ppu/src/oam_bug.rt`), row timing UNPINNED. blargg
  `oam_bug/*`.
- CGB revisions C/D/E (`Chip`) are recorded but change nothing in r717's PPU.

## Not modelled / unfinished

- LCD off: `vblank_started` fires 4 lines after the LCDC write and then once per frame, as r717's
  blit event (memory.cpp, LCDC write: `cc + (456*4 << ds)`); the console paints the blank frame
  on the second one, as r717 does (oracle campaign repro 3: white at +144096 ticks).
- `Gb::key` should treat the PPU's absolute times (`cc`, `now`, `ly_time`, `ev`, `lyc_time`,
  `oam_lu`, `last_m0_time`, `next_m0_time`) relative to `cc`.
