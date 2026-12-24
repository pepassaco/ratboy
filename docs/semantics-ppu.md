# PPU semantics (`crates/ppu`)

ratboy has one behaviour: the real hardware's, for CPU CGB C and DMG-B (AGENTS.md "Reference
order"). The PPU has two parts:

- the **timing core** (`lcd.rt`, `render.rt`, `predict.rt`, `sprites.rt`, `irqs.rt`, `lycnt.rt`):
  modes, STAT, LY/LYC, interrupts, VRAM/OAM/palette blocking, the mode-3 length the CPU sees,
  HBlank DMA. It is derived from Gambatte-Speedrun r717 (`F:\ratboy-ref\gsr-r717\libgambatte\src`:
  `video.cpp`, `video/ppu.cpp`, `video/sprite_mapper.cpp`, `video/ly_counter.cpp`,
  `video/lyc_irq.cpp`, `video/mstat_irq.h`, `video/next_m0_time.cpp`, the PPU paths of
  `memory.cpp`; GPL, attributed in each file) because r717 passes Gambatte's hardware tests, which
  were measured on CGB-04C and DMG-08;
- the **pixel pipeline** (`fifo.rt`, `fifo/*.rt`): dot-exact background/window and object
  fetchers and the two pixel FIFOs, which make every pixel. Ported from SameBoy `Core/display.c`
  (MIT; THIRD_PARTY_NOTICES.md), with register write timing adjusted where hardware tests say so.
  It replaced the r717 tile renderer, which drew whole tiles with mode-3 predictions and so put
  mid-mode-3 register changes on the wrong pixel (that renderer still runs inside the timing core
  for its timing, with `Ppu::r717_pixels = false`).

**Pinned status:** a rule counts as pinned when ratboy itself passes the named test ROM (under
`F:\ratboy-roms\game-boy-test-roms`). For the timing core, Gambatte's hwtests (`_dmg08_` for DMG,
`_cgb04c_` for CGB) are the pinning tests. `crates/ppu/check/main.rt` drives the crate on its own
(mode-3 lengths, a rendered frame, and the state encoding's round trip).

## Pixel pipeline (`fifo.rt`)

- **Alignment.** The pipeline takes its line position from the timing core's LY counter: its
  dot `d` is line cycle `d - 8` (`LINE_OFFSET`, `LINE_OFFSET_CGB`; DMG and CGB alike). Mode 3
  starts at dot 89 (SameBoy), so its mode 3 spans dots 84..256 + SCX & 7 with no objects, within
  a dot of the timing core's STAT mode 3 (line cycles 77..249). Pinned by mealybug-tearoom (`m3_window_timing*`,
  `m3_wx_*`, `m3_scx_*` pass only with 8). On the line the LCD was turned on there is no OAM scan
  and mode 3 starts 83 (CGB) / 84 (DMG) dots after the write (SameBoy; UNPINNED).
- **Lag and write timing.** The pipeline runs 4 clock units behind the console, so a write can
  reach it up to 2 T-cycles before its access point `A`. Writes are queued with their due time
  (`fifo/queue.rt`); the result does not depend on how often `Ppu::dot` is called. Timing per
  register (T-cycles from `A`; SameBoy's `cycle_write` conflict table, then hardware tests):

  | Register | DMG-B | CGB C normal speed | CGB C double speed |
  |---|---|---|---|
  | LCDC | `A-2`: bits 2-4, 6 new, BG_EN on; `A-1`: all (OBJ_EN off at `A-2` at x = 0 or during an object fetch) | `A`, bit 2 (OBJ_SIZE) `A+1` (mealybug `m3_lcdc_obj_size_change_scx`); bit 4 changing (either way) makes the tile-select glitch for 1 T-cycle | `A-2`: all but BG_EN/ENABLE, glitch if bit 4 changes; `A`: all |
  | SCY | `A-2` | `A` | `A-2` |
  | SCX | bits 3-7 `A-2`, bits 0-2 `A-1` | `A` | `A-2` |
  | BGP, OBP0, OBP1 | `A-2` | `A-1` | `A` |
  | WY | `A` | `A` | `A` |
  | WX | `A`, "just written" for 1 T-cycle | `A+1` | `A` |

  Where this departs from SameBoy: DMG LCDC map/data/size bits one T-cycle earlier and OBJ_EN one
  later (mealybug `m3_lcdc_*`); DMG SCY `A-2` (mealybug `m3_scy_change`); CGB double-speed SCY
  `A-2` (Gambatte `scy/*_ds_*`, 67/67 with it); DMG palettes without SameBoy's old | new step
  (Gambatte `dmgpalette_during_m3/*` 17/17, dmg08); DMG SCX in two steps (Gambatte
  `scx_during_m3/*`, dmg08, all pass only so; UNPINNED beyond them); CGB single speed: a rising
  bit 4 also opens the tile-select glitch (mealybug's PPU documentation; mealybug
  `m3_lcdc_tile_sel_*`, Gambatte `bgtiledata/*_spx*`, AGE `m3-bg-lcdc`), and only a 0x8000-mode
  tile's high byte becomes the glitch data (fitted to those tests: UNPINNED).
- **Revision choice (DMG).** mealybug's DMG pictures are of a DMG-blob; Gambatte's are of a
  DMG-08 (DMG-CPU B). They disagree by one T-cycle on palette writes. ratboy models DMG-B, so
  mealybug `m3_bgp_change` and `m3_bgp_change_sprites` fail on DMG on purpose (they pass with the
  blob timing, which the git history of `fifo/queue.rt` has). The two-step SCX passes both
  Gambatte's `scx_during_m3/*` and the blob's `m3_scx_high_5_bits`.
- **Fetcher, FIFOs, objects, window:** SameBoy's rules (`fifo/fetch.rt`, `fifo/pixel.rt`,
  `fifo/mode3.rt`): 2-dot VRAM reads, push when the background FIFO is empty, 8 junk pixels and
  SCX & 7 dropped at the start, object fetch waits for the fetcher then takes 6 dots, objects at X
  = 0 hold the pixel output, CGB tile-select glitch (CPU CGB C variant), CGB WX glitch, DMG window
  pixel insertion, DMG WX = WX - 1 start with the LCD shifting left. Object priority: by X on DMG
  and in DMG compatibility mode (OPRI bit 0), by OAM index in CGB mode. Compatibility mode colours
  come from the palettes copied at FF50 (`dmg_colors`). Pinned by mealybug, dmg-acid2 (DMG
  and CGB), cgb-acid2, AGE `m3-bg-*`, Gambatte `sprites/*`, `bgtilemap/*`, `cgbpal_m3/*`.
- **DMG WX = 166** (r717's "start pending"/"started" bits): with WY matched, the end of mode 3
  makes a start pending, whatever LCDC.5 says, without counting a window line. The next line's
  mode-3 start takes it: if LCDC.5 is on, the window starts at its second tile and the window line
  counts. LCDC.5 going on later (any dot) with a start pending starts it the same way; going off
  outside mode 3 cancels a started window. The window line counter restarts at line 0. Gambatte
  `window/on_screen/wxA6_*` 11/11 (478/478 window ids); r717's extra count at the first trigger
  is rejected by those tests.
- **Headless:** `set_render(false)` does not run the pipeline at all (it feeds nothing back);
  queued writes are applied at once. When rendering comes back on, the pipeline re-synchronises
  at the next line (the window line counter may be wrong for the rest of that frame).
- **OAM DMA** (strikethrough test, DMG and CGB; SameBoy display.c): while it runs and the CPU is
  not halted, the OAM scan does not reload its Y/X latches, so every entry scanned sees the last
  pair read before (up to 10 copies of one object); the object fetch reads OAM byte
  `(dest & !1) | (addr & 1)`, `dest` being the next byte the DMA writes. The pipeline takes `dest`
  and the byte's value at its own time (`dma_t0`, `oam_old`), so it does not depend on how far
  behind the console it runs. With the CPU halted the scan reads 0xFF. The timing core keeps
  r717's model (no objects during OAM DMA), which Gambatte `oamdma/*` pin for STAT.
- **Other write rules from hardware tests:** DMG LCDC clearing BG_EN just before the first
  visible pixel is off for that pixel (mealybug `m3_lcdc_bg_en_change`, DMG-B); the window's
  blank-pixel insertion on a WX re-match happens on CPU CGB C too (mealybug
  `m3_wx_4_change_sprites`; SameBoy limits it to DMG); DMG LCDC.5 cleared by the dot after a
  window tile's first fetcher dot still makes that tile a background one (mealybug
  `m3_lcdc_win_en_change_multiple_wx`, DMG-B; UNPINNED beyond it).
- **Not modelled:** STOP's PPU blocking, the fetchers' HDMA bus conflicts, the mode-3 abort when mode 3 overruns
  the line (the rest of the line is white; UNPINNED). The pipeline's mode-3 length does not yet
  drive STAT, the mode-0 interrupt or blocking; the timing core does.

## State encoding (`state.rt`)

`save_state` writes every field (little-endian, fixed order, absolute times as they are);
`load_state` reads exactly that back (false and no change on malformed input); `key` is the same
walk without the pending pixels, the render switches and the pixel pipeline, with absolute times
as offsets from `cc` (markers for "disabled" and "zero"). Checked by `crates/ppu/check`.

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

## Timing core rules (from r717; tests that pin them)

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
  at x = 168 (`xposEnd`). DMG with LCDC.1 = 0 skips sprites; CGB fetches them. Two hardware
  rules r717 lacks (both in `render.rt` and `predict.rt`): an object at X = 0 costs 11 cycles
  whatever SCX & 7 is (r717 overlaps it with the SCX wait: 11 - SCX & 7, at least 6), so the tile
  loop starts `min(SCX & 7, 5)` cycles later (`x0_sprite_wait`; Pan Docs "OBJ penalty algorithm",
  AGE `stat-mode-sprites*`); a window started by WX = 0 with SCX & 7 != 0 takes one cycle more
  (`wx0_extra`; AGE `stat-mode-window*`, verified on CPU CGB C). GHW `sprites/*`,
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
  console calls `set_double_speed` from that M-cycle's `complete_cpu`, before its T-cycles run, so
  the PPU clock is `stop_cc` itself. If the switch time is ever behind the PPU's clock, the PPU
  rewinds its budget (signed, rounding down) so the cycles since then count at the new speed, as
  in r717. GHW `speedchange/*` (all), `lcd_offset/*`, every `*_lcdoffset*` test,
  `oamdma_late_speedchange_stat_1`, `dma/*speedchange*`; AGE `spsw-mode0-cgbBCE`.
- **Post-boot without a boot ROM** (`post_boot`): positioned like r717's `PPU::loadState` for a
  state outside mode 3 at the given video cycle. UNPINNED (r717 needs a boot ROM).

## Headless mode

`set_render(false)` stops the pixel pipeline (above); the timing core never draws, so every
timing path runs the same either way. `Ppu::catch_up(dots)` advances in one stride when no event
falls inside (the quick engine's bulk path) and `next_event_cc()` says when the next one is.

## Hardware behaviour r717 does not have

- DMG OAM corruption bug (`oam_bug.rt`), always on for DMG and absent on CGB, also with monochrome
  software (Pan Docs "OAM Corruption Bug"). Formulas from SameBoy `memory.c` (MIT, ported); row
  timing UNPINNED beyond blargg `oam_bug/*`.
- The pixel pipeline (above): mealybug-tearoom, AGE `m3-bg-*`, dmg-acid2 on CGB.
- `Chip` keeps CGB D/E for the record; ratboy models CPU CGB C (and DMG-B) only.

## Not modelled / unfinished

- LCD off: `vblank_started` fires 4 lines after the LCDC write and then once per frame, as r717's
  blit event (memory.cpp, LCDC write: `cc + (456*4 << ds)`); the console paints the blank frame
  on the second one, as r717 does (oracle campaign repro 3: white at +144096 ticks).
- Gambatte PNG checks: all pass (331/331).
- AGE `m3-bg-bgp` on DMG: verified on a DMG-CPU C (blob), whose BGP write shows one pixel earlier
  than DMG-B's (Gambatte `dmgpalette_during_m3/*`, dmg08, pins the current timing), as with
  mealybug's blob pictures.
