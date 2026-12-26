/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Ppu.FieldKeep
/-! `r717_pixels` and `ds` are not written by the timing core (`ds` only by `speed_change`);
`ly_time`, `ev_ly`, `lcdc` are kept by the functions that do not catch up. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace Ratboy.Ppu

set_option maxHeartbeats 1000000
set_option maxRecDepth 20000

field_keeps r717_pixels r717
field_keeps ds ds
field_keeps ly_time ly_time
field_keeps ev_ly ev_ly
field_keeps lcdc lcdc

theorem Ppu_write_r717 (p : Ppu) (a : UInt16) (v : UInt8) : (Ppu.write p a v).r717_pixels = p.r717_pixels := by
  have k : (Ppu.refresh_ev_next (Lcd.cpu_write p.toCore a v)).r717_pixels = p.r717_pixels := by
    rw [refresh_ev_next_r717, Lcd.cpu_write_r717]
  unfold Ppu.write
  dsimp only
  split <;> exact k

theorem Ppu_enable_hdma_r717 (p : Ppu) : (Ppu.enable_hdma p).r717_pixels = p.r717_pixels := by
  show (Ppu.refresh_ev_next (Lcd.enable_hdma p.toCore)).r717_pixels = p.r717_pixels
  rw [refresh_ev_next_r717, Lcd.enable_hdma_r717]

theorem Ppu_set_oam_dma_r717 (p : Ppu) (on : Bool) : (Ppu.set_oam_dma p on).r717_pixels = p.r717_pixels := by
  unfold Ppu.set_oam_dma
  dsimp only
  split
  · rfl
  · rw [refresh_ev_next_r717]
    split <;> simp

theorem Ppu_write_ds (p : Ppu) (a : UInt16) (v : UInt8) : (Ppu.write p a v).ds = p.ds := by
  have k : (Ppu.refresh_ev_next (Lcd.cpu_write p.toCore a v)).ds = p.ds := by
    rw [refresh_ev_next_ds, Lcd.cpu_write_ds]
  unfold Ppu.write
  dsimp only
  split <;> exact k

theorem Ppu_enable_hdma_ds (p : Ppu) : (Ppu.enable_hdma p).ds = p.ds := by
  show (Ppu.refresh_ev_next (Lcd.enable_hdma p.toCore)).ds = p.ds
  rw [refresh_ev_next_ds, Lcd.enable_hdma_ds]

theorem Ppu_set_oam_dma_ds (p : Ppu) (on : Bool) : (Ppu.set_oam_dma p on).ds = p.ds := by
  unfold Ppu.set_oam_dma
  dsimp only
  split
  · rfl
  · rw [refresh_ev_next_ds]
    split <;> simp

theorem Ppu_set_double_speed_r717 (p : Ppu) (on : Bool) : (Ppu.set_double_speed p on).r717_pixels = p.r717_pixels := by
  unfold Ppu.set_double_speed
  split
  · rfl
  · show (Ppu.refresh_ev_next (Lcd.speed_change p.toCore _)).r717_pixels = p.r717_pixels
    rw [refresh_ev_next_r717, Lcd.speed_change_r717]

end Ratboy.Ppu
