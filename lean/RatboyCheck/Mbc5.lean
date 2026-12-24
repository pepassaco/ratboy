/- ratboy formal model checks. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel
/-! Behaviour checks for the cartridge model, run when the project is built (Pan Docs, "MBC5"
and "HuC1"). The differential test against the Rattle code is `tests/test_cartcheck.py`. -/

namespace RatboyCheck.Mbc5

open Ratboy.Cart

/-- 8 banks of ROM, each filled with its number; 32 KiB of battery RAM filled with $FF. -/
def cart : Cart :=
  { rom := ⟨Array.ofFn (n := 8 * 0x4000) fun i => (i.val / 0x4000).toUInt8⟩
    mbc := .Mbc5 (Ratboy.Cart.Mbc5.new false)
    ram := ⟨Array.replicate 0x8000 0xFF⟩
    battery := true }

def enabled := cart.write 0x0000 0x0A

#guard cart.read 0x0000 == 0 && cart.read 0x4000 == 1
#guard (cart.write 0x2000 5).read 0x7FFF == 5
#guard (cart.write 0x2000 0).read 0x4000 == 0          -- bank 0 is selectable
#guard (cart.write 0x2000 13).read 0x4000 == 5         -- unconnected bank bits
#guard cart.read 0xA000 == 0xFF && (cart.write 0xA000 1).read_driven 0xA000 == none
#guard (enabled.write 0xA000 0x42).read 0xA000 == 0x42
#guard (cart.write 0x0000 0x1A).read_driven 0xA000 == none  -- only $0A enables
#guard ((enabled.write 0x4000 3).write 0xBFFF 7).ram.get! 0x7FFF == 7
#guard (((enabled.write 0xA000 0x42).power_cycle).write 0x0000 0x0A).read 0xA000 == 0x42

/-- HuC1 has no RAM enable: a write right after power-up does reach the save. -/
def huc1 : Cart := { cart with mbc := .Huc1 {} }

#guard (huc1.power_cycle.write 0xA000 0x42).ram.get! 0 == 0x42

end RatboyCheck.Mbc5
