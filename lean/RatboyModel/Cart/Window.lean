/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
/-! What a board's registers put at $A000-$BFFF (`crates/cart/src/window.rt`). -/

namespace Ratboy.Cart

inductive Window where
  | Open
  | Ram (i : Nat)
  | RamRo (i : Nat)
  | Nibble (i : Nat)
  | Rtc (reg : UInt8)
  | Ir
  | Huc3
deriving Repr, DecidableEq, Inhabited

def ram_window (len bank : Nat) (addr : UInt16) : Window :=
  if len == 0 then .Open
  else .Ram (((bank % 256) * 0x2000 + (addr &&& 0x1FFF).toNat) % len)

end Ratboy.Cart
