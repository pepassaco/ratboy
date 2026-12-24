/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
/-! `ByteArray` cells under `set!`, for proofs about the memories. -/

namespace Ratboy.Mem

theorem size_set! (a : ByteArray) (i : Nat) (v : UInt8) : (a.set! i v).size = a.size := by
  cases a
  simp [ByteArray.set!, ByteArray.size]

theorem get!_set!_eq (a : ByteArray) (i : Nat) (v : UInt8) (h : i < a.size) :
    (a.set! i v).get! i = v := by
  cases a with | mk d =>
  have h' : i < d.size := h
  simp [ByteArray.set!, ByteArray.get!, h']

theorem get!_set!_ne (a : ByteArray) (i j : Nat) (v : UInt8) (h : i ≠ j) :
    (a.set! i v).get! j = a.get! j := by
  cases a with | mk d =>
  simp [ByteArray.set!, ByteArray.get!, getElem!_def, h]

end Ratboy.Mem
