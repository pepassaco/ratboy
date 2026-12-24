/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Cpu.Alu
/-! The CB-prefixed opcodes (`exec_cb.rt`). -/

namespace Ratboy.Cpu

/-- The operation in `cb_opcode` on `v`. BIT returns `v` unchanged. -/
def apply_cb (cpu : Cpu) (v : UInt8) : Cpu × UInt8 :=
  let n := (cpu.cb_opcode >>> 3) &&& 7
  match (cpu.cb_opcode >>> 6).toNat with
  | 0 => shift cpu n v
  | 1 => (bit cpu n v, v)
  | 2 => (cpu, v &&& ~~~((1 : UInt8) <<< n))
  | _ => (cpu, v ||| ((1 : UInt8) <<< n))

def exec_cb (cpu : Cpu) (data : UInt8) : Cpu :=
  match cpu.step.toNat with
  | 0 => read_imm cpu
  | 1 =>
    let cpu := { cpu with cb_opcode := data }
    let n := data &&& 7
    if n == 6 then read cpu (hl cpu)
    else
      let r := apply_cb cpu (get_r cpu n)
      finish (set_r r.1 n r.2)
  | 2 =>
    let r := apply_cb cpu data
    if r.1.cb_opcode >>> 6 == 1 then finish r.1 else write r.1 (hl r.1) r.2
  | _ => finish cpu

end Ratboy.Cpu
