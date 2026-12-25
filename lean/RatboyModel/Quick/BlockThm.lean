/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockEq0
import RatboyModel.Quick.BlockEq1
import RatboyModel.Quick.BlockEq2
import RatboyModel.Quick.BlockEq3
import RatboyModel.Quick.BlockCb0
import RatboyModel.Quick.BlockCb1
import RatboyModel.Quick.BlockCb2
import RatboyModel.Quick.BlockCb3
/-! **One block step of `crates/quick` is that many M-cycles of `Cpu::clock`** over plain memory,
for every instruction the block executor accepts. -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

private theorem cb_table : ∀ n < 256, GoalCb (UInt8.ofNat n)
  | 0, _ => cb00
  | 1, _ => cb01
  | 2, _ => cb02
  | 3, _ => cb03
  | 4, _ => cb04
  | 5, _ => cb05
  | 6, _ => cb06
  | 7, _ => cb07
  | 8, _ => cb08
  | 9, _ => cb09
  | 10, _ => cb0A
  | 11, _ => cb0B
  | 12, _ => cb0C
  | 13, _ => cb0D
  | 14, _ => cb0E
  | 15, _ => cb0F
  | 16, _ => cb10
  | 17, _ => cb11
  | 18, _ => cb12
  | 19, _ => cb13
  | 20, _ => cb14
  | 21, _ => cb15
  | 22, _ => cb16
  | 23, _ => cb17
  | 24, _ => cb18
  | 25, _ => cb19
  | 26, _ => cb1A
  | 27, _ => cb1B
  | 28, _ => cb1C
  | 29, _ => cb1D
  | 30, _ => cb1E
  | 31, _ => cb1F
  | 32, _ => cb20
  | 33, _ => cb21
  | 34, _ => cb22
  | 35, _ => cb23
  | 36, _ => cb24
  | 37, _ => cb25
  | 38, _ => cb26
  | 39, _ => cb27
  | 40, _ => cb28
  | 41, _ => cb29
  | 42, _ => cb2A
  | 43, _ => cb2B
  | 44, _ => cb2C
  | 45, _ => cb2D
  | 46, _ => cb2E
  | 47, _ => cb2F
  | 48, _ => cb30
  | 49, _ => cb31
  | 50, _ => cb32
  | 51, _ => cb33
  | 52, _ => cb34
  | 53, _ => cb35
  | 54, _ => cb36
  | 55, _ => cb37
  | 56, _ => cb38
  | 57, _ => cb39
  | 58, _ => cb3A
  | 59, _ => cb3B
  | 60, _ => cb3C
  | 61, _ => cb3D
  | 62, _ => cb3E
  | 63, _ => cb3F
  | 64, _ => cb40
  | 65, _ => cb41
  | 66, _ => cb42
  | 67, _ => cb43
  | 68, _ => cb44
  | 69, _ => cb45
  | 70, _ => cb46
  | 71, _ => cb47
  | 72, _ => cb48
  | 73, _ => cb49
  | 74, _ => cb4A
  | 75, _ => cb4B
  | 76, _ => cb4C
  | 77, _ => cb4D
  | 78, _ => cb4E
  | 79, _ => cb4F
  | 80, _ => cb50
  | 81, _ => cb51
  | 82, _ => cb52
  | 83, _ => cb53
  | 84, _ => cb54
  | 85, _ => cb55
  | 86, _ => cb56
  | 87, _ => cb57
  | 88, _ => cb58
  | 89, _ => cb59
  | 90, _ => cb5A
  | 91, _ => cb5B
  | 92, _ => cb5C
  | 93, _ => cb5D
  | 94, _ => cb5E
  | 95, _ => cb5F
  | 96, _ => cb60
  | 97, _ => cb61
  | 98, _ => cb62
  | 99, _ => cb63
  | 100, _ => cb64
  | 101, _ => cb65
  | 102, _ => cb66
  | 103, _ => cb67
  | 104, _ => cb68
  | 105, _ => cb69
  | 106, _ => cb6A
  | 107, _ => cb6B
  | 108, _ => cb6C
  | 109, _ => cb6D
  | 110, _ => cb6E
  | 111, _ => cb6F
  | 112, _ => cb70
  | 113, _ => cb71
  | 114, _ => cb72
  | 115, _ => cb73
  | 116, _ => cb74
  | 117, _ => cb75
  | 118, _ => cb76
  | 119, _ => cb77
  | 120, _ => cb78
  | 121, _ => cb79
  | 122, _ => cb7A
  | 123, _ => cb7B
  | 124, _ => cb7C
  | 125, _ => cb7D
  | 126, _ => cb7E
  | 127, _ => cb7F
  | 128, _ => cb80
  | 129, _ => cb81
  | 130, _ => cb82
  | 131, _ => cb83
  | 132, _ => cb84
  | 133, _ => cb85
  | 134, _ => cb86
  | 135, _ => cb87
  | 136, _ => cb88
  | 137, _ => cb89
  | 138, _ => cb8A
  | 139, _ => cb8B
  | 140, _ => cb8C
  | 141, _ => cb8D
  | 142, _ => cb8E
  | 143, _ => cb8F
  | 144, _ => cb90
  | 145, _ => cb91
  | 146, _ => cb92
  | 147, _ => cb93
  | 148, _ => cb94
  | 149, _ => cb95
  | 150, _ => cb96
  | 151, _ => cb97
  | 152, _ => cb98
  | 153, _ => cb99
  | 154, _ => cb9A
  | 155, _ => cb9B
  | 156, _ => cb9C
  | 157, _ => cb9D
  | 158, _ => cb9E
  | 159, _ => cb9F
  | 160, _ => cbA0
  | 161, _ => cbA1
  | 162, _ => cbA2
  | 163, _ => cbA3
  | 164, _ => cbA4
  | 165, _ => cbA5
  | 166, _ => cbA6
  | 167, _ => cbA7
  | 168, _ => cbA8
  | 169, _ => cbA9
  | 170, _ => cbAA
  | 171, _ => cbAB
  | 172, _ => cbAC
  | 173, _ => cbAD
  | 174, _ => cbAE
  | 175, _ => cbAF
  | 176, _ => cbB0
  | 177, _ => cbB1
  | 178, _ => cbB2
  | 179, _ => cbB3
  | 180, _ => cbB4
  | 181, _ => cbB5
  | 182, _ => cbB6
  | 183, _ => cbB7
  | 184, _ => cbB8
  | 185, _ => cbB9
  | 186, _ => cbBA
  | 187, _ => cbBB
  | 188, _ => cbBC
  | 189, _ => cbBD
  | 190, _ => cbBE
  | 191, _ => cbBF
  | 192, _ => cbC0
  | 193, _ => cbC1
  | 194, _ => cbC2
  | 195, _ => cbC3
  | 196, _ => cbC4
  | 197, _ => cbC5
  | 198, _ => cbC6
  | 199, _ => cbC7
  | 200, _ => cbC8
  | 201, _ => cbC9
  | 202, _ => cbCA
  | 203, _ => cbCB
  | 204, _ => cbCC
  | 205, _ => cbCD
  | 206, _ => cbCE
  | 207, _ => cbCF
  | 208, _ => cbD0
  | 209, _ => cbD1
  | 210, _ => cbD2
  | 211, _ => cbD3
  | 212, _ => cbD4
  | 213, _ => cbD5
  | 214, _ => cbD6
  | 215, _ => cbD7
  | 216, _ => cbD8
  | 217, _ => cbD9
  | 218, _ => cbDA
  | 219, _ => cbDB
  | 220, _ => cbDC
  | 221, _ => cbDD
  | 222, _ => cbDE
  | 223, _ => cbDF
  | 224, _ => cbE0
  | 225, _ => cbE1
  | 226, _ => cbE2
  | 227, _ => cbE3
  | 228, _ => cbE4
  | 229, _ => cbE5
  | 230, _ => cbE6
  | 231, _ => cbE7
  | 232, _ => cbE8
  | 233, _ => cbE9
  | 234, _ => cbEA
  | 235, _ => cbEB
  | 236, _ => cbEC
  | 237, _ => cbED
  | 238, _ => cbEE
  | 239, _ => cbEF
  | 240, _ => cbF0
  | 241, _ => cbF1
  | 242, _ => cbF2
  | 243, _ => cbF3
  | 244, _ => cbF4
  | 245, _ => cbF5
  | 246, _ => cbF6
  | 247, _ => cbF7
  | 248, _ => cbF8
  | 249, _ => cbF9
  | 250, _ => cbFA
  | 251, _ => cbFB
  | 252, _ => cbFC
  | 253, _ => cbFD
  | 254, _ => cbFE
  | 255, _ => cbFF
  | n + 256, h => absurd h (by omega)

theorem goal_cb (cb : UInt8) : GoalCb cb := by
  have h := cb_table cb.toNat cb.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

theorem opCB : Goal 0xCB := by
  intro M B v irqs s x a d c' p hex
  cases hr : B.rd s x.pc with
  | none =>
    have : (dispatch ⟨B.rd s⟩ { x with opcode := 0xCB } { vram := v } 0xCB).2.2 = false := by
      simp (config := {decide := true}) only [dispatch, u8Shr, UInt8.reduceToNat, high, u8And,
        high3, prefixed, imm, with_rd, hr, ↓reduceIte]
    rw [hex] at this
    exact Bool.noConfusion this
  | some cb => exact goal_cb cb M B v irqs s x a d c' p hr hex

private theorem op_table : ∀ n < 256, Goal (UInt8.ofNat n)
  | 0, _ => op00
  | 1, _ => op01
  | 2, _ => op02
  | 3, _ => op03
  | 4, _ => op04
  | 5, _ => op05
  | 6, _ => op06
  | 7, _ => op07
  | 8, _ => op08
  | 9, _ => op09
  | 10, _ => op0A
  | 11, _ => op0B
  | 12, _ => op0C
  | 13, _ => op0D
  | 14, _ => op0E
  | 15, _ => op0F
  | 16, _ => op10
  | 17, _ => op11
  | 18, _ => op12
  | 19, _ => op13
  | 20, _ => op14
  | 21, _ => op15
  | 22, _ => op16
  | 23, _ => op17
  | 24, _ => op18
  | 25, _ => op19
  | 26, _ => op1A
  | 27, _ => op1B
  | 28, _ => op1C
  | 29, _ => op1D
  | 30, _ => op1E
  | 31, _ => op1F
  | 32, _ => op20
  | 33, _ => op21
  | 34, _ => op22
  | 35, _ => op23
  | 36, _ => op24
  | 37, _ => op25
  | 38, _ => op26
  | 39, _ => op27
  | 40, _ => op28
  | 41, _ => op29
  | 42, _ => op2A
  | 43, _ => op2B
  | 44, _ => op2C
  | 45, _ => op2D
  | 46, _ => op2E
  | 47, _ => op2F
  | 48, _ => op30
  | 49, _ => op31
  | 50, _ => op32
  | 51, _ => op33
  | 52, _ => op34
  | 53, _ => op35
  | 54, _ => op36
  | 55, _ => op37
  | 56, _ => op38
  | 57, _ => op39
  | 58, _ => op3A
  | 59, _ => op3B
  | 60, _ => op3C
  | 61, _ => op3D
  | 62, _ => op3E
  | 63, _ => op3F
  | 64, _ => op40
  | 65, _ => op41
  | 66, _ => op42
  | 67, _ => op43
  | 68, _ => op44
  | 69, _ => op45
  | 70, _ => op46
  | 71, _ => op47
  | 72, _ => op48
  | 73, _ => op49
  | 74, _ => op4A
  | 75, _ => op4B
  | 76, _ => op4C
  | 77, _ => op4D
  | 78, _ => op4E
  | 79, _ => op4F
  | 80, _ => op50
  | 81, _ => op51
  | 82, _ => op52
  | 83, _ => op53
  | 84, _ => op54
  | 85, _ => op55
  | 86, _ => op56
  | 87, _ => op57
  | 88, _ => op58
  | 89, _ => op59
  | 90, _ => op5A
  | 91, _ => op5B
  | 92, _ => op5C
  | 93, _ => op5D
  | 94, _ => op5E
  | 95, _ => op5F
  | 96, _ => op60
  | 97, _ => op61
  | 98, _ => op62
  | 99, _ => op63
  | 100, _ => op64
  | 101, _ => op65
  | 102, _ => op66
  | 103, _ => op67
  | 104, _ => op68
  | 105, _ => op69
  | 106, _ => op6A
  | 107, _ => op6B
  | 108, _ => op6C
  | 109, _ => op6D
  | 110, _ => op6E
  | 111, _ => op6F
  | 112, _ => op70
  | 113, _ => op71
  | 114, _ => op72
  | 115, _ => op73
  | 116, _ => op74
  | 117, _ => op75
  | 118, _ => op76
  | 119, _ => op77
  | 120, _ => op78
  | 121, _ => op79
  | 122, _ => op7A
  | 123, _ => op7B
  | 124, _ => op7C
  | 125, _ => op7D
  | 126, _ => op7E
  | 127, _ => op7F
  | 128, _ => op80
  | 129, _ => op81
  | 130, _ => op82
  | 131, _ => op83
  | 132, _ => op84
  | 133, _ => op85
  | 134, _ => op86
  | 135, _ => op87
  | 136, _ => op88
  | 137, _ => op89
  | 138, _ => op8A
  | 139, _ => op8B
  | 140, _ => op8C
  | 141, _ => op8D
  | 142, _ => op8E
  | 143, _ => op8F
  | 144, _ => op90
  | 145, _ => op91
  | 146, _ => op92
  | 147, _ => op93
  | 148, _ => op94
  | 149, _ => op95
  | 150, _ => op96
  | 151, _ => op97
  | 152, _ => op98
  | 153, _ => op99
  | 154, _ => op9A
  | 155, _ => op9B
  | 156, _ => op9C
  | 157, _ => op9D
  | 158, _ => op9E
  | 159, _ => op9F
  | 160, _ => opA0
  | 161, _ => opA1
  | 162, _ => opA2
  | 163, _ => opA3
  | 164, _ => opA4
  | 165, _ => opA5
  | 166, _ => opA6
  | 167, _ => opA7
  | 168, _ => opA8
  | 169, _ => opA9
  | 170, _ => opAA
  | 171, _ => opAB
  | 172, _ => opAC
  | 173, _ => opAD
  | 174, _ => opAE
  | 175, _ => opAF
  | 176, _ => opB0
  | 177, _ => opB1
  | 178, _ => opB2
  | 179, _ => opB3
  | 180, _ => opB4
  | 181, _ => opB5
  | 182, _ => opB6
  | 183, _ => opB7
  | 184, _ => opB8
  | 185, _ => opB9
  | 186, _ => opBA
  | 187, _ => opBB
  | 188, _ => opBC
  | 189, _ => opBD
  | 190, _ => opBE
  | 191, _ => opBF
  | 192, _ => opC0
  | 193, _ => opC1
  | 194, _ => opC2
  | 195, _ => opC3
  | 196, _ => opC4
  | 197, _ => opC5
  | 198, _ => opC6
  | 199, _ => opC7
  | 200, _ => opC8
  | 201, _ => opC9
  | 202, _ => opCA
  | 203, _ => opCB
  | 204, _ => opCC
  | 205, _ => opCD
  | 206, _ => opCE
  | 207, _ => opCF
  | 208, _ => opD0
  | 209, _ => opD1
  | 210, _ => opD2
  | 211, _ => opD3
  | 212, _ => opD4
  | 213, _ => opD5
  | 214, _ => opD6
  | 215, _ => opD7
  | 216, _ => opD8
  | 217, _ => opD9
  | 218, _ => opDA
  | 219, _ => opDB
  | 220, _ => opDC
  | 221, _ => opDD
  | 222, _ => opDE
  | 223, _ => opDF
  | 224, _ => opE0
  | 225, _ => opE1
  | 226, _ => opE2
  | 227, _ => opE3
  | 228, _ => opE4
  | 229, _ => opE5
  | 230, _ => opE6
  | 231, _ => opE7
  | 232, _ => opE8
  | 233, _ => opE9
  | 234, _ => opEA
  | 235, _ => opEB
  | 236, _ => opEC
  | 237, _ => opED
  | 238, _ => opEE
  | 239, _ => opEF
  | 240, _ => opF0
  | 241, _ => opF1
  | 242, _ => opF2
  | 243, _ => opF3
  | 244, _ => opF4
  | 245, _ => opF5
  | 246, _ => opF6
  | 247, _ => opF7
  | 248, _ => opF8
  | 249, _ => opF9
  | 250, _ => opFA
  | 251, _ => opFB
  | 252, _ => opFC
  | 253, _ => opFD
  | 254, _ => opFE
  | 255, _ => opFF
  | n + 256, h => absurd h (by omega)

theorem goal_all (op : UInt8) : Goal op := by
  have h := op_table op.toNat op.toNat_lt
  rwa [UInt8.ofNat_toNat] at h

/-- **The block executor is the CPU.** From an instruction boundary `c` (about to fetch at PC, no
HALT bug, no interrupt to dispatch), if `exec` accepts the instruction, then running the CPU
M-cycle by M-cycle over the same plain memory for `p.n` M-cycles (whatever the interrupt lines
do after the fetch) makes exactly the plain accesses, stays inside the instruction until the last,
and ends in the CPU and memory `block::run` leaves. -/
theorem block_eq {M : Type} (B : Bus M) (v : Bool) (irqs : Nat → Irq) (s : M) (c c' : Cpu)
    (p : Plan) (op : UInt8) (hhb : c.halt_bug = false)
    (hirq : ¬(c.ime = true ∧ ((irqs 0).pending &&& 0x1F != 0) = true))
    (hop : B.rd s c.pc = some op) (hex : exec ⟨B.rd s⟩ c { vram := v } op = (c', p, true)) :
    0 < p.n ∧
      busRun B v irqs p.n (finalize c, s) = some (finalize c', apply_writes B s p.writes) := by
  have parts : ∀ r : R, (r.1, r.2.1, r.2.2 && decide (r.2.1.n > 0)) = (c', p, true) →
      r = (c', p, true) ∧ 0 < p.n := by
    intro r h
    obtain ⟨x, y, z⟩ := r
    simp only [Prod.mk.injEq, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    subst h1 h2 h3
    exact ⟨rfl, h4⟩
  obtain ⟨hd, hn⟩ := parts (dispatch ⟨B.rd s⟩ (fetched c op) { vram := v } op) hex
  have hop' : ({ fetched c op with opcode := op } : Cpu) = fetched c op := rfl
  have g := goal_all op M B v irqs s (fetched c op) c.pc op c' p (by rw [hop']; exact hd)
  have first : Cpu.clock (finalize c) op (irqs 0) =
      exec_with (fun x => fetch_inner x op (irqs 0)) (started (fetched c op) c.pc op) op (irqs 0) := by
    have nodisp : ¬((finalize c).ime && (irqs 0).pending &&& 0x1F != 0) = true := by
      rw [Bool.and_eq_true]; exact hirq
    have st : start_instr (finalize c) op = started (fetched c op) c.pc op := by
      unfold start_instr started fetched finalize
      cases h : c.ime_scheduled <;> simp [hhb, h]
    show fetch_done (finalize c) op (irqs 0) = _
    unfold fetch_done fetch_with
    rw [if_neg nodisp, st]
  refine ⟨hn, ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, p.n = m + 1 := ⟨p.n - 1, by omega⟩
  have step : busStep B v (irqs 0) (finalize c, s) = some (Cpu.clock (finalize c) op (irqs 0), s) := by
    unfold busStep
    show (match B.rd s c.pc with
      | some d => some (Cpu.clock (finalize c) d (irqs 0), s)
      | none => none) = _
    rw [hop]
  unfold Tail at g
  rw [hm, Nat.add_sub_cancel, ← first] at g
  rw [hm]
  show (match busStep B v (irqs 0) (finalize c, s) with
    | some y => if m = 0 || y.1.phase == Phase.exec then busRun B v (fun k => irqs (k + 1)) m y else none
    | none => none) = _
  rw [step]
  exact g

end Ratboy.Quick.Block
