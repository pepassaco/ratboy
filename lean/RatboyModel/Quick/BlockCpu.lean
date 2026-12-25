/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.CaseRunBlk
import RatboyModel.Quick.BlockCpu0
import RatboyModel.Quick.BlockCpu1
import RatboyModel.Quick.BlockCpu2
import RatboyModel.Quick.BlockCpu3
import RatboyModel.Quick.BlockCpuCb0
import RatboyModel.Quick.BlockCpuCb1
import RatboyModel.Quick.BlockCpuCb2
import RatboyModel.Quick.BlockCpuCb3
/-! **The CPU at every M-cycle of a block**: at a fetch, or inside an instruction that is neither
HALT nor STOP; and on the DMG no address on the increment/decrement unit is in OAM's page. -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

private theorem cbin_table : ∀ n < 256, GoalInCb (UInt8.ofNat n)
  | 0, _ => cbin00
  | 1, _ => cbin01
  | 2, _ => cbin02
  | 3, _ => cbin03
  | 4, _ => cbin04
  | 5, _ => cbin05
  | 6, _ => cbin06
  | 7, _ => cbin07
  | 8, _ => cbin08
  | 9, _ => cbin09
  | 10, _ => cbin0A
  | 11, _ => cbin0B
  | 12, _ => cbin0C
  | 13, _ => cbin0D
  | 14, _ => cbin0E
  | 15, _ => cbin0F
  | 16, _ => cbin10
  | 17, _ => cbin11
  | 18, _ => cbin12
  | 19, _ => cbin13
  | 20, _ => cbin14
  | 21, _ => cbin15
  | 22, _ => cbin16
  | 23, _ => cbin17
  | 24, _ => cbin18
  | 25, _ => cbin19
  | 26, _ => cbin1A
  | 27, _ => cbin1B
  | 28, _ => cbin1C
  | 29, _ => cbin1D
  | 30, _ => cbin1E
  | 31, _ => cbin1F
  | 32, _ => cbin20
  | 33, _ => cbin21
  | 34, _ => cbin22
  | 35, _ => cbin23
  | 36, _ => cbin24
  | 37, _ => cbin25
  | 38, _ => cbin26
  | 39, _ => cbin27
  | 40, _ => cbin28
  | 41, _ => cbin29
  | 42, _ => cbin2A
  | 43, _ => cbin2B
  | 44, _ => cbin2C
  | 45, _ => cbin2D
  | 46, _ => cbin2E
  | 47, _ => cbin2F
  | 48, _ => cbin30
  | 49, _ => cbin31
  | 50, _ => cbin32
  | 51, _ => cbin33
  | 52, _ => cbin34
  | 53, _ => cbin35
  | 54, _ => cbin36
  | 55, _ => cbin37
  | 56, _ => cbin38
  | 57, _ => cbin39
  | 58, _ => cbin3A
  | 59, _ => cbin3B
  | 60, _ => cbin3C
  | 61, _ => cbin3D
  | 62, _ => cbin3E
  | 63, _ => cbin3F
  | 64, _ => cbin40
  | 65, _ => cbin41
  | 66, _ => cbin42
  | 67, _ => cbin43
  | 68, _ => cbin44
  | 69, _ => cbin45
  | 70, _ => cbin46
  | 71, _ => cbin47
  | 72, _ => cbin48
  | 73, _ => cbin49
  | 74, _ => cbin4A
  | 75, _ => cbin4B
  | 76, _ => cbin4C
  | 77, _ => cbin4D
  | 78, _ => cbin4E
  | 79, _ => cbin4F
  | 80, _ => cbin50
  | 81, _ => cbin51
  | 82, _ => cbin52
  | 83, _ => cbin53
  | 84, _ => cbin54
  | 85, _ => cbin55
  | 86, _ => cbin56
  | 87, _ => cbin57
  | 88, _ => cbin58
  | 89, _ => cbin59
  | 90, _ => cbin5A
  | 91, _ => cbin5B
  | 92, _ => cbin5C
  | 93, _ => cbin5D
  | 94, _ => cbin5E
  | 95, _ => cbin5F
  | 96, _ => cbin60
  | 97, _ => cbin61
  | 98, _ => cbin62
  | 99, _ => cbin63
  | 100, _ => cbin64
  | 101, _ => cbin65
  | 102, _ => cbin66
  | 103, _ => cbin67
  | 104, _ => cbin68
  | 105, _ => cbin69
  | 106, _ => cbin6A
  | 107, _ => cbin6B
  | 108, _ => cbin6C
  | 109, _ => cbin6D
  | 110, _ => cbin6E
  | 111, _ => cbin6F
  | 112, _ => cbin70
  | 113, _ => cbin71
  | 114, _ => cbin72
  | 115, _ => cbin73
  | 116, _ => cbin74
  | 117, _ => cbin75
  | 118, _ => cbin76
  | 119, _ => cbin77
  | 120, _ => cbin78
  | 121, _ => cbin79
  | 122, _ => cbin7A
  | 123, _ => cbin7B
  | 124, _ => cbin7C
  | 125, _ => cbin7D
  | 126, _ => cbin7E
  | 127, _ => cbin7F
  | 128, _ => cbin80
  | 129, _ => cbin81
  | 130, _ => cbin82
  | 131, _ => cbin83
  | 132, _ => cbin84
  | 133, _ => cbin85
  | 134, _ => cbin86
  | 135, _ => cbin87
  | 136, _ => cbin88
  | 137, _ => cbin89
  | 138, _ => cbin8A
  | 139, _ => cbin8B
  | 140, _ => cbin8C
  | 141, _ => cbin8D
  | 142, _ => cbin8E
  | 143, _ => cbin8F
  | 144, _ => cbin90
  | 145, _ => cbin91
  | 146, _ => cbin92
  | 147, _ => cbin93
  | 148, _ => cbin94
  | 149, _ => cbin95
  | 150, _ => cbin96
  | 151, _ => cbin97
  | 152, _ => cbin98
  | 153, _ => cbin99
  | 154, _ => cbin9A
  | 155, _ => cbin9B
  | 156, _ => cbin9C
  | 157, _ => cbin9D
  | 158, _ => cbin9E
  | 159, _ => cbin9F
  | 160, _ => cbinA0
  | 161, _ => cbinA1
  | 162, _ => cbinA2
  | 163, _ => cbinA3
  | 164, _ => cbinA4
  | 165, _ => cbinA5
  | 166, _ => cbinA6
  | 167, _ => cbinA7
  | 168, _ => cbinA8
  | 169, _ => cbinA9
  | 170, _ => cbinAA
  | 171, _ => cbinAB
  | 172, _ => cbinAC
  | 173, _ => cbinAD
  | 174, _ => cbinAE
  | 175, _ => cbinAF
  | 176, _ => cbinB0
  | 177, _ => cbinB1
  | 178, _ => cbinB2
  | 179, _ => cbinB3
  | 180, _ => cbinB4
  | 181, _ => cbinB5
  | 182, _ => cbinB6
  | 183, _ => cbinB7
  | 184, _ => cbinB8
  | 185, _ => cbinB9
  | 186, _ => cbinBA
  | 187, _ => cbinBB
  | 188, _ => cbinBC
  | 189, _ => cbinBD
  | 190, _ => cbinBE
  | 191, _ => cbinBF
  | 192, _ => cbinC0
  | 193, _ => cbinC1
  | 194, _ => cbinC2
  | 195, _ => cbinC3
  | 196, _ => cbinC4
  | 197, _ => cbinC5
  | 198, _ => cbinC6
  | 199, _ => cbinC7
  | 200, _ => cbinC8
  | 201, _ => cbinC9
  | 202, _ => cbinCA
  | 203, _ => cbinCB
  | 204, _ => cbinCC
  | 205, _ => cbinCD
  | 206, _ => cbinCE
  | 207, _ => cbinCF
  | 208, _ => cbinD0
  | 209, _ => cbinD1
  | 210, _ => cbinD2
  | 211, _ => cbinD3
  | 212, _ => cbinD4
  | 213, _ => cbinD5
  | 214, _ => cbinD6
  | 215, _ => cbinD7
  | 216, _ => cbinD8
  | 217, _ => cbinD9
  | 218, _ => cbinDA
  | 219, _ => cbinDB
  | 220, _ => cbinDC
  | 221, _ => cbinDD
  | 222, _ => cbinDE
  | 223, _ => cbinDF
  | 224, _ => cbinE0
  | 225, _ => cbinE1
  | 226, _ => cbinE2
  | 227, _ => cbinE3
  | 228, _ => cbinE4
  | 229, _ => cbinE5
  | 230, _ => cbinE6
  | 231, _ => cbinE7
  | 232, _ => cbinE8
  | 233, _ => cbinE9
  | 234, _ => cbinEA
  | 235, _ => cbinEB
  | 236, _ => cbinEC
  | 237, _ => cbinED
  | 238, _ => cbinEE
  | 239, _ => cbinEF
  | 240, _ => cbinF0
  | 241, _ => cbinF1
  | 242, _ => cbinF2
  | 243, _ => cbinF3
  | 244, _ => cbinF4
  | 245, _ => cbinF5
  | 246, _ => cbinF6
  | 247, _ => cbinF7
  | 248, _ => cbinF8
  | 249, _ => cbinF9
  | 250, _ => cbinFA
  | 251, _ => cbinFB
  | 252, _ => cbinFC
  | 253, _ => cbinFD
  | 254, _ => cbinFE
  | 255, _ => cbinFF
  | n + 256, h => absurd h (by omega)

private theorem opin_table : ∀ n < 256, n ≠ 0xCB → GoalIn (UInt8.ofNat n)
  | 0, _, _ => opin00
  | 1, _, _ => opin01
  | 2, _, _ => opin02
  | 3, _, _ => opin03
  | 4, _, _ => opin04
  | 5, _, _ => opin05
  | 6, _, _ => opin06
  | 7, _, _ => opin07
  | 8, _, _ => opin08
  | 9, _, _ => opin09
  | 10, _, _ => opin0A
  | 11, _, _ => opin0B
  | 12, _, _ => opin0C
  | 13, _, _ => opin0D
  | 14, _, _ => opin0E
  | 15, _, _ => opin0F
  | 16, _, _ => opin10
  | 17, _, _ => opin11
  | 18, _, _ => opin12
  | 19, _, _ => opin13
  | 20, _, _ => opin14
  | 21, _, _ => opin15
  | 22, _, _ => opin16
  | 23, _, _ => opin17
  | 24, _, _ => opin18
  | 25, _, _ => opin19
  | 26, _, _ => opin1A
  | 27, _, _ => opin1B
  | 28, _, _ => opin1C
  | 29, _, _ => opin1D
  | 30, _, _ => opin1E
  | 31, _, _ => opin1F
  | 32, _, _ => opin20
  | 33, _, _ => opin21
  | 34, _, _ => opin22
  | 35, _, _ => opin23
  | 36, _, _ => opin24
  | 37, _, _ => opin25
  | 38, _, _ => opin26
  | 39, _, _ => opin27
  | 40, _, _ => opin28
  | 41, _, _ => opin29
  | 42, _, _ => opin2A
  | 43, _, _ => opin2B
  | 44, _, _ => opin2C
  | 45, _, _ => opin2D
  | 46, _, _ => opin2E
  | 47, _, _ => opin2F
  | 48, _, _ => opin30
  | 49, _, _ => opin31
  | 50, _, _ => opin32
  | 51, _, _ => opin33
  | 52, _, _ => opin34
  | 53, _, _ => opin35
  | 54, _, _ => opin36
  | 55, _, _ => opin37
  | 56, _, _ => opin38
  | 57, _, _ => opin39
  | 58, _, _ => opin3A
  | 59, _, _ => opin3B
  | 60, _, _ => opin3C
  | 61, _, _ => opin3D
  | 62, _, _ => opin3E
  | 63, _, _ => opin3F
  | 64, _, _ => opin40
  | 65, _, _ => opin41
  | 66, _, _ => opin42
  | 67, _, _ => opin43
  | 68, _, _ => opin44
  | 69, _, _ => opin45
  | 70, _, _ => opin46
  | 71, _, _ => opin47
  | 72, _, _ => opin48
  | 73, _, _ => opin49
  | 74, _, _ => opin4A
  | 75, _, _ => opin4B
  | 76, _, _ => opin4C
  | 77, _, _ => opin4D
  | 78, _, _ => opin4E
  | 79, _, _ => opin4F
  | 80, _, _ => opin50
  | 81, _, _ => opin51
  | 82, _, _ => opin52
  | 83, _, _ => opin53
  | 84, _, _ => opin54
  | 85, _, _ => opin55
  | 86, _, _ => opin56
  | 87, _, _ => opin57
  | 88, _, _ => opin58
  | 89, _, _ => opin59
  | 90, _, _ => opin5A
  | 91, _, _ => opin5B
  | 92, _, _ => opin5C
  | 93, _, _ => opin5D
  | 94, _, _ => opin5E
  | 95, _, _ => opin5F
  | 96, _, _ => opin60
  | 97, _, _ => opin61
  | 98, _, _ => opin62
  | 99, _, _ => opin63
  | 100, _, _ => opin64
  | 101, _, _ => opin65
  | 102, _, _ => opin66
  | 103, _, _ => opin67
  | 104, _, _ => opin68
  | 105, _, _ => opin69
  | 106, _, _ => opin6A
  | 107, _, _ => opin6B
  | 108, _, _ => opin6C
  | 109, _, _ => opin6D
  | 110, _, _ => opin6E
  | 111, _, _ => opin6F
  | 112, _, _ => opin70
  | 113, _, _ => opin71
  | 114, _, _ => opin72
  | 115, _, _ => opin73
  | 116, _, _ => opin74
  | 117, _, _ => opin75
  | 118, _, _ => opin76
  | 119, _, _ => opin77
  | 120, _, _ => opin78
  | 121, _, _ => opin79
  | 122, _, _ => opin7A
  | 123, _, _ => opin7B
  | 124, _, _ => opin7C
  | 125, _, _ => opin7D
  | 126, _, _ => opin7E
  | 127, _, _ => opin7F
  | 128, _, _ => opin80
  | 129, _, _ => opin81
  | 130, _, _ => opin82
  | 131, _, _ => opin83
  | 132, _, _ => opin84
  | 133, _, _ => opin85
  | 134, _, _ => opin86
  | 135, _, _ => opin87
  | 136, _, _ => opin88
  | 137, _, _ => opin89
  | 138, _, _ => opin8A
  | 139, _, _ => opin8B
  | 140, _, _ => opin8C
  | 141, _, _ => opin8D
  | 142, _, _ => opin8E
  | 143, _, _ => opin8F
  | 144, _, _ => opin90
  | 145, _, _ => opin91
  | 146, _, _ => opin92
  | 147, _, _ => opin93
  | 148, _, _ => opin94
  | 149, _, _ => opin95
  | 150, _, _ => opin96
  | 151, _, _ => opin97
  | 152, _, _ => opin98
  | 153, _, _ => opin99
  | 154, _, _ => opin9A
  | 155, _, _ => opin9B
  | 156, _, _ => opin9C
  | 157, _, _ => opin9D
  | 158, _, _ => opin9E
  | 159, _, _ => opin9F
  | 160, _, _ => opinA0
  | 161, _, _ => opinA1
  | 162, _, _ => opinA2
  | 163, _, _ => opinA3
  | 164, _, _ => opinA4
  | 165, _, _ => opinA5
  | 166, _, _ => opinA6
  | 167, _, _ => opinA7
  | 168, _, _ => opinA8
  | 169, _, _ => opinA9
  | 170, _, _ => opinAA
  | 171, _, _ => opinAB
  | 172, _, _ => opinAC
  | 173, _, _ => opinAD
  | 174, _, _ => opinAE
  | 175, _, _ => opinAF
  | 176, _, _ => opinB0
  | 177, _, _ => opinB1
  | 178, _, _ => opinB2
  | 179, _, _ => opinB3
  | 180, _, _ => opinB4
  | 181, _, _ => opinB5
  | 182, _, _ => opinB6
  | 183, _, _ => opinB7
  | 184, _, _ => opinB8
  | 185, _, _ => opinB9
  | 186, _, _ => opinBA
  | 187, _, _ => opinBB
  | 188, _, _ => opinBC
  | 189, _, _ => opinBD
  | 190, _, _ => opinBE
  | 191, _, _ => opinBF
  | 192, _, _ => opinC0
  | 193, _, _ => opinC1
  | 194, _, _ => opinC2
  | 195, _, _ => opinC3
  | 196, _, _ => opinC4
  | 197, _, _ => opinC5
  | 198, _, _ => opinC6
  | 199, _, _ => opinC7
  | 200, _, _ => opinC8
  | 201, _, _ => opinC9
  | 202, _, _ => opinCA
  | 203, _, h => absurd rfl h
  | 204, _, _ => opinCC
  | 205, _, _ => opinCD
  | 206, _, _ => opinCE
  | 207, _, _ => opinCF
  | 208, _, _ => opinD0
  | 209, _, _ => opinD1
  | 210, _, _ => opinD2
  | 211, _, _ => opinD3
  | 212, _, _ => opinD4
  | 213, _, _ => opinD5
  | 214, _, _ => opinD6
  | 215, _, _ => opinD7
  | 216, _, _ => opinD8
  | 217, _, _ => opinD9
  | 218, _, _ => opinDA
  | 219, _, _ => opinDB
  | 220, _, _ => opinDC
  | 221, _, _ => opinDD
  | 222, _, _ => opinDE
  | 223, _, _ => opinDF
  | 224, _, _ => opinE0
  | 225, _, _ => opinE1
  | 226, _, _ => opinE2
  | 227, _, _ => opinE3
  | 228, _, _ => opinE4
  | 229, _, _ => opinE5
  | 230, _, _ => opinE6
  | 231, _, _ => opinE7
  | 232, _, _ => opinE8
  | 233, _, _ => opinE9
  | 234, _, _ => opinEA
  | 235, _, _ => opinEB
  | 236, _, _ => opinEC
  | 237, _, _ => opinED
  | 238, _, _ => opinEE
  | 239, _, _ => opinEF
  | 240, _, _ => opinF0
  | 241, _, _ => opinF1
  | 242, _, _ => opinF2
  | 243, _, _ => opinF3
  | 244, _, _ => opinF4
  | 245, _, _ => opinF5
  | 246, _, _ => opinF6
  | 247, _, _ => opinF7
  | 248, _, _ => opinF8
  | 249, _, _ => opinF9
  | 250, _, _ => opinFA
  | 251, _, _ => opinFB
  | 252, _, _ => opinFC
  | 253, _, _ => opinFD
  | 254, _, _ => opinFE
  | 255, _, _ => opinFF
  | n + 256, h, _ => absurd h (by omega)

/-- `GoalIn` for every opcode, the CB prefix included. -/
theorem goal_in (op : UInt8) : GoalIn op := by
  by_cases hcb : op = 0xCB
  · subst hcb
    intro M B v irqs s x a d c' p hex
    cases hr : B.rd s x.pc with
    | none =>
      have : (dispatch ⟨B.rd s⟩ { x with opcode := 0xCB } { vram := v } 0xCB).2.2 = false := by
        simp (config := {decide := true}) only [dispatch, u8Shr, UInt8.reduceToNat, high, u8And,
          high3, prefixed, imm, with_rd, hr]
      rw [hex] at this
      exact Bool.noConfusion this
    | some cb =>
      have h := cbin_table cb.toNat cb.toNat_lt
      rw [UInt8.ofNat_toNat] at h
      exact h M B v irqs s x a d c' p hr hex
  · have h := opin_table op.toNat op.toNat_lt
      (fun e => hcb (by rw [← UInt8.ofNat_toNat (x := op), e]; rfl))
    rwa [UInt8.ofNat_toNat] at h

variable {M : Type}

theorem trace_at (Q : Cpu → Prop) (B : Bus M) (v : Bool) :
    ∀ (i n : Nat) (irqs : Nat → Irq) (x y : Cpu × M), Trace Q B v irqs n x → 0 < i → i < n →
      busRun B v irqs i x = some y → Q y.1 := by
  intro i
  induction i with
  | zero => intro n irqs x y _ h; exact absurd h (Nat.lt_irrefl 0)
  | succ i ih =>
    intro n irqs x y t _ hi h
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold busRun at h
    unfold Trace at t
    cases hs : busStep B v (irqs 0) x with
    | none => rw [hs] at h; cases h
    | some z =>
      rw [hs] at h t
      dsimp only at h t
      split at h
      case isFalse => cases h
      case isTrue =>
        rcases t with t | ⟨q, t⟩
        · exact absurd t (show m ≠ 0 by omega)
        cases i with
        | zero =>
          unfold busRun at h
          injection h with h
          subst h; exact q
        | succ i => exact ih m _ z y t (Nat.succ_pos _) (by omega) h

theorem busRun_prefix (B : Bus M) (v : Bool) :
    ∀ (i n : Nat) (irqs : Nat → Irq) (x z : Cpu × M), busRun B v irqs n x = some z → i ≤ n →
      ∃ y, busRun B v irqs i x = some y := by
  intro i
  induction i with
  | zero => intro n irqs x z _ _; exact ⟨x, rfl⟩
  | succ i ih =>
    intro n irqs x z h hi
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    unfold busRun at h
    cases hs : busStep B v (irqs 0) x with
    | none => rw [hs] at h; cases h
    | some w =>
      rw [hs] at h
      dsimp only at h
      split at h
      case isFalse => cases h
      case isTrue c =>
        obtain ⟨y, hy⟩ := ih m _ w z h (by omega)
        refine ⟨y, ?_⟩
        unfold busRun
        rw [hs]
        dsimp only
        rw [if_pos]
        · exact hy
        rw [Bool.or_eq_true] at c ⊢
        rcases c with c | c
        · have := of_decide_eq_true c
          exact Or.inl (decide_eq_true (by omega))
        · exact Or.inr c

/-- HALT and STOP are not accepted. -/
theorem exec_no_halt (m : Mem) (c c' : Cpu) (v : Bool) (p : Plan) (op : UInt8)
    (hex : exec m c { vram := v } op = (c', p, true)) : op ≠ 0x76 ∧ op ≠ 0x10 := by
  have h := congrArg (fun r => r.2.2) hex
  refine ⟨?_, ?_⟩ <;> intro e <;> subst e <;>
    simp (config := {decide := true}) [exec, load, low, row0] at h

/-- The instruction `block_eq` runs, at its M-cycle `i`. -/
theorem instr_at (B : Bus M) (v : Bool) (irqs : Nat → Irq) (s : M) (c c' : Cpu) (p : Plan)
    (op : UInt8) (hhb : c.halt_bug = false)
    (hirq : ¬(c.ime = true ∧ ((irqs 0).pending &&& 0x1F != 0) = true))
    (hop : B.rd s c.pc = some op) (hex : exec ⟨B.rd s⟩ c { vram := v } op = (c', p, true))
    (i : Nat) (hi0 : 0 < i) (hi : i < p.n) (y : Cpu × M)
    (hy : busRun B v irqs i (finalize c, s) = some y) :
    Good (FarRegs (fetched c op)) op y.1 := by
  have hd : dispatch ⟨B.rd s⟩ { fetched c op with opcode := op } { vram := v } op = (c', p, true) := by
    have e : ({ fetched c op with opcode := op } : Cpu) = fetched c op := rfl
    rw [e]
    have h : ∀ r : R, (r.1, r.2.1, r.2.2 && decide (r.2.1.n > 0)) = (c', p, true) →
        r = (c', p, true) := by
      intro r h
      obtain ⟨x, y, z⟩ := r
      simp only [Prod.mk.injEq, Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, _⟩ := h
      subst h1 h2 h3
      rfl
    exact h (dispatch ⟨B.rd s⟩ (fetched c op) { vram := v } op) hex
  have g := goal_in op M B v irqs s (fetched c op) c.pc op c' p hd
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
  have t : Trace (Good (FarRegs (fetched c op)) op) B v irqs p.n (finalize c, s) := by
    obtain ⟨m, hm⟩ : ∃ m, p.n = m + 1 := ⟨p.n - 1, by omega⟩
    have step : busStep B v (irqs 0) (finalize c, s) = some (Cpu.clock (finalize c) op (irqs 0), s) := by
      unfold busStep
      show (match B.rd s c.pc with
        | some d => some (Cpu.clock (finalize c) d (irqs 0), s)
        | none => none) = _
      rw [hop]
    rw [hm]
    unfold Trace
    rw [step, first]
    unfold Inside at g
    rw [hm, Nat.add_sub_cancel] at g
    exact g
  exact trace_at _ B v i p.n irqs _ y t hi0 hi hy

theorem far_of_near {v : UInt16} (h : near_oam v = false) : Far v := by
  unfold near_oam at h
  have h := of_decide_eq_false h
  rw [UInt16.lt_iff_toNat_lt, UInt16.toNat_sub] at h
  change ¬ (65536 - 65021 + v.toNat) % 65536 < 261 at h
  have hv : v.toNat < 65536 := v.toBitVec.isLt
  unfold Far
  omega

end Ratboy.Quick.Block

namespace Ratboy.Quick.BlockCpu

open Ratboy.Gb Ratboy.Gb.Clock Ratboy.Cpu Ratboy.Quick.Behind Ratboy.Quick.Lib Ratboy.Quick.Loop
open Ratboy.Quick.Assembly Ratboy.Quick.CaseCart Ratboy.Quick.AssemblyW Ratboy.Quick.CaseIo
  Ratboy.Quick.CaseBlock Ratboy.Quick.CaseBlockW Ratboy.Quick.CaseRunBlk
open Ratboy.Quick.Block (finalize busStep busRun)

variable {P A : Type} [LibPpu P] [QuickApu A]

/-- The CPU half of `PlainCond` at an M-cycle inside a block. -/
def InnerOk (gb : Gb P A) (c : Cpu.Cpu) : Prop :=
  (c.phase = .fetch ∨ (c.phase = .exec ∧ c.opcode ≠ 0x76 ∧ c.opcode ≠ 0x10)) ∧
  (gb.config.model = .Dmg → ∀ x, c.idu_addr = some x → x.toNat < 0xFE00 ∨ 0xFEFF < x.toNat)

/-- **Every M-cycle of a block is at such a CPU.** -/
theorem blk_inner (q : Loop.Quick) (gb : Gb P A) (limit room : UInt64) (single : Bool)
    (hfin : Block.finalize gb.cpu = gb.cpu) (k : Nat) (gb' : Gb P A)
    (hb : blk q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single = (k, gb')) :
    ∀ j, j < k → InnerOk gb (msteps q (vram_base gb) j gb).cpu := by
  refine (blk_ind q gb limit room single hfin k gb' hb
    (fun n => ∀ j, j < n → InnerOk gb (msteps q (vram_base gb) j gb).cpu)
    (fun j hj => absurd hj (Nat.not_lt_zero j)) ?_).1
  intro s total count c' p I _ r a hn _ j hj
  by_cases hlt : j < total
  · exact r j hlt
  obtain ⟨i, rfl⟩ : ∃ i, j = total + i := ⟨j - total, by omega⟩
  have hi : i < p.n := by omega
  obtain ⟨v, op, hop, hex⟩ := a.exec
  have regs : gb.config.model = .Dmg → Block.FarRegs (Block.fetched s.c op) ∧ Block.Far s.c.pc := by
    intro hm
    have hd : (env q gb (m_ticks gb) limit room (gb.ie &&& gb.iflag &&& 0x1F) single).dmg = true := by
      show (!(gb.config.model == .Cgb)) = true
      rw [hm]; rfl
    have o := a.oam
    rw [hd, Bool.true_and] at o
    have o := Bool.eq_false_iff.mpr o
    unfold Block.may_hit_oam at o
    simp only [Bool.or_eq_false_iff] at o
    obtain ⟨⟨⟨⟨o1, o2⟩, o3⟩, o4⟩, o5⟩ := o
    have f := Block.far_of_near o1
    have e : (Block.fetched s.c op).pc - 1 = s.c.pc ∧ (Block.fetched s.c op).sp = s.c.sp ∧
        (Block.fetched s.c op).b = s.c.b ∧ (Block.fetched s.c op).c = s.c.c ∧
        (Block.fetched s.c op).d = s.c.d ∧ (Block.fetched s.c op).e = s.c.e ∧
        (Block.fetched s.c op).h = s.c.h ∧ (Block.fetched s.c op).l = s.c.l := by
      unfold Block.fetched
      cases s.c.ime_scheduled <;>
        exact ⟨UInt16.add_sub_cancel _ _, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
    refine ⟨?_, f⟩
    unfold Block.FarRegs
    rw [e1, e2, e3, e4, e5, e6, e7, e8]
    exact ⟨f, Block.far_of_near o2, Block.far_of_near o3, Block.far_of_near o4,
      Block.far_of_near o5⟩
  rw [msteps_add]
  cases i with
  | zero =>
    show InnerOk gb (msteps q (vram_base gb) total gb).cpu
    rw [I.cpu]
    refine ⟨Or.inl rfl, fun hm x hx => ?_⟩
    have e : s.c.pc = x := Option.some.inj hx
    exact e ▸ Block.out0 (regs hm).2
  | succ i =>
    have hirq : ¬(s.c.ime = true ∧ (((irq_of gb).pending &&& 0x1F) != 0) = true) := by
      intro ⟨x, y⟩
      apply a.ime
      have z : (irq_of gb).pending &&& 0x1F = gb.ie &&& gb.iflag &&& 0x1F := and_idem31 _
      rw [z] at y
      show (s.c.ime && (gb.ie &&& gb.iflag &&& 0x1F) != 0) = true
      rw [x, y]; rfl
    have hrun := (Block.block_eq (bus q (vram_base gb)) v (fun _ => irq_of gb) s.g s.c c' p op
      I.halt_bug hirq hop hex).2
    obtain ⟨y, hy⟩ := Block.busRun_prefix _ _ (i + 1) _ _ _ _ hrun (by omega)
    have g := Block.instr_at (bus q (vram_base gb)) v (fun _ => irq_of gb) s.g s.c c' p op
      I.halt_bug hirq hop hex (i + 1) (Nat.succ_pos _) hi y hy
    have hirqg : irq_of (msteps q (vram_base gb) total gb) = irq_of gb := by
      unfold irq_of; rw [I.ie, I.iflag]
    rw [← I.cpu] at hy hrun
    obtain ⟨cf, mf⟩ := y
    have hc := (msteps_run q (vram_base gb) v (irq_of gb) (i + 1) _ s.g cf mf (Nat.succ_pos _)
      I.mem hirqg hy).2.1
    have hph := run_exec q (vram_base gb) v (irq_of gb) p.n _ s.g _ _ I.mem hirqg hrun (i + 1)
      (Nat.succ_pos _) hi
    have nh := Block.exec_no_halt _ _ _ _ _ _ hex
    refine ⟨Or.inr ⟨hph, ?_, ?_⟩, fun hm => ?_⟩
    · rw [hc, g.1]; exact nh.1
    · rw [hc, g.1]; exact nh.2
    · rw [hc]; exact g.2 (regs hm).1

end Ratboy.Quick.BlockCpu
