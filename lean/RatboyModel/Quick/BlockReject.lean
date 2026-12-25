/- ratboy formal model. SPDX-License-Identifier: GPL-2.0-only. -/
import RatboyModel.Quick.BlockRun
/-! `block::run` executes in place and, when an instruction turns out not to be plain, puts back
only `pc`, `opcode`, `z`, `w`, `cb_opcode`, `ime` and `ime_scheduled`. That is enough: **no handler
changes anything else before it rejects.** -/

namespace Ratboy.Quick.Block

open Ratboy.Cpu

/-- Unfold one handler and look at each of its ends: a rejected one has changed only what
`restore` puts back. -/
local macro "rejects" h:ident : tactic => `(tactic| (
  repeat' split at $h:ident
  all_goals first
    | rfl
    | (exact absurd $h (by simp))
    | (simp at $h:ident)))

theorem row0_reject (m : Mem) (c0 c : Cpu) (p : Plan) (op : UInt8) (hc : restore c0 c = c0)
    (h : (row0 m c p op).2.2 = false) : restore c0 (row0 m c p op).1 = c0 := by
  revert h
  simp only [row0, imm, imm2, with_rd]
  repeat' split
  all_goals intro h
  all_goals first
    | exact hc
    | exact Bool.noConfusion h

theorem low_reject (m : Mem) (c0 c : Cpu) (p : Plan) (op : UInt8) (hc : restore c0 c = c0)
    (h : (low m c p op).2.2 = false) : restore c0 (low m c p op).1 = c0 := by
  revert h
  simp only [low, row0, indirect, inc_dec_op, imm, imm2, with_rd]
  repeat' split
  all_goals intro h
  all_goals first
    | exact hc
    | exact Bool.noConfusion h

theorem load_reject (m : Mem) (c0 c : Cpu) (p : Plan) (op : UInt8) (hc : restore c0 c = c0)
    (h : (load m c p op).2.2 = false) : restore c0 (load m c p op).1 = c0 := by
  revert h
  simp only [load, with_rd]
  repeat' split
  all_goals intro h
  all_goals first
    | exact hc
    | exact Bool.noConfusion h

theorem alu_reject (m : Mem) (c0 c : Cpu) (p : Plan) (op : UInt8) (hc : restore c0 c = c0)
    (h : (alu_r m c p op).2.2 = false) : restore c0 (alu_r m c p op).1 = c0 := by
  revert h
  simp only [alu_r, with_rd]
  repeat' split
  all_goals intro h
  all_goals first
    | exact hc
    | exact Bool.noConfusion h

theorem high0_reject (m : Mem) (c0 c : Cpu) (p : Plan) (op : UInt8) (hc : restore c0 c = c0)
    (h : (high0 m c p op).2.2 = false) : restore c0 (high0 m c p op).1 = c0 := by
  revert h
  simp only [high0, pop2, imm, with_rd]
  repeat' split
  all_goals intro h
  all_goals first
    | exact hc
    | exact Bool.noConfusion h

theorem high1_reject (m : Mem) (c0 c : Cpu) (p : Plan) (op : UInt8) (hc : restore c0 c = c0)
    (h : (high1 m c p op).2.2 = false) : restore c0 (high1 m c p op).1 = c0 := by
  revert h
  simp only [high1, pop2, with_rd]
  repeat' split
  all_goals intro h
  all_goals first
    | exact hc
    | exact Bool.noConfusion h

theorem high2_reject (m : Mem) (c0 c : Cpu) (p : Plan) (op : UInt8) (hc : restore c0 c = c0)
    (h : (high2 m c p op).2.2 = false) : restore c0 (high2 m c p op).1 = c0 := by
  revert h
  simp only [high2, jump, imm, imm2, with_rd]
  repeat' split
  all_goals intro h
  all_goals first
    | exact hc
    | exact Bool.noConfusion h

theorem prefixed_reject (m : Mem) (c0 c : Cpu) (p : Plan) (hc : restore c0 c = c0)
    (h : (prefixed m c p).2.2 = false) : restore c0 (prefixed m c p).1 = c0 := by
  revert h
  simp only [prefixed, imm, with_rd]
  repeat' split
  all_goals intro h
  all_goals first
    | exact hc
    | exact Bool.noConfusion h

theorem call_reject (m : Mem) (c0 c : Cpu) (p : Plan) (t : Bool) (hc : restore c0 c = c0)
    (h : (call m c p t).2.2 = false) : restore c0 (call m c p t).1 = c0 := by
  revert h
  simp only [call, push2, imm, imm2, with_rd]
  repeat' split
  all_goals intro h
  all_goals first
    | exact hc
    | exact Bool.noConfusion h

theorem push_reject (c0 c : Cpu) (p : Plan) (v : UInt16) (n : Nat) (k : Cpu → Plan → R)
    (hc : restore c0 c = c0) (hk : ∀ c' p', (k c' p').2.2 = true)
    (h : (push2 c p v n k).2.2 = false) : restore c0 (push2 c p v n k).1 = c0 := by
  revert h
  unfold push2
  dsimp only
  split
  · intro _; exact hc
  · intro h
    rw [hk] at h
    exact Bool.noConfusion h

theorem high3_reject (m : Mem) (c0 c : Cpu) (p : Plan) (op : UInt8) (hc : restore c0 c = c0)
    (h : (high3 m c p op).2.2 = false) : restore c0 (high3 m c p op).1 = c0 := by
  revert h
  unfold high3
  split
  · simp only [jump, imm, imm2, with_rd]
    repeat' split
    all_goals intro h
    all_goals first
      | exact hc
      | exact Bool.noConfusion h
  · exact prefixed_reject m c0 c p hc
  · intro h; exact Bool.noConfusion h
  · intro h; exact Bool.noConfusion h
  · intro _; exact hc

theorem high_reject (m : Mem) (c0 c : Cpu) (p : Plan) (op : UInt8) (hc : restore c0 c = c0)
    (h : (high m c p op).2.2 = false) : restore c0 (high m c p op).1 = c0 := by
  revert h
  unfold high
  split
  · exact high0_reject m c0 c p op hc
  · exact high1_reject m c0 c p op hc
  · exact high2_reject m c0 c p op hc
  · exact high3_reject m c0 c p op hc
  · split
    · intro _; exact hc
    · exact call_reject m c0 c p _ hc
  · split
    · exact push_reject c0 c p _ 4 _ hc (fun _ _ => rfl)
    · split
      · exact call_reject m c0 c p true hc
      · intro _; exact hc
  · simp only [imm, with_rd]
    repeat' split
    all_goals intro h
    all_goals first
      | exact hc
      | exact Bool.noConfusion h
  · exact push_reject c0 c p _ 4 _ hc (fun _ _ => rfl)

/-- An accepted instruction has a length. -/
local macro "has_length" : tactic => `(tactic| (
  repeat' split
  all_goals intro h
  all_goals first
    | exact Nat.succ_pos _
    | exact Bool.noConfusion h))

theorem low_length (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) :
    (low m c p op).2.2 = true → 0 < (low m c p op).2.1.n := by
  simp only [low, row0, indirect, inc_dec_op, imm, imm2, with_rd]
  has_length

theorem load_length (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) :
    (load m c p op).2.2 = true → 0 < (load m c p op).2.1.n := by
  simp only [load, with_rd]
  has_length

theorem alu_length (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) :
    (alu_r m c p op).2.2 = true → 0 < (alu_r m c p op).2.1.n := by
  simp only [alu_r, with_rd]
  has_length

theorem high_length (m : Mem) (c : Cpu) (p : Plan) (op : UInt8) :
    (high m c p op).2.2 = true → 0 < (high m c p op).2.1.n := by
  simp only [high, high0, high1, high2, high3, prefixed, call, jump, push2, pop2, imm, imm2, with_rd]
  has_length

/-- **A rejected instruction leaves nothing behind** that `block::run` does not put back:
`restore` of what `exec` left is the CPU as it was. -/
theorem exec_reject (m : Mem) (c : Cpu) (p : Plan) (op : UInt8)
    (h : (exec m c p op).2.2 = false) : restore c (exec m c p op).1 = c := by
  have hc : restore c (fetched c op) = c := by
    unfold restore fetched
    cases h : c.ime_scheduled <;> cases c <;> simp_all
  have length : (dispatch m (fetched c op) p op).2.2 = true →
      0 < (dispatch m (fetched c op) p op).2.1.n := by
    unfold dispatch
    split
    · exact low_length m _ p op
    · exact load_length m _ p op
    · exact alu_length m _ p op
    · exact high_length m _ p op
  have rejected : (dispatch m (fetched c op) p op).2.2 = false →
      restore c (dispatch m (fetched c op) p op).1 = c := by
    unfold dispatch
    split
    · exact low_reject m c _ p op hc
    · exact load_reject m c _ p op hc
    · exact alu_reject m c _ p op hc
    · exact high_reject m c _ p op hc
  have e : exec m c p op =
      ((dispatch m (fetched c op) p op).1, (dispatch m (fetched c op) p op).2.1,
        (dispatch m (fetched c op) p op).2.2 && decide ((dispatch m (fetched c op) p op).2.1.n > 0)) := rfl
  rw [e] at h ⊢
  refine rejected ?_
  cases hd : (dispatch m (fetched c op) p op).2.2
  · rfl
  · have := length hd
    rw [hd] at h
    simp [this] at h

end Ratboy.Quick.Block
