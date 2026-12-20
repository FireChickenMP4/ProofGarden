import Reuse.Core
import Reuse.Facts
import Reuse.Chain
import Reuse.Repeat
open Garden
set_option linter.unusedVariables false

theorem proof_stock_pair : ∀ k : Nat, Preserves positive (follow (refill k) double) := by
  intro k
  apply Garden.chain
  apply Garden.refill_ok
  apply Garden.double_ok

theorem proof_list_pair : ∀ x : Nat, Preserves occupied (follow (push x) mirror) := by
  intro x
  apply Garden.chain
  apply Garden.push_ok
  apply Garden.mirror_ok

theorem proof_pair_pair : ∀ k : Nat, Preserves balanced (follow swap (bump k)) := by
  intro k
  apply Garden.chain
  apply Garden.swap_ok
  apply Garden.bump_ok

theorem proof_stock_loop : ∀ n : Nat, Preserves positive (times n double) := by
  intro n
  apply Garden.repeat_ok
  apply Garden.double_ok

theorem proof_list_loop : ∀ n : Nat, Preserves occupied (times n mirror) := by
  intro n
  apply Garden.repeat_ok
  apply Garden.mirror_ok

theorem proof_pair_loop : ∀ n : Nat, Preserves balanced (times n swap) := by
  intro n
  apply Garden.repeat_ok
  apply Garden.swap_ok

theorem proof_stock_nested : ∀ n k : Nat, Preserves positive (times n (follow double (refill k))) := by
  intro n k
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.double_ok
  apply Garden.refill_ok

theorem proof_list_nested : ∀ n x : Nat, Preserves occupied (times n (follow mirror (push x))) := by
  intro n x
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.mirror_ok
  apply Garden.push_ok

theorem proof_pair_nested : ∀ n k : Nat, Preserves balanced (times n (follow (bump k) swap)) := by
  intro n k
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.bump_ok
  apply Garden.swap_ok

theorem proof_stock_two : ∀ n m k : Nat, Preserves positive (follow (times n double) (times m (refill k))) := by
  intro n m k
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.double_ok
  apply Garden.repeat_ok
  apply Garden.refill_ok

theorem proof_list_two : ∀ n m x : Nat, Preserves occupied (follow (times n mirror) (times m (push x))) := by
  intro n m x
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.mirror_ok
  apply Garden.repeat_ok
  apply Garden.push_ok

theorem proof_pair_two : ∀ n m k : Nat, Preserves balanced (follow (times n swap) (times m (bump k))) := by
  intro n m k
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.swap_ok
  apply Garden.repeat_ok
  apply Garden.bump_ok

theorem proof_repair : ∀ k : Nat, Preserves positive (follow (debit k) (refill 1)) := by
  intro k
  intro s hs
  solve | simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times]

theorem proof_cancel : Preserves balanced (follow swap swap) := by
  apply Garden.chain
  apply Garden.swap_ok
  apply Garden.swap_ok
