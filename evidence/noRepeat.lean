import Reuse.Core
import Reuse.Facts
import Reuse.Chain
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

theorem proof_repair : ∀ k : Nat, Preserves positive (follow (debit k) (refill 1)) := by
  intro k
  intro s hs
  solve | simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times]

theorem proof_cancel : Preserves balanced (follow swap swap) := by
  apply Garden.chain
  apply Garden.swap_ok
  apply Garden.swap_ok
