import Reuse.Core
open Garden
set_option linter.unusedVariables false

theorem proof_stock_pair : ∀ k : Nat, Preserves positive (follow (refill k) double) := by
  intro k
  intro s hs
  solve | simp_all only [Garden.positive, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.swap, Garden.bump] <;> omega

theorem proof_list_pair : ∀ x : Nat, Preserves occupied (follow (push x) mirror) := by
  intro x
  intro s hs
  solve | simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times]

theorem proof_pair_pair : ∀ k : Nat, Preserves balanced (follow swap (bump k)) := by
  intro k
  intro s hs
  solve | simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times]

theorem proof_repair : ∀ k : Nat, Preserves positive (follow (debit k) (refill 1)) := by
  intro k
  intro s hs
  solve | simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times]

theorem proof_cancel : Preserves balanced (follow swap swap) := by
  intro s hs
  assumption
