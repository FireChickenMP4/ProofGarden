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

theorem proof_stock_loop : ∀ n : Nat, Preserves positive (times n double) := by
  intro n
  intro s hs
  solve | induction n <;> simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times] <;> omega

theorem proof_list_loop : ∀ n : Nat, Preserves occupied (times n mirror) := by
  intro n
  intro s hs
  solve | induction n <;> simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times] <;> omega

theorem proof_pair_loop : ∀ n : Nat, Preserves balanced (times n swap) := by
  intro n
  intro s hs
  solve | induction n <;> simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times] <;> omega

theorem proof_stock_nested : ∀ n k : Nat, Preserves positive (times n (follow double (refill k))) := by
  intro n k
  intro s hs
  solve | induction n <;> simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times] <;> omega

theorem proof_list_nested : ∀ n x : Nat, Preserves occupied (times n (follow mirror (push x))) := by
  intro n x
  intro s hs
  solve | induction n <;> simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times] <;> omega

theorem proof_pair_nested : ∀ n k : Nat, Preserves balanced (times n (follow (bump k) swap)) := by
  intro n k
  intro s hs
  solve | induction n <;> simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times] <;> omega

theorem proof_stock_two : ∀ n m k : Nat, Preserves positive (follow (times n double) (times m (refill k))) := by
  intro n m k
  intro s hs
  solve | induction n <;> simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times] <;> induction m <;> simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times] <;> omega

theorem proof_list_two : ∀ n m x : Nat, Preserves occupied (follow (times n mirror) (times m (push x))) := by
  intro n m x
  intro s hs
  solve | induction n <;> simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times] <;> induction m <;> simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times] <;> omega

theorem proof_pair_two : ∀ n m k : Nat, Preserves balanced (follow (times n swap) (times m (bump k))) := by
  intro n m k
  intro s hs
  solve | induction n <;> simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times] <;> induction m <;> simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times] <;> omega

theorem proof_repair : ∀ k : Nat, Preserves positive (follow (debit k) (refill 1)) := by
  intro k
  intro s hs
  solve | simp_all [Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times]

theorem proof_cancel : Preserves balanced (follow swap swap) := by
  intro s hs
  assumption
