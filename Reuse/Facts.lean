import Reuse.Core

namespace Garden

theorem refill_ok (k : Nat) : Preserves positive (refill k) := by
  intro n hn
  exact Nat.lt_of_lt_of_le hn (Nat.le_add_right n k)

theorem double_ok : Preserves positive double := by
  intro n hn
  exact Nat.lt_of_lt_of_le hn (Nat.le_add_right n n)

theorem push_ok (x : Nat) : Preserves occupied (push x) := by
  intro xs _
  exact List.cons_ne_nil _ _

theorem mirror_ok : Preserves occupied mirror := by
  intro xs hx h
  apply hx
  simpa [mirror] using congrArg List.reverse h

theorem swap_ok : Preserves balanced swap := by
  intro p h
  exact Eq.symm h

theorem bump_ok (k : Nat) : Preserves balanced (bump k) := by
  intro p h
  exact congrArg (fun n => n + k) h

end Garden
