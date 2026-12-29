import Mathlib.Data.List.Infix
import Mathlib.Data.List.Lemmas

namespace Search.BranchExample

/- 这组例子用于解释题意，独立于计分。具体列表展示了前缀和尾部的差别。 -/
theorem shifted : [4, 7, 9].tail[0] = [4, 7, 9][1] := rfl

theorem notPrefix : ¬ ([4, 7, 9].tail <+: [4, 7, 9]) := by
  intro h
  obtain ⟨t, ht⟩ := h
  have bad : (7 : Nat) = 4 := congrArg (fun xs : List Nat => xs.headD 0) ht
  exact (by decide : (7 : Nat) ≠ 4) bad

private theorem nextBound {α : Type u} {n : Nat} (l : List α) (h : n < l.tail.length) :
    n + 1 < l.length := by
  cases l with
  | nil => exact False.elim (Nat.not_lt_zero n h)
  | cons _ _ => exact Nat.succ_lt_succ h

/- 手工按列表形状分情况。空列表时越界，非空列表时两边按定义相等。 -/
theorem tailIndex {α : Type u} {n : Nat} (l : List α) (h : n < l.tail.length) :
    l.tail[n] = l[n + 1]'(nextBound l h) := by
  cases l with
  | nil => exact False.elim (Nat.not_lt_zero n h)
  | cons _ _ => rfl

open Lean Meta in
run_meta do
  let hand ← getConstInfo ``tailIndex
  for name in [`List.nthLe_tail, `List.getElem_tail] do
    let original ← getConstInfo name
    let target := original.instantiateTypeLevelParams (hand.levelParams.map mkLevelParam)
    unless ← isDefEq target hand.type do throwError "different list statement"

#print axioms shifted
#print axioms notPrefix
#print axioms tailIndex

end Search.BranchExample
