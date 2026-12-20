import Arena.Model

/- 将回文反例对应到 pal_162 检索中第 12 格产生的两个子目标。 -/
namespace Garden

def addEnd (xs : List Nat) := ([].append xs).append [0]

theorem frame_splits : frame = follow addEnd (List.cons 0) := by rfl

theorem addEnd_breaks : ¬ Preserves palindrome addEnd := by
  intro h
  have wrong := h [1] (by unfold palindrome; decide)
  exact (by unfold palindrome; decide : ¬ palindrome (addEnd [1])) wrong

theorem addStart_breaks : ¬ Preserves palindrome (List.cons 0) := by
  intro h
  have wrong := h [1] (by unfold palindrome; decide)
  exact (by unfold palindrome; decide : ¬ palindrome (0 :: [1])) wrong

theorem safe_whole_bad_parts :
    Preserves palindrome (follow addEnd (List.cons 0)) ∧
    ¬ Preserves palindrome addEnd ∧ ¬ Preserves palindrome (List.cons 0) :=
  ⟨frame_splits ▸ frame_ok, addEnd_breaks, addStart_breaks⟩

#print axioms safe_whole_bad_parts

end Garden
