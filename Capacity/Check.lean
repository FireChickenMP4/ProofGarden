import Capacity.Classification

/- 用最短目录的有限判据检查候选。返回实际的树，便于把失败直接变成复现样例。
   目录过长时可能通过全部小题，所以把长度条件明确写进定理。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Minimum

def firstMiss (d : Nat) (ps : List Tree) : Option Tree :=
  (shapes d).find? fun t => decide (worst d (size t) < cost ps t)

theorem firstMiss_some {d : Nat} {ps : List Tree} {t : Tree}
    (h : firstMiss d ps = some t) :
    size t ≤ d ∧ worst d (size t) < cost ps t := by
  unfold firstMiss at h
  have miss := List.find?_some h
  exact ⟨(shape_iff d t).mp (List.mem_of_find?_eq_some h), of_decide_eq_true miss⟩

theorem firstMiss_iff {d : Nat} (pos : 1 ≤ d) {ps : List Tree}
    (short : ps.length ≤ minTotal d) : firstMiss d ps = none ↔ Minimal d ps := by
  rw [minimal_iff pos, and_iff_left short, firstMiss, List.find?_eq_none]
  simp only [shape_iff, decide_eq_true_eq, Nat.not_lt, UpTo]

theorem check_four (ps : List Tree) :
    (ps.length ≤ 24 ∧ firstMiss 4 ps = none) ↔ ∃ lib ∈ sevenOptima4, ps.Perm lib := by
  rw [← four_classification, and_comm, firstMiss, List.find?_eq_none]
  simp only [shape_iff, decide_eq_true_eq, Nat.not_lt, UpTo]

#print axioms firstMiss_some
#print axioms firstMiss_iff
#print axioms check_four
end Garden.Capacity
