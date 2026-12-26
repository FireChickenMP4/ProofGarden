import Capacity.FourAll

/- 容量四的 9 套 29 题最小逐题测试集。
   对任意候选库 ps，只需通过任一套 29 题并满足 ps.length ≤ 24，
   即可推出 ps 是七套最优库之一的排列，进而等价于 UpTo 4 与任意规模最坏值最优。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

def nineSuites4 : List (List Tree) :=
  suiteLeft4.bind fun c => suiteRight4.map (suite29 c)

private def suitePermBool (a b : List Tree) : Bool :=
  a.length == b.length && a.all (fun t => a.count t == b.count t)

theorem nineSuites4_spec :
    nineSuites4.length = 9 ∧
    ∀ ts ∈ nineSuites4, ts.length = 29 ∧ ts.Nodup ∧ ∀ t ∈ ts, size t ≤ 4 := by
  have hlen : nineSuites4.length = 9 := by decide
  have hall : nineSuites4.all (fun ts =>
      ts.length == 29 && decide ts.Nodup &&
      ts.all (fun t => decide (size t ≤ 4))) = true := by
    decide
  refine ⟨hlen, fun ts m => ?_⟩
  have h := List.all_eq_true.mp hall ts m
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem nineSuites4_distinct :
    nineSuites4.Pairwise (fun a b => ¬ a.Perm b) := by
  have check : nineSuites4.Pairwise (fun a b => suitePermBool a b = false) := by decide
  exact check.imp (fun {a b} h hp => by
    have eq : suitePermBool a b = true := by
      simp only [suitePermBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨hp.length_eq, fun t _ => hp.count_eq t⟩
    rw [eq] at h
    contradiction)

theorem nineSuites4_lower :
    ∀ ts ∈ nineSuites4, ∀ ps,
      (∀ t ∈ ts, cost ps t ≤ worst 4 (size t)) → 24 ≤ ps.length := by
  intro ts mts ps ok
  simp only [nineSuites4, List.mem_bind, List.mem_map] at mts
  obtain ⟨c, hc, d, hd, rfl⟩ := mts
  exact suite29_lower hc hd ok

theorem nineSuites4_classification :
    ∀ ts ∈ nineSuites4, ∀ ps,
      ((∀ t ∈ ts, cost ps t ≤ worst 4 (size t)) ∧ ps.length ≤ 24) ↔
      ∃ lib ∈ sevenOptima4, ps.Perm lib := by
  intro ts mts ps
  simp only [nineSuites4, List.mem_bind, List.mem_map] at mts
  obtain ⟨c, hc, d, hd, rfl⟩ := mts
  exact suite29_classification hc hd ps

theorem nineSuites4_upTo :
    ∀ ts ∈ nineSuites4, ∀ ps, ps.length ≤ 24 →
      ((∀ t ∈ ts, cost ps t ≤ worst 4 (size t)) ↔ UpTo 4 ps) := by
  intro ts mts ps short
  constructor
  · intro ok
    exact ((four_classification ps).mpr
      ((nineSuites4_classification ts mts ps).mp ⟨ok, short⟩)).1
  · intro ok t mt
    exact ok t ((nineSuites4_spec.2 ts mts).2.2 t mt)

theorem nineSuites4_minimal :
    ∀ ts ∈ nineSuites4, ∀ ps,
      ((∀ t ∈ ts, cost ps t ≤ worst 4 (size t)) ∧ ps.length ≤ 24) ↔
      (Limited 4 ps ∧ (∀ n, Garden.Eight.Worst ps n (worst 4 n)) ∧ ps.length ≤ 24) := by
  intro ts mts ps
  rw [nineSuites4_classification ts mts ps, ← four_minimal_classification ps]

def firstMissSuite (ts ps : List Tree) : Option Tree :=
  ts.find? fun t => decide (worst 4 (size t) < cost ps t)

theorem firstMissSuite_some {ts ps : List Tree} {t : Tree}
    (h : firstMissSuite ts ps = some t) :
    t ∈ ts ∧ worst 4 (size t) < cost ps t := by
  unfold firstMissSuite at h
  have miss := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true miss⟩

theorem firstMissSuite_iff {ts : List Tree} (mts : ts ∈ nineSuites4) (ps : List Tree) :
    (ps.length ≤ 24 ∧ firstMissSuite ts ps = none) ↔
    ∃ lib ∈ sevenOptima4, ps.Perm lib := by
  rw [← nineSuites4_classification ts mts ps, and_comm, firstMissSuite, List.find?_eq_none]
  simp only [decide_eq_true_eq, Nat.not_lt]

#print axioms nineSuites4_spec
#print axioms nineSuites4_distinct
#print axioms nineSuites4_lower
#print axioms nineSuites4_classification
#print axioms nineSuites4_upTo
#print axioms nineSuites4_minimal
#print axioms firstMissSuite_some
#print axioms firstMissSuite_iff
end Garden.Capacity
