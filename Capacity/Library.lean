import Capacity.Sparse

/- 构造一个实际目录。纯串联枚举独立于完整库，避免生成用不到的循环结构。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

def pureShapes : Nat → List Tree
  | 0 => [x]
  | n+1 =>
    let smaller := pureShapes n
    x :: (smaller.bind fun a => smaller.map (s a)).filter (fun p => decide (size p ≤ n+1))

def series (start stop : Nat) :=
  (pureShapes stop).filter (fun p => decide (start ≤ size p))

def compact (lo hi : Nat) :=
  series 2 (lo+hi+2) ++ (series 1 hi).map r ++ (series 1 lo).bind inserts

theorem pure_iff (n : Nat) (p : Tree) :
    p ∈ pureShapes n ↔ binary p = true ∧ size p ≤ n := by
  induction n generalizing p with
  | zero => cases p <;> simp [pureShapes,binary,size]
  | succ n ih =>
    cases p with
    | x | r => simp [pureShapes,List.mem_bind,List.mem_map,binary,size]
    | s a b =>
      simp [pureShapes,List.mem_bind,List.mem_map,binary,size,ih]
      intro le
      simp [show size a ≤ n by omega,show size b ≤ n by omega]

theorem series_iff {lo hi : Nat} {p : Tree} :
    p ∈ series lo hi ↔ binary p = true ∧ lo ≤ size p ∧ size p ≤ hi := by
  simp [series,pure_iff,and_assoc,and_left_comm,and_comm]

private theorem no_repeats (n : Nat) : (pureShapes n).Nodup := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pureShapes,List.nodup_cons]
    constructor
    · simp [List.mem_filter,List.mem_bind,List.mem_map]
    · apply List.Sublist.nodup (List.filter_sublist _)
      apply List.pairwise_bind.mpr
      constructor
      · intro a _
        apply List.pairwise_map.mpr
        exact List.Pairwise.imp (fun ne e => ne (Tree.s.inj e).2) ih
      · apply List.Pairwise.imp _ ih
        intro a b ne p ma q mb eq
        obtain ⟨l,_,rfl⟩ := List.mem_map.mp ma
        obtain ⟨f,_,rfl⟩ := List.mem_map.mp mb
        exact ne (Tree.s.inj eq).1

theorem series_nodup (lo hi : Nat) : (series lo hi).Nodup :=
  (List.filter_sublist _).nodup (no_repeats hi)

theorem compact_rules {lo hi : Nat} (order : lo ≤ hi) :
    Rules (lo+hi+2) lo hi (compact lo hi) := by
  refine ⟨rfl,order,?_,?_,?_⟩
  · intro p pure lo' hi'
    by_cases big : 2 ≤ size p
    · have m := series_iff.mpr ⟨pure,big,hi'⟩
      simp [library,compact,m]
    · rcases one_tree pure (by omega) with rfl|rfl
      · simp [size] at lo'
      · simp [library,u]
  · intro p pure le
    by_cases zero : size p = 0
    · simp [library,zero_tree zero]
    · have m := series_iff.mpr ⟨pure,show 1 ≤ size p by omega,le⟩
      simp [library,compact,m]
  · intro p pure le z mem
    by_cases zero : size p = 0
    · rw [zero_tree zero] at mem
      simp [inserts] at mem
      simp [mem,library]
    · have m := series_iff.mpr ⟨pure,show 1 ≤ size p by omega,le⟩
      have into : z ∈ (series 1 lo).bind inserts := List.mem_bind.mpr ⟨p,m,mem⟩
      simp only [library,compact,List.mem_cons,List.mem_append]
      exact .inr (.inr (.inr into))

theorem compact_limited (lo hi : Nat) : Limited (lo+hi+2) (compact lo hi) := by
  intro p m
  simp only [library,compact,List.mem_cons,List.mem_append,List.mem_map,List.mem_bind] at m
  rcases m with rfl|rfl|((m|⟨q,m,rfl⟩)|⟨q,m,mem⟩)
  · simp [size]
  · simp [size]
  · exact (series_iff.mp m).2.2
  · have := (series_iff.mp m).2.2
    rw [size]; omega
  · have := (series_iff.mp m).2.2
    rw [insert_size mem]; omega

theorem compact_worst {lo hi : Nat} (order : lo ≤ hi) (n : Nat) :
    Garden.Eight.Worst (compact lo hi) n (worst (lo+hi+2) n) :=
  sparse_worst (compact_rules order) (compact_limited lo hi) n

#print axioms compact_worst
end Garden.Capacity
