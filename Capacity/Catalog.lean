import Capacity.Cutting
import Boundary.Profile

namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

/- 每一层只保留大小不超过当前容量的树。用成员刻画定理保证候选库存在，
   从而任意容量的最坏值结论都有实际可代入的有限目录。 -/
def shapes : Nat → List Tree
  | 0 => [x]
  | d+1 =>
    let smaller := shapes d
    x :: (smaller.map r ++
      (smaller.bind fun a => smaller.map (s a)).filter (fun p => decide (size p ≤ d+1)))

def catalog (d : Nat) := (shapes d).filter (fun t => decide (2 ≤ size t))

theorem shape_iff (d : Nat) (t : Tree) : t ∈ shapes d ↔ size t ≤ d := by
  induction d generalizing t with
  | zero => cases t <;> simp [shapes,size]
  | succ d ih =>
    cases t <;>
      simp [shapes,List.mem_bind,List.mem_map,List.mem_filter,size,ih] <;> omega

theorem catalog_iff (d : Nat) (t : Tree) : t ∈ catalog d ↔ 2 ≤ size t ∧ size t ≤ d := by
  simp [catalog,shape_iff,and_comm]

theorem limited {d : Nat} (pos : 1 ≤ d) : Limited d (catalog d) := by
  intro p m
  simp only [library,List.mem_cons] at m
  rcases m with rfl|rfl|m
  · exact pos
  · exact pos
  · exact ((catalog_iff _ _).mp m).2

theorem complete (d : Nat) : Complete d (catalog d) := by
  intro p lo hi
  simp only [library,List.mem_cons,catalog_iff]
  by_cases big : 2 ≤ size p
  · exact .inr (.inr ⟨big,hi⟩)
  cases p with
  | x => simp [size] at lo
  | r a =>
    rw [size] at big
    exact .inl (congrArg r (zero_tree (by omega)))
  | s a b =>
    rw [size] at big
    exact .inr (.inl (by rw [zero_tree (t:=a) (by omega),zero_tree (t:=b) (by omega)]))

theorem catalog_worst {d : Nat} (pos : 1 ≤ d) (n : Nat) :
    Garden.Eight.Worst (catalog d) n (worst d n) :=
  exact_worst pos (limited pos) (complete d) n

theorem at_three : (∀ p ∈ catalog 3, p ∈ fixed) ∧ (∀ p ∈ fixed, p ∈ catalog 3) := by
  decide

theorem agrees (n : Nat) : worst 3 n = Garden.Eight.bound n := by
  have full : Complete 3 fixed := by
    intro p lo hi
    have mem := complete 3 p lo hi
    simp only [library,List.mem_cons] at mem ⊢
    exact mem.imp_right (fun m => m.imp_right (at_three.1 p))
  have lim : Limited 3 fixed := by
    intro p m
    apply limited (by decide : 1 ≤ 3)
    simp only [library,List.mem_cons] at m ⊢
    exact m.imp_right (fun e => e.imp_right (at_three.2 p))
  exact (exact_worst (by decide) lim full n).unique (Garden.Eight.fixed_optimal n)

theorem tips_binary {t : Tree} (pure : binary t = true) : tips t = size t + 1 := by
  induction t with
  | x => rfl
  | r => cases pure
  | s a b ha hb =>
    rw [binary,Bool.and_eq_true] at pure
    rw [tips,size,ha pure.1,hb pure.2]
    omega

theorem one_block {d n : Nat} (pos : 1 ≤ n) (le : n ≤ d) : blocks d n = 1 := by
  have div : (2*n+1)/(d+1) < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  unfold blocks
  split <;> omega

/- 只比较前 d 个规模，就能强制得到大小 2 到 d 的每一个纯串联模板。 -/
theorem mandatory {d : Nat} {ps : List Tree}
    (ok : ∀ t, size t ≤ d → cost ps t ≤ worst d (size t))
    {p : Tree} (pure : binary p = true) (big : 2 ≤ size p) (fits : size p ≤ d) :
    p ∈ ps := by
  apply Garden.Eight.required (least ps p).1 big
  have h := ok p fits
  rw [worst,one_block (by omega) fits,← tips_binary pure] at h
  exact h

#print axioms catalog_worst
#print axioms agrees
#print axioms mandatory
end Garden.Capacity
