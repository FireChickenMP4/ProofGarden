import Boundary.Unique
import Boundary.Tally

/- 与原实验的具体目录对接。最坏值相同只要求逐个规模的最大值相同，
   每棵树的最短推导仍可能相差很大。 -/
namespace Garden.Eight
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum Garden.Small

theorem fixed_spec :
    fixed.length = 28 ∧ fixed.Nodup ∧ (∀ p ∈ fixed, 1 ≤ size p ∧ size p ≤ 3) ∧
    (∀ p ∈ eight, p ∈ fixed) := by decide

theorem fixed_optimal : Optimal fixed :=
  optimal_of_contains fixed_spec.2.2.1 fixed_spec.2.2.2

theorem Worst.unique {ps : List Tree} {n a b : Nat} (ha : Worst ps n a) (hb : Worst ps n b) :
    a = b := by
  obtain ⟨t,ht,et⟩ := ha.2
  obtain ⟨s,hs,es⟩ := hb.2
  have := ha.1 s hs
  have := hb.1 t ht
  omega

def Matches (ps : List Tree) : Prop := ∀ n, ∃ k, Worst ps n k ∧ Worst fixed n k

theorem matches_iff (ps : List Tree) : Matches ps ↔ Optimal ps := by
  constructor
  · intro h n
    obtain ⟨k,hp,hf⟩ := h n
    exact (hf.unique (fixed_optimal n)) ▸ hp
  · exact fun h n => ⟨_,h n,fixed_optimal n⟩

theorem unique_minimum (ps : List Tree) :
    (Matches ps ∧ ps.length ≤ 8) ↔ ps.Perm eight := by
  constructor
  · rintro ⟨same,short⟩
    obtain ⟨le,uniq⟩ := necessary ((matches_iff ps).mp same)
    exact uniq (by omega)
  · intro perm
    have valid : Legal ps := by
      intro p m
      have h := spec.1 p (perm.mem_iff.mp m)
      omega
    exact ⟨(matches_iff ps).mpr (optimal_of_contains valid (fun _ m => perm.mem_iff.mpr m)),
      Nat.le_of_eq (perm.length_eq.trans spec.2.1)⟩

/- 单边链上只要目录中所有可用的模式至多含两个内部节点，
   每两次串联至少花费一次调用。这个条件允许任意多的非链模式。 -/
def spine : Tree → Bool
  | x => true
  | s x b => spine b
  | _ => false

private theorem spine_seq {a b : Tree} : spine (s a b) = true ↔ a = x ∧ spine b = true := by
  cases a <;> simp [spine]

theorem chain_lower {ps : List Tree}
    (short : ∀ p ∈ library ps, spine p = true → size p ≤ 2)
    {t : Tree} {k : Nat} (h : Proof ps t k) :
    spine t = true → 2*tips t + size t ≤ 2*k := by
  refine Proof.rec
    (motive_1 := fun a i _ => spine a = true → 2*tips a + size a ≤ 2*i)
    (motive_2 := fun p a i _ => spine a = true →
      spine p = true ∧ 2*tips a + size a ≤ 2*i + size p)
    (fun _ => by decide) ?_ ?_ ?_ ?_ h
  · intro p a i m _ _ ih e
    obtain ⟨sp,le⟩ := ih e
    have := short p m sp
    omega
  · intro a i _ ih e
    exact ⟨rfl,ih e⟩
  · intro p a i _ _ e
    cases e
  · intro p a i q b j left _ ha hb e
    obtain ⟨rfl,eb⟩ := spine_seq.mp e
    have eq : p = x := by cases left; rfl
    subst p
    obtain ⟨_,la⟩ := ha rfl
    obtain ⟨sq,lb⟩ := hb eb
    refine ⟨spine_seq.mpr ⟨rfl,sq⟩,?_⟩
    simp only [tips,size] at *
    omega

def chain : Nat → Tree
  | 0 => x
  | n+1 => s x (chain n)

private theorem chain_facts (n : Nat) :
    size (chain n) = n ∧ tips (chain n) = n+1 ∧ spine (chain n) = true := by
  induction n <;> simp_all [chain,tips,size,spine] <;> omega

theorem trio_worst (n : Nat) : Worst trio n (n + 1 + (n+1)/2) := by
  obtain ⟨sz,leaves,sp⟩ := chain_facts n
  refine ⟨fun t e => by simpa only [e] using Garden.Small.upper t,chain n,sz,?_⟩
  have lo := chain_lower (ps := trio) (by decide) (least trio (chain n)).1 sp
  have hi := Garden.Small.upper (chain n)
  omega

theorem odd_gap (k : Nat) :
    ∃ i, Worst eight (2*k+3) i ∧ Worst fixed (2*k+3) i ∧ Worst trio (2*k+3) (i+1) := by
  refine ⟨_,optimal _,fixed_optimal _,?_⟩
  have e : bound (2*k+3)+1 = 2*k+3+1+(2*k+3+1)/2 := by
    unfold bound
    split <;> omega
  rw [e]
  exact trio_worst _

theorem pointwise_gap :
    cost eight (r (r x)) = 3 ∧ cost fixed (r (r x)) = 2 := by decide

#print axioms fixed_optimal
#print axioms unique_minimum
#print axioms trio_worst
#print axioms odd_gap
#print axioms pointwise_gap
end Garden.Eight
