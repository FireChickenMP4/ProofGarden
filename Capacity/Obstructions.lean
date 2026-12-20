import Capacity.Library

/- 只有两次内部调用时，沿一条边把目标分成根块和一个子树。
   若多道题各自必须用到的模板集合两两不交，就得到新增模板数量的下界。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

def cuts : Tree → List (Tree × Tree)
  | x => [(x,x)]
  | r a => (x,r a) :: (cuts a).map fun (p,q) => (r p,q)
  | s a b => (x,s a b) ::
      ((cuts a).map fun (p,q) => (s p b,q)) ++
      ((cuts b).map fun (p,q) => (s a p,q))

theorem top_cut (t : Tree) : (x,t) ∈ cuts t := by cases t <;> simp [cuts]

variable {ps : List Tree} {p t : Tree} {i d : Nat}

theorem fill_two (h : Fill ps p t i) :
    tips t ≤ i ∧ (i = tips t → t = p) ∧
    (i = tips t+1 → ∃ q ∈ library ps, (p,q) ∈ cuts t) := by
  refine Fill.rec
    (motive_1 := fun _ _ _ => True)
    (motive_2 := fun a b k _ => tips b ≤ k ∧ (k = tips b → b = a) ∧
       (k = tips b+1 → ∃ q ∈ library ps, (a,q) ∈ cuts b))
    trivial (fun _ _ _ _ => trivial) ?_ ?_ ?_ h
  · intro a k pr _
    obtain ⟨le,eq,mem⟩ := Garden.Eight.tip_budget pr
    exact ⟨le,eq,fun e => ⟨a,mem e,top_cut _⟩⟩
  · rintro p a i _ ⟨le,eq,choose⟩
    refine ⟨le,fun e => congrArg r (eq e),?_⟩
    intro e
    obtain ⟨q,mem,cut⟩ := choose e
    exact ⟨q,mem,.tail _ (List.mem_map.mpr ⟨(p,q),cut,rfl⟩)⟩
  · rintro p a i q b j _ _ ⟨la,ea,ca⟩ ⟨lb,eb,cb⟩
    rw [tips]
    refine ⟨by omega,fun e => by rw [ea (by omega),eb (by omega)],?_⟩
    intro e
    by_cases used : i = tips a+1
    · obtain ⟨z,mem,cut⟩ := ca used
      rw [← eb (by omega)]
      exact ⟨z,mem,.tail _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨(p,z),cut,rfl⟩)))⟩
    · obtain ⟨z,mem,cut⟩ := cb (by omega)
      rw [← ea (by omega)]
      exact ⟨z,mem,.tail _ (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨(q,z),cut,rfl⟩)))⟩

/- 在只有一个循环的试题上，任选一次切分，保留含循环的那一块。
   整树一次解决也被第一项覆盖。 -/
def side (t : Tree) : List Tree :=
  (cuts t).map fun (p,q) => if binary p then q else p

theorem hit (nonempty : t ≠ x) (pr : Proof ps t i) (cheap : i ≤ tips t+2) :
    ∃ z ∈ side t, z ∈ library ps := by
  cases pr with
  | atom => contradiction
  | @call p t k mem _ fill =>
    obtain ⟨le,eq,choose⟩ := fill_two fill
    by_cases alone : k = tips t
    · have e := eq alone
      exact ⟨t,List.mem_map.mpr ⟨(x,t),top_cut t,rfl⟩,e.symm ▸ mem⟩
    obtain ⟨q,m,cut⟩ := choose (by omega)
    refine ⟨if binary p then q else p,List.mem_map.mpr ⟨(p,q),cut,rfl⟩,?_⟩
    split <;> assumption

def Separate (a b : Tree) : Prop := ∀ z ∈ side a, z ∉ side b

def Test (d : Nat) (t : Tree) : Prop :=
  size t = d ∧ tips t = d ∧ ∀ z ∈ side t, binary z = false ∧ 2 ≤ size z

def Tests (d : Nat) (ts : List Tree) : Prop :=
  (∀ t ∈ ts, Test d t) ∧ ts.Pairwise Separate

private theorem many (ts : List Tree) (disjoint : ts.Pairwise Separate)
    (hits : ∀ t ∈ ts, ∃ p ∈ side t, p ∈ ps) : ts.length ≤ ps.length := by
  induction ts generalizing ps with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    obtain ⟨z,here,mem⟩ := hits t (.head _)
    obtain ⟨outside,rest⟩ := List.pairwise_cons.mp disjoint
    have bound : ts.length ≤ (ps.erase z).length := by
      apply ih rest
      intro a m
      obtain ⟨p,inA,found⟩ := hits a (.tail _ m)
      have ne : p ≠ z := by
        intro e
        exact outside a m z here (e ▸ inA)
      exact ⟨p,inA,(List.mem_erase_of_ne ne).mpr found⟩
    rw [List.length_erase_of_mem mem] at bound
    have positive : 0 < ps.length := by cases ps <;> simp_all
    rw [List.length_cons]
    omega

def UpTo (d : Nat) (ps : List Tree) :=
  ∀ t, size t ≤ d → cost ps t ≤ worst d (size t)

theorem extract_rest (pos : 1 ≤ d) (ok : UpTo d ps) :
    ∃ rest, ps.Perm (series 2 d ++ rest) ∧ ∀ t, Test d t → ∃ z ∈ side t, z ∈ rest := by
  have inc : ∀ p ∈ series 2 d, p ∈ ps := by
    intro p m
    obtain ⟨pure,big,fits⟩ := series_iff.mp m
    exact mandatory ok pure big fits
  obtain ⟨rest,perm⟩ := Garden.Eight.extract (series_nodup _ _) inc
  refine ⟨rest,perm,?_⟩
  intro t test
  obtain ⟨sz,leaves,shapes⟩ := test
  have costBound := ok t (Nat.le_of_eq sz)
  rw [sz,worst,one_block pos (Nat.le_refl d)] at costBound
  have ne : t ≠ x := by intro e; rw [e,size] at sz; omega
  obtain ⟨z,inT,mem⟩ := hit ne (least ps t).1 (by omega)
  obtain ⟨unary,big⟩ := shapes z inT
  have present : z ∈ ps := by
    simp only [library,List.mem_cons] at mem
    rcases mem with rfl|rfl|mem <;> simp_all only [size] <;> omega
  have absent : z ∉ series 2 d := fun h => by
    have := (series_iff.mp h).1
    simp_all only [Bool.false_eq_true]
  exact ⟨z,inT,(List.mem_append.mp (perm.mem_iff.mp present)).resolve_left absent⟩

theorem library_floor (pos : 1 ≤ d) (ok : UpTo d ps)
    (ts : List Tree) (tests : Tests d ts) :
    (series 2 d).length + ts.length ≤ ps.length := by
  obtain ⟨rest,perm,hits⟩ := extract_rest pos ok
  have h := many (ps:=rest) ts tests.2 (fun t m => hits t (tests.1 t m))
  rw [perm.length_eq,List.length_append]
  omega

#print axioms library_floor
end Garden.Capacity
