import Boundary.Small

/- 度量固定为显式推导的命名调用数，每片叶子也算一次。
   逐个规模匹配完整库的最坏值，比在一个截止点统一达标要求更强。 -/
namespace Garden.Eight
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

def seven := [v, w, s x v, s x w, s u u, s v x, s w x]
def eight := r u :: seven

def bound (n : Nat) := if n = 1 then 3 else n + 1 + n / 2

def Worst (ps : List Tree) (n k : Nat) : Prop :=
  (∀ t, size t = n → cost ps t ≤ k) ∧ ∃ t, size t = n ∧ cost ps t = k

def Optimal (ps : List Tree) : Prop := ∀ n, Worst ps n (bound n)

theorem spec : Garden.Small.admissible eight ∧ eight.length = 8 ∧
    total size eight = 21 := by
  simp [Garden.Small.admissible,eight,seven,total,u,v,w,size]

/- 2*调用数 ≤ 3*内部节点数+2 就足够。保存一个还可与父串联合并的根模式，
   或者一份已有至少半次余量的闭合证明。只有单独的一次串联需特殊处理。 -/
private def Spare (t : Tree) :=
  ∃ i, Proof eight t i ∧ 2*i ≤ 3*size t + 1

private def OpenTop (t : Tree) :=
  ∃ p ∈ [u,v,w], ∃ i, Fill eight p t i ∧ 2*i ≤ 3*size t

private def Ready (t : Tree) := t = x ∨ Spare t ∨ OpenTop t

private theorem close {t : Tree} (h : Ready t) :
    ∃ i, Proof eight t i ∧ 2*i ≤ 3*size t + 2 := by
  rcases h with rfl | ⟨i,hi,le⟩ | ⟨p,m,i,hi,le⟩
  · exact ⟨1,.atom,by decide⟩
  · exact ⟨i,hi,by omega⟩
  · have mem : p ∈ library eight ∧ p ≠ x := by
      simp at m
      rcases m with rfl|rfl|rfl <;> decide
    exact ⟨i+1,.call mem.1 mem.2 hi,by omega⟩

private theorem lifted {a : Tree} (ha : a = u ∨ Ready a) : Spare (r a) := by
  rcases ha with rfl|h
  · exact ⟨3,.call (p := r u) (by decide) (by decide)
      (.loop (.seq (.hole .atom) (.hole .atom))),by decide⟩
  obtain ⟨i,pr,le⟩ := close h
  exact ⟨i+1,.call (p := r x) (by decide) (by decide) (.loop (.hole pr)),
    by rw [size]; omega⟩

private theorem join {a b : Tree} (ha : Ready a) (hb : Ready b) :
    s a b = u ∨ Ready (s a b) := by
  obtain ⟨i,pa,ia⟩ := close ha
  obtain ⟨j,pb,jb⟩ := close hb
  -- 有富余的一侧足以留出一个裸根，已暴露的模式则可以直接合并。
  rcases ha with rfl|⟨k,pk,hk⟩|⟨p,m,k,pk,hk⟩
  · rcases hb with rfl|⟨k,pk,hk⟩|⟨p,m,k,pk,hk⟩
    · exact .inl rfl
    · exact .inr (.inr (.inr ⟨u,by simp,i+k,.seq (.hole pa) (.hole pk),by rw [size]; omega⟩))
    · have mem : s x p ∈ library eight := by
        simp at m
        rcases m with rfl|rfl|rfl <;> decide
      exact .inr (.inr (.inl ⟨i+k+1,.call mem (by simp) (.seq (.hole pa) pk),
        by rw [size]; omega⟩))
  · exact .inr (.inr (.inr ⟨u,by simp,k+j,.seq (.hole pk) (.hole pb),by rw [size]; omega⟩))
  · have mem : s p x ∈ library eight := by
      simp at m
      rcases m with rfl|rfl|rfl <;> decide
    exact .inr (.inr (.inl ⟨k+j+1,.call mem (by simp) (.seq pk (.hole pb)),
      by rw [size]; omega⟩))

private theorem prepare (t : Tree) : t = u ∨ Ready t := by
  induction t with
  | x => exact .inr (.inl rfl)
  | r a ha => exact .inr (.inr (.inl (lifted ha)))
  | s a b ha hb =>
    rcases ha with rfl|ha <;> rcases hb with rfl|hb
    · exact .inr (.inr (.inl ⟨5,.call (p := s u u) (by decide) (by decide)
        (.seq (.seq (.hole .atom) (.hole .atom)) (.seq (.hole .atom) (.hole .atom))),by decide⟩))
    · obtain ⟨j,pb,jb⟩ := close hb
      exact .inr (.inr (.inr ⟨w,by simp,2+j,
        .seq (.seq (.hole .atom) (.hole .atom)) (.hole pb),by simp only [size,u]; omega⟩))
    · obtain ⟨i,pa,ia⟩ := close ha
      exact .inr (.inr (.inr ⟨v,by simp,i+2,
        .seq (.hole pa) (.seq (.hole .atom) (.hole .atom)),by simp only [size,u]; omega⟩))
    · exact join ha hb

theorem upper (t : Tree) : cost eight t ≤ bound (size t) := by
  rcases prepare t with rfl|h
  · decide
  obtain ⟨i,pr,le⟩ := close h
  have := (least eight t).2 _ pr
  unfold bound
  split <;> omega

#print axioms upper

/- 势函数给每个最底层串联一分。两个这样的串联共用父节点时，三节点
   模板可能同时覆盖它们，所以要扣回一分。填洞时以两倍计分避开分数。 -/
def weight : Tree → Nat
  | x => 1
  | r a => weight a
  | s a b => weight a + weight b + (if a = x ∧ b = x then 1 else 0)
               - (if a = u ∧ b = u then 1 else 0)

private def Credit (p t : Tree) (i : Nat) :=
  size p ≤ size t ∧ 2*weight t ≤ 2*i + size p + (if t = u then 1 else 0)

private theorem pair_credit {p a q b : Tree} {i j : Nat}
    (ha : Credit p a i) (hb : Credit q b j) : Credit (s p q) (s a b) (i+j) := by
  unfold Credit at *
  rw [size,size,weight]
  by_cases h : a = x ∧ b = x
  · rcases h with ⟨rfl,rfl⟩
    simp [u] at *
    omega
  rw [if_neg h,if_neg (show s a b ≠ u by simpa [u] using h)]
  by_cases left : a = u <;> by_cases right : b = u <;>
    simp only [left,right,if_true,if_false,and_self,false_and,and_false] at * <;> omega

theorem lower {ps : List Tree} (valid : Legal ps) {t : Tree} {k : Nat}
    (h : Proof ps t k) : weight t ≤ k := by
  refine Proof.rec (motive_1 := fun a i _ => weight a ≤ i)
    (motive_2 := fun p a i _ => Credit p a i) (Nat.le_refl 1) ?_ ?_ ?_ ?_ h
  · intro p a i m _ _ credit
    have limit : size p ≤ 3 := by
      simp only [library,List.mem_cons] at m
      rcases m with rfl|rfl|m
      · decide
      · decide
      · exact (valid p m).2
    unfold Credit at credit
    split at credit
    · subst a
      have : size u = 1 := rfl
      omega
    · omega
  · intro a i _ ih
    unfold Credit
    rw [size]
    omega
  · intro p a i _ ih
    unfold Credit at *
    rw [size,size,weight]
    split at ih <;> omega
  · exact fun _ _ ha hb => pair_credit ha hb

def comb : Nat → Tree
  | 0 => x
  | k+1 => s u (comb k)

theorem comb_facts (k : Nat) :
    size (comb k) = 2*k ∧ weight (comb k) = 3*k+1 ∧ comb k ≠ u := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨a,b,c⟩ := ih
    simp [comb,size,weight,a,b,c,u] at *
    omega

def witness (n : Nat) : Tree :=
  if n%2 = 0 then comb (n/2) else s x (comb (n/2))

theorem witness_facts (n : Nat) :
    size (witness n) = n ∧ weight (witness n) = bound n := by
  by_cases one : n = 1
  · subst n
    decide
  obtain ⟨a,b,_⟩ := comb_facts (n/2)
  unfold witness bound
  rw [if_neg one]
  split
  · omega
  · have ne : comb (n/2) ≠ x := by
      intro e
      rw [e,size] at a
      omega
    simp [size,a,weight,b,ne,u]
    omega

theorem sharp {ps : List Tree} (valid : Legal ps) (n : Nat) :
    bound n ≤ cost ps (witness n) := by
  rw [← (witness_facts n).2]
  exact lower valid (least ps _).1

theorem optimal_of_contains {ps : List Tree} (valid : Legal ps)
    (inc : ∀ p ∈ eight, p ∈ ps) : Optimal ps := by
  have ub (t : Tree) := Nat.le_trans (larger_library inc t) (upper t)
  intro n
  have e := (witness_facts n).1
  exact ⟨fun t ht => ht ▸ ub t, witness n, e,
    Nat.le_antisymm (by simpa only [e] using ub (witness n)) (sharp valid n)⟩

theorem optimal : Optimal eight :=
  optimal_of_contains (fun p m => ⟨Nat.le_trans (by decide) (spec.1 p m).1, (spec.1 p m).2⟩)
    (fun _ m => m)

#print axioms sharp
#print axioms optimal
end Garden.Eight
