import Capacity.Catalog

/- 只保留纯串联模板，再选两种各只含一个循环的模板。
   一种是把若干串联包进循环，另一种是在串联的某个洞里插入循环。
   只要两个阈值之和是 d-2，且第二种的阈值不大于第一种，就够用了。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

def inserts : Tree → List Tree
  | x => [r x]
  | r _ => []
  | s a b => ((inserts a).map fun p => s p b) ++ (inserts b).map (s a)

structure Rules (d lo hi : Nat) (ps : List Tree) : Prop where
  split : d = lo + hi + 2
  order : lo ≤ hi
  pureRule : ∀ p, binary p = true → 1 ≤ size p → size p ≤ d → p ∈ library ps
  outer : ∀ p, binary p = true → size p ≤ hi → r p ∈ library ps
  inner : ∀ p, binary p = true → size p ≤ lo → ∀ z ∈ inserts p, z ∈ library ps

variable {d lo hi n m i j a b : Nat} {ps : List Tree} {t p q l f : Tree}

theorem insert_size {z : Tree} (mem : z ∈ inserts p) : size z = size p + 1 := by
  induction p generalizing z with
  | x => simp [inserts] at mem; rw [mem]; rfl
  | r => cases mem
  | s a b ha hb =>
    simp only [inserts,List.mem_append,List.mem_map] at mem
    rcases mem with ⟨y,h,rfl⟩|⟨y,h,rfl⟩
    · rw [size,size,ha h]; omega
    · rw [size,size,hb h]; omega

/- 根块通常只含串联。若一次闭合会超出最坏界，就同时保存另一份填洞证明。
   这份证明允许把根块里某个已计费的循环拿出来，与根块一起闭合。 -/
private def Extra (ps : List Tree) (p t : Tree) (i : Nat) : Prop :=
  ∃ z ∈ inserts p, Fill ps z t (size t + i)

private def Open (ps : List Tree) (d lo hi : Nat) (p t : Tree) (i : Nat) : Prop :=
  binary p = true ∧ Fill ps p t (size t+1+i) ∧ Space d (size t) (size p) i ∧
    (0 < i → 2*size t < (d+1)*i+d →
      (d+1)*i + 2*size p + hi ≤ 2*size t + lo ∧ Extra ps p t i)

private def Covered (ps : List Tree) (d lo hi : Nat) (t : Tree) : Prop :=
  ∃ p i, Open ps d lo hi p t i

private theorem ordinary (pure : binary p = true) (pr : Fill ps p t (size t+1+i))
    (ok : Account d (size t) (size p) i) : Covered ps d lo hi t := by
  exact ⟨p,i,pure,pr,ok.1,fun used bad => False.elim (Nat.not_lt_of_ge (ok.2 used) bad)⟩

private theorem close_pure (rules : Rules d lo hi ps)
    (h : Open ps d lo hi p t i) (pos : 1 ≤ size p) :
    Proof ps t (size t+1+i+1) :=
  .call (rules.pureRule p h.1 pos h.2.2.1.1) (by intro e; rw [e,size] at pos; omega) h.2.1

private theorem recover (rules : Rules d lo hi ps) (h : Open ps d lo hi p t i)
    (used : 0 < i) (bad : 2*size t < (d+1)*i+d) : Proof ps t (size t+1+i) := by
  obtain ⟨credit,z,mem,pr⟩ := h.2.2.2 used bad
  have := rules.split
  have small : size p ≤ lo := by omega
  have ne : z ≠ x := by
    have sz := insert_size mem
    intro e
    rw [e,size] at sz
    omega
  rw [show size t+1+i = size t+i+1 by omega]
  exact .call (rules.inner p h.1 small z mem) ne pr

private theorem loop_step (rules : Rules d lo hi ps) (item : Covered ps d lo hi t) :
    Covered ps d lo hi (r t) := by
  obtain ⟨p,i,h⟩ := item
  have := rules.split
  have ord := rules.order
  have room := h.2.2.1
  by_cases fits : size p ≤ hi
  · have pr := Proof.call (rules.outer p h.1 fits) (by simp) (Fill.loop h.2.1)
    refine ⟨x,i,rfl,?_,?_,?_⟩
    · rw [size,show size t+1+1+i = size t+1+i+1 by omega]
      exact .hole pr
    · have := room.paid
      unfold Space
      rw [size,size]
      omega
    · intro used bad
      rw [size] at bad
      have prev := recover rules h used (by omega)
      have credit := (h.2.2.2 used (by omega)).1
      have := rules.split
      refine ⟨?_,r x,by simp [inserts],.loop (.hole prev)⟩
      rw [size,size]
      omega
  · have pr := close_pure rules h (by omega)
    have credit : (d+1)*(i+1) + hi ≤ 2*(size t+1) + lo := by
      have bonus_le : bonus d (size p) ≤ 1 := by unfold bonus; split <;> omega
      unfold Space at room
      rw [Nat.mul_succ]
      omega
    refine ⟨x,i+1,rfl,?_,?_,?_⟩
    · rw [size,show size t+1+1+(i+1) = size t+1+i+1+1 by omega]
      exact .hole (.call (p := r x) (by simp [library]) (by simp) (.loop (.hole pr)))
    · unfold Space
      rw [size,size]
      omega
    · intro _ _
      refine ⟨?_,r x,by simp [inserts],?_⟩
      · rw [size,size]
        omega
      · rw [size,show size t+1+(i+1) = size t+1+i+1 by omega]
        exact .loop (.hole pr)

private theorem join_fill (a : Fill ps p l (size l+1+i)) (b : Fill ps q f (size f+1+j)) :
    Fill ps (s p q) (s l f) (size (s l f)+1+(i+j)) := by
  rw [size,show size l+size f+1+1+(i+j) = size l+1+i+(size f+1+j) by omega]
  exact .seq a b

private theorem small_room (ha : Space d n a i) (lt : 2*n < (d+1)*i+d) :
    (d+1)*i + 2*a ≤ 2*n := by
  unfold Space bonus at ha
  split at ha <;> omega

private theorem join_step (ha : Open ps d lo hi p l i) (hb : Open ps d lo hi q f j)
    (fits : size p+size q+1 ≤ d) : Covered ps d lo hi (s l f) := by
  have left := ha.2.2.1
  have right := hb.2.2.1
  refine ⟨s p q,i+j,by simp [binary,ha.1,hb.1],join_fill ha.2.1 hb.2.1,
    left.join right fits,?_⟩
  intro used bad
  rw [size,Nat.mul_add (d+1) i j] at bad
  have := left.paid
  have := right.paid
  have sl := small_room left (by omega)
  have sr := small_room right (by omega)
  by_cases before : 0 < i
  · obtain ⟨credit,z,mem,pr⟩ := ha.2.2.2 before (by omega)
    refine ⟨?_,s z q,?_,?_⟩
    · rw [size,size,Nat.mul_add (d+1) i j]; omega
    · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨z,mem,rfl⟩))
    · rw [size,show size l+size f+1+(i+j) = size l+i+(size f+1+j) by omega]
      exact .seq pr hb.2.1
  · obtain ⟨credit,z,mem,pr⟩ := hb.2.2.2 (by omega) (by omega)
    refine ⟨?_,s p z,?_,?_⟩
    · rw [size,size,Nat.mul_add (d+1) i j]; omega
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨z,mem,rfl⟩))
    · rw [size,show size l+size f+1+(i+j) = size l+1+i+(size f+j) by omega]
      exact .seq ha.2.1 pr

private theorem hole_after {i : Nat} (pr : Proof ps t (size t+1+i+1)) :
    Fill ps x t (size t+1+(i+1)) := .hole pr

private theorem seq_step (rules : Rules d lo hi ps)
    (left : Covered ps d lo hi l) (right : Covered ps d lo hi f) :
    Covered ps d lo hi (s l f) := by
  obtain ⟨p,i,ha⟩ := left
  obtain ⟨q,j,hb⟩ := right
  have a := ha.2.2.1
  have b := hb.2.2.1
  have la := a.1
  have lb := b.1
  have := rules.split
  by_cases fits : size p+size q+1 ≤ d
  · exact join_step ha hb fits
  by_cases both : size p = d ∧ size q = d
  · have pr := join_fill (hole_after (close_pure rules ha (by omega)))
        (hole_after (close_pure rules hb (by omega)))
    rw [both.1] at a
    rw [both.2] at b
    rw [show i+1+(j+1) = i+j+2 by omega] at pr
    exact ordinary (p := s x x) rfl pr (cut_both (by omega) a b)
  by_cases order : size q ≤ size p
  · have pr := join_fill (hole_after (close_pure rules ha (by omega))) hb.2.1
    rw [show i+1+j = i+j+1 by omega] at pr
    apply ordinary (by simp [binary,hb.1]) pr
    simpa only [size,Nat.zero_add] using cut a b order (by omega) (by omega)
  · have pr := join_fill ha.2.1 (hole_after (close_pure rules hb (by omega)))
    rw [show i+(j+1) = j+i+1 by omega] at pr
    apply ordinary (by simp [binary,ha.1]) pr
    rw [size,size,size,Nat.add_zero,Nat.add_comm (size l) (size f)]
    exact cut b a (by omega) (by omega) (by omega)

private theorem cover (rules : Rules d lo hi ps) (t : Tree) : Covered ps d lo hi t := by
  induction t with
  | x => exact ordinary (p := x) (i := 0) rfl (.hole .atom) (by simp [Account,Space,size])
  | r a ha => exact loop_step rules ha
  | s a b ha hb => exact seq_step rules ha hb

theorem sparse_upper (rules : Rules d lo hi ps) (t : Tree) : cost ps t ≤ worst d (size t) := by
  by_cases zero : size t = 0
  · rw [zero_tree zero]
    exact Nat.le_trans ((least ps x).2 _ (plain ps x)) (by simp [size,tips,worst,blocks])
  obtain ⟨p,i,h⟩ := cover rules t
  have space := h.2.2.1
  unfold worst
  by_cases close : 0 < i → (d+1)*i+d ≤ 2*size t
  · have le := Account.enough (And.intro space close) zero
    by_cases e : size p = 0
    · have pr := h.2.1
      rw [zero_tree e] at pr
      cases pr with
      | hole f => exact Nat.le_trans ((least ps t).2 _ f) (by omega)
    · have pr := close_pure rules h (by omega)
      exact Nat.le_trans ((least ps t).2 _ pr) (by omega)
  · have pr := recover rules h (by omega) (by omega)
    have le : i ≤ blocks d (size t) := by
      rw [blocks,if_neg zero]
      apply Nat.le_trans _ (Nat.le_max_right _ _)
      apply (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr
      rw [Nat.mul_comm]
      have := space.paid
      omega
    exact Nat.le_trans ((least ps t).2 _ pr) (by omega)

theorem sparse_worst (rules : Rules d lo hi ps) (lim : Limited d ps) (n : Nat) :
    Garden.Eight.Worst ps n (worst d n) := by
  have := rules.split
  obtain ⟨t,sz,hard⟩ := hard_tree (d := d) (by omega) n
  have hi (a : Tree) (e : size a = n) : cost ps a ≤ worst d n := e ▸ sparse_upper rules a
  exact ⟨hi,t,sz,Nat.le_antisymm (hi _ sz) (hard ps lim)⟩

#print axioms sparse_upper
#print axioms sparse_worst
end Garden.Capacity
