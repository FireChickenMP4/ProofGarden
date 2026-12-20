import Boundary.Bounds

/- 显式模板下的最少调用数。一个洞表示由另一个完整的证明填入的子树。
   保留两个基本规则，因此对任意给定的模板目录都能构造证明。 -/
namespace Garden.Minimum
open Garden.Boundary Garden.Boundary.Tree

def library (ps : List Tree) := r x :: s x x :: ps

mutual
  inductive Proof (ps : List Tree) : Tree → Nat → Prop where
    | atom : Proof ps x 1
    | call : p ∈ library ps → p ≠ x → Fill ps p t k → Proof ps t (k+1)

  inductive Fill (ps : List Tree) : Tree → Tree → Nat → Prop where
    | hole : Proof ps t i → Fill ps x t i
    | loop : Fill ps p a i → Fill ps (r p) (r a) i
    | seq : Fill ps p a i → Fill ps q b j → Fill ps (s p q) (s a b) (i+j)
end

/- some i 代表能做到 i 且每个解至少花 i。none 代表该模式没有匹配。 -/
def Best (v : Option Nat) (P : Nat → Prop) :=
  (∀ i, v = some i → P i) ∧ (∀ n, P n → ∃ i, v = some i ∧ i ≤ n)

def cheaper : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some i, some j => some (min i j)

def together : Option Nat → Option Nat → Option Nat
  | some i, some j => some (i+j)
  | _, _ => none

variable {i j : Option Nat} {P Q : Nat → Prop}

theorem best_union (a : Best i P) (b : Best j Q) :
    Best (cheaper i j) (fun k => P k ∨ Q k) := by
  constructor
  · intro k hk
    cases i with
    | none => cases j <;> exact .inr (b.1 k hk)
    | some m =>
      cases j with
      | none => exact .inl (a.1 k hk)
      | some n =>
        by_cases h : m ≤ n
        · simp only [cheaper,Nat.min_eq_left h] at hk
          exact .inl (a.1 k hk)
        · simp only [cheaper,Nat.min_eq_right (by omega : n ≤ m)] at hk
          exact .inr (b.1 k hk)
  · intro k hk
    rcases hk with h|h
    · obtain ⟨m,rfl,hm⟩ := a.2 k h
      cases j with
      | none => exact ⟨m,rfl,hm⟩
      | some n => exact ⟨min m n,rfl,by omega⟩
    · obtain ⟨n,rfl,hn⟩ := b.2 k h
      cases i with
      | none => exact ⟨n,rfl,hn⟩
      | some m => exact ⟨min m n,rfl,by omega⟩

theorem best_sum (a : Best i P) (b : Best j Q) :
    Best (together i j) (fun k => ∃ m n, P m ∧ Q n ∧ k = m+n) := by
  constructor
  · intro k hk
    cases i with
    | none => cases hk
    | some m =>
      cases j with
      | none => cases hk
      | some n => exact ⟨m,n,a.1 m rfl,b.1 n rfl,(Option.some.inj hk).symm⟩
  · rintro _ ⟨m,n,pm,qn,rfl⟩
    obtain ⟨u,rfl,hu⟩ := a.2 m pm
    obtain ⟨v,rfl,hv⟩ := b.2 n qn
    exact ⟨u+v,rfl,Nat.add_le_add hu hv⟩

theorem convert_best (a : Best i P) (e : ∀ n, P n ↔ Q n) : Best i Q :=
  ⟨fun k h => (e k).mp (a.1 k h), fun k h => a.2 k ((e k).mpr h)⟩

theorem impossible (h : ∀ n, ¬ P n) : Best none P :=
  ⟨fun _ e => (nomatch e), fun n p => (h n p).elim⟩

/- 只在当前根取一次最小值。返回给父节点的函数可查询任意模式的填洞成本。
   遇到洞时读取已经计算好的最小值，避免重新规划整棵子树。 -/
abbrev Table := Tree → Option Nat

def scan (f : Table) : List Tree → Option Nat
  | [] => none
  | x :: ps => scan f ps
  | p :: ps => cheaper (f p) (scan f ps)

structure Entry where
  price : Option Nat
  part : Table

def Entry.read (a : Entry) : Table
  | x => a.price
  | p => a.part p

def settle (ps : List Tree) (f : Table) : Entry :=
  ⟨(scan f (library ps)).map Nat.succ, f⟩

def table (ps : List Tree) : Tree → Entry
  | x => ⟨some 1, fun _ => none⟩
  | r a =>
    let left := table ps a
    settle ps fun | r p => left.read p | _ => none
  | s a b =>
    let left := table ps a
    let right := table ps b
    settle ps fun | s p q => together (left.read p) (right.read q) | _ => none

def cost (ps : List Tree) (t : Tree) := ((table ps t).read x).getD 0

variable {ps : List Tree} {t : Tree} {f : Table}

def Correct (ps : List Tree) (t : Tree) (f : Table) :=
  ∀ p, p ≠ x → Best (f p) (Fill ps p t)

theorem scan_best (h : Correct ps t f) (qs : List Tree) :
    Best (scan f qs) (fun i => ∃ p ∈ qs, p ≠ x ∧ Fill ps p t i) := by
  induction qs with
  | nil => exact impossible (by simp)
  | cons p qs ih =>
    by_cases he : p = x
    · subst p
      rw [scan]
      apply convert_best ih
      intro n
      constructor
      · rintro ⟨q,m,hq,ok⟩
        exact ⟨q,.tail _ m,hq,ok⟩
      · rintro ⟨q,m,hq,ok⟩
        exact ⟨q,(List.mem_cons.mp m).resolve_left hq,hq,ok⟩
    · have eq : scan f (p::qs) = cheaper (f p) (scan f qs) := by
        cases p <;> simp_all only [scan,ne_eq,not_true_eq_false]
      rw [eq]
      apply convert_best (best_union (h p he) ih)
      intro n
      constructor
      · rintro (ok|⟨q,m,hq,ok⟩)
        · exact ⟨p,.head _,he,ok⟩
        · exact ⟨q,.tail _ m,hq,ok⟩
      · rintro ⟨q,m,hq,ok⟩
        rcases List.mem_cons.mp m with rfl|mem
        · exact .inl ok
        · exact .inr ⟨q,mem,hq,ok⟩

theorem root_best (h : Correct ps t f) (ht : t ≠ x) :
    Best ((scan f (library ps)).map Nat.succ) (Proof ps t) := by
  have best := scan_best h (library ps)
  constructor
  · intro n eq
    cases hv : scan f (library ps) with
    | none => rw [hv] at eq; cases eq
    | some i =>
      rw [hv] at eq
      obtain ⟨p,m,hp,fill⟩ := best.1 i hv
      have : i+1 = n := Option.some.inj eq
      subst n
      exact .call m hp fill
  · intro k hk
    cases hk with
    | atom => exact (ht rfl).elim
    | @call p _ i m hp fill =>
      obtain ⟨n,en,le⟩ := best.2 i ⟨p,m,hp,fill⟩
      exact ⟨n+1,by rw [en]; rfl,Nat.succ_le_succ le⟩

theorem settled (h : Correct ps t f) (ht : t ≠ x) (p : Tree) :
    Best ((settle ps f).read p) (Fill ps p t) := by
  cases p with
  | x =>
    apply convert_best (root_best h ht)
    exact fun i => ⟨fun e => .hole e, fun e => by cases e; assumption⟩
  | r p => exact h (r p) (by simp)
  | s p q => exact h (s p q) (by simp)

theorem table_best (ps : List Tree) (t p : Tree) :
    Best ((table ps t).read p) (Fill ps p t) := by
  induction t generalizing p with
  | x =>
    cases p with
    | x =>
      constructor
      · intro i eq
        have : 1 = i := Option.some.inj eq
        subst i
        exact .hole .atom
      · intro i hi
        cases hi with
        | hole pr =>
          cases pr with
          | atom => exact ⟨1,rfl,by decide⟩
          | call _ hp fill => cases fill; exact (hp rfl).elim
    | r | s => exact impossible (by intro i e; cases e)
  | r a ha =>
    rw [table]
    apply settled _ (by simp)
    intro q hq
    cases q with
    | x => exact (hq rfl).elim
    | r u =>
      apply convert_best (ha u)
      exact fun i => ⟨fun e => .loop e, fun e => by cases e; assumption⟩
    | s => exact impossible (by intro i e; cases e)
  | s a b ha hb =>
    rw [table]
    apply settled _ (by simp)
    intro q hq
    cases q with
    | x => exact (hq rfl).elim
    | r => exact impossible (by intro i e; cases e)
    | s u v =>
      apply convert_best (best_sum (ha u) (hb v))
      intro i
      constructor
      · rintro ⟨j,k,left,right,rfl⟩
        exact .seq left right
      · intro e
        cases e with
        | seq left right => exact ⟨_,_,left,right,rfl⟩

theorem plain (ps : List Tree) (t : Tree) : Proof ps t (size t + tips t) := by
  induction t with
  | x => exact .atom
  | r a ha =>
    rw [size,tips,show size a + 1 + tips a = size a + tips a + 1 by omega]
    exact .call (p := r x) (by simp [library]) (by simp) (.loop (.hole ha))
  | s a b ha hb =>
    rw [size,tips, show size a + size b + 1 + (tips a + tips b) =
      size a + tips a + (size b + tips b) + 1 by omega]
    exact .call (p := s x x) (by simp [library]) (by simp) (.seq (.hole ha) (.hole hb))

/- 目录中的模式可以任意长、重复或不适用。根上的单独一个洞会被明确跳过。 -/
theorem least (ps : List Tree) (t : Tree) :
    Proof ps t (cost ps t) ∧ ∀ k, Proof ps t k → cost ps t ≤ k := by
  have h := table_best ps t x
  obtain ⟨i,eq,_⟩ := h.2 _ (.hole (plain ps t))
  have d : cost ps t = i := by unfold cost; rw [eq]; rfl
  rw [d]
  constructor
  · have fill := h.1 i eq
    cases fill
    assumption
  · intro k pk
    obtain ⟨j,eq',le⟩ := h.2 k (.hole pk)
    have : i = j := Option.some.inj (eq.symm.trans eq')
    exact this.symm ▸ le

theorem extend {qs : List Tree} (inc : ∀ p ∈ ps, p ∈ qs) {k : Nat}
    (h : Proof ps t k) : Proof qs t k := by
  refine Proof.rec (motive_1 := fun a i _ => Proof qs a i)
    (motive_2 := fun p a i _ => Fill qs p a i) .atom ?_ ?_ ?_ ?_ h
  · intro p a i m hp _ e
    have mem : p ∈ library qs := by
      simp only [library,List.mem_cons] at m ⊢
      exact m.imp_right fun h' => h'.imp_right (inc p)
    exact .call mem hp e
  · exact fun _ e => .hole e
  · exact fun _ e => .loop e
  · exact fun _ _ h₁ h₂ => .seq h₁ h₂

theorem larger_library {qs : List Tree} (inc : ∀ p ∈ ps, p ∈ qs) (t : Tree) :
    cost qs t ≤ cost ps t := (least qs t).2 _ (extend inc (least ps t).1)

/- 与固定顺序模型的接口。分裂得到的洞列表，逐一填入可行的子证明。 -/
theorem plug {pay : Tree → Nat} (h : ∀ t, Proof ps t (pay t)) (p a : Tree)
    (xs : List Tree) (hs : split p a = some xs) : Fill ps p a (total pay xs) := by
  induction p generalizing a xs with
  | x =>
    simp [split] at hs
    subst xs
    simpa [total] using Fill.hole (h a)
  | r p hp =>
    cases a with
    | r b => exact .loop (hp b xs hs)
    | x | s => simp [split] at hs
  | s p q hp hq =>
    cases a with
    | x | r => simp [split] at hs
    | s a b =>
      cases hl : split p a with
      | none => simp [split,hl] at hs
      | some left =>
        cases hr : split q b with
        | none => simp [split,hl,hr] at hs
        | some right =>
          simp [split,hl,hr] at hs
          subst xs
          rw [append_total]
          exact .seq (hp a left hl) (hq b right hr)

theorem selected (legal : Legal ps) (nonempty : t ≠ x) :
    ∃ p ∈ library ps, p ≠ x ∧ split p t = some (choose ps t) := by
  induction ps with
  | nil =>
    cases t with
    | x => exact (nonempty rfl).elim
    | r a => exact ⟨r x,by simp [library],by simp,rfl⟩
    | s a b => exact ⟨s x x,by simp [library],by simp,rfl⟩
  | cons p rest ih =>
    cases hs : split p t with
    | none =>
      obtain ⟨q,m,hq,eq⟩ := ih (fun u hu => legal u (.tail _ hu))
      have mem : q ∈ library (p::rest) := by
        simp only [library,List.mem_cons] at m ⊢
        exact m.imp_right fun h => h.imp_right .inr
      exact ⟨q,mem,hq,by simpa [choose,hs] using eq⟩
    | some xs =>
      have hp : p ≠ x := by
        have lower := (legal p (.head _)).1
        intro e
        simp [e,size] at lower
      exact ⟨p,by simp [library],hp,by simp [choose,hs]⟩

theorem first_match (legal : Legal ps) (n : Nat) (t : Tree) :
    Proof ps t (greedy ps n t) := by
  induction n generalizing t with
  | zero => exact plain ps t
  | succ n ih =>
    by_cases h : t = x
    · subst t
      exact .atom
    obtain ⟨p,m,hp,eq⟩ := selected legal h
    have valid := Proof.call m hp (plug ih p t _ eq)
    have e : greedy ps (n+1) t = total (greedy ps n) (choose ps t) + 1 := by
      cases t <;> simp_all only [greedy,Nat.add_comm,ne_eq,not_true_eq_false]
    exact e.symm ▸ valid

theorem no_worse (legal : Legal ps) (n : Nat) (t : Tree) :
    cost ps t ≤ greedy ps n t := (least ps t).2 _ (first_match legal n t)

/- 能实现自底向上安排的目录，只需覆盖 3 个循环和 9 个串联模式。
   其中两条是基本规则。用显式列表使给定目录的包含关系可以直接计算。 -/
def pieces : List Tree := [x, r x, s x x]

def needed : List Tree :=
  pieces.map r ++ pieces.bind fun p => pieces.map (s p)

def covers (ps : List Tree) := needed.all fun p => (library ps).contains p

theorem piece_mem (h : covers ps = true) (p : Tree) (hp : p ∈ needed) :
    p ∈ library ps := by
  have ok := List.all_eq_true.mp h p hp
  simpa using ok

theorem realize (enough : covers ps = true) {k : Nat} (h : Done t k) : Proof ps t k := by
  refine Done.rec (motive_1 := fun a i _ => Proof ps a i)
    (motive_2 := fun a i _ => ∃ p ∈ pieces, Fill ps p a i) .atom ?_ ?_ ?_ ?_ ?_ h
  · rintro a i _ ⟨p,hp,fill⟩
    have mem : r p ∈ needed := List.mem_append.mpr (.inl (List.mem_map.mpr ⟨p,hp,rfl⟩))
    exact .call (piece_mem enough _ mem) (by simp) (.loop fill)
  · rintro a i b j _ _ ⟨p,hp,u⟩ ⟨q,hq,v⟩
    have mem : s p q ∈ needed :=
      List.mem_append.mpr (.inr (List.mem_bind.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩))
    exact .call (piece_mem enough _ mem) (by simp) (.seq u v)
  · exact fun _ e => ⟨x,by simp [pieces],.hole e⟩
  · exact fun _ e => ⟨r x,by simp [pieces],.loop (.hole e)⟩
  · exact fun _ _ u v => ⟨s x x,by simp [pieces],.seq (.hole u) (.hole v)⟩

theorem at_most_schedule (enough : covers ps = true) (t : Tree) :
    cost ps t ≤ calls t := (least ps t).2 _ (realize enough (bottom_up t).1)

theorem strict_gap (legal : Legal ps) (enough : covers ps = true) :
    ∃ t, size t = 8 ∧ 14 ≤ greedy ps 8 t ∧ Proof ps t (cost ps t) ∧ cost ps t ≤ 13 := by
  obtain ⟨a,hs,g,_,hi⟩ := separation ps legal
  exact ⟨a,hs,g,(least ps a).1,Nat.le_trans (at_most_schedule enough a) hi⟩

#print axioms least
#print axioms larger_library
#print axioms no_worse
#print axioms at_most_schedule
#print axioms strict_gap
end Garden.Minimum
