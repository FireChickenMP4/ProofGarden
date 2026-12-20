import Boundary.Minimum

/- 固定每条模板的建库成本为它包含的内部节点数。两条基本规则免费可用。
   这里优化最坏调用数上界所需的新增库，与求平均调用次数分开。 -/
namespace Garden.Small
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

def trio := [s u u, v, w]
def admissible (ps : List Tree) := ∀ p ∈ ps, 2 ≤ size p ∧ size p ≤ 3

theorem price : admissible trio ∧ trio.length = 3 ∧ total size trio = 7 := by
  simp [admissible,trio,total,u,v,w,size]

/- 循环永远单独处理。串联在两个孩子都已闭合时保留根，
   其余情况用一次调用吸收一个或两个尚未闭合的串联。 -/
def Offer (t : Tree) :=
  ∃ i, (Proof trio t i ∧ 2*i ≤ 3*size t + 2) ∨
       (Fill trio u t i ∧ 2*i+1 ≤ 3*size t + 2)

theorem close {t : Tree} {i : Nat} (openRoot : Fill trio u t i) :
    Proof trio t (i+1) := .call (by simp [library,u]) (by simp [u]) openRoot

theorem wrap {t : Tree} {i : Nat} (h : Proof trio t i) :
    Proof trio (r t) (i+1) := .call (p := r x) (by simp [library]) (by simp) (.loop (.hole h))

theorem arrange (t : Tree) : Offer t := by
  induction t with
  | x => exact ⟨1,.inl ⟨.atom,by decide⟩⟩
  | r a ha =>
    obtain ⟨i,⟨h,hi⟩|⟨h,hi⟩⟩ := ha
    · exact ⟨_,.inl ⟨wrap h,by simp only [size]; omega⟩⟩
    · exact ⟨_,.inl ⟨wrap (close h),by simp only [size]; omega⟩⟩
  | s a b ha hb =>
    obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj⟩ := hb
    rcases hi with ⟨left,le⟩|⟨left,le⟩ <;> rcases hj with ⟨right,ri⟩|⟨right,ri⟩
    · exact ⟨i+j,.inr ⟨.seq (.hole left) (.hole right),by simp only [size]; omega⟩⟩
    · exact ⟨i+j+1,.inl ⟨.call (p := v) (by simp [library,trio]) (by simp [v])
          (.seq (.hole left) right),by simp only [size]; omega⟩⟩
    · exact ⟨i+j+1,.inl ⟨.call (p := w) (by simp [library,trio]) (by simp [w])
          (.seq left (.hole right)),by simp only [size]; omega⟩⟩
    · exact ⟨i+j+1,.inl ⟨.call (p := s u u) (by simp [library,trio]) (by simp)
          (.seq left right),by simp only [size]; omega⟩⟩

theorem upper (t : Tree) : cost trio t ≤ size t + 1 + (size t + 1)/2 := by
  obtain ⟨i,⟨h,hi⟩|⟨h,hi⟩⟩ := arrange t
  · have := (least trio t).2 _ h
    omega
  · have := (least trio t).2 _ (close h)
    omega

def Enough (ps : List Tree) := ∀ t, size t ≤ 8 → cost ps t ≤ 13

theorem sufficient : Enough trio := by
  intro t h
  have := upper t
  omega

/- 两个只含串联的具体目标。使用反例只需要检查两个位置的纯串联模板。
   menu 包含一个基本串联，允许用它填补空位。 -/
def leftCase := s x (s x (s (s (s u x) x) v))
def rightCase := s x (s x (s x (s u (s v x))))

theorem cases_size : size leftCase = 8 ∧ size rightCase = 8 ∧
    binary leftCase = true ∧ binary rightCase = true := by decide

def fails (a b : Tree) : Bool :=
  decide (14 ≤ cost [a,b] leftCase) || decide (14 ≤ cost [a,b] rightCase)

set_option maxHeartbeats 3000000 in
theorem every_pair : (menu.all fun a => menu.all (fails a)) = true := by decide

variable {ps qs : List Tree}

/- 纯串联树的任意推导都可以搬到含有同样纯串联模板的目录。
   归纳中同时跟踪填洞步骤，只有分支结构一致的模式能参与推导。 -/
theorem move {t : Tree} {k : Nat}
    (keep : ∀ p ∈ ps, binary p = true → p ∈ qs) (h : Proof ps t k) :
    binary t = true → Proof qs t k := by
  refine Proof.rec (motive_1 := fun a i _ => binary a = true → Proof qs a i)
    (motive_2 := fun p a i _ => binary a = true → binary p = true ∧ Fill qs p a i)
    (fun _ => .atom) ?_ ?_ ?_ ?_ h
  · intro p a i m hp _ ih pureA
    obtain ⟨pb,valid⟩ := ih pureA
    have mem : p ∈ library qs := by
      simp only [library,List.mem_cons] at m ⊢
      exact m.imp_right fun hv => hv.imp_right (fun he => keep p he pb)
    exact .call mem hp valid
  · exact fun _ ih e => ⟨rfl,.hole (ih e)⟩
  · intro p a i _ _ e
    simp [binary] at e
  · intro p a i q b j _ _ ha hb e
    simp only [binary,Bool.and_eq_true] at e ⊢
    obtain ⟨pl,hl⟩ := ha e.1
    obtain ⟨pr,hr⟩ := hb e.2
    exact ⟨⟨pl,pr⟩,.seq hl hr⟩

def substitute (p : Tree) := if binary p then p else u

theorem present (p : Tree) (h : 2 ≤ size p ∧ size p ≤ 3) : substitute p ∈ menu := by
  by_cases e : binary p = true
  · rw [substitute,if_pos e]
    exact menu_complete e (by omega)
  · simp [substitute,e,menu]

theorem min_price (valid : admissible ps) : 2 * ps.length ≤ total size ps := by
  induction ps with
  | nil => exact Nat.le_refl 0
  | cons p more ih =>
    have h := ih (fun q m => valid q (.tail _ m))
    have := (valid p (.head _)).1
    simp only [List.length_cons,total]
    omega

theorem price_with (valid : admissible ps) (p : Tree) (mem : p ∈ ps) :
    2 * ps.length + size p ≤ total size ps + 2 := by
  induction ps with
  | nil => cases mem
  | cons q more ih =>
    have rest : admissible more := fun r m => valid r (.tail _ m)
    simp only [List.length_cons,total]
    rcases List.mem_cons.mp mem with rfl|m
    · have := min_price rest
      omega
    · have h := ih rest m
      have := (valid q (.head _)).1
      omega

theorem reduce (valid : admissible ps) (low : ps.length ≤ 2 ∨ total size ps ≤ 6) :
    ∃ a ∈ menu, ∃ b ∈ menu, ∀ p ∈ ps, binary p = true → p ∈ [a,b] := by
  by_cases short : ps.length ≤ 2
  · match ps with
    | [] => exact ⟨u,by simp [menu],u,by simp [menu],by simp⟩
    | [p] =>
      refine ⟨substitute p,present p (valid p (by simp)),u,by simp [menu],?_⟩
      intro z hz hb
      simp only [List.mem_singleton] at hz
      subst z
      simp [substitute,hb]
    | [p,q] =>
      refine ⟨substitute p,present p (valid p (by simp)),substitute q,present q (valid q (by simp)),?_⟩
      intro z hz hb
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl <;> simp [substitute,hb]
    | _::_::_::_ => simp at short
  · refine ⟨v,by simp [menu],w,by simp [menu],?_⟩
    intro p mem pureP
    have := price_with valid p mem
    have lo := (valid p mem).1
    have hi : size p ≤ 2 := by omega
    rcases two_tree pureP hi with rfl|rfl|rfl|rfl <;> simp [size,u] at *

theorem misses (valid : admissible ps) (low : ps.length ≤ 2 ∨ total size ps ≤ 6) :
    ∃ t, binary t = true ∧ size t = 8 ∧ 14 ≤ cost ps t := by
  obtain ⟨a,ha,b,hb,keep⟩ := reduce valid low
  have bad := List.all_eq_true.mp (List.all_eq_true.mp every_pair a ha) b hb
  simp only [fails,Bool.or_eq_true,decide_eq_true_eq] at bad
  obtain ⟨hl,hr,pl,pr⟩ := cases_size
  have transfer : ∀ t, binary t = true → cost [a,b] t ≤ cost ps t :=
    fun t ht => (least [a,b] t).2 _ (move keep (least ps t).1 ht)
  rcases bad with h|h
  · exact ⟨leftCase,pl,hl,Nat.le_trans h (transfer _ pl)⟩
  · exact ⟨rightCase,pr,hr,Nat.le_trans h (transfer _ pr)⟩

theorem necessary (valid : admissible ps) (ok : Enough ps) :
    3 ≤ ps.length ∧ 7 ≤ total size ps := by
  have notLow : ¬ (ps.length ≤ 2 ∨ total size ps ≤ 6) := by
    intro low
    obtain ⟨t,_,hs,hc⟩ := misses valid low
    have := ok t (by omega)
    omega
  omega

#print axioms price
#print axioms upper
#print axioms sufficient
#print axioms necessary
end Garden.Small
