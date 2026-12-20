/- 搜索限制的抽象模型。x 是一次单步操作，r 是循环，s 是有序串联。
   这里只计算证明里出现的定理调用。 -/
namespace Garden.Boundary

inductive Tree where
  | x
  | r (body : Tree)
  | s (left right : Tree)
  deriving DecidableEq, Repr

open Tree

def size : Tree → Nat
  | x => 0
  | r t => size t + 1
  | s a b => size a + size b + 1

def tips : Tree → Nat
  | x => 1
  | r t => tips t
  | s a b => tips a + tips b

def binary : Tree → Bool
  | x => true
  | r _ => false
  | s a b => binary a && binary b

/- 第一部分。匹配一个模板时，每个 x 留下一棵待处理的子树。
   顺序扫描目录，第一条成功的模板获选。若没有匹配则使用单个基本规则。 -/
def split : Tree → Tree → Option (List Tree)
  | x, t => some [t]
  | r p, r a => split p a
  | s p q, s a b => do
    let left ← split p a
    let right ← split q b
    return left ++ right
  | _, _ => none

def choose : List Tree → Tree → List Tree
  | [], x => []
  | [], r a => [a]
  | [], s a b => [a,b]
  | p::ps, t =>
    match split p t with
    | some rest => rest
    | none => choose ps t

def total (f : Tree → Nat) : List Tree → Nat
  | [] => 0
  | a::as => f a + total f as

theorem append_total (f : Tree → Nat) (xs ys : List Tree) :
    total f (xs ++ ys) = total f xs + total f ys := by
  induction xs <;> simp [total, *, Nat.add_assoc]

theorem monotone_total {f g : Tree → Nat} (h : ∀ t, f t ≤ g t) (xs : List Tree) :
    total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons t _ ih => exact Nat.add_le_add (h t) ih

theorem split_facts (p t : Tree) (xs : List Tree) (h : split p t = some xs) :
    total tips xs = tips t ∧ (binary t = true → binary p = true) := by
  induction p generalizing t xs with
  | x =>
    simp [split] at h
    subst xs
    simp [total,binary]
  | r p ih =>
    cases t with
    | x | s => simp [split] at h
    | r a => exact ⟨(ih a xs h).1, by simp [binary]⟩
  | s p q hp hq =>
    cases t with
    | x | r => simp [split] at h
    | s a b =>
      cases h₁ : split p a with
      | none => simp [split,h₁] at h
      | some left =>
        cases h₂ : split q b with
        | none => simp [split,h₁,h₂] at h
        | some right =>
          simp [split,h₁,h₂] at h
          subst xs
          obtain ⟨el, pl⟩ := hp a left h₁
          obtain ⟨er, pr⟩ := hq b right h₂
          constructor
          · simp [append_total,el,er,tips]
          · simp only [binary,Bool.and_eq_true]
            exact fun h => ⟨pl h.1, pr h.2⟩

theorem choose_tips (ps : List Tree) (t : Tree) (h : t ≠ x) :
    total tips (choose ps t) = tips t := by
  induction ps with
  | nil => cases t <;> simp_all [choose,total,tips]
  | cons p ps ih =>
    cases hp : split p t with
    | none => simpa [choose,hp] using ih
    | some rest => simpa [choose,hp] using (split_facts p t rest hp).1

/- fuel 只给递归定界，耗尽时退回逐节点证明。每次匹配的模板至少含一个内部节点，
   从根往下每走一步都至少消耗一个节点，所以大小为 n 的树给 n 层即可。 -/
def greedy (ps : List Tree) : Nat → Tree → Nat
  | 0, t => size t + tips t
  | _+1, x => 1
  | n+1, t => 1 + total (greedy ps n) (choose ps t)

def bottom : Tree → Nat
  | x => 1
  | r a => 1 + tips a
  | s a b => 1 + (tips a + tips b)

theorem greedy_floor (ps : List Tree) (n : Nat) (t : Tree) :
    bottom t ≤ greedy ps n t := by
  induction n generalizing t with
  | zero => cases t <;> simp only [greedy,bottom,size,tips] <;> omega
  | succ n ih =>
    have hl : ∀ u, tips u ≤ greedy ps n u := by
      intro u
      have hh := ih u
      cases u <;> simp only [bottom,tips] at * <;> omega
    cases t with
    | x => exact Nat.le_refl 1
    | r a =>
      have hm := monotone_total hl (choose ps (r a))
      rw [choose_tips ps (r a) (by simp)] at hm
      exact Nat.add_le_add_left hm 1
    | s a b =>
      have hm := monotone_total hl (choose ps (s a b))
      rw [choose_tips ps (s a b) (by simp)] at hm
      exact Nat.add_le_add_left hm 1

/- 纯串联目标上，含循环的模板不可能命中。取目录里最先出现的纯串联模板。 -/
def firstBinary : List Tree → Tree
  | [] => s x x
  | p::ps => if binary p then p else firstBinary ps

theorem chosen {a b : Tree} (ps : List Tree) (pureTree : binary (s a b) = true)
    {rest : List Tree} (ok : split (firstBinary ps) (s a b) = some rest) :
    choose ps (s a b) = rest := by
  induction ps with
  | nil =>
    simp [firstBinary,split] at ok
    exact ok
  | cons p ps ih =>
    by_cases pureP : binary p = true
    · simp [firstBinary,pureP] at ok
      simp [choose,ok]
    · have miss : split p (s a b) = none := by
        cases e : split p (s a b) with
        | none => rfl
        | some ts => exact False.elim (pureP ((split_facts p _ ts e).2 pureTree))
      simp [firstBinary,pureP] at ok
      simpa [choose,miss] using ih ok

/- 只展开被第一条模板强制选定的前两层。其他位置按每个叶子一次、
   每棵非空操作树至少一次组合计费，得到与后续目录无关的下界。 -/
def forced (p : Tree) : Nat → Tree → Nat
  | 0, t => bottom t
  | _+1, x => 1
  | _+1, r a => bottom (r a)
  | n+1, s a b =>
    if binary (s a b) then
      match split p (s a b) with
      | some ts => 1 + total (forced p n) ts
      | none => bottom (s a b)
    else bottom (s a b)

theorem forced_lower (ps : List Tree) (k n : Nat) (t : Tree) :
    forced (firstBinary ps) n t ≤ greedy ps (k+n) t := by
  induction n generalizing t with
  | zero => exact greedy_floor ps k t
  | succ n ih =>
    cases t with
    | x => exact Nat.le_refl 1
    | r a => exact greedy_floor ps (k+(n+1)) (r a)
    | s a b =>
      have floor := greedy_floor ps (k+(n+1)) (s a b)
      by_cases hp : binary (s a b) = true
      · cases he : split (firstBinary ps) (s a b) with
        | none => simpa only [forced,if_pos hp,he] using floor
        | some ts =>
          have hh := chosen ps hp he
          simp only [forced,if_pos hp,he,Nat.add_succ,greedy,hh]
          exact Nat.add_le_add_left (monotone_total ih ts) 1
      · simpa only [forced,if_neg hp] using floor

abbrev u := s x x
abbrev v := s x u
abbrev w := s u x

def menu := [u, v, w, s x v, s x w, s u u, s v x, s w x]

theorem zero_tree {t : Tree} (h : size t = 0) : t = x := by
  cases t <;> simp [size] at *

theorem one_tree {t : Tree} (h : binary t = true) (limit : size t ≤ 1) :
    t = x ∨ t = u := by
  cases t with
  | x => exact .inl rfl
  | r => simp [binary] at h
  | s a b =>
    rw [size] at limit
    have ha : a = x := zero_tree (by omega)
    have hb : b = x := zero_tree (by omega)
    subst a b
    exact .inr rfl

theorem two_tree {t : Tree} (h : binary t = true) (limit : size t ≤ 2) :
    t = x ∨ t = u ∨ t = v ∨ t = w := by
  cases t with
  | x => exact .inl rfl
  | r => simp [binary] at h
  | s a b =>
    simp only [binary,Bool.and_eq_true] at h
    rw [size] at limit
    have ha := one_tree h.1 (by omega)
    have hb := one_tree h.2 (by omega)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [size,u,v,w] at *

theorem menu_complete {t : Tree} (h : binary t = true) (limit : 1 ≤ size t ∧ size t ≤ 3) :
    t ∈ menu := by
  cases t with
  | x => simp [size] at limit
  | r => simp [binary] at h
  | s a b =>
    simp only [binary,Bool.and_eq_true] at h
    rw [size] at limit
    have ha := two_tree h.1 (by omega)
    have hb := two_tree h.2 (by omega)
    rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
      simp [size,u,v,w,menu] at *

def Legal (ps : List Tree) := ∀ p ∈ ps, 1 ≤ size p ∧ size p ≤ 3

theorem first_mem (ps : List Tree) (h : Legal ps) : firstBinary ps ∈ menu := by
  induction ps with
  | nil => simp [firstBinary,menu,u]
  | cons p ps ih =>
    by_cases hp : binary p = true
    · rw [firstBinary,if_pos hp]
      exact menu_complete hp (h p (by simp))
    · rw [firstBinary,if_neg hp]
      exact ih (fun q hq => h q (by simp [hq]))

/- 对每种首选规则给一个见证。剩余规则不论怎样排序，前两层强制选择的代价都已足够。 -/
theorem witness {p : Tree} (hp : p ∈ menu) :
    ∃ t, binary t = true ∧ size t = 8 ∧ 14 ≤ forced p 2 t := by
  simp only [menu,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨s (s v u) (s u u), by decide⟩
  · exact ⟨s (s u u) (s v u), by decide⟩
  · exact ⟨s (s (s u u) v) u, by decide⟩
  · exact ⟨s v (s u (s u u)), by decide⟩
  · exact ⟨s v (s (s u u) u), by decide⟩
  · exact ⟨s (s v u) (s u u), by decide⟩
  · exact ⟨s (s v (s u u)) u, by decide⟩
  · exact ⟨s (s (s v u) u) u, by decide⟩

theorem fixed_order_limit (ps : List Tree) (legal : Legal ps) :
    ∃ t, binary t = true ∧ size t = 8 ∧ ∀ k, 14 ≤ greedy ps (k+2) t := by
  obtain ⟨t, h₁, h₂, lo⟩ := witness (first_mem ps legal)
  exact ⟨t,h₁,h₂,fun k => Nat.le_trans lo (forced_lower ps k 2 t)⟩

#print axioms fixed_order_limit

/- 每个非空模板至少消去一个内部节点。证明树深上限达到内部节点数后，
   再放宽递归深度就不会改变计算结果。 -/
theorem split_size (p t : Tree) (xs : List Tree) (h : split p t = some xs) :
    total size xs + size p = size t := by
  induction p generalizing t xs with
  | x =>
    simp [split] at h
    subst xs
    simp [size,total]
  | r p ih =>
    cases t with
    | x | s => simp [split] at h
    | r a =>
      have := ih a xs h
      simp only [size]
      omega
  | s p q hp hq =>
    cases t with
    | x | r => simp [split] at h
    | s a b =>
      cases h₁ : split p a with
      | none => simp [split,h₁] at h
      | some left =>
        cases h₂ : split q b with
        | none => simp [split,h₁,h₂] at h
        | some right =>
          simp [split,h₁,h₂] at h
          subst xs
          have pl := hp a left h₁
          have pr := hq b right h₂
          simp only [append_total,size]
          omega

theorem strictly_smaller (ps : List Tree) (valid : Legal ps) (t : Tree) (ht : t ≠ x) :
    total size (choose ps t) < size t := by
  induction ps with
  | nil => cases t <;> simp_all [total,size,choose]
  | cons p ps ih =>
    cases e : split p t with
    | none =>
      simp only [choose,e]
      exact ih (fun q hq => valid q (by simp [hq]))
    | some ts =>
      have bound := valid p (by simp)
      have sum := split_size p t ts e
      simp only [choose,e]
      omega

theorem same_total {f g : Tree → Nat} {n : Nat} (eq : ∀ t, size t ≤ n → f t = g t)
    (ts : List Tree) (limit : total size ts ≤ n) : total f ts = total g ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [total] at limit ⊢
    rw [eq t (by omega), ih (by omega)]

theorem stable (ps : List Tree) (valid : Legal ps) (n : Nat) (t : Tree) (enough : size t ≤ n) :
    greedy ps (n+1) t = greedy ps n t := by
  induction n generalizing t with
  | zero =>
    have ht := zero_tree (t := t) (by omega)
    subst t
    rfl
  | succ n ih =>
    by_cases h : t = x
    · subst t
      rfl
    · have hs := strictly_smaller ps valid t h
      have eq := same_total ih (choose ps t) (by omega)
      cases t with
      | x => contradiction
      | r | s => exact congrArg (1 + ·) eq

#print axioms stable

/- 第二部分。允许从叶子向上组合。Piece 可以是已证明的子树，
   也可以暂留一个根节点，等其父节点把这一步合并进同一次调用。
   最后一个组合最多覆盖父节点和两个子节点，共三个内部节点。 -/
mutual
  inductive Done : Tree → Nat → Prop where
    | atom : Done x 1
    | loop : Piece a i → Done (r a) (i+1)
    | seq : Piece a i → Piece b j → Done (s a b) (i+j+1)

  inductive Piece : Tree → Nat → Prop where
    | closed : Done a i → Piece a i
    | keepR : Done a i → Piece (r a) i
    | keepS : Done a i → Done b j → Piece (s a b) (i+j)
end

inductive State where
  | ready (cost : Nat)
  | pending (cost : Nat)

def schedule : Tree → State
  | x => .ready 1
  | r a =>
    match schedule a with
    | .ready i => .pending i
    | .pending i => .ready (i+1)
  | s a b =>
    match schedule a, schedule b with
    | .ready i, .ready j => .pending (i+j)
    | .ready i, .pending j => .ready (i+j+1)
    | .pending i, .ready j => .ready (i+j+1)
    | .pending i, .pending j => .ready (i+j+1)

def certified (t : Tree) : State → Prop
  | .ready i => Done t i ∧ 2*i ≤ size t + 2*tips t
  | .pending i => Piece t i ∧ Done t (i+1) ∧ 2*i+1 ≤ size t + 2*tips t

theorem pack (t : Tree) : certified t (schedule t) := by
  induction t with
  | x => exact ⟨.atom,by decide⟩
  | r a ha =>
    cases h : schedule a <;> simp only [schedule,h,certified,size,tips] at ha ⊢
    · exact ⟨.keepR ha.1,.loop (.closed ha.1),by omega⟩
    · exact ⟨.loop ha.1,by omega⟩
  | s a b ha hb =>
    cases h : schedule a <;> cases k : schedule b <;>
      simp only [schedule,h,k,certified,size,tips] at ha hb ⊢
    · exact ⟨.keepS ha.1 hb.1,.seq (.closed ha.1) (.closed hb.1),by omega⟩
    · exact ⟨.seq (.closed ha.1) hb.1,by omega⟩
    · exact ⟨.seq ha.1 (.closed hb.1),by omega⟩
    · exact ⟨.seq ha.1 hb.1,by omega⟩

def calls (t : Tree) : Nat :=
  match schedule t with
  | .ready i => i
  | .pending i => i+1

theorem bottom_up (t : Tree) :
    Done t (calls t) ∧ calls t ≤ tips t + (size t + 1)/2 := by
  have cert := pack t
  cases h : schedule t <;> simp only [calls,h,certified] at cert ⊢
  · exact ⟨cert.1,by omega⟩
  · exact ⟨cert.2.1,by omega⟩

theorem tip_bound (t : Tree) : tips t ≤ size t + 1 := by
  induction t <;> simp only [tips,size] <;> omega

theorem thirteen (t : Tree) (small : size t ≤ 8) : Done t (calls t) ∧ calls t ≤ 13 := by
  obtain ⟨d,h⟩ := bottom_up t
  have := tip_bound t
  exact ⟨d,by omega⟩

/- 量词次序很重要。给定任何固定目录，都能选出一个依赖该目录的反例。
   同一棵树允许重新组合时，调用数可以压到 13 以内。 -/
theorem separation (ps : List Tree) (legal : Legal ps) :
    ∃ t, size t = 8 ∧ 14 ≤ greedy ps 8 t ∧ Done t (calls t) ∧ calls t ≤ 13 := by
  obtain ⟨t,_,hs,lo⟩ := fixed_order_limit ps legal
  exact ⟨t,hs,lo 6,thirteen t (by omega)⟩

#print axioms bottom_up
#print axioms separation
end Garden.Boundary
