import Boundary.Eight

/- 两个小规模已强制决定所有八个位置。这里的必要性允许目录中有任意大的
   额外模板、重复项和改变顺序，证明只观察真正用到的规则。 -/
namespace Garden.Eight
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

variable {ps : List Tree} {t : Tree} {k : Nat}

/- 除了叶子调用只剩一个名额时，根模板必须覆盖整棵树。
   这个引理也适用于其他容量的最小库问题。 -/
theorem tip_budget (h : Proof ps t k) :
    tips t ≤ k ∧ (k = tips t → t = x) ∧ (k = tips t + 1 → t ∈ library ps) := by
  refine Proof.rec
    (motive_1 := fun a i _ =>
      tips a ≤ i ∧ (i = tips a → a = x) ∧ (i = tips a + 1 → a ∈ library ps))
    (motive_2 := fun p a i _ => tips a ≤ i ∧ (i = tips a → a = p))
    (by simp [tips]) ?_ ?_ ?_ ?_ h
  · rintro p a i m _ _ ⟨le,eq⟩
    exact ⟨by omega,by omega,fun e => (eq (by omega)).symm ▸ m⟩
  · exact fun _ ih => ⟨ih.1,ih.2.1⟩
  · rintro p a i _ ⟨le,eq⟩
    exact ⟨le, fun e => congrArg r (eq e)⟩
  · rintro p a i q b j _ _ ⟨la,ea⟩ ⟨lb,eb⟩
    rw [tips]
    exact ⟨by omega,fun e => by rw [ea (by omega),eb (by omega)]⟩

theorem required (h : Proof ps t k) (big : 2 ≤ size t) (cheap : k ≤ tips t + 1) :
    t ∈ ps := by
  obtain ⟨le,eq,mem⟩ := tip_budget h
  have ne : k ≠ tips t := by
    intro e
    rw [eq e,size] at big
    omega
  have m := mem (by omega)
  simp only [library,List.mem_cons] at m
  rcases m with rfl|rfl|m
  · simp [size] at big
  · simp [size] at big
  · exact m

def SmallTests (ps : List Tree) : Prop :=
  ∀ t, size t = 2 ∨ size t = 3 → cost ps t ≤ bound (size t)

theorem forced_seven (ok : SmallTests ps) : ∀ p ∈ seven, p ∈ ps := by
  intro p m
  have h : (size p = 2 ∨ size p = 3) ∧ bound (size p) = tips p + 1 := by
    simp only [seven,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact required (least ps p).1 (by omega) (Nat.le_trans (ok p h.1) (Nat.le_of_eq h.2))

private theorem on_leaf {p : Tree} (h : Fill ps p x k) : p = x ∧ 1 ≤ k := by
  cases h with
  | hole pr => exact ⟨rfl,(tip_budget pr).1⟩

private theorem on_pair {p : Tree} (h : Fill ps p u k) : p = x ∨ p = u := by
  cases h with
  | hole => exact .inl rfl
  | seq ha hb => exact .inr (by rw [(on_leaf ha).1,(on_leaf hb).1])

private theorem on_bridge {p : Tree} (h : Fill ps p (r u) k) (le : k ≤ 3) :
    r u ∈ ps ∨ p = r x ∨ p = r u := by
  cases h with
  | hole pr => exact .inl (required pr (by decide) le)
  | loop child => exact .inr ((on_pair child).imp (congrArg r) (congrArg r))

/- 当循环下接串联时，若不打包这两步，必须连同外层串联一起考虑。
   交换左右使其余两个选择都改变形状。 -/
theorem mirror (ok : SmallTests ps) :
    r u ∈ ps ∨ ((s x (r x) ∈ ps ∨ s x (r u) ∈ ps) ∧
                (s (r x) x ∈ ps ∨ s (r u) x ∈ ps)) := by
  by_cases h : r u ∈ ps
  · exact .inl h
  right
  constructor
  · have le : cost ps (s x (r u)) ≤ 5 := ok _ (by decide : size (s x (r u)) = 2 ∨ _)
    generalize e : cost ps (s x (r u)) = i at le
    have pr := e ▸ (least ps (s x (r u))).1
    cases pr with
    | call m ne fill =>
      cases fill with
      | hole => exact (ne rfl).elim
      | seq left right =>
        obtain ⟨rfl,hl⟩ := on_leaf left
        rcases (on_bridge right (by omega)).resolve_left h with rfl|rfl <;>
          simp [library,u] at m <;> simp [u,m]
  · have le : cost ps (s (r u) x) ≤ 5 := ok _ (by decide : size (s (r u) x) = 2 ∨ _)
    generalize e : cost ps (s (r u) x) = i at le
    have pr := e ▸ (least ps (s (r u) x)).1
    cases pr with
    | call m ne fill =>
      cases fill with
      | hole => exact (ne rfl).elim
      | seq left right =>
        obtain ⟨rfl,hr⟩ := on_leaf right
        rcases (on_bridge left (by omega)).resolve_left h with rfl|rfl <;>
          simp [library,u] at m <;> simp [u,m]

theorem extract {qs : List Tree} (nd : qs.Nodup) (inc : ∀ p ∈ qs, p ∈ ps) :
    ∃ rest, ps.Perm (qs ++ rest) := by
  induction qs generalizing ps with
  | nil => exact ⟨ps,List.Perm.refl _⟩
  | cons p qs ih =>
    obtain ⟨hm,ht⟩ := List.nodup_cons.mp nd
    have into : ∀ q ∈ qs, q ∈ ps.erase p := by
      intro q m
      have ne : q ≠ p := fun e => hm (e ▸ m)
      exact (List.mem_erase_of_ne ne).mpr (inc q (.tail _ m))
    obtain ⟨rest,h⟩ := ih ht into
    exact ⟨rest,(List.perm_cons_erase (inc p (.head _))).trans (.cons p h)⟩

theorem small_unique (ok : SmallTests ps) (short : ps.length ≤ 8) : ps.Perm eight := by
  obtain ⟨rest,perm⟩ := extract (by decide : seven.Nodup) (forced_seven ok)
  have len := perm.length_eq
  rw [List.length_append,show seven.length = 7 by rfl] at len
  have bridge : r u ∈ rest := by
    have extra : ∀ p ∈ ps, p ∉ seven → p ∈ rest := fun p m no =>
      (List.mem_append.mp (perm.mem_iff.mp m)).resolve_left no
    rcases mirror ok with yes|⟨left,right⟩
    · exact extra _ yes (by decide)
    · have single : ∀ a ∈ rest, ∀ b ∈ rest, a = b := by
        match rest with
        | [] => simp
        | [_] => simp
        | _::_::_ => simp at len; omega
      rcases left with h|h <;> rcases right with g|g <;>
        have bad := single _ (extra _ h (by decide)) _ (extra _ g (by decide)) <;> cases bad
  have singleton : rest = [r u] := by
    match rest with
    | [] => cases bridge
    | [p] => simp at bridge; rw [bridge]
    | _::_::_ => simp at len; omega
  rw [singleton] at perm
  exact perm.trans List.perm_append_comm

theorem necessary (ok : Optimal ps) : 8 ≤ ps.length ∧ (ps.length = 8 → ps.Perm eight) := by
  have tests : SmallTests ps := fun t _ => (ok _).1 t rfl
  have uniq : ps.length ≤ 8 → ps.Perm eight := small_unique tests
  refine ⟨?_,fun e => uniq (by omega)⟩
  by_cases le : ps.length ≤ 8
  · have := (uniq le).length_eq
    rw [spec.2.1] at this
    omega
  · omega

#print axioms forced_seven
#print axioms mirror
#print axioms small_unique
#print axioms necessary
end Garden.Eight
