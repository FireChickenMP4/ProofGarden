import Boundary.Minimum

/- 比较只在目标树之外有区别的规则库。可用的规则只取决于模式能否匹配某个子树。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

/-- 判断模式 `p` 是否在根部匹配目标树 `t`。 -/
def matchesRoot : Tree → Tree → Bool
  | x, _ => true
  | r p, r a => matchesRoot p a
  | s p q, s a b => matchesRoot p a && matchesRoot q b
  | _, _ => false

/-- 判断模式 `p` 是否匹配目标树 `t` 的某个子树。 -/
def matchesSubtree (p : Tree) : Tree → Bool
  | x => matchesRoot p x
  | r a => matchesRoot p (r a) || matchesSubtree p a
  | s a b => matchesRoot p (s a b) || matchesSubtree p a || matchesSubtree p b

private theorem fill_matchesRoot {ps : List Tree} {p t : Tree} {k : Nat}
    (h : Fill ps p t k) : matchesRoot p t = true :=
  Fill.rec
    (motive_1 := fun _ _ _ => True)
    (motive_2 := fun p t _ _ => matchesRoot p t = true)
    trivial (fun _ _ _ _ => trivial)
    (fun _ _ => rfl)
    (fun _ ih => ih)
    (fun _ _ iha ihb => by simp [matchesRoot, iha, ihb])
    h

private theorem matchesRoot_imp_subtree {p t : Tree} (h : matchesRoot p t = true) :
    matchesSubtree p t = true := by
  cases t <;> simp [matchesSubtree, h]

private theorem matchesSubtree_r {p a : Tree} (h : matchesSubtree p a = true) :
    matchesSubtree p (r a) = true := by
  simp [matchesSubtree, h]

private theorem matchesSubtree_s_left {p a b : Tree} (h : matchesSubtree p a = true) :
    matchesSubtree p (s a b) = true := by
  simp [matchesSubtree, h]

private theorem matchesSubtree_s_right {p a b : Tree} (h : matchesSubtree p b = true) :
    matchesSubtree p (s a b) = true := by
  simp [matchesSubtree, h]

private theorem proof_transfer_aux {lib wit : List Tree} {a : Tree} {k : Nat}
    (pr : Proof lib a k) :
    ∀ big, (∀ p ∈ lib, matchesSubtree p big = true → p ∈ wit) →
      (∀ p, matchesSubtree p a = true → matchesSubtree p big = true) →
      Proof wit a k := by
  refine Proof.rec
    (motive_1 := fun a k _ =>
      ∀ big, (∀ p ∈ lib, matchesSubtree p big = true → p ∈ wit) →
        (∀ p, matchesSubtree p a = true → matchesSubtree p big = true) →
        Proof wit a k)
    (motive_2 := fun p a k _ =>
      ∀ big, (∀ q ∈ lib, matchesSubtree q big = true → q ∈ wit) →
        (∀ q, matchesSubtree q a = true → matchesSubtree q big = true) →
        Fill wit p a k)
    (fun _ _ _ => .atom) ?_ ?_ ?_ ?_ pr
  · intro p a i mem ne fill ih big hsub hmono
    have hm : matchesSubtree p big = true :=
      hmono p (matchesRoot_imp_subtree (fill_matchesRoot fill))
    have mem' : p ∈ library wit := by
      simp only [library, List.mem_cons] at mem ⊢
      rcases mem with rfl | rfl | m
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (hsub p m hm))
    exact .call mem' ne (ih big hsub hmono)
  · exact fun _ ih big hsub hmono => .hole (ih big hsub hmono)
  · exact fun _ ih big hsub hmono =>
      .loop (ih big hsub (fun q hq => hmono q (matchesSubtree_r hq)))
  · exact fun _ _ iha ihb big hsub hmono =>
      .seq (iha big hsub (fun q hq => hmono q (matchesSubtree_s_left hq)))
           (ihb big hsub (fun q hq => hmono q (matchesSubtree_s_right hq)))

/-- 若 `lib` 中所有能匹配 `t` 某子树的规则都在 `wit` 中，则 `wit` 在 `t` 上的代价不劣于 `lib`。 -/
theorem cost_le_of_transfer {lib wit : List Tree} {t : Tree}
    (h : ∀ p ∈ lib, matchesSubtree p t = true → p ∈ wit) :
    cost wit t ≤ cost lib t :=
  (least wit t).2 _ (proof_transfer_aux (least lib t).1 t h (fun _ hm => hm))

#print axioms cost_le_of_transfer
end Garden.Capacity
