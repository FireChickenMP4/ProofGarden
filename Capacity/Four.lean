import Capacity.Obstructions

/- 容量从三增到四后，最小库仍可精确求出，但唯一性消失。
   四个单循环例子约束头两条混合规则，再用双循环打破这唯一一对。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

private def first := s (r v) x
private def second := s x (r w)
private def left := s (s (r u) x) x
private def right := s x (s x (r u))
private def doubleLoop := s x (r (r u))

private theorem force_pair (p q : Tree) (a : p ∈ side first) (b : q ∈ side second)
    (c : p ∈ side left ∨ q ∈ side left) (e : p ∈ side right ∨ q ∈ side right) :
    p = s (r u) x ∧ q = s x (r u) := by
  have check : ∀ p ∈ side first, ∀ q ∈ side second,
      (p ∈ side left ∨ q ∈ side left) → (p ∈ side right ∨ q ∈ side right) →
        p = s (r u) x ∧ q = s x (r u) := by decide
  exact check p a q b c e

theorem four_lower {ps : List Tree} (ok : UpTo 4 ps) : 24 ≤ ps.length := by
  obtain ⟨rest,perm,hits⟩ := extract_rest (by decide) ok
  have count := perm.length_eq
  rw [List.length_append,show (series 2 4).length = 21 by decide] at count
  by_cases short : rest.length ≤ 2
  · obtain ⟨p,ma,mp⟩ := hits first (by unfold Test; decide)
    obtain ⟨q,mb,mq⟩ := hits second (by unfold Test; decide)
    have ne : p ≠ q := by
      have disjoint : Separate first second := by unfold Separate; decide
      exact fun e => disjoint p ma (e.symm ▸ mb)
    have into : ∀ z ∈ rest, z = p ∨ z = q := by
      have nd : [p,q].Nodup := by simp [ne]
      obtain ⟨tail,pr⟩ := Garden.Eight.extract (ps:=rest) nd (by simp [mp,mq])
      have le := pr.length_eq
      simp at le
      have empty : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
      intro z mz
      simpa [empty] using pr.mem_iff.mp mz
    have choose (t : Tree) (test : Test 4 t) : p ∈ side t ∨ q ∈ side t := by
      obtain ⟨z,hz,mz⟩ := hits t test
      rcases into z mz with rfl|rfl <;> simp [hz]
    obtain ⟨rfl,rfl⟩ := force_pair p q ma mb (choose left (by unfold Test; decide))
      (choose right (by unfold Test; decide))
    let two := series 2 4 ++ [s (r u) x,s x (r u)]
    have inc : ∀ z ∈ ps, z ∈ two := by
      intro z m
      rw [perm.mem_iff,List.mem_append] at m
      exact List.mem_append.mpr (m.imp_right fun mem => by simpa using into z mem)
    have lo : cost two doubleLoop = 7 := by dsimp only [two]; decide
    have le := larger_library inc doubleLoop
    have hi : cost ps doubleLoop ≤ 6 := ok doubleLoop (by decide)
    omega
  · omega

theorem four_optima :
    (compact 0 2).length = 24 ∧ (compact 1 1).length = 24 ∧
    ¬ (compact 0 2).Perm (compact 1 1) ∧
    ∀ n, Garden.Eight.Worst (compact 0 2) n (worst 4 n) ∧
         Garden.Eight.Worst (compact 1 1) n (worst 4 n) := by
  refine ⟨by decide,by decide,?_,fun n =>
    ⟨compact_worst (lo:=0) (hi:=2) (by decide) n,compact_worst (lo:=1) (hi:=1) (by decide) n⟩⟩
  intro perm
  exact (by decide : r v ∉ compact 1 1) (perm.mem_iff.mp (by decide))

#print axioms four_lower
#print axioms four_optima
end Garden.Capacity
