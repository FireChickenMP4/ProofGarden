import Capacity.NoTie
import Capacity.FourAll
import Capacity.MidUnique

/- 分类的检验条件只要求规模 0 到 d 上达标且目录足够短。
   同时证明该条件推出任意规模的最坏值最优，所有结论按目录排列取商。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

private theorem upto_of_worst {ps : List Tree} {d : Nat}
    (h : ∀ n, Garden.Eight.Worst ps n (worst d n)) : UpTo d ps :=
  fun t _ => (h (size t)).1 t rfl

private theorem exists_minimum {d : Nat} (pos : 1 ≤ d) :
    ∃ lib, Limited d lib ∧ Minimal d lib ∧ lib.length = minTotal d := by
  by_cases hd : 2 ≤ d
  · obtain ⟨lo, hi, _, eq, spec, len⟩ := general_minimal hd
    exact ⟨_, eq ▸ compact_limited lo hi, spec, len⟩
  · have : d = 1 := by omega
    subst d
    exact ⟨catalog 1, limited pos, ⟨catalog_worst pos, fun _ _ => Nat.zero_le _⟩, rfl⟩

private theorem unique_three {ps : List Tree} (ok : UpTo 3 ps) (tight : ps.length ≤ 8) :
    ps.Perm Garden.Eight.eight := by
  apply Garden.Eight.small_unique _ tight
  intro t ht
  have h := ok t (by omega)
  rcases ht with h2 | h3
  · rw [h2] at h ⊢
    exact h
  · rw [h3] at h ⊢
    exact h

/- 先对抽象数列化简求和，再代入已证的 Catalan 项，避免内核展开树枚举。 -/
private def totalWith (f : Nat → Nat) (d : Nat) :=
  sumBetween 2 d f + sumBetween 1 (d - 2) (fun i => min ((i + 1) * f i) (f (d - 1 - i)))

private theorem as_total : minTotal = totalWith catalan := by
  funext d
  rfl

private theorem tabulate {f : Nat → Nat}
    (h1 : f 1 = 1) (h2 : f 2 = 2) (h3 : f 3 = 5) (h4 : f 4 = 14)
    (h5 : f 5 = 42) (h6 : f 6 = 132) (h7 : f 7 = 429) :
    totalWith f 1 = 0 ∧ totalWith f 2 = 2 ∧ totalWith f 3 = 8 ∧ totalWith f 4 = 24 ∧
    totalWith f 5 = 68 ∧ totalWith f 6 = 205 ∧ totalWith f 7 = 640 := by
  simp [totalWith, sumBetween, sumRangeFrom, h1, h2, h3, h4, h5, h6, h7]
  decide

private theorem seventh {f : Nat → Nat} (h6 : f 6 = 132)
    (step : ∀ n, (n + 2) * f (n + 1) = (4 * n + 2) * f n) : f 7 = 429 := by
  have h := step 6
  rw [h6, show 6 + 1 = 7 from rfl] at h
  omega

private theorem small_totals :
    minTotal 1 = 0 ∧ minTotal 2 = 2 ∧ minTotal 3 = 8 ∧ minTotal 4 = 24 ∧
    minTotal 5 = 68 ∧ minTotal 6 = 205 ∧ minTotal 7 = 640 := by
  have c7 := seventh catalan_six catalan_step
  rw [as_total]
  exact tabulate catalan_one catalan_two catalan_three catalan_four catalan_five catalan_six c7

/- 两套目录只要都达到公式给出的长度，且通过同一批小规模测试，
   就能先分别与同一套标准库比较，避免计算大目录的排列。 -/
theorem unique_tight {d : Nat} (pos : 1 ≤ d) (ne : d ≠ 4) {ps qs : List Tree}
    (hp : UpTo d ps) (sp : ps.length ≤ minTotal d)
    (hq : UpTo d qs) (sq : qs.length ≤ minTotal d) : ps.Perm qs := by
  by_cases large : 8 ≤ d
  · obtain ⟨lo, hi, ord, sum, len⟩ := optimal_threshold (by omega : 2 ≤ d)
    have a := general_unique_no_tie large (no_tie ne) hp sp lo hi ord sum len
    have b := general_unique_no_tie large (no_tie ne) hq sq lo hi ord sum len
    exact a.trans b.symm
  have ⟨h1, h2, h3, _, h5, h6, h7⟩ := small_totals
  have cases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [List.eq_nil_of_length_eq_zero (show ps.length = 0 by omega),
        List.eq_nil_of_length_eq_zero (show qs.length = 0 by omega)]
  · exact (unique_two hp (by omega)).trans (unique_two hq (by omega)).symm
  · exact (unique_three hp (by omega)).trans (unique_three hq (by omega)).symm
  · exact (unique_five hp (by omega)).trans (unique_five hq (by omega)).symm
  · exact (unique_six hp (by omega)).trans (unique_six hq (by omega)).symm
  · exact (unique_seven hp (by omega)).trans (unique_seven hq (by omega)).symm

private theorem upto_perm {ps qs : List Tree} {d : Nat} (perm : ps.Perm qs)
    (h : UpTo d qs) : UpTo d ps :=
  fun t small => Nat.le_trans (larger_library (fun _ m => perm.mem_iff.mpr m) t) (h t small)

/- 在最小长度门槛下，有限检查恰好刻画了所有规模都达标的最优目录。 -/
theorem finite_criterion {d : Nat} (pos : 1 ≤ d) (ps : List Tree) :
    (UpTo d ps ∧ ps.length ≤ minTotal d) ↔
    (Limited d ps ∧ Minimal d ps ∧ ps.length = minTotal d) := by
  obtain ⟨lib, lim, best, len⟩ := exists_minimum pos
  constructor
  · rintro ⟨ok, short⟩
    have eq := Nat.le_antisymm short (len ▸ best.2 ps ok)
    have least : ∀ qs, UpTo d qs → ps.length ≤ qs.length :=
      fun qs test => (eq.trans len.symm) ▸ best.2 qs test
    by_cases h : d = 4
    · subst d
      rw [small_totals.2.2.2.1] at short
      obtain ⟨bd, w, _⟩ := (four_minimal_classification ps).mpr
        ((four_classification ps).mp ⟨ok, short⟩)
      exact ⟨bd, ⟨w, least⟩, eq⟩
    have perm := unique_tight pos h ok short (upto_of_worst best.1) (Nat.le_of_eq len)
    have allPerm : (library ps).Perm (library lib) := .cons _ (.cons _ perm)
    refine ⟨fun p m => lim p (allPerm.mem_iff.mp m), ⟨?_, least⟩, eq⟩
    have same : ∀ t, cost ps t = cost lib t :=
      fun t => Nat.le_antisymm (larger_library (fun _ m => perm.mem_iff.mpr m) t)
        (larger_library (fun _ m => perm.mem_iff.mp m) t)
    intro n
    simpa only [Garden.Eight.Worst, same] using best.1 n
  · rintro ⟨_, h, l⟩
    exact ⟨upto_of_worst h.1, Nat.le_of_eq l⟩

theorem minimal_iff {d : Nat} (pos : 1 ≤ d) (ps : List Tree) :
    Minimal d ps ↔ UpTo d ps ∧ ps.length ≤ minTotal d := by
  constructor
  · intro h
    obtain ⟨lib, _, best, len⟩ := exists_minimum pos
    exact ⟨upto_of_worst h.1, len ▸ h.2 lib (upto_of_worst best.1)⟩
  · exact fun h => ((finite_criterion pos ps).mp h).2.1

/- reps 为不同排列类的代表表。长度是七或一，且每套最优库恰有一个代表。 -/
theorem classification {d : Nat} (pos : 1 ≤ d) :
    ∃ reps : List (List Tree),
      reps.length = (if d = 4 then 7 else 1) ∧
      reps.Pairwise (fun a b => ¬ a.Perm b) ∧
      ∀ ps, Minimal d ps ↔ ∃ lib ∈ reps, ps.Perm lib := by
  by_cases h : d = 4
  · subst d
    refine ⟨sevenOptima4, sevenOptima4_spec.1, sevenOptima4_distinct, fun ps => ?_⟩
    rw [minimal_iff pos, small_totals.2.2.2.1]
    exact four_classification ps
  obtain ⟨lib, _, best, len⟩ := exists_minimum pos
  have test := upto_of_worst best.1
  refine ⟨[lib], by simp [h], by simp, fun ps => ?_⟩
  rw [minimal_iff pos]
  simp only [List.mem_singleton, exists_eq_left]
  constructor
  · exact fun ⟨ok, short⟩ => unique_tight pos h ok short test (Nat.le_of_eq len)
  · exact fun perm => ⟨upto_perm perm test, Nat.le_of_eq (perm.length_eq.trans len)⟩

theorem unique_iff {d : Nat} (pos : 1 ≤ d) :
    (∀ ps qs, Minimal d ps → Minimal d qs → ps.Perm qs) ↔ d ≠ 4 := by
  constructor
  · intro uniq eq
    subst d
    obtain ⟨left, right, diff, w⟩ := four_optima
    have total := small_totals.2.2.2.1
    apply diff
    exact uniq _ _
      ((minimal_iff pos _).mpr ⟨upto_of_worst (fun n => (w n).1), by omega⟩)
      ((minimal_iff pos _).mpr ⟨upto_of_worst (fun n => (w n).2), by omega⟩)
  · intro h ps qs p q
    have ⟨hp, sp⟩ := (minimal_iff pos ps).mp p
    have ⟨hq, sq⟩ := (minimal_iff pos qs).mp q
    exact unique_tight pos h hp sp hq sq

#print axioms unique_tight
#print axioms finite_criterion
#print axioms minimal_iff
#print axioms classification
#print axioms unique_iff
end Garden.Capacity
