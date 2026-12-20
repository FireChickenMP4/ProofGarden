import Capacity.Catalan

/- 求解上下文数与 Catalan 数的平局方程。设 m = i + 1，j = i + k。
   若 C_j = m C_i，把 2m · 4^k C_i 除以 C_j 必得整数 2 · 4^k。
   在 i ≥ 4 且 k > 0 时，平局假设还给出 3^k ≤ m。借这个下界控制
   余量，可得商严格落在 2m + 3k 与 2m + 3k + 1 之间，产生矛盾。 -/
namespace Garden.Capacity

private def budget (k : Nat) := 2 * (k * k) + 4 * k

private theorem budget_step (k : Nat) :
    budget (k + 1) = budget k + 4 * k + 6 := by
  simp only [budget, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  omega

private theorem budget_pow {k : Nat} (hk : 2 ≤ k) : budget k + 2 ≤ 2 * 3 ^ k := by
  induction hk with
  | refl => decide
  | @step k hk ih =>
    change 2 ≤ k at hk
    have := show 4 * k ≤ budget k from Nat.le_add_left _ _
    rw [budget_step, Nat.pow_succ]
    omega

private theorem growth (i k : Nat) (hi : 4 ≤ i) :
    3 ^ k * catalan i ≤ catalan (i + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm _ 3]
    exact Nat.le_trans (Nat.mul_le_mul_left 3 ih) (catalan_three_le (by omega))

/- 以 g = 4 C_n - C_(n+1) 表示一次递推中损失的项。
   等式 (2n+1)g = 3 C_(n+1) 会消去主项中的 3。 -/
private theorem deficit (n : Nat) :
    ∃ g, catalan (n + 1) + g = 4 * catalan n ∧
      (2 * n + 1) * g = 3 * catalan (n + 1) ∧ 0 < g := by
  have step := catalan_step n
  have pos := catalan_pos (n + 1)
  have eq : (2 * n + 1) * (4 * catalan n) =
      (2 * n + 1) * catalan (n + 1) + 3 * catalan (n + 1) := by
    have aux : (2 * n + 1) * 4 = 2 * (4 * n + 2) := by omega
    rw [← Nat.mul_assoc, aux, Nat.mul_assoc 2, ← step, ← Nat.mul_assoc, ← Nat.add_mul]
    congr 1
  have lt : catalan (n + 1) < 4 * catalan n := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2 * n + 1)
    omega
  obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
  refine ⟨g, hg.symm, ?_, by omega⟩
  rw [hg, Nat.mul_add] at eq
  exact Nat.add_left_cancel eq

/- 每走一步，余量 f 变成 4f + (k+1)g。预算的额外 4k+6 同时覆盖
   新增项和旧余量在分母从 4C_n 下降到 C_(n+1) 时的放大。 -/
private theorem carry {i k c c' g f : Nat}
    (step : c' + g = 4 * c) (loss : (2 * (i + k) + 1) * g = 3 * c')
    (small : budget k < 2 * i + 1)
    (cap : (2 * i + 1) * f ≤ budget k * c) :
    (2 * i + 1) * (4 * f + (k + 1) * g) ≤ budget (k + 1) * c' := by
  have old : budget k * g ≤ 3 * c' := by
    rw [← loss]
    exact Nat.mul_le_mul_right _ (by omega)
  have fresh : (2 * i + 1) * g ≤ 3 * c' := by
    rw [← loss]
    exact Nat.mul_le_mul_right _ (by omega)
  have h := Nat.mul_le_mul_left (k + 1) fresh
  have aux := congrArg (Nat.mul (budget k)) step
  change budget k * (c' + g) = budget k * (4 * c) at aux
  rw [Nat.mul_add, Nat.mul_left_comm _ 4] at aux
  rw [Nat.mul_left_comm _ 3, Nat.add_mul k 1 c', Nat.one_mul] at h
  rw [Nat.mul_add, Nat.mul_left_comm _ 4, Nat.mul_left_comm _ (k + 1),
      budget_step, Nat.add_mul _ 6 c', Nat.add_mul _ (4*k) c', Nat.mul_assoc 4 k]
  omega

private theorem remainder (i k : Nat) (small : budget k < 2 * i + 1) :
    ∃ f, 2 * (i + 1) * 4 ^ k * catalan i =
          (2 * (i + 1) + 3 * k) * catalan (i + k) + f ∧
      (k = 0 ∨ 0 < f) ∧ (2 * i + 1) * f ≤ budget k * catalan (i + k) := by
  induction k with
  | zero => exact ⟨0, by simp, Or.inl rfl, by simp⟩
  | succ k ih =>
    rw [budget_step] at small
    have sm : budget k < 2 * i + 1 := by omega
    obtain ⟨f, eq, _, cap⟩ := ih sm
    obtain ⟨g, step, loss, pos⟩ := deficit (i + k)
    refine ⟨4 * f + (k + 1) * g, ?_, Or.inr ?_, carry step loss sm cap⟩
    · have h := congrArg ((2 * (i + 1) + 3 * k) * ·) step
      dsimp only at h
      rw [Nat.mul_add _ (catalan (i+k+1)) g, Nat.mul_left_comm _ 4] at h
      have hsum : 2 * (i + 1) + 3 * k = 2 * (i + k) + 1 + (k + 1) := by omega
      have t : (2 * (i + 1) + 3 * k) * g =
          3 * catalan (i + k + 1) + (k + 1) * g := by
        rw [hsum, Nat.add_mul, loss]
      have adjust : 2 * (i + 1) + 3 * (k + 1) = (2 * (i + 1) + 3 * k) + 3 := by omega
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm _ 4, eq,
          Nat.mul_comm _ 4, Nat.mul_add 4 _ f, adjust, Nat.add_mul _ 3 (catalan _)]
      rw [t] at h
      rw [← h]
      ac_rfl
    · exact Nat.lt_of_lt_of_le (Nat.mul_pos (Nat.succ_pos _) pos) (Nat.le_add_left _ _)

private theorem large_ne {i k : Nat} (hi : 4 ≤ i) (hk : 0 < k)
    (eq : ctxCount i = catalan (i + k)) : False := by
  have bound : 3 ^ k ≤ i + 1 := by
    have h := growth i k hi
    rw [← eq, ctxCount] at h
    rw [Nat.mul_comm _ (catalan i), Nat.mul_comm (i + 1)] at h
    exact Nat.le_of_mul_le_mul_left h (catalan_pos i)
  have small : budget k < 2 * i + 1 := by
    by_cases h : k = 1
    · rw [h, show budget 1 = 6 by rfl]
      omega
    · have := budget_pow (k := k) (by omega)
      omega
  obtain ⟨f, expansion, hpos, cap⟩ := remainder i k small
  have pos : 0 < f := by omega
  have lt : f < catalan (i + k) := by
    have h := Nat.mul_lt_mul_of_pos_right small (catalan_pos (i + k))
    exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_le_of_lt cap h)
  have whole : (2 * 4 ^ k) * catalan (i + k) =
      (2 * (i + 1) + 3 * k) * catalan (i + k) + f := by
    rw [← expansion, ← eq, ctxCount]
    ac_rfl
  have lower : 2 * (i + 1) + 3 * k < 2 * 4 ^ k := by
    apply Nat.lt_of_mul_lt_mul_right (a := catalan (i + k))
    omega
  have upper := Nat.mul_le_mul_right (catalan (i + k)) (Nat.succ_le_of_lt lower)
  rw [Nat.succ_mul] at upper
  omega

theorem catalan_tie_iff {i j : Nat} (hi : 1 ≤ i) :
    ctxCount i = catalan j ↔ i = 1 ∧ j = 2 := by
  constructor
  · intro eq
    have lt : i < j := by
      apply Nat.lt_of_not_ge
      intro h
      have mono := catalan_mono (m := j) (n := i) (by omega)
      have strict := Nat.mul_lt_mul_of_pos_right (show 1 < i + 1 by omega) (catalan_pos i)
      rw [Nat.one_mul] at strict
      change catalan i < ctxCount i at strict
      rw [eq] at strict
      omega
    by_cases big : 4 ≤ i
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt lt)
      rw [hk] at eq
      exact False.elim (large_ne big (by omega) eq)
    have cases : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl
    · have upper := catalan_strict_mono (m := 2) (n := j) (by omega)
      simp only [ctxCount, catalan_one] at eq
      rw [catalan_two] at upper
      exact ⟨rfl, by omega⟩
    · have lo := catalan_mono (m := j) (n := 3)
      have up := catalan_mono (m := 4) (n := j)
      simp only [ctxCount, catalan_two] at eq
      rw [catalan_three] at lo
      rw [catalan_four] at up
      exfalso; omega
    · have lo := catalan_mono (m := j) (n := 4)
      have up := catalan_mono (m := 5) (n := j)
      simp only [ctxCount, catalan_three] at eq
      rw [catalan_four] at lo
      rw [catalan_five] at up
      exfalso; omega
  · rintro ⟨rfl, rfl⟩
    rw [ctxCount, catalan_one, catalan_two]

theorem no_tie {d : Nat} (hd : d ≠ 4) (i : Nat) (hi : 1 ≤ i) (hle : i ≤ d - 2) :
    ctxCount i ≠ catalan (d - 1 - i) := by
  intro eq
  obtain ⟨rfl, t⟩ := (catalan_tie_iff hi).mp eq
  omega

#print axioms catalan_tie_iff
#print axioms no_tie
end Garden.Capacity
