import Std

/- 两次独立的有界搜索。首次命中超过总预算时，可以用预算加一表示。
   spent 是基线直到成功、穷尽或截断为止的实际尝试数。 -/
namespace Search.Prefix

structure Times where
  base : Nat
  extra : Nat
  spent : Nat

/-- 先给基线至多 k 次。它停止以后，组合组从头开始，重试也要收费。 -/
def solved (t : Times) (budget k : Nat) : Prop :=
  t.base ≤ k ∨ min k t.spent + t.extra ≤ budget

theorem protect (t : Times) (budget k : Nat)
    (h : t.base ≤ k ∨ k + t.extra ≤ budget) : solved t budget k := by
  unfold solved
  omega

/-- 对每道题，只需向一个左闭右开区间记一次失败。空区间允许起点大于终点。 -/
def missed (t : Times) (budget : Nat) : Nat × Nat :=
  if t.spent + t.extra ≤ budget then (0, 0)
  else (budget + 1 - t.extra, min (budget + 1) t.base)

theorem missed_iff (t : Times) {budget k : Nat} (hk : k ≤ budget) :
    ¬ solved t budget k ↔ (missed t budget).1 ≤ k ∧ k < (missed t budget).2 := by
  unfold solved missed
  split <;> simp only <;> omega

/-- 重启方案解出的题，至少有一路原搜索在预算内能解出。 -/
theorem subset (t : Times) {budget k : Nat} (hk : k ≤ budget)
    (h : solved t budget k) : t.base ≤ budget ∨ t.extra ≤ budget := by
  unfold solved at h
  omega

/-- 若两个原搜索各自最多用 a 和 b 次，合计预算 a+b 可兼顾两者。 -/
theorem cover (t : Times) {a b : Nat} (h : t.base ≤ a ∨ t.extra ≤ b) :
    solved t (a+b) a := by
  apply protect
  omega

/-- 要对任意轨迹都保住这两类成功，固定前缀的最坏情形恰好需要 a+b 次。
    两个见证分别把成功放在各自的最后一次，另一路始终未解。 -/
theorem necessary {a b budget k : Nat} (hk : k ≤ budget)
    (guarantee : ∀ t : Times, t.spent = min t.base budget →
      (t.base ≤ a ∨ t.extra ≤ b) → solved t budget k) : a + b ≤ budget := by
  have first := guarantee ⟨a, budget+1, min a budget⟩ rfl (Or.inl (Nat.le_refl a))
  have second := guarantee ⟨budget+1, b, budget⟩ (by
    change budget = min (budget + 1) budget
    omega) (Or.inr (Nat.le_refl b))
  simp only [solved] at first second
  omega

end Search.Prefix
