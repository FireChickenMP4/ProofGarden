/- 只用 Lean 自带库。把具体操作与循环次数擦掉后，证明第三轮历史库的调用数下界。 -/
namespace Garden.Optimal

inductive Shape where
  | x
  | r (body : Shape)
  | s (first second : Shape)

open Shape

/- 下标分别给出操作形状和总调用数。最后两种推理正好对应两条新引理。 -/
inductive Uses : Shape → Nat → Prop where
  | atom : Uses x 1
  | repeatOne : Uses a i → Uses (r a) (1+i)
  | chain : Uses a i → Uses b j → Uses (s a b) (1+i+j)
  | rsxx : Uses a i → Uses b j → Uses (r (s a b)) (1+i+j)
  | srxrx : Uses a i → Uses b j → Uses (s (r a) (r b)) (1+i+j)

def plain : Shape → Nat
  | x => 1
  | r a => 1 + plain a
  | s a b => 1 + plain a + plain b

def best : Shape → Nat
  | x => 1
  | r (s a b) => min (1 + best (s a b)) (1 + best a + best b)
  | s (r a) (r b) => min (1 + best (r a) + best (r b)) (1 + best a + best b)
  | r x => 1 + best x
  | r (r a) => 1 + best (r a)
  | s x b => 1 + best x + best b
  | s (s a b) c => 1 + best (s a b) + best c
  | s (r a) x => 1 + best (r a) + best x
  | s (r a) (s b c) => 1 + best (r a) + best (s b c)

theorem repeatBound (a) : best (r a) ≤ 1 + best a := by
  cases a <;> simp only [best] <;> omega

theorem chainBound (a b) : best (s a b) ≤ 1 + best a + best b := by
  cases a <;> cases b <;> simp only [best] <;> omega

theorem lower {a n} (h : Uses a n) : best a ≤ n := by
  induction h with
  | atom => simp [best]
  | @repeatOne a _ _ ih => exact Nat.le_trans (repeatBound a) (by omega)
  | @chain a _ b _ _ _ ha hb => exact Nat.le_trans (chainBound a b) (by omega)
  | rsxx _ _ ha hb => rw [best]; omega
  | srxrx _ _ ha hb => rw [best]; omega

theorem choose {a i j} (left : Uses a i) (right : Uses a j) : Uses a (min i j) := by
  by_cases h : i ≤ j
  · rw [Nat.min_eq_left h]
    exact left
  · rw [Nat.min_eq_right (by omega)]
    exact right

/- 每次递归都转向严格更小的子树。两种方案取最小值时也保留达到它的推导。 -/
theorem attained : ∀ a, Uses a (best a)
  | x => by rw [best]; exact .atom
  | r (s a b) => by
      rw [best]
      exact choose (.repeatOne (attained (s a b))) (.rsxx (attained a) (attained b))
  | s (r a) (r b) => by
      rw [best]
      exact choose (.chain (attained (r a)) (attained (r b))) (.srxrx (attained a) (attained b))
  | r x => by rw [best]; exact .repeatOne (attained x)
  | r (r a) => by rw [best]; exact .repeatOne (attained (r a))
  | s x b => by rw [best]; exact .chain (attained x) (attained b)
  | s (s a b) c => by rw [best]; exact .chain (attained (s a b)) (attained c)
  | s (r a) x => by rw [best]; exact .chain (attained (r a)) (attained x)
  | s (r a) (s b c) => by rw [best]; exact .chain (attained (r a)) (attained (s b c))

theorem minimum (a) : Uses a (best a) ∧ ∀ n, Uses a n → best a ≤ n :=
  ⟨attained a, fun _ h => lower h⟩

/- 任意长度的两段循环嵌套。第 801 题取 k = 2。 -/
def family : Nat → Shape
  | 0 => x
  | k+1 => s (r x) (r (family k))

theorem plain_family (k) : plain (family k) = 4*k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [family, plain]; omega

def skeleton : Shape → Nat
  | x => 1
  | r a => skeleton a
  | s a b => 1 + skeleton a + skeleton b

theorem skeleton_lower {a n} (h : Uses a n) : skeleton a ≤ n := by
  induction h <;> simp only [skeleton] <;> omega

theorem skeleton_family (k) : skeleton (family k) = 2*k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [family, skeleton]; omega

theorem best_family (k) : best (family k) = 2*k + 1 := by
  have lo := skeleton_lower (attained (family k))
  rw [skeleton_family] at lo
  apply Nat.le_antisymm _ lo
  apply lower
  clear lo
  induction k with
  | zero => exact .atom
  | succ k ih =>
    rw [family, show 2*(k+1)+1 = 1+1+(2*k+1) by omega]
    exact .srxrx .atom ih

example : plain (family 2) = 9 ∧ best (family 2) = 5 := by decide

#print axioms minimum
#print axioms best_family

end Garden.Optimal
