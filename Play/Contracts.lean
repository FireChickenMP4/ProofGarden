/- 只用 Lean 自带的 Init。试着删掉契约中的任意一条，看看谁会蒙混过关。 -/
namespace Contracts

abbrev Picker := UInt8 → UInt8 → UInt8
def aboveLeft  (f : Picker) := ∀ a b, a ≤ f a b
def aboveRight (f : Picker) := ∀ a b, b ≤ f a b
def picksInput (f : Picker) := ∀ a b, f a b = a ∨ f a b = b
def correct (f : Picker) := aboveLeft f ∧ aboveRight f ∧ picksInput f

-- 1. 恒返回 255 的实现能通过两个上界检查。
def ceiling : Picker := fun _ _ => 255

theorem weak_passes : aboveLeft ceiling ∧ aboveRight ceiling := by
  have bound (x : UInt8) : x ≤ 255 := by
    change x.toNat ≤ 255
    exact Nat.le_of_lt_succ x.val.isLt
  exact ⟨fun a _ => bound a, fun _ b => bound b⟩

theorem missing_source : ¬ picksInput ceiling := by
  intro h
  exact (by decide : ¬ (ceiling 1 2 = 1 ∨ ceiling 1 2 = 2)) (h 1 2)

-- 2. 再分别删去左右上界，各有一个满足其余两条的反例。
def first : Picker := fun a _ => a
def second : Picker := fun _ b => b

theorem missing_left : aboveRight second ∧ picksInput second ∧ ¬ aboveLeft second := by
  refine ⟨fun _ b => UInt8.le_refl b, fun _ _ => Or.inr rfl, ?_⟩
  intro h
  exact (by decide : ¬ (2 ≤ second 2 1)) (h 2 1)

theorem missing_right : aboveLeft first ∧ picksInput first ∧ ¬ aboveRight first := by
  refine ⟨fun a _ => UInt8.le_refl a, fun _ _ => Or.inl rfl, ?_⟩
  intro h
  exact (by decide : ¬ (2 ≤ first 1 2)) (h 1 2)

-- 3. 正确实现存在。相等时选右边。
def larger (a b : UInt8) := if a ≤ b then b else a

theorem larger_ok : correct larger := by
  have point (a b : UInt8) :
      a ≤ larger a b ∧ b ≤ larger a b ∧ (larger a b = a ∨ larger a b = b) := by
    unfold larger
    split
    · exact ⟨by assumption, UInt8.le_refl _, Or.inr rfl⟩
    · rename_i h
      exact ⟨UInt8.le_refl _, (UInt8.le_total a b).resolve_left h, Or.inl rfl⟩
  exact ⟨fun a b => (point a b).1, fun a b => (point a b).2.1, fun a b => (point a b).2.2⟩

-- 4. 左边的结果来自输入，右边的结果压住两个输入，所以左边 ≤ 右边。
theorem compare_outputs {f g : Picker} (hf : picksInput f)
    (h₁ : aboveLeft g) (h₂ : aboveRight g) (a b : UInt8) : f a b ≤ g a b := by
  cases hf a b with
  | inl h =>
    rw [h]
    exact h₁ a b
  | inr h =>
    rw [h]
    exact h₂ a b

theorem unique {f g : Picker} (hf : correct f) (hg : correct g) (a b : UInt8) :
    f a b = g a b := by
  have fg := compare_outputs hf.2.2 hg.1 hg.2.1 a b
  have gf := compare_outputs hg.2.2 hf.1 hf.2.1 a b
  -- Lean 4.12 中 UInt8 的顺序由内部的 Fin 256 给出。
  exact congrArg UInt8.mk (Fin.le_antisymm (x := (f a b).val) (y := (g a b).val) fg gf)

theorem agrees {f : Picker} (hf : correct f) (a b : UInt8) : f a b = larger a b :=
  unique hf larger_ok a b

#print axioms unique
#print axioms agrees

-- 5. 只改下一行。先猜哪一条检查会失败，再运行。
def candidate : Picker := larger
#eval (candidate 1 2, candidate 2 1, candidate 255 2)
#guard 2 ≤ candidate 2 1
#guard 2 ≤ candidate 1 2
#guard candidate 1 2 = 1 ∨ candidate 1 2 = 2

end Contracts
