import Mathlib.Data.Opposite
import Mathlib.Data.Seq.Computation

namespace Search.RootExamples

universe u
variable (α : Type u)

/- 两个候选来自不同模块。将类型本身与自反性的类型比较，避免只比较两个证明项。 -/
theorem oppositeType :
    (∀ x : α, Opposite.unop (Opposite.op x) = x) = (∀ x : α, x = x) :=
  rfl

theorem pureType :
    (∀ x : α, Computation.get (Computation.pure x) = x) = (∀ x : α, x = x) :=
  rfl

/- 只用自反性重建第一个候选。把它用作等式传递的左半，右半仍须证明原目标。 -/
theorem rebuild (x : α) : Opposite.unop (Opposite.op x) = x :=
  Eq.refl x

theorem remaining (x y : α) (h : x = y) : x = y :=
  Eq.trans (rebuild α x) h

#print axioms oppositeType
#print axioms pureType
#print axioms remaining

end Search.RootExamples
