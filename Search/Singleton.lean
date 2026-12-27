import Mathlib.Data.Set.Defs

/- 单独导入集合定义，保留原题名称。第一份照录覆盖组第 523 次尝试的展开项，
   第二份检查定义展开后局部等式本身就能作证。 -/
universe u
variable {α : Type u} {x y : α}

theorem Set.mem_singleton_of_eq (H : x = y) : x ∈ ({y} : Set α) :=
  of_eq_true
    (Eq.trans (Eq.refl (x ∈ ({y} : Set α)))
      (Eq.trans (congrArg (Membership.mem ({y} : Set α)) H)
        (Eq.trans (Eq.refl (y ∈ ({y} : Set α))) (eq_self y))))

theorem Search.singletonDirect (H : x = y) : x ∈ ({y} : Set α) :=
  H

#print axioms Set.mem_singleton_of_eq
#print axioms Search.singletonDirect
