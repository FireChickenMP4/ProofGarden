import Capacity.Obstructions

/- 见证只负责给出一组互斥的需求，核验独立于找到它们时用的搜索顺序。
   目录长度保留公共项，避免对大列表进行核内笛卡尔积展开。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree

def Minimal (d : Nat) (ps : List Tree) :=
  (∀ n, Garden.Eight.Worst ps n (worst d n)) ∧
  (∀ qs, UpTo d qs → ps.length ≤ qs.length)

private theorem certify {lo hi : Nat} {ts : List Tree} (order : lo ≤ hi)
    (tested : Tests (lo+hi+2) ts)
    (sizeEq : ((series 1 hi).map r).length + ((series 1 lo).bind inserts).length = ts.length) :
    Minimal (lo+hi+2) (compact lo hi) := by
  refine ⟨compact_worst order,?_⟩
  intro ps ok
  rw [compact,List.length_append,List.length_append,Nat.add_assoc,sizeEq]
  exact library_floor (by omega) ok ts tested

/- 把每题的候选集合投到位图，再逐个核对它与后续题目没有公共位。
   散列冲突会要求更换参数或见证。互斥性只用到成员一定占位，故无需假设散列单射。 -/
private def digits : Tree → Nat → Nat
  | x, k => 3*k
  | r a, k => digits a (3*k+1)
  | s a b, k => digits b (digits a (3*k+2))

private def index (t : Tree) := digits t 0 % 4987

private def mask : List Tree → Nat
  | [] => 0
  | z::zs => (1 <<< index z) ||| mask zs

private theorem present {z : Tree} {zs : List Tree} (m : z ∈ zs) :
    (mask zs).testBit (index z) = true := by
  induction zs with
  | nil => cases m
  | cons a zs ih =>
    rw [mask,Nat.testBit_or,Nat.testBit_shiftLeft]
    rcases List.mem_cons.mp m with rfl|h
    · simp [Nat.testBit_zero]
    · simp [ih h]

private def union : List Tree → Nat
  | [] => 0
  | t::ts => mask (side t) ||| union ts

private theorem present_union {z t : Tree} {ts : List Tree} (m : t ∈ ts) (e : z ∈ side t) :
    (union ts).testBit (index z) = true := by
  induction ts with
  | nil => cases m
  | cons a ts ih =>
    rw [union,Nat.testBit_or]
    rcases List.mem_cons.mp m with rfl|h
    · simp [present e]
    · simp [ih h]

private def clear : List Tree → Bool
  | [] => true
  | t::ts => (mask (side t) &&& union ts == 0) && clear ts

private theorem disjoint {ts : List Tree} (ok : clear ts = true) : ts.Pairwise Separate := by
  induction ts with
  | nil => exact .nil
  | cons a ts ih =>
    simp only [clear,Bool.and_eq_true,beq_iff_eq] at ok
    refine .cons ?_ (ih ok.2)
    intro b m z here there
    have e := congrArg (fun n : Nat => n.testBit (index z)) ok.1
    simp [Nat.testBit_and,present here,present_union m there,Nat.zero_testBit] at e

private def tests5 := [
  s x (r (s v x)),
  s (s u (r u)) x,
  s (s (r w) x) x,
  s x (s x (r v)),
  s (r (s x w)) x]

private theorem checked5 : Tests 5 tests5 := by
  exact ⟨by unfold Test; decide,disjoint (by decide)⟩

theorem minimal5 : Minimal 5 (compact 1 2) :=
  certify (lo := 1) (hi := 2) (by decide) checked5 (by decide)

#print axioms minimal5

private def tests6 := [
  s (s x (r (s u u))) x,
  s x (s x (r (s x w))),
  s x (s (r (s x v)) x),
  s u (r (s v x)),
  s (r (s w x)) u,
  s (s (r v) u) x,
  s (r (s v u)) x,
  s (s x (s (r w) x)) x,
  s x (r (s (s v x) x)),
  s (s w (r u)) x]

private theorem checked6 : Tests 6 tests6 := by
  exact ⟨by unfold Test; decide,disjoint (by decide)⟩

theorem minimal6 : Minimal 6 (compact 1 3) :=
  certify (lo := 1) (hi := 3) (by decide) checked6 (by decide)

#print axioms minimal6

private def tests7 := [
  s (s (r (s u u)) u) x,
  s (s x (r (s u v))) x,
  s x (s x (r (s v u))),
  s u (r (s u w)),
  s x (s (r (s w u)) x),
  s x (s u (r (s x v))),
  s (s u (r (s w x))) x,
  s x (s (r (s x w)) u),
  s (s (s (r (s v x)) x) x) x,
  s (r (s (s u u) x)) u,
  s (s (r (s x (s u u))) x) x,
  s x (s v (r w)),
  s (s w (r v)) x,
  s (r (s (s x w) u)) x,
  s x (r (s (s w x) u)),
  s (s (r u) w) u]

private theorem checked7 : Tests 7 tests7 := by
  exact ⟨by unfold Test; decide,disjoint (by decide)⟩

theorem minimal7 : Minimal 7 (compact 2 3) :=
  certify (lo := 2) (hi := 3) (by decide) checked7 (by decide)

#print axioms minimal7

private def tests8 := [
  s x (s (r (s u v)) u),
  s (s (r (s u w)) u) x,
  s x (s u (r (s w u))),
  s (s u (r (s v u))) x,
  s (s (r (s w v)) x) x,
  s (s x (r (s w w))) x,
  s x (s x (r (s v w))),
  s x (s x (s x (r (s x (s u u))))),
  s v (r (s (s u u) x)),
  s x (s (r (s (s u u) u)) x),
  s u (r (s u (s u u))),
  s x (s x (s (r (s x (s x v))) x)),
  s u (s (r (s x (s w x))) x),
  s (s (r (s (s x w) x)) x) u,
  s u (s x (r (s (s v x) x))),
  s (s x (r (s (s x v) x))) u,
  s x (s (s x (r (s x (s v x)))) x),
  s (s x (s x (r (s (s w x) x)))) x,
  s (s (s x (r (s x (s x w)))) x) x,
  s x (s (s u (r (s w x))) x),
  s (s u (r (s x v))) u,
  s u (s u (r (s x w))),
  s (r (s (s x v) u)) u,
  s (s (r (s v x)) v) x,
  s x (s (s x (r (s u u))) u),
  s (r (s v (s u u))) x,
  s x (r (s w (s x v))),
  s x (s x (s v (r w))),
  s (s (s (r v) w) x) x,
  s x (s (s (r u) (s u u)) x)]

private theorem checked8 : Tests 8 tests8 := by
  exact ⟨by unfold Test; decide,disjoint (by decide)⟩

theorem minimal8 : Minimal 8 (compact 2 4) :=
  certify (lo := 2) (hi := 4) (by decide) checked8 (by decide)

#print axioms minimal8

end Garden.Capacity
