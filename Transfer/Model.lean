import Reuse.Core

/- 第二轮只增加新领域的单步事实和表示转换，保留原实验的两个通用引理。 -/
namespace Garden

structure Stats where
  hits : Nat
  total : Nat

def validStats (s : Stats) := s.hits ≤ s.total
def hit (s : Stats) : Stats := ⟨s.hits + 1, s.total + 1⟩
def miss (s : Stats) : Stats := ⟨s.hits, s.total + 1⟩

theorem hit_ok : Preserves validStats hit := by
  intro s h
  exact Nat.succ_le_succ h

theorem miss_ok : Preserves validStats miss := by
  intro s h
  exact Nat.le_succ_of_le h

def allEven (xs : List Nat) := ∀ a, a ∈ xs → a % 2 = 0
def padZero (xs : List Nat) := 0 :: xs
def pop (xs : List Nat) := xs.tail

theorem padZero_ok : Preserves allEven padZero := by
  intro xs h a ha
  cases List.mem_cons.mp ha with
  | inl eq => rw [eq]
  | inr hx => exact h a hx

theorem pop_ok : Preserves allEven pop := by
  intro xs h a ha
  cases xs with
  | nil => exact h a ha
  | cons x xs => exact h a (List.mem_cons.mpr (.inr ha))

/-- 逐个消费一串相同的事件，每个事件都执行一次 f。 -/
def batch {S : Type} (n : Nat) (f : S → S) (s : S) : S :=
  (List.replicate n ()).foldl (fun t _ => f t) s

-- 函数组合记法从右向左读，follow 从左向右读。
theorem comp_eq_follow {S : Type} (g f : S → S) :
    g ∘ f = follow f g := rfl

-- foldl 先作用再递归，times 先递归再作用。下面说明同一操作可穿过自己的迭代。
theorem move_step {S : Type} (n : Nat) (f : S → S) (s : S) :
    times n f (f s) = f (times n f s) := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg f ih

theorem batch_eq_times {S : Type} (n : Nat) (f : S → S) :
    batch n f = times n f := by
  funext s
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
    change (List.replicate (k + 1) ()).foldl (fun t _ => f t) s = f (times k f s)
    rw [List.replicate_succ, List.foldl_cons]
    exact (ih (f s)).trans (move_step k f s)

-- 顺序错误也可能保持同一不变量。用具体输入额外检查操作语义。
theorem order_matters : (padZero ∘ pop) [] ≠ follow padZero pop [] := by
  decide

end Garden
