import Reuse.Chain
import Reuse.Repeat
import Reuse.Facts

/- 历史样例与反例单独放在这里。搜索阶段只导入允许使用的模块。 -/
namespace Garden

theorem restockTwice (a b : Nat) :
    Preserves positive (follow (refill a) (refill b)) := by
  intro n hn
  exact refill_ok b (refill a n) (refill_ok a n hn)

theorem restockLoop (k count : Nat) :
    Preserves positive (times count (refill k)) := by
  intro n hn
  induction count with
  | zero => exact hn
  | succ i ih => exact refill_ok k (times i (refill k) n) ih

-- 对照两条历史证明，看哪些参数可以从接口里拿掉。
example (a b : Nat) : Preserves positive (follow (refill a) (refill b)) :=
  chain (refill_ok a) (refill_ok b)

example (k count : Nat) : Preserves positive (times count (refill k)) :=
  repeat_ok count (refill_ok k)

-- 从 1 扣去 1 得到 0。这里证明的是原命题的否定。
theorem debit_refuted : ¬ Preserves positive (debit 1) := by
  intro h
  exact (Nat.lt_irrefl 0) (h 1 (Nat.zero_lt_succ 0))

theorem debit_guarded (k n : Nat) (h : k < n) : positive (debit k n) :=
  Nat.sub_pos_of_lt h

-- 两个上界条件允许恒等于 255 的实现。添加来源条件后，输入 (1,2) 足以区分。
def weakMax (f : UInt8 → UInt8 → UInt8) : Prop :=
  ∀ a b, a ≤ f a b ∧ b ≤ f a b

def picksInput (f : UInt8 → UInt8 → UInt8) : Prop :=
  ∀ a b, f a b = a ∨ f a b = b

theorem ceiling_passes : weakMax (fun _ _ => 255) := by
  have bound (a : UInt8) : a ≤ 255 := by
    change a.toNat ≤ 255
    have h : a.toNat < 256 := a.val.isLt
    exact Nat.le_of_lt_succ h
  exact fun a b => ⟨bound a, bound b⟩

theorem ceiling_rejected : ¬ picksInput (fun _ _ => 255) := by
  intro h
  have bad := h 1 2
  exact (by decide : ¬ ((255 : UInt8) = 1 ∨ (255 : UInt8) = 2)) bad

end Garden
