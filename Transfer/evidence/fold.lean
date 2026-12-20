import Transfer.Model
import Reuse.Chain
import Reuse.Repeat
open Garden
set_option linter.unusedVariables false

theorem transfer_stats_pair : Preserves validStats (miss ∘ hit) := by
  intro s hs
  apply Garden.miss_ok
  apply Garden.hit_ok
  assumption

theorem transfer_stats_loop : ∀ n : Nat, Preserves validStats (batch n hit) := by
  intro n
  simp only [Garden.batch_eq_times]
  apply Garden.repeat_ok
  apply Garden.hit_ok

theorem transfer_stats_inside : ∀ n : Nat, Preserves validStats (batch n (miss ∘ hit)) := by
  intro n
  simp only [Garden.batch_eq_times]
  apply Garden.repeat_ok
  intro s hs
  apply Garden.miss_ok
  apply Garden.hit_ok
  assumption

theorem transfer_parity_pair : Preserves allEven (pop ∘ padZero) := by
  intro s hs
  assumption

theorem transfer_parity_loop : ∀ n : Nat, Preserves allEven (batch n padZero) := by
  intro n
  simp only [Garden.batch_eq_times]
  apply Garden.repeat_ok
  apply Garden.padZero_ok

theorem transfer_parity_inside : ∀ n : Nat, Preserves allEven (batch n (pop ∘ padZero)) := by
  intro n
  simp only [Garden.batch_eq_times]
  apply Garden.repeat_ok
  intro s hs
  assumption
