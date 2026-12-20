import Transfer.Model
import Reuse.Chain
import Reuse.Repeat
open Garden
set_option linter.unusedVariables false

theorem transfer_stats_pair : Preserves validStats (miss ∘ hit) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  apply Garden.chain
  apply Garden.hit_ok
  apply Garden.miss_ok

theorem transfer_stats_loop : ∀ n : Nat, Preserves validStats (batch n hit) := by
  intro n
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  apply Garden.repeat_ok
  apply Garden.hit_ok

theorem transfer_stats_inside : ∀ n : Nat, Preserves validStats (batch n (miss ∘ hit)) := by
  intro n
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.hit_ok
  apply Garden.miss_ok

theorem transfer_stats_two : ∀ n m : Nat, Preserves validStats ((batch m miss) ∘ (batch n hit)) := by
  intro n m
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.hit_ok
  apply Garden.repeat_ok
  apply Garden.miss_ok

theorem transfer_stats_nested : ∀ n m : Nat, Preserves validStats (batch n (miss ∘ (batch m hit))) := by
  intro n m
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.hit_ok
  apply Garden.miss_ok

theorem transfer_stats_twoPairs : ∀ n m : Nat, Preserves validStats ((batch n (miss ∘ hit)) ∘ (batch m (hit ∘ miss))) := by
  intro n m
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.miss_ok
  apply Garden.hit_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.hit_ok
  apply Garden.miss_ok

theorem transfer_parity_pair : Preserves allEven (pop ∘ padZero) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  apply Garden.chain
  apply Garden.padZero_ok
  apply Garden.pop_ok

theorem transfer_parity_loop : ∀ n : Nat, Preserves allEven (batch n padZero) := by
  intro n
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  apply Garden.repeat_ok
  apply Garden.padZero_ok

theorem transfer_parity_inside : ∀ n : Nat, Preserves allEven (batch n (pop ∘ padZero)) := by
  intro n
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.padZero_ok
  apply Garden.pop_ok

theorem transfer_parity_two : ∀ n m : Nat, Preserves allEven ((batch m pop) ∘ (batch n padZero)) := by
  intro n m
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.padZero_ok
  apply Garden.repeat_ok
  apply Garden.pop_ok

theorem transfer_parity_nested : ∀ n m : Nat, Preserves allEven (batch n (pop ∘ (batch m padZero))) := by
  intro n m
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.padZero_ok
  apply Garden.pop_ok

theorem transfer_parity_twoPairs : ∀ n m : Nat, Preserves allEven ((batch n (pop ∘ padZero)) ∘ (batch m (padZero ∘ pop))) := by
  intro n m
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pop_ok
  apply Garden.padZero_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.padZero_ok
  apply Garden.pop_ok
