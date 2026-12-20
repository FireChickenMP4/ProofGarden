import Transfer.Model
import Reuse.Chain
import Reuse.Repeat
open Garden

theorem equal_stats_pair : (miss ∘ hit) = (follow hit miss) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]

theorem equal_stats_loop (n : Nat) : (batch n hit) = (times n hit) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]

theorem equal_stats_inside (n : Nat) : (batch n (miss ∘ hit)) = (times n (follow hit miss)) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]

theorem equal_stats_two (n m : Nat) : ((batch m miss) ∘ (batch n hit)) = (follow (times n hit) (times m miss)) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]

theorem equal_stats_nested (n m : Nat) : (batch n (miss ∘ (batch m hit))) = (times n (follow (times m hit) miss)) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]

theorem equal_stats_twoPairs (n m : Nat) : ((batch n (miss ∘ hit)) ∘ (batch m (hit ∘ miss))) = (follow (times m (follow miss hit)) (times n (follow hit miss))) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]

theorem equal_parity_pair : (pop ∘ padZero) = (follow padZero pop) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]

theorem equal_parity_loop (n : Nat) : (batch n padZero) = (times n padZero) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]

theorem equal_parity_inside (n : Nat) : (batch n (pop ∘ padZero)) = (times n (follow padZero pop)) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]

theorem equal_parity_two (n m : Nat) : ((batch m pop) ∘ (batch n padZero)) = (follow (times n padZero) (times m pop)) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]

theorem equal_parity_nested (n m : Nat) : (batch n (pop ∘ (batch m padZero))) = (times n (follow (times m padZero) pop)) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]

theorem equal_parity_twoPairs (n m : Nat) : ((batch n (pop ∘ padZero)) ∘ (batch m (padZero ∘ pop))) = (follow (times m (follow pop padZero)) (times n (follow padZero pop))) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
