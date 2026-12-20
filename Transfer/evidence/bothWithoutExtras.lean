import Transfer.Model
open Garden
set_option linter.unusedVariables false

theorem transfer_stats_pair : Preserves validStats (miss ∘ hit) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  intro s hs
  apply Garden.miss_ok
  apply Garden.hit_ok
  assumption

theorem transfer_parity_pair : Preserves allEven (pop ∘ padZero) := by
  simp only [Garden.comp_eq_follow, Garden.batch_eq_times]
  intro s hs
  assumption
