import Transfer.Model
import Reuse.Chain
import Reuse.Repeat
open Garden
set_option linter.unusedVariables false

theorem transfer_stats_pair : Preserves validStats (miss ∘ hit) := by
  simp only [Garden.comp_eq_follow]
  apply Garden.chain
  apply Garden.hit_ok
  apply Garden.miss_ok

theorem transfer_parity_pair : Preserves allEven (pop ∘ padZero) := by
  simp only [Garden.comp_eq_follow]
  apply Garden.chain
  apply Garden.padZero_ok
  apply Garden.pop_ok
