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

theorem transfer_parity_pair : Preserves allEven (pop ∘ padZero) := by
  intro s hs
  assumption
