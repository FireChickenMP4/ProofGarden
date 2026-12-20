import Reuse.Core

namespace Garden

/-- 循环次数任意，归纳时只需要单步保持性。 -/
theorem repeat_ok {S : Type} {P : S → Prop} {f : S → S}
    (n : Nat) (hf : Preserves P f) :
    Preserves P (times n f) := by
  intro s hs
  induction n with
  | zero => exact hs
  | succ k ih => exact hf (times k f s) ih

end Garden
