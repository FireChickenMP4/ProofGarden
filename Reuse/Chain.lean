import Reuse.Core

namespace Garden

/-- 两步都能保持同一性质时，把第一步的证据交给第二步即可。 -/
theorem chain {S : Type} {P : S → Prop} {f g : S → S}
    (hf : Preserves P f) (hg : Preserves P g) :
    Preserves P (follow f g) := by
  intro s hs
  exact hg (f s) (hf s hs)

end Garden
