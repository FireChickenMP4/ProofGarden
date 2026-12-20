import Reuse.Chain
import Reuse.Repeat
open Garden

namespace Garden

theorem packed_ssxxx {S : Type} {P : S → Prop}
    {f2 f3 f4 : S → S} (h2 : Preserves P f2) (h3 : Preserves P f3) (h4 : Preserves P f4) :
    Preserves P (follow (follow f2 f3) f4) :=
  (chain (chain h2 h3) h4)

theorem packed_sxsxsxx {S : Type} {P : S → Prop}
    {f1 f3 f5 f6 : S → S} (h1 : Preserves P f1) (h3 : Preserves P f3) (h5 : Preserves P f5) (h6 : Preserves P f6) :
    Preserves P (follow f1 (follow f3 (follow f5 f6))) :=
  (chain h1 (chain h3 (chain h5 h6)))

end Garden
