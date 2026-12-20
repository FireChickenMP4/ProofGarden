import Reuse.Chain
import Reuse.Repeat
open Garden

namespace Garden

theorem packed_rsxx {S : Type} {P : S → Prop} (n0 : Nat)
    {f2 f3 : S → S} (h2 : Preserves P f2) (h3 : Preserves P f3) :
    Preserves P (times n0 (follow f2 f3)) :=
  (repeat_ok n0 (chain h2 h3))

theorem packed_srxrx {S : Type} {P : S → Prop} (n1 : Nat) (n3 : Nat)
    {f2 f4 : S → S} (h2 : Preserves P f2) (h4 : Preserves P f4) :
    Preserves P (follow (times n1 f2) (times n3 f4)) :=
  (chain (repeat_ok n1 h2) (repeat_ok n3 h4))

end Garden
