import Reuse.Chain
import Reuse.Repeat
open Garden

namespace Garden

theorem packed_rrx {S : Type} {P : S → Prop} (n0 : Nat) (n1 : Nat)
    {f2 : S → S} (h2 : Preserves P f2) :
    Preserves P (times n0 (times n1 f2)) :=
  (repeat_ok n0 (repeat_ok n1 h2))

theorem packed_rsxx {S : Type} {P : S → Prop} (n0 : Nat)
    {f2 f3 : S → S} (h2 : Preserves P f2) (h3 : Preserves P f3) :
    Preserves P (times n0 (follow f2 f3)) :=
  (repeat_ok n0 (chain h2 h3))

theorem packed_sxrx {S : Type} {P : S → Prop} (n2 : Nat)
    {f1 f3 : S → S} (h1 : Preserves P f1) (h3 : Preserves P f3) :
    Preserves P (follow f1 (times n2 f3)) :=
  (chain h1 (repeat_ok n2 h3))

theorem packed_sxsxx {S : Type} {P : S → Prop}
    {f1 f3 f4 : S → S} (h1 : Preserves P f1) (h3 : Preserves P f3) (h4 : Preserves P f4) :
    Preserves P (follow f1 (follow f3 f4)) :=
  (chain h1 (chain h3 h4))

theorem packed_srxx {S : Type} {P : S → Prop} (n1 : Nat)
    {f2 f3 : S → S} (h2 : Preserves P f2) (h3 : Preserves P f3) :
    Preserves P (follow (times n1 f2) f3) :=
  (chain (repeat_ok n1 h2) h3)

theorem packed_ssxxx {S : Type} {P : S → Prop}
    {f2 f3 f4 : S → S} (h2 : Preserves P f2) (h3 : Preserves P f3) (h4 : Preserves P f4) :
    Preserves P (follow (follow f2 f3) f4) :=
  (chain (chain h2 h3) h4)

theorem packed_rrrx {S : Type} {P : S → Prop} (n0 : Nat) (n1 : Nat) (n2 : Nat)
    {f3 : S → S} (h3 : Preserves P f3) :
    Preserves P (times n0 (times n1 (times n2 f3))) :=
  (repeat_ok n0 (repeat_ok n1 (repeat_ok n2 h3)))

theorem packed_rrsxx {S : Type} {P : S → Prop} (n0 : Nat) (n1 : Nat)
    {f3 f4 : S → S} (h3 : Preserves P f3) (h4 : Preserves P f4) :
    Preserves P (times n0 (times n1 (follow f3 f4))) :=
  (repeat_ok n0 (repeat_ok n1 (chain h3 h4)))

theorem packed_rsxrx {S : Type} {P : S → Prop} (n0 : Nat) (n3 : Nat)
    {f2 f4 : S → S} (h2 : Preserves P f2) (h4 : Preserves P f4) :
    Preserves P (times n0 (follow f2 (times n3 f4))) :=
  (repeat_ok n0 (chain h2 (repeat_ok n3 h4)))

theorem packed_rsxsxx {S : Type} {P : S → Prop} (n0 : Nat)
    {f2 f4 f5 : S → S} (h2 : Preserves P f2) (h4 : Preserves P f4) (h5 : Preserves P f5) :
    Preserves P (times n0 (follow f2 (follow f4 f5))) :=
  (repeat_ok n0 (chain h2 (chain h4 h5)))

theorem packed_rsrxx {S : Type} {P : S → Prop} (n0 : Nat) (n2 : Nat)
    {f3 f4 : S → S} (h3 : Preserves P f3) (h4 : Preserves P f4) :
    Preserves P (times n0 (follow (times n2 f3) f4)) :=
  (repeat_ok n0 (chain (repeat_ok n2 h3) h4))

theorem packed_rssxxx {S : Type} {P : S → Prop} (n0 : Nat)
    {f3 f4 f5 : S → S} (h3 : Preserves P f3) (h4 : Preserves P f4) (h5 : Preserves P f5) :
    Preserves P (times n0 (follow (follow f3 f4) f5)) :=
  (repeat_ok n0 (chain (chain h3 h4) h5))

theorem packed_sxrrx {S : Type} {P : S → Prop} (n2 : Nat) (n3 : Nat)
    {f1 f4 : S → S} (h1 : Preserves P f1) (h4 : Preserves P f4) :
    Preserves P (follow f1 (times n2 (times n3 f4))) :=
  (chain h1 (repeat_ok n2 (repeat_ok n3 h4)))

theorem packed_sxrsxx {S : Type} {P : S → Prop} (n2 : Nat)
    {f1 f4 f5 : S → S} (h1 : Preserves P f1) (h4 : Preserves P f4) (h5 : Preserves P f5) :
    Preserves P (follow f1 (times n2 (follow f4 f5))) :=
  (chain h1 (repeat_ok n2 (chain h4 h5)))

theorem packed_sxsxrx {S : Type} {P : S → Prop} (n4 : Nat)
    {f1 f3 f5 : S → S} (h1 : Preserves P f1) (h3 : Preserves P f3) (h5 : Preserves P f5) :
    Preserves P (follow f1 (follow f3 (times n4 f5))) :=
  (chain h1 (chain h3 (repeat_ok n4 h5)))

theorem packed_sxsxsxx {S : Type} {P : S → Prop}
    {f1 f3 f5 f6 : S → S} (h1 : Preserves P f1) (h3 : Preserves P f3) (h5 : Preserves P f5) (h6 : Preserves P f6) :
    Preserves P (follow f1 (follow f3 (follow f5 f6))) :=
  (chain h1 (chain h3 (chain h5 h6)))

theorem packed_sxsrxx {S : Type} {P : S → Prop} (n3 : Nat)
    {f1 f4 f5 : S → S} (h1 : Preserves P f1) (h4 : Preserves P f4) (h5 : Preserves P f5) :
    Preserves P (follow f1 (follow (times n3 f4) f5)) :=
  (chain h1 (chain (repeat_ok n3 h4) h5))

theorem packed_sxssxxx {S : Type} {P : S → Prop}
    {f1 f4 f5 f6 : S → S} (h1 : Preserves P f1) (h4 : Preserves P f4) (h5 : Preserves P f5) (h6 : Preserves P f6) :
    Preserves P (follow f1 (follow (follow f4 f5) f6)) :=
  (chain h1 (chain (chain h4 h5) h6))

theorem packed_srxrx {S : Type} {P : S → Prop} (n1 : Nat) (n3 : Nat)
    {f2 f4 : S → S} (h2 : Preserves P f2) (h4 : Preserves P f4) :
    Preserves P (follow (times n1 f2) (times n3 f4)) :=
  (chain (repeat_ok n1 h2) (repeat_ok n3 h4))

theorem packed_srxsxx {S : Type} {P : S → Prop} (n1 : Nat)
    {f2 f4 f5 : S → S} (h2 : Preserves P f2) (h4 : Preserves P f4) (h5 : Preserves P f5) :
    Preserves P (follow (times n1 f2) (follow f4 f5)) :=
  (chain (repeat_ok n1 h2) (chain h4 h5))

theorem packed_ssxxrx {S : Type} {P : S → Prop} (n4 : Nat)
    {f2 f3 f5 : S → S} (h2 : Preserves P f2) (h3 : Preserves P f3) (h5 : Preserves P f5) :
    Preserves P (follow (follow f2 f3) (times n4 f5)) :=
  (chain (chain h2 h3) (repeat_ok n4 h5))

theorem packed_ssxxsxx {S : Type} {P : S → Prop}
    {f2 f3 f5 f6 : S → S} (h2 : Preserves P f2) (h3 : Preserves P f3) (h5 : Preserves P f5) (h6 : Preserves P f6) :
    Preserves P (follow (follow f2 f3) (follow f5 f6)) :=
  (chain (chain h2 h3) (chain h5 h6))

theorem packed_srrxx {S : Type} {P : S → Prop} (n1 : Nat) (n2 : Nat)
    {f3 f4 : S → S} (h3 : Preserves P f3) (h4 : Preserves P f4) :
    Preserves P (follow (times n1 (times n2 f3)) f4) :=
  (chain (repeat_ok n1 (repeat_ok n2 h3)) h4)

theorem packed_srsxxx {S : Type} {P : S → Prop} (n1 : Nat)
    {f3 f4 f5 : S → S} (h3 : Preserves P f3) (h4 : Preserves P f4) (h5 : Preserves P f5) :
    Preserves P (follow (times n1 (follow f3 f4)) f5) :=
  (chain (repeat_ok n1 (chain h3 h4)) h5)

theorem packed_ssxrxx {S : Type} {P : S → Prop} (n3 : Nat)
    {f2 f4 f5 : S → S} (h2 : Preserves P f2) (h4 : Preserves P f4) (h5 : Preserves P f5) :
    Preserves P (follow (follow f2 (times n3 f4)) f5) :=
  (chain (chain h2 (repeat_ok n3 h4)) h5)

theorem packed_ssxsxxx {S : Type} {P : S → Prop}
    {f2 f4 f5 f6 : S → S} (h2 : Preserves P f2) (h4 : Preserves P f4) (h5 : Preserves P f5) (h6 : Preserves P f6) :
    Preserves P (follow (follow f2 (follow f4 f5)) f6) :=
  (chain (chain h2 (chain h4 h5)) h6)

theorem packed_ssrxxx {S : Type} {P : S → Prop} (n2 : Nat)
    {f3 f4 f5 : S → S} (h3 : Preserves P f3) (h4 : Preserves P f4) (h5 : Preserves P f5) :
    Preserves P (follow (follow (times n2 f3) f4) f5) :=
  (chain (chain (repeat_ok n2 h3) h4) h5)

theorem packed_sssxxxx {S : Type} {P : S → Prop}
    {f3 f4 f5 f6 : S → S} (h3 : Preserves P f3) (h4 : Preserves P f4) (h5 : Preserves P f5) (h6 : Preserves P f6) :
    Preserves P (follow (follow (follow f3 f4) f5) f6) :=
  (chain (chain (chain h3 h4) h5) h6)

end Garden
