import Reuse.Chain

/- 若建库本身也允许调用已建好的模板，三条的合计可以从 7 降到 6。
   显式命名调用只统计组合步骤，参数直接取自局部证明。 -/
namespace Garden.Shared
variable {S : Type} {P : S → Prop} {a b c d : S → S}

theorem right (ha : Preserves P a) (hb : Preserves P b) (hc : Preserves P c) :
    Preserves P (follow a (follow b c)) :=
  chain ha (chain hb hc)

theorem left (ha : Preserves P a) (hb : Preserves P b) (hc : Preserves P c) :
    Preserves P (follow (follow a b) c) :=
  chain (chain ha hb) hc

theorem both (ha : Preserves P a) (hb : Preserves P b) (hc : Preserves P c) (hd : Preserves P d) :
    Preserves P (follow (follow a b) (follow c d)) :=
  right (chain ha hb) hc hd

#print axioms both
end Garden.Shared
