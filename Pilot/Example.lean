import Pilot.Bench

/- 从发行版中取出一个证明，逐步查看学到的第一条引理。 -/
open Lean Meta Pilot
run_meta do
  let env ← getEnv
  let frozen ← loadSelection
  let rule ← synthesize frozen.support[0]! `finish
  let (extended, axioms) ← auditRule env rule
  let .thmInfo t ← getConstInfo ``Fin.lt_irrefl | throwError "expected theorem"
  let after := pack #[rule] t.value
  unless auditBody #[rule] t.value after && Expr.equal (unpack #[rule] after) t.value do
    throwError "fold did not reproduce the original"
  let _ ← replay extended t after
  withEnv extended do
    let beforeSize := (count extended t.value).size
    let afterSize := (count extended after).size
    unless afterSize.calls < beforeSize.calls do throwError "no compression"
    IO.println s!"学到的引理 finish   {← ppExpr rule.decl.type}"
    IO.println s!"引理证明   {← ppExpr rule.decl.value}"
    IO.println s!"引理公理   {axioms}"
    IO.println s!"目标 {t.name}   {← ppExpr t.type}"
    IO.println s!"折叠前   {← ppExpr t.value}"
    IO.println s!"折叠后   {← ppExpr after}"
    IO.println s!"定理引用   {beforeSize.calls} -> {afterSize.calls}"
    IO.println s!"语法树节点   {beforeSize.tree} -> {afterSize.tree}"
    IO.println s!"去重节点   {beforeSize.dag} -> {afterSize.dag}"
    IO.println "[完成] 还原原证明项，内核按原类型复核通过"
