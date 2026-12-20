import Boundary.Audit

namespace Garden.Select
open Lean Boundary Minimum

structure Decision where
  prefer : Option Name := none
  visits : Nat := 0
  prices : Nat := 0

/- 从当前目标规划，不读取样本序号或历史脚本。相同代价时按目录顺序取首项。 -/
def pick (ps : List Tree) (target : Expr) : CoreM Decision := do
  unless target.isAppOf ``Garden.Preserves do return {}
  let t ← PlanAudit.action target.appArg! false
  if t == Tree.x then return {visits := 1}
  let chart := table ps t
  let some best := chart.price | throwError "缺少基本规则"
  for p in library ps do
    if let some n := chart.part p then
      if n + 1 == best then
        return {prefer := some (PlanAudit.ruleName p), visits := size t + tips t,
                prices := (library ps).length * size t}
  throwError "未找到与规划值一致的模板"

end Garden.Select
