import Search.Citations

namespace Search.Repair
open Lean Meta Carry

/-- 只给出当前应用的类型。外层参数已在上下文中，搜索菜单只从孔内的量词引入假设。 -/
private def fill (sc : Scope) (lib : Library) (parent : Option (Array Name))
    (source : Name) (e : Expr) : MetaM (Json × Option Hit) := do
  let goal ← inferType e
  if goal.hasMVar || goal.hasLooseBVars then throwError "open gap type"
  let retrieved := parent.getD (retrieve lib.index goal)
  let choices := retrieved.map fun n => (lib.aliases.find? n).getD n
  if choices.contains source || sc.fixed.contains source || leaves.contains source then
    throwError "original source on menu {source}"
  let saved ← saveState
  let runAt (cap : Nat) : MetaM Result := do
    try
      solve goal sc.fixed choices #[] false cap .default true
    finally
      saved.restore
  let result ← runAt 256
  let ks := (keys goal).qsort fun a b => a.toString < b.toString
  let shape := goal.abstract (← getLCtx).getFVars
  let fields := [("args", toJson e.getAppNumArgs), ("goalHash", toJson (hash shape).toNat),
    ("keys", toJson ks), ("retrieved", toJson retrieved),
    ("probes", toJson result.stats.probes), ("wave", toJson result.wave)]
  let some hit := result.hit | do
    let status := if result.stats.probes == 256 then "budget" else "exhausted"
    return (Json.mkObj (("status", toJson status) :: fields), none)
  -- 事后预算图的临界值直接交给求解器复验，单独计量，保留原始 256 次记录。
  let cost := result.stats.probes
  let atCost ← runAt cost
  unless cost > 0 && atCost.stats.probes == cost &&
      atCost.hit.any (fun h => h.trace == hit.trace && Expr.equal h.proof hit.proof) do
    throwError "gap did not reproduce at its first success"
  if cost > 1 then
    if (← runAt (cost-1)).hit.isSome then throwError "earlier gap success"
  let mut used := #[]
  for n in hit.proof.getUsedConstants do
    if let some f := lib.facts.find? n then
      unless choices.contains n do throwError "unretrieved alias {n}"
      used := used.push f.source.name
  for term in [hit.proof, expand lib hit.proof] do
    if term.hasMVar || term.hasLooseBVars || term.getUsedConstants.contains source then
      throwError "unfilled or self-referential gap {source}"
  return (Json.mkObj <| [("status", toJson "solved"), ("trace", toJson hit.trace),
    ("used", toJson used)] ++ fields, some hit)

/-- 一次只处理一个来源。最大应用整体挖空，相同的开放表达式沿用 transform 的缓存。 -/
def attempt (sc : Scope) (lib : Library) (t : TheoremVal) (source : Name)
    (parent : Option (Array Name) := none) : CoreM Json := do
  let records ← IO.mkRef #[]
  let complete ← IO.mkRef true
  let changed ← withEnv lib.env <| MetaM.run' do
    Meta.transform t.value (pre := fun e => do
      unless e.getAppFn.constName? == some source do return .continue
      let (row, hit) ← fill sc lib parent source e
      records.modify (·.push row)
      if let some h := hit then return .done h.proof
      complete.set false
      return .done e)
  let sites ← records.get
  let ok ← complete.get
  if sites.isEmpty then throwError "missing source {t.name}/{source}"
  let expanded := expand lib changed
  if expanded.getUsedConstants.any lib.facts.contains then throwError "unexpanded alias {t.name}"
  for proof in [changed, expanded] do
    if proof.getUsedConstants.contains source == ok then
      throwError "completion disagrees with direct occurrences {t.name}/{source}"
  Citations.verify lib.env t changed
  Citations.verify (← getEnv) t expanded
  return Json.mkObj [("sites", .arr sites), ("complete", toJson ok),
    ("proofHash", toJson (hash changed).toNat), ("expandedHash", toJson (hash expanded).toNat)]

def replay (layers : Array (Array Name)) (stage : Nat) : CoreM Unit := do
  let env ← getEnv
  let sc ← scope (← Pilot.loadSelection) (layers.extract 0 (stage-1)).flatten true
  let prior := sc.answers.foldl (fun (s : NameSet) p => s.insert p.2.name) {}
  Reach.withHistory layers stage fun here base growing t => do
    let some (.thmInfo original) := env.find? t.name | throwError "missing theorem {t.name}"
    Citations.verify env original original.value
    let parent := retrieve base.index t.type
    for source in Citations.references prior original.value do
      let originalList ← attempt here base original source (some parent)
      let localList ← attempt here base original source
      let growingList ← attempt here growing original source
      Pilot.emit "repairs" <| Json.mkObj [
        ("name", toJson t.name), ("source", toJson source),
        ("originalHash", toJson (hash original.value).toNat),
        ("parent", originalList), ("local", localList), ("growing", growingList)]

end Search.Repair
