import Lean
import Reuse.Core

/- 搜索只认识操作符和允许使用的定理。每次查询在临时环境中检查，
   生成的证明另存成普通 Lean 文件，便于脱离搜索器复验。 -/
open Lean Meta Elab Tactic

namespace Garden.Search

register_option garden.induct : Nat := {
  defValue := 0
  descr := "自然数归纳的最大层数（0、1 或 2）"
}

register_option garden.measure : Bool := {
  defValue := false
  descr := "记录 Lean 搜索和检查的分配计数与耗时"
}

structure Fact where
  name : Name
  action : Name

def indexFact (name : Name) : MetaM Fact := do
  let .thmInfo info ← getConstInfo name | throwError "expected a theorem: {name}"
  let goal := info.type.getForallBody
  unless goal.isAppOf ``Garden.Preserves do
    throwError "expected Preserves: {name}"
  let some key := goal.appArg!.getAppFn.constName? | throwError "no action in {name}"
  return ⟨name, key⟩

/-- 按目标中出现的操作符召回。外层操作排在前面，同分保留目录顺序。 -/
def retrieve (facts : Array Fact) (target : Expr) : Array Fact := Id.run do
  let keys := target.getUsedConstants
  let hits := facts.filter fun f => keys.contains f.action
  if target.isAppOf ``Garden.Preserves then
    let head := target.appArg!.getAppFn.constName?
    return hits.filter (fun f => some f.action == head) ++
      hits.filter (fun f => some f.action != head)
  return hits

def unfoldAll := "[Garden.positive, Garden.occupied, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.push, Garden.mirror, Garden.swap, Garden.bump, Garden.times]"

def commands (hits : Array Fact) (target : Expr) (variables : Array String)
    (inductionDepth : Nat) : Array String := Id.run do
  let whole := target.isAppOf ``Garden.Preserves
  let mut steps := #["assumption"]
  for hit in hits do
    -- 高阶规则只拆最外层操作。否则 chain 可以把循环分解成恒等操作和原循环。
    let structural := hit.action == ``Garden.follow || hit.action == ``Garden.times
    if !structural || (whole && target.appArg!.getAppFn.isConstOf hit.action) then
      steps := steps.push ("apply " ++ hit.name.toString)
  if whole then
    return steps.push "intro s hs"
  steps := steps ++ #["rfl", "solve | simp_all " ++ unfoldAll,
    "solve | simp_all only [Garden.positive, Garden.balanced, Garden.follow, Garden.refill, Garden.double, Garden.debit, Garden.swap, Garden.bump] <;> omega"]
  if inductionDepth > 0 && target.getUsedConstants.contains ``Garden.times then
    for v in variables do
      steps := steps.push ("solve | induction " ++ v ++ " <;> simp_all " ++ unfoldAll ++ " <;> omega")
    if inductionDepth > 1 then
      for v in variables do
        for w in variables do
          if v != w then
            steps := steps.push ("solve | induction " ++ v ++ " <;> simp_all " ++ unfoldAll ++
              " <;> induction " ++ w ++ " <;> simp_all " ++ unfoldAll ++ " <;> omega")
  return steps

def goalText (g : MVarId) : MetaM String := g.withContext do
  return (← ppExpr (← instantiateMVars (← g.getType))).pretty

def emit (data : Json) : IO Unit :=
  IO.println ("GARDEN " ++ data.compress)

structure Log where
  events : Array Json := #[]
  script : Array String := #[]
  limit : Bool := false
  deriving Inhabited

/-- 外层参数统一引入后开始计费。一次召回或一次候选脚本（含复合 tactic）计一格。
    预算存在回溯状态之外，失败分支也消耗额度。 -/
partial def search (facts : Array Fact) (variables : Array String) (budget : Nat) (log : IO.Ref Log)
    (path : Array String) : TacticM Bool := do
  let goals ← getUnsolvedGoals
  let g :: _ := goals | do
    log.modify fun l => {l with script := path}
    return true
  let target ← instantiateMVars (← g.getType)
  let before ← goalText g
  if (← log.get).events.size >= budget then
    log.modify fun l => {l with limit := true}
    return false
  let hits := retrieve facts target
  log.modify fun l => {l with events := l.events.push <| Json.mkObj [
    ("goal", toJson before), ("found", toJson (hits.map fun h => h.name.toString)),
    ("depth", toJson path.size)]}
  for step in commands hits target variables (garden.induct.get (← getOptions)) do
    if (← log.get).events.size >= budget then
      log.modify fun l => {l with limit := true}
      return false
    let .ok stx := Parser.runParserCategory (← getEnv) `tactic step
      | throwError "cannot parse {step}"
    let saved ← Tactic.saveState
    let failure ← try
      withoutRecover (evalTactic stx)
      pure none
    catch e =>
      if e.isInterrupt || e.isMaxHeartbeat || e.isMaxRecDepth then throw e
      if isAbortTacticException e then pure (some "unfinished goals")
      else pure (some (((← e.toMessageData.toString).splitOn "\n").head!.take 160))
    let after ← if failure.isSome then pure [] else (← getUnsolvedGoals).mapM fun goal => goalText goal
    log.modify fun l => {l with events := l.events.push <| Json.mkObj [
      ("step", toJson step), ("error", toJson failure), ("after", toJson after),
      ("depth", toJson path.size)]}
    -- 用嵌套分支控制递归，避免 do 语法提前执行有副作用的搜索。
    if failure.isNone then
      if ← search facts variables budget log (path.push step) then
        return true
    saved.restore true
    if (← log.get).limit then return false
  return false

def audit (name : Name) : MetaM Json := do
  let .thmInfo info ← getConstInfo name | throwError "expected theorem {name}"
  let axioms ← collectAxioms name
  for ax in axioms do
    unless #[``propext, ``Quot.sound, ``Classical.choice].contains ax do
      throwError "unexpected axiom {ax} in {name}"
  let deps := info.value.getUsedConstants.filter (fun d => d.getRoot == `Garden)
  return Json.mkObj [("axioms", toJson (axioms.map (·.toString))),
    ("dependencies", toJson (deps.map (·.toString))),
    ("type", toJson (← ppExpr info.type).pretty)]

elab "#audit " name:ident : command => Command.liftTermElabM do
  emit <| Json.mkObj [("name", toJson name.getId.toString), ("audit", ← audit name.getId)]

elab "#probe " id:str budget:num "[" names:ident,* "]" ":" t:term : command =>
  Command.liftTermElabM do
    let time0 ← IO.monoNanosNow
    let hb0 ← IO.getNumHeartbeats
    let facts ← names.getElems.mapM fun n => indexFact n.getId
    let type ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    let type ← instantiateMVars type
    unless (← isProp type) && !type.hasMVar && !type.hasSorry do
      throwError "expected a closed proposition"
    let root ← mkFreshExprSyntheticOpaqueMVar type
    let log ← IO.mkRef ({} : Log)
    let (binders, indices) ← forallTelescope type fun xs _ => do
      let mut binders := #[]
      let mut indices := #[]
      for x in xs do
        let n := (← x.fvarId!.getUserName).toString
        binders := binders.push n
        if (← inferType x).isConstOf ``Nat then
          indices := indices.push n
      return (binders, indices)
    let remaining ← Tactic.run root.mvarId! do
      let mut start := #[]
      unless binders.isEmpty do
        let step := "intro " ++ String.intercalate " " binders.toList
        let .ok introStep := Parser.runParserCategory (← getEnv) `tactic step
          | throwError "please use simple, distinct binder names"
        evalTactic introStep
        start := #[step]
      discard <| search facts indices budget.getNat log start
    let hb1 ← IO.getNumHeartbeats
    let time1 ← IO.monoNanosNow
    let result ← log.get
    let mut checked := Json.null
    if remaining.isEmpty then
      let proof ← instantiateMVars root
      if proof.hasMVar || proof.hasSorry then throwError "incomplete proof"
      checked ← withoutModifyingEnv do
        addDecl <| .thmDecl {name := `ProbeResult, type, value := proof, levelParams := []}
        audit `ProbeResult
    if garden.measure.get (← getOptions) then
      let hb2 ← IO.getNumHeartbeats
      let time2 ← IO.monoNanosNow
      let counts := Json.mkObj [("id", toJson id.getString),
        ("searchHB", toJson (hb1 - hb0)), ("auditHB", toJson (hb2 - hb1)),
        ("searchNS", toJson (time1 - time0)), ("auditNS", toJson (time2 - time1))]
      IO.println ("MEASURE " ++ counts.compress)
    emit <| Json.mkObj [("id", toJson id.getString), ("events", toJson result.events),
      ("script", toJson result.script), ("audit", checked), ("limit", toJson result.limit)]

end Garden.Search
