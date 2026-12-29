import Search.Scope

namespace Search
open Lean Meta

structure Candidate where
  label : String
  head : Option Name
  global? : Option Name := none
  variable? : Option Expr := none
  exactLocal : Bool := false
  helper : Bool := false
  deriving Inhabited

private def head? (e : Expr) : Option Name :=
  e.consumeMData.getAppFn.constName?

private def conclusion : Expr → Expr
  | .forallE _ _ body _ => conclusion body
  | other => other

private def named (name : Name) (helper := false) : MetaM Candidate := do
  let type := (← getConstInfo name).type
  return {label := name.toString, head := head? (conclusion type), global? := some name, helper}

structure Menu where
  direct : Array Candidate
  steps : Array Candidate

def menu (xs : Array Expr) (fixed retrieved helpers : Array Name) (last : Bool)
    (tryLocals := false) : MetaM Menu := do
  let mut direct := #[]
  let mut steps := #[]
  for x in xs, i in [:xs.size] do
    let ty ← inferType x
    if ← isProp ty then
      -- 放开原样使用的假设时，应用局部函数仍按其结论筛选。
      let head := if tryLocals then none else head? ty
      let c : Candidate := {label := s!"@{i}", head, variable? := some x, exactLocal := true}
      direct := direct.push c
      if ty.isForall then
        steps := steps.push { c with
          head := head? (conclusion ty), exactLocal := false, label := s!"@{i}*" }
  for name in leaves do direct := direct.push (← named name)
  for name in retrieved ++ fixed do steps := steps.push (← named name)
  let extra ← helpers.mapM (fun n => named n true)
  return ⟨direct, if last then steps ++ extra else extra ++ steps⟩

structure Stats where
  probes : Nat := 0
  helperProbes : Nat := 0
  helperMatches : Nat := 0
  deriving Inhabited, ToJson

structure Hit where
  proof : Expr
  trace : Array String
  deriving Inhabited

structure Result where
  hit : Option Hit
  stats : Stats
  wave : Nat
  deriving Inhabited

inductive Decision where
  | screened
  | rejected
  | matched (pending : Nat)

/-- 观测者只接收当前候选、已走的路径、调用前的探测数和目标快照。 -/
abbrev Observer := Candidate → Array String → Nat → Expr → Decision → BaseIO Unit

/-- 只在当前局部上下文中使用。保留整个证明与兄弟目标，共享的未知量才能一起约束。 -/
structure Checkpoint where
  binders : Array Expr
  choices : Menu
  root : Expr
  queue : List MVarId
  path : Array String
  wave : Nat
  slots : Nat
  before : Nat

private abbrev OnVisit := List MVarId → Array String → Nat → Nat → MetaM Unit

private def matchesHead (c : Candidate) (target : Option Name) : Bool :=
  match c.head, target with
  | some a, some b => a == b
  | _, _ => true

/-- 每个孔都作为普通未知量处理，包括实例参数。只有合一与后续子目标能给它赋值。 -/
private partial def holes (ty : Expr) (args : Array Expr := #[]) : MetaM (Array Expr × Expr) := do
  match ty with
  | .forallE _ dom body _ =>
    let x ← mkFreshExprMVar dom
    holes (body.instantiate1 x) (args.push x)
  | _ => return (args, ty)

private def attempt (goal : MVarId) (target : Expr) (c : Candidate) :
    MetaM (Option (List MVarId)) := do
  let fn ← match c.global? with
    | some name => mkConstWithFreshMVarLevels name
    | none => pure c.variable?.get!
  let ty ← inferType fn
  let (args, result) ← if c.exactLocal then pure (#[], ty) else holes ty
  let matched ← catchInternalId isDefEqStuckExceptionId
    (approxDefEq (isDefEq result target)) (fun _ => pure false)
  unless matched do return none
  if ← goal.isAssigned then throwError "goal assigned while matching"
  goal.assign (mkAppN fn args)
  let mut pending := #[]
  for x in args do
    if ← x.mvarId!.isAssigned then continue
    if ← isProp (← instantiateMVars (← inferType x)) then
      pending := pending.push x.mvarId!
  return some pending.toList

/-- 对一整条证明路径分配步数。回溯恢复 Lean 元变量，探测次数始终累计。 -/
private partial def visit (m : Menu) (meter : IO.Ref Stats) (budget : Nat) (root : Expr)
    (pending : List MVarId) (steps : Nat) (trace : Array String)
    (observer : Option Observer) (onVisit : Option OnVisit := none) : MetaM (Option Hit) := do
  let goal :: rest := pending | do
    let value ← instantiateMVars root
    if value.hasMVar then return none
    return some ⟨value, trace⟩
  if ← goal.isAssigned then return ← visit m meter budget root rest steps trace observer onVisit
  if let some fork := onVisit then
    let before := (← meter.get).probes
    if !trace.isEmpty && steps > 0 && before < budget then
      let saved ← saveState
      fork pending trace steps before
      saved.restore
  let target ← instantiateMVars (← goal.getType)
  let head := head? target
  for (candidates, cost) in [(m.direct, 0), (m.steps, 1)] do
    if steps < cost then break
    for c in candidates do
      if !matchesHead c head then
        if let some log := observer then
          let before := (← meter.get).probes
          if before < budget then log c trace before target .screened
        continue
      if (← meter.get).probes >= budget then return none
      meter.modify fun s => { s with
        probes := s.probes+1,
        helperProbes := s.helperProbes + (if c.helper then 1 else 0) }
      let saved ← saveState
      let outcome ← attempt goal target c
      if let some log := observer then
        let result := match outcome with
          | none => Decision.rejected
          | some more => Decision.matched more.length
        log c trace ((← meter.get).probes - 1) target result
      if let some more := outcome then
        if c.helper then meter.modify fun s => {s with helperMatches := s.helperMatches+1}
        if let some hit ← visit m meter budget root (more ++ rest) (steps-cost) (trace.push c.label)
            observer onVisit then
          return some hit
      saved.restore
  return none

private def solveCore (type : Expr) (fixed retrieved helpers : Array Name) (last : Bool)
    (budget : Nat) (mode : TransparencyMode) (tryLocals : Bool)
    (observer : Option Observer) (fork : Option (Checkpoint → MetaM Unit)) (maxWave : Nat) : MetaM Result :=
    withTransparency mode do
  forallTelescope type fun xs body => do
    let m ← menu xs fixed retrieved helpers last tryLocals
    let meter ← IO.mkRef ({} : Stats)
    let root ← mkFreshExprMVar body
    for wave in [:maxWave+1] do
      let onVisit : Option OnVisit := fork.map fun f pending path slots before =>
        f ⟨xs, m, root, pending, path, wave, slots, before⟩
      if let some hit ← visit m meter budget root [root.mvarId!] wave #[] observer onVisit then
        let proof ← mkLambdaFVars xs hit.proof
        return ⟨some { hit with proof }, ← meter.get, wave⟩
      if (← meter.get).probes >= budget then return ⟨none, ← meter.get, wave⟩
    return ⟨none, ← meter.get, maxWave⟩

/-- Lean 4.12 的合一器也会尝试求解普通实例孔。超过嵌套上限才会阻止首次调用。 -/
private def guarded {α} (run : MetaM α) : MetaM α := do
  let depth := maxSynthPendingDepth.get (← getOptions) + 1
  withReader (fun ctx : Meta.Context => { ctx with synthPendingDepth := depth }) run

def solve (type : Expr) (fixed retrieved helpers : Array Name) (last : Bool)
    (budget := 1024) (mode := TransparencyMode.reducible) (tryLocals := false)
    (observer : Option Observer := none)
    (fork : Option (Checkpoint → MetaM Unit) := none) : MetaM Result :=
  guarded <| solveCore type fixed retrieved helpers last budget mode tryLocals observer fork 3

/-- 最外层的分类已占一个步骤，子证明独立搜索至多再用两个步骤。 -/
def solveCase (type : Expr) (fixed retrieved : Array Name) (budget : Nat) : MetaM Result :=
  guarded <| solveCore type fixed retrieved #[] false budget .default true none none 2

structure FirstStep where
  passesHead : Bool
  pending : Option Nat
  result : Result

/-- 独立尝试当前子目标的一条规则。余下的新旧目标共用同一份预算，只允许直接闭合。 -/
def Checkpoint.probe (p : Checkpoint) (c : Candidate) (budget := 256) : MetaM FirstStep := do
  let goal :: rest := p.queue | throwError "no live goal"
  if p.slots == 0 || budget == 0 then throwError "no branch allowance"
  let saved ← saveState
  try
    let target ← instantiateMVars (← goal.getType)
    let passes := matchesHead c (head? target)
    let meter ← IO.mkRef ({probes := 1} : Stats)
    let some more ← attempt goal target c
      | return ⟨passes, none, ⟨none, ← meter.get, p.wave⟩⟩
    let hit ← visit p.choices meter budget p.root (more ++ rest) 0 (p.path.push c.label) none
    let closed ← hit.mapM fun h => do
      let proof ← mkLambdaFVars p.binders h.proof
      return { h with proof }
    return ⟨passes, some more.length, ⟨closed, ← meter.get, p.wave⟩⟩
  finally
    saved.restore

def Checkpoint.probeStored (p : Checkpoint) (alias : Name) (budget := 256) : MetaM FirstStep := do
  p.probe (← named alias) budget

/-- 只在根部指定一次已入库的事实。余下各轮从同一次根赋值出发，共用原基线菜单。 -/
def forceFirst (type : Expr) (fixed retrieved : Array Name) (fact : Name)
    (budget := 256) : MetaM FirstStep := guarded <| withTransparency .default do
  if budget == 0 then throwError "a forced root costs one probe"
  forallTelescope type fun xs body => do
    let c ← named fact
    let passes := matchesHead c (head? body)
    let root ← mkFreshExprMVar body
    let meter ← IO.mkRef ({probes := 1} : Stats)
    let some goals ← attempt root.mvarId! body c
      | return ⟨passes, none, ⟨none, ← meter.get, 1⟩⟩
    let m ← menu xs fixed retrieved #[] false true
    for slots in [:3] do
      let saved ← saveState
      if let some hit ← visit m meter budget root goals slots #[c.label] none then
        let proof ← mkLambdaFVars xs hit.proof
        return ⟨passes, some goals.length, ⟨some {hit with proof}, ← meter.get, slots+1⟩⟩
      saved.restore
      if (← meter.get).probes >= budget then
        return ⟨passes, some goals.length, ⟨none, ← meter.get, slots+1⟩⟩
    return ⟨passes, some goals.length, ⟨none, ← meter.get, 3⟩⟩

end Search
