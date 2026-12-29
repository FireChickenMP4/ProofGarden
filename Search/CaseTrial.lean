import Search.Cases

namespace Search.Cases
open Lean Meta Carry

def share (spent size i : Nat) : Nat :=
  let remaining := 256 - spent - 1
  remaining / size + (if i < remaining % size then 1 else 0)

private def sortedKeys (ty : Expr) : Array Name :=
  (keys ty).qsort fun a b => a.toString < b.toString

private def counters (res : Result) (budget : Nat) : List (String × Json) :=
  let status := if res.hit.isSome then "solved"
    else if res.stats.probes == budget then "budget" else "exhausted"
  [("status", toJson status), ("probes", toJson res.stats.probes), ("wave", toJson res.wave)]

private def proofFields (proof expanded : Expr) (used : Array Name) : List (String × Json) :=
  [("proofHash", toJson (hash proof).toNat), ("expandedHash", toJson (hash expanded).toNat),
   ("used", toJson used)]

private def describe (child : Child) : MetaM Json :=
  forallTelescope child.type fun xs _ => do
    let m ← menu xs #[] #[] #[] false true
    return Json.mkObj [("ctor", toJson child.ctor), ("keys", toJson (sortedKeys child.type)),
      ("typeHash", toJson (hash child.type).toNat), ("direct", toJson (m.direct.map (·.label))),
      ("functions", toJson (m.steps.map (·.label)))]

/-- 独立检查每支的可用常量和展开形式。即使兄弟目标未解，也留下这份局部证据。 -/
private def searchChild (sc : Scope) (lib : Library) (t : ConstantVal) (child : Child)
    (names : Array Name) (budget : Nat) : CoreM (Json × Result × Array Name) := do
  let choices := names.map fun n => (lib.aliases.find? n).getD n
  let res ← withEnv lib.env <| MetaM.run' (solveCase child.type sc.fixed choices budget)
  let fields := ("retrieved", toJson names) :: ("budget", toJson budget) :: counters res budget
  let some hit := res.hit | return (Json.mkObj fields, res, choices)
  let (fact, used) ← Carry.check lib sc.seen {t with type := child.type} hit.proof choices
  let row := Json.mkObj <| fields ++ ("trace", toJson hit.trace) :: proofFields hit.proof fact.expanded used
  return (row, res, choices)

def runArm (sc : Scope) (lib : Library) (t : ConstantVal) (plan : Plan) (spent : Nat)
    (parent : Option (Array Name) := none) : CoreM Json := do
  let lib ← plan.extend lib t.name
  let mut parts := #[]
  let mut cost := spent + 1
  let mut proofs := #[]
  let mut depth := 1
  let mut choices := #[]
  for child in plan.children, i in [:plan.children.size] do
    let names := match parent with
      | some names => names
      | none => retrieve lib.index child.type
    let (part, res, selected) ← searchChild sc lib t child names (share spent plan.children.size i)
    parts := parts.push part
    cost := cost + res.stats.probes
    if let some hit := res.hit then
      proofs := proofs.push hit.proof
      depth := depth + res.wave
      choices := choices ++ selected
  if cost > 256 then throwError "case budget exceeded"
  let fields := [("parts", Json.arr parts), ("probes", toJson cost)]
  if proofs.size != plan.children.size then
    return Json.mkObj <| ("status", toJson "incomplete") :: fields
  let proof := mkAppN plan.combine proofs
  let (fact, used) ← Carry.check lib sc.seen t proof choices
  let status := if depth > 3 then "depth" else "solved"
  return Json.mkObj <| [("status", toJson status), ("depth", toJson depth)] ++
    fields ++ proofFields proof fact.expanded used

/-- 三组拆题策略共享同一段基线搜索。普通搜索的后续结果只供事后核对。 -/
def intervention (sc : Scope) (base growing : Library) (t : ConstantVal) (lastChoice := false) :
    CoreM (List (String × Json)) := do
  let some plan ← MetaM.run' (prepare t.type lastChoice) | return [("pivots", Json.arr #[])]
  plan.verify t
  let parent := retrieve base.index t.type
  let early ← withEnv base.env <| MetaM.run' (solve t.type sc.fixed parent #[] false 64 .default true)
  let mut before := counters early 64
  if let some hit := early.hit then
    let (fact, used) ← Carry.check base sc.seen t hit.proof parent
    before := before ++ ("trace", toJson hit.trace) :: proofFields hit.proof fact.expanded used
  let common := [("pivots", toJson plan.pivots), ("prefix", Json.mkObj before)]
  if early.hit.isSome then return common
  let children ← MetaM.run' (plan.children.mapM describe)
  let cost := early.stats.probes
  let a ← runArm sc base t plan cost (some parent)
  let b ← runArm sc base t plan cost
  let c ← runArm sc growing t plan cost
  return common ++ [("children", Json.arr children), ("parent", a), ("local", b), ("reuse", c)]

def evaluate (sc : Scope) (base growing : Library) (t : ConstantVal) : CoreM Json := do
  let details ← intervention sc base growing t
  let a ← Carry.attempt sc base t
  let b ← Carry.attempt sc growing t
  return Json.mkObj <| [("name", toJson t.name), ("keys", toJson (sortedKeys t.type)),
    ("base", a.row), ("growing", b.row)] ++ details

def replay (layers : Array (Array Name)) (stage : Nat) (lastChoice := false) : CoreM Unit :=
  Reach.withHistory layers stage fun sc base growing t => do
    if lastChoice then
      -- 以题面单独筛选有两个以上候选的题，保留其余题名核对全批覆盖范围。
      let details ← if (candidates t.type).size > 1 then intervention sc base growing t true else pure []
      Pilot.emit "cases" (Json.mkObj (("name", toJson t.name) :: details))
    else
      Pilot.emit "cases" (← evaluate sc base growing t)

end Search.Cases
