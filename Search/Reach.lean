import Search.Carry

namespace Search.Reach
open Lean Meta Carry

/-- 只跟踪检索来的候选。before 是进入候选前已花掉的探测数，筛掉的条目不扣费。 -/
def recorder (items : Array Name) (events : IO.Ref (Array Json)) : Observer :=
  fun c path before target decision => do
    let some n := c.global? | return
    unless items.contains n do return
    let (kind, goals) := match decision with
      | .screened => ("screened", none)
      | .rejected => ("rejected", none)
      | .matched count => ("matched", some count)
    events.modify fun entries => entries.push <| Json.mkObj [
      ("name", toJson n), ("path", toJson path), ("before", toJson before),
      ("holes", toJson target.hasExprMVar), ("kind", toJson kind), ("pending", toJson goals)]

def observe (sc : Scope) (lib : Library) (t : ConstantVal) : CoreM Json := do
  let choices := (retrieve lib.index t.type).map fun n => (lib.aliases.find? n).getD n
  let events ← IO.mkRef #[]
  let out ← Carry.attempt sc lib t false (some (recorder choices events))
  return Json.mkObj [("outcome", out.row), ("events", .arr (← events.get))]

/-- 每个指定根都有独立的 Meta 状态。退回原环境以后才做别名展开及第二次内核检查。 -/
def one (sc : Scope) (lib : Library) (t : ConstantVal) (base : Array Name)
    (alias : Name) (budget := 256) : CoreM Json := do
  let some fact := lib.facts.find? alias | throwError "unknown carried alias {alias}"
  let step ← withEnv lib.env <| MetaM.run' (forceFirst t.type sc.fixed base alias budget)
  let r := step.result
  let fields := [("parent", toJson fact.source.name), ("passesHead", toJson step.passesHead),
    ("pending", toJson step.pending), ("probes", toJson r.stats.probes), ("wave", toJson r.wave)]
  let some hit := r.hit | do
    let status := if step.pending.isNone then "rejected"
      else if r.stats.probes == budget then "budget" else "exhausted"
    return Json.mkObj (("status", toJson status) :: fields)
  let (checked, used) ← Carry.check lib sc.seen t hit.proof #[alias]
  unless hit.trace[0]? == some alias.toString && used == #[fact.source.name] do
    throwError "designated fact absent from proof"
  return Json.mkObj <| [("status", toJson "solved"), ("trace", toJson hit.trace),
    ("proofHash", toJson (hash hit.proof).toNat),
    ("expandedHash", toJson (hash checked.expanded).toNat)] ++ fields

private def readNames (key : String) : IO (Array String) := do
  let some text ← IO.getEnv key | throw <| IO.userError s!"missing {key}"
  IO.ofExcept (Json.parse text >>= fromJson?)

/-- 用原轮次中确实入库的题名重建历史，诊断路径始终只读这份历史。 -/
def withHistory (layers : Array (Array Name)) (round : Nat)
    (run : Scope → Library → Library → ConstantVal → CoreM Unit) : CoreM Unit := do
  unless 2 ≤ round && round ≤ layers.size do throwError "invalid replay round"
  let admit ← readNames "PROOFGARDEN_HISTORY"
  let selected ← readNames "PROOFGARDEN_NAMES"
  let s ← Pilot.loadSelection
  let base ← initial (← scope s #[])
  let mut growing := base
  let mut actual := #[]
  for roots in layers, i in [:layers.size] do
    let sc ← scope s roots true
    if i+1 == round then
      unless actual == admit do throwError "promotion order or membership changed"
      for (_, t) in sc.answers do
        unless selected.contains t.name.toString do continue
        run sc base growing t
      return
    let mut ready := #[]
    for (_, t) in sc.answers do
      unless admit.contains t.name.toString do continue
      let old ← Carry.attempt sc growing t
      let some fact := old.fact | throwError "cannot rebuild {t.name}"
      ready := ready.push fact
      actual := actual.push t.name.toString
      Pilot.emit "admitted" <| Json.mkObj [("name", toJson t.name), ("outcome", old.row)]
    growing ← promote growing ready

def replay (layers : Array (Array Name)) (round : Nat) (force : Bool) : CoreM Unit :=
  withHistory layers round fun sc base growing t => do
    if force then
      let ordinary := retrieve sc.index t.type
      let mut pairs := #[]
      for j in [:growing.nextId] do
        pairs := pairs.push (← one sc growing t ordinary (Name.num `Search.Carried j))
      Pilot.emit "roots" <| Json.mkObj [
        ("name", toJson t.name), ("base", toJson ordinary), ("pairs", .arr pairs)]
    else
      let a ← observe sc base t
      let b ← observe sc growing t
      Pilot.emit "observed" <| Json.mkObj [
        ("name", toJson t.name), ("base", a), ("growing", b)]

end Search.Reach
