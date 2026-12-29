import Search.Cases

namespace Search.Cases
open Lean Meta

/-- 沿用 Reach.one 的单次指定应用。合一会给隐式参数填入定义展开得到的项，
    所以在普通的双重校验前，单列超出许可范围的候选。 -/
def directPair (sc : Scope) (lib : Carry.Library) (t : ConstantVal)
    (allowed : NameSet) (alias : Name) : CoreM Json := do
  let some fact := lib.facts.find? alias | throwError "unknown carried alias {alias}"
  let step ← withEnv lib.env <| MetaM.run' (forceFirst t.type sc.fixed #[] alias 1)
  let r := step.result
  let fields := [("parent", toJson fact.source.name), ("passesHead", toJson step.passesHead),
    ("pending", toJson step.pending), ("probes", toJson r.stats.probes), ("wave", toJson r.wave)]
  let some hit := r.hit | do
    let status := if step.pending.isNone then "rejected" else "budget"
    return Json.mkObj (("status", toJson status) :: fields)
  let names := hit.proof.getUsedConstants
  unless step.pending == some 0 && hit.trace == #[alias.toString] && names.contains alias do
    throwError "unexpected direct proof {alias}"
  let extra := (names.filter fun n => n != alias && !allowed.contains n).qsort fun a b =>
    a.toString < b.toString
  if !extra.isEmpty then
    -- 记录越界的常量名，仍然拒绝原题依赖、未知常量和禁用公理。
    let _ ← closure (← getEnv) extra t.name sc.seen
    return Json.mkObj <| [("status", toJson "outside"), ("outside", toJson extra)] ++ fields
  let (checked, used) ← Carry.check lib sc.seen t hit.proof #[alias]
  unless used == #[fact.source.name] do throwError "designated fact absent from proof"
  return Json.mkObj <| [("status", toJson "solved"), ("trace", toJson hit.trace),
    ("proofHash", toJson (hash hit.proof).toNat),
    ("expandedHash", toJson (hash checked.expanded).toNat)] ++ fields

/-- 仅检验一条旧证明能否独立填完整个分支。每一对都重新开局，独立花一次。 -/
def directFits (layers : Array (Array Name)) (stage : Nat) : CoreM Unit :=
  Reach.withHistory layers stage fun sc _ growing t => do
    let some plan ← MetaM.run' (prepare t.type) | throwError "missing split {t.name}"
    plan.verify t
    let lib ← plan.extend growing t.name
    let mut children := #[]
    for child in plan.children do
      let allowed ← closure (← getEnv) child.type.getUsedConstants t.name lib.allowed
      let mut pairs := #[]
      for j in [:lib.nextId] do
        let pair ← directPair sc lib {t with type := child.type} allowed (Name.num `Search.Carried j)
        pairs := pairs.push pair
      children := children.push <| Json.mkObj [("ctor", toJson child.ctor),
        ("typeHash", toJson (hash child.type).toNat), ("pairs", .arr pairs)]
    Pilot.emit "fits" <| Json.mkObj [("name", toJson t.name), ("children", .arr children)]

end Search.Cases
