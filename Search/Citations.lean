import Search.Reach

namespace Search.Citations
open Lean Carry

/-- 只记录给定题库中的直接常量，证明项与题面分开，重复出现只算一次。 -/
def references (catalog : NameSet) (e : Expr) : Array Name :=
  (e.getUsedConstants.filter catalog.contains).qsort fun a b => a.toString < b.toString

def replaceStored (lib : Library) (e : Expr) : Expr :=
  e.replace fun x => do
    let .const n levels := x | none
    let alias ← lib.aliases.find? n
    return mkConst alias levels

private def verify (env : Environment) (t : TheoremVal) (proof : Expr) : CoreM Unit := do
  if proof.hasFVar || proof.hasMVar || proof.hasLooseBVars then throwError "open proof {t.name}"
  let _ ← Pilot.checked env {
    name := `Search.RecordedCheck, levelParams := t.levelParams,
    type := t.type, value := proof}

/-- 保留原证明的其余部分。这里允许原库的依赖，所得结果只用于事后分析。 -/
def inspectProof (lib : Library) (catalog : NameSet) (t : TheoremVal) : CoreM Json := do
  let env ← getEnv
  let value := references catalog t.value
  let signature := references catalog t.type
  let sources := value.filter lib.aliases.contains
  verify env t t.value
  let mut fields := [("name", toJson t.name), ("value", toJson value), ("type", toJson signature),
    ("replaced", toJson sources), ("originalHash", toJson (hash t.value).toNat)]
  unless sources.isEmpty do
    let changed := replaceStored lib t.value
    let expanded := Carry.expand lib changed
    let aliases := sources.map fun n => (lib.aliases.find? n).get!
    let used := changed.getUsedConstants.filter lib.facts.contains
    unless used.size == aliases.size && aliases.all used.contains do
      throwError "replacement set changed {t.name}"
    if expanded.getUsedConstants.any lib.facts.contains ||
        [changed, expanded].any (fun term => term.getUsedConstants.any sources.contains) then
      throwError "unexpanded reference {t.name}"
    verify lib.env t changed
    verify env t expanded
    fields := ("aliasHash", toJson (hash changed).toNat) ::
      ("expandedHash", toJson (hash expanded).toNat) :: fields
  return Json.mkObj fields

def replay (layers : Array (Array Name)) (stage : Nat) : CoreM Unit := do
  let env ← getEnv
  let roots := layers.flatten
  let sc ← scope (← Pilot.loadSelection) roots true
  let names := sc.answers.map fun (root, t) => (root, t.name)
  let catalog := names.foldl (fun (acc : NameSet) p => acc.insert p.2) {}
  let mut edges := #[]
  for root in env.header.moduleNames, data in env.header.moduleData do
    if roots.contains root then
      let parents := (data.imports.map (·.module)).filter roots.contains
      edges := edges.push (root, parents.qsort fun a b => a.toString < b.toString)
  Pilot.emit "catalog" (toJson names)
  Pilot.emit "imports" (toJson edges)
  Reach.withHistory layers stage fun _ _ growing t => do
    let some (.thmInfo original) := env.find? t.name | throwError "missing theorem {t.name}"
    Pilot.emit "citations" (← inspectProof growing catalog original)

end Search.Citations
