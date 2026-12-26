import Pilot.Learn

namespace Pilot
open Lean Meta

structure Model where
  label : String
  env : Environment
  rules : Array Rule

def loadSelection : IO Selection := do
  let data ← IO.FS.readFile "Pilot/selection.json"
  IO.ofExcept (Json.parse data >>= fromJson?)

def prepare (label : String) (pairs : Array Pair) : MetaM Model := do
  let mut env ← getEnv
  let mut rules := #[]
  for p in pairs do
    let r ← synthesize p (helperName rules.size)
    let (next, axioms) ← auditRule env r
    let body := (count env r.decl.value).size
    let type := (count env r.decl.type).size
    emit "helper" <| Json.mkObj [
      ("arm", toJson label), ("pair", toJson p), ("axioms", toJson axioms),
      ("body", toJson body), ("type", toJson type)]
    rules := rules.push r
    env := next
  return ⟨label, env, rules⟩

def replay (env : Environment) (t : TheoremVal) (value : Expr) : CoreM Nat := do
  let name := `Pilot.Replay
  let copy := { t with name, value, all := [name] }
  let start ← IO.monoNanosNow
  let _ ← checked env copy
  return (← IO.monoNanosNow) - start

/-- 只允许引用原证明中的常量及本组新引理。结合 auditRule 可推出公理集合包含关系。 -/
def auditBody (rules : Array Rule) (old new : Expr) : Bool := Id.run do
  let allowed := old.getUsedConstantsAsSet
  for name in new.getUsedConstants do
    if allowed.contains name then continue
    let some r := rules.find? (·.decl.name == name) | return false
    unless allowed.contains r.pair.outer && allowed.contains r.pair.inner do return false
  return true

def tryModel (m : Model) (t : TheoremVal) (c : Counts) (rename : Bool) : CoreM (Json × Nat) := do
  -- 同一点优先折叠靠左的参数，输出计数仍按原始排名排列。
  let rules := (m.rules.filter (fun r => c.pairs.contains r.pair)).qsort (·.pair.slot < ·.pair.slot)
  let raw := rules.foldl (fun n r => n + c.pairs.getD r.pair 0) 0
  let value := if rules.isEmpty then t.value else pack rules t.value rename
  let changed := !Expr.equal value t.value
  if changed then
    unless sameTerm (unpack rules value) t.value rename do throwError "round trip failed: {t.name}"
    unless auditBody rules t.value value do throwError "dependency mismatch: {t.name}"
  let elapsed ← replay m.env t value
  let result := if changed then count m.env value false (rules.map (·.decl.name)) else c
  let uses := m.rules.map fun r => result.uses.getD r.decl.name 0
  unless changed == uses.any (· > 0) do throwError "helper count mismatch: {t.name}"
  return (Json.mkObj [("raw", toJson raw), ("size", toJson result.size), ("uses", toJson uses)], elapsed)

def testFamily (models : Array Model) (root : Name) (rename := false) : CoreM Unit := do
  let env ← getEnv
  let all := family env root
  let targets := all.filter (!·.name.isInternalDetail)
  if targets.isEmpty then throwError "missing family {root}"
  let mut nanos := Array.mkArray (models.size + 1) 0
  let start ← IO.monoNanosNow
  for t in targets do
    let c := count env t.value true
    let elapsed ← replay env t t.value
    nanos := nanos.set! 0 (nanos[0]! + elapsed)
    let mut fields := [("root", toJson root), ("name", toJson t.name),
      ("base", toJson c.size), ("paired", toJson (!c.pairs.isEmpty))]
    for model in models, i in [:models.size] do
      let (result, ns) ← tryModel model t c rename
      fields := (model.label, result) :: fields
      nanos := nanos.set! (i + 1) (nanos[i+1]! + ns)
    emit "row" (Json.mkObj fields)
  emit "family" (Json.mkObj [("root", toJson root), ("total", toJson all.size),
    ("targets", toJson targets.size)])
  emit "timing" <| Json.mkObj [("root", toJson root), ("kernelNs", toJson nanos),
    ("totalNs", toJson ((← IO.monoNanosNow) - start))]

def prepareModels : MetaM (Array Model) := do
  let env ← getEnv
  if env.header.trustLevel != 0 then throwError "run with lean -t 0"
  let bad : TheoremVal := {
    name := `Pilot.Invalid, type := mkConst ``False, levelParams := [], value := mkConst ``True.intro }
  if (env.addDeclCore 0 (.thmDecl bad) none).isOk then throwError "invalid proof accepted"
  let frozen ← loadSelection
  let s ← prepare "support" frozen.support
  let f ← prepare "frequency" frozen.frequency
  return #[s, f]

def evaluate (rename : Bool) : MetaM Unit := do
  let models ← prepareModels
  for root in heldOut do testFamily models root rename

end Pilot
