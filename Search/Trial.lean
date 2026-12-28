import Search.Engine

namespace Search
open Lean Meta

structure Model where
  label : String
  env : Environment
  rules : Array Pilot.Rule

def prepare (label : String) (pairs : Array Pilot.Pair) : MetaM Model := do
  let mut env ← getEnv
  let mut rules := #[]
  for pair in pairs, i in [:pairs.size] do
    let name := Name.num (Name.str `Search.Learned label) i
    let r ← Pilot.synthesize pair name
    let (next, axioms) ← Pilot.auditRule env r
    unless axioms.all permittedAxioms.contains do throwError "unexpected axiom for {name}"
    env := next
    rules := rules.push r
  return {label, env, rules}

def models (s : Pilot.Selection) : MetaM (Array Model) := do
  let base ← getEnv
  unless base.header.trustLevel == 0 do throwError "need lean -t 0"
  let bad : TheoremVal := {
    name := `Search.Bad, type := mkConst ``False, levelParams := [], value := mkConst ``True.intro }
  if (base.addDeclCore 0 (.thmDecl bad) none).isOk then throwError "invalid proof accepted"
  return #[⟨"base", base, #[]⟩, ← prepare "support" s.support, ← prepare "frequency" s.frequency]

private def theoremFor (t : ConstantVal) (v : Expr) : TheoremVal :=
  {name := `Search.Recheck, levelParams := t.levelParams, type := t.type, value := v}

/-- 用原题类型重验，并在基础环境中核对展开后证明的所有依赖。 -/
def certify (t : ConstantVal) (allowed : NameSet) (m : Model) (proof : Expr) : CoreM Expr := do
  if proof.hasMVar || proof.hasFVar || proof.hasLooseBVars then throwError "open proof"
  if allowed.contains t.name then throwError "answer in scope"
  for n in proof.getUsedConstants do
    unless allowed.contains n || m.rules.any (·.decl.name == n) do
      throwError "unexpected constant {n} in proof of {t.name}"
  let expanded := Pilot.unpack m.rules proof
  for n in expanded.getUsedConstants do
    unless allowed.contains n do throwError "dependency outside closure {n} for {t.name}"
  let _ ← Pilot.checked m.env (theoremFor t proof)
  let _ ← Pilot.checked (← getEnv) (theoremFor t expanded)
  return expanded

private def pretty (env : Environment) (e : Expr) : CoreM String :=
  withEnv env <| MetaM.run' do return (← ppExpr e).pretty

def testArm (m : Model) (t : ConstantVal) (allowed : NameSet) (fixed retrieved : Array Name)
    (last explain : Bool) (budget : Nat) (mode : TransparencyMode) (tryLocals := false) : CoreM Json := do
  let helpers := m.rules.map (·.decl.name)
  let res ← withEnv m.env <| MetaM.run' (solve t.type fixed retrieved helpers last budget mode tryLocals)
  let mut fields := [("wave", toJson res.wave), ("stats", toJson res.stats)]
  if let some hit := res.hit then
    let expanded ← certify t allowed m hit.proof
    let constants := hit.proof.getUsedConstantsAsSet
    let used := (Array.range helpers.size).filter (fun i => constants.contains helpers[i]!)
    fields := [("status", toJson "solved"), ("trace", toJson hit.trace), ("helpers", toJson used),
      ("proofHash", toJson (hash hit.proof).toNat), ("expandedHash", toJson (hash expanded).toNat)] ++ fields
    if explain then
      fields := ("proof", toJson (← pretty m.env hit.proof)) ::
        ("expanded", toJson (← pretty (← getEnv) expanded)) :: fields
  else
    let status := if res.stats.probes == budget then "budget" else "exhausted"
    fields := ("status", toJson status) :: fields
  return Json.mkObj fields

def row (sc : Scope) (arms : Array Model) (root : Name) (t : ConstantVal) (explain : Bool)
    (budget := 1024) (mode := TransparencyMode.reducible) (tryLocals := false) : CoreM Json := do
  let env ← getEnv
  let allowed ← closure env t.type.getUsedConstants t.name sc.seen
  let retrieved := retrieve sc.index t.type
  let mut fields := [("root", toJson root), ("name", toJson t.name), ("retrieved", toJson retrieved)]
  if explain then fields := ("statement", toJson (← pretty env t.type)) :: fields
  for m in arms do
    let front ← testArm m t allowed sc.fixed retrieved false explain budget mode tryLocals
    fields := (m.label, front) :: fields
    if !m.rules.isEmpty then
      let back ← testArm m t allowed sc.fixed retrieved true explain budget mode tryLocals
      fields := (m.label ++ "Last", back) :: fields
  return Json.mkObj fields

def trial (unfoldDefs : Bool) (budget : Nat) (roots : Array Name)
    (tryLocals := false) (exactModules := false) : CoreM Unit := do
  let mode := if unfoldDefs then TransparencyMode.default else TransparencyMode.reducible
  let some input ← IO.getEnv "PROOFGARDEN_NAMES" | throwError "missing statement list"
  let names : Array String ← IO.ofExcept (Json.parse input >>= fromJson?)
  let explain := (← IO.getEnv "PROOFGARDEN_EXPLAIN") == some "1"
  let s ← Pilot.loadSelection
  let sc ← scope s roots exactModules
  let arms ← MetaM.run' (models s)
  for name in names do
    let some (root, t) := sc.answers.find? (fun x => x.2.name.toString == name)
      | throwError "missing or excluded target {name}"
    Pilot.emit "trial" (← row sc arms root t explain budget mode tryLocals)

end Search
