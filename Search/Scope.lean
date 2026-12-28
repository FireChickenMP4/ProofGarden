import Pilot.Bench

namespace Search
open Lean Meta

def leaves : Array Name := #[``Eq.refl, ``Iff.rfl, ``True.intro]

def logic : Array Name := #[
  ``Eq.symm, ``congrArg, ``congr, ``congrFun, ``Eq.trans, ``of_eq_true, ``eq_self,
  ``And.intro, ``Or.inl, ``Or.inr, ``Iff.intro, ``propext, ``False.elim]

def common (s : Pilot.Selection) : Array Name := Id.run do
  let mut out := logic
  for p in s.support ++ s.frequency do
    for n in #[p.outer, p.inner] do
      if !out.contains n then out := out.push n
  return out

/-- 只把定理的签名带出模块枚举。 -/
def statements (env : Environment) (root : Name) (exactModule := false) : Array ConstantVal := Id.run do
  let mut out := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (if exactModule then root == name else root.isPrefixOf name) then
      for c in data.constants do
        if let .thmInfo t := c then
          if !t.name.isInternalDetail then out := out.push t.toConstantVal
  return out.qsort fun a b => a.name.toString < b.name.toString

def permittedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

/-- 访问声明前先查禁用名。类型、定义与不透明声明也会携带间接依赖。 -/
partial def walk (env : Environment) (banned : Name) (n : Name)
    (seen : NameSet) : CoreM NameSet := do
  if n == banned then throwError "forbidden dependency {n}"
  if seen.contains n then return seen
  let some c := env.find? n | throwError "unknown dependency {n}"
  if let .axiomInfo _ := c then
    unless permittedAxioms.contains n do throwError "forbidden axiom {n}"
  let mut seen := seen.insert n
  for dep in c.getUsedConstantsAsSet do
    seen ← walk env banned dep seen
  return seen

def closure (env : Environment) (roots : Array Name) (banned := Name.anonymous)
    (seen : NameSet := {}) : CoreM NameSet := do
  if seen.contains banned then throwError "forbidden starting set {banned}"
  roots.foldlM (fun seen n => walk env banned n seen) seen

def keys (ty : Expr) : Array Name :=
  ty.getUsedConstants.filter fun n =>
    !#[``Eq, ``HEq, ``Not, ``Iff, ``And, ``Or, ``True, ``False, ``Exists].contains n

abbrev Index := NameMap (Array Name)

def indexBank (bank : Array ConstantVal) (fixed : Array Name) : Index := Id.run do
  let mut index : Index := {}
  for t in bank do
    if fixed.contains t.name then continue
    for key in keys t.type do
      index := index.insert key (((index.find? key).getD #[]).push t.name)
  return index

def retrieve (index : Index) (ty : Expr) : Array Name := Id.run do
  let mut scores : NameMap Nat := {}
  for key in keys ty do
    for n in (index.find? key).getD #[] do
      scores := scores.insert n ((scores.find? n).getD 0 + 1)
  let sorted := scores.toList.toArray.qsort fun a b =>
    a.2 > b.2 || (a.2 == b.2 && a.1.toString < b.1.toString)
  return (sorted.extract 0 8).map Prod.fst

structure Scope where
  fixed : Array Name
  index : Index
  seen : NameSet
  answers : Array (Name × ConstantVal)
  excluded : Array Name
  bankSize : Nat

def scope (s : Pilot.Selection) (roots : Array Name) (exactModules := false) : CoreM Scope := do
  let env ← getEnv
  if env.header.trustLevel != 0 then throwError "need lean -t 0"
  let bank := Pilot.train.foldl (fun acc n => acc ++ statements env n) #[]
  let fixed := common s
  let seen ← closure env (leaves ++ fixed ++ bank.map (·.name))
  let mut answers := #[]
  let mut excluded := #[]
  for root in roots do
    let all := statements env root exactModules
    if all.isEmpty && !(exactModules && env.header.moduleNames.contains root) then
      throwError "no statements under {root}"
    for t in all do
      if seen.contains t.name then
        excluded := excluded.push t.name
      else
        answers := answers.push (root, t)
  return ⟨fixed, indexBank bank (fixed ++ leaves), seen, answers, excluded, bank.size⟩

def emitSplit (sc : Scope) : CoreM Unit := do
  Pilot.emit "split" <| Json.mkObj [
    ("bank", toJson sc.bankSize), ("excluded", toJson sc.excluded),
    ("signatures", toJson <| sc.answers.map fun (_, t) =>
      Json.arr #[toJson t.name, toJson t.levelParams, toJson (toString t.type),
                 toJson (hash t.type).toNat]),
    ("eligible", toJson <| sc.answers.map (fun (r, t) => (r, t.name)))]

def manifest (roots : Array Name) : CoreM Unit := do
  emitSplit (← scope (← Pilot.loadSelection) roots)

end Search
