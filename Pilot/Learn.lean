import Pilot.Rules

namespace Pilot
open Lean Meta

structure Frequency where
  support : Nat := 0
  occurrences : Nat := 0
  deriving Inhabited, ToJson

abbrev Histogram := Std.HashMap Pair Frequency

def emit (kind : String) (data : Json) : IO Unit :=
  IO.println ("PILOT " ++ kind ++ " " ++ data.compress)

structure Sample where
  root : Name
  total : Nat
  targets : Nat
  paired : Nat
  size : Size
  deriving ToJson

def histogram : CoreM Histogram := do
  let env ← getEnv
  let mut hist : Histogram := {}
  for root in train do
    let all := family env root
    let rows := all.filter (!·.name.isInternalDetail)
    if rows.isEmpty then throwError "missing family {root}"
    let mut paired := 0
    let mut size := {}
    for t in rows do
      let c := count env t.value true
      size := Size.plus size c.size
      if !c.pairs.isEmpty then paired := paired + 1
      for (p, k) in c.pairs do
        let prev := hist.getD p {}
        hist := hist.insert p ⟨prev.support + 1, prev.occurrences + k⟩
    emit "train" (toJson (Sample.mk root all.size rows.size paired size))
  return hist

def ranked (hist : Histogram) (score : Frequency → Nat) : Array (Pair × Frequency) :=
  (hist.toArray.filter (·.2.support >= 3)).qsort fun a b =>
    let x := score a.2
    let y := score b.2
    x > y || (x == y && a.1.key < b.1.key)

def helperName (i : Nat) := Name.num `Pilot.Fold i

/-- 核对新引理的公理闭包只来自两个原始定理。 -/
def auditRule (env : Environment) (r : Rule) : CoreM (Environment × Array Name) := do
  let next ← checked env r.decl
  let inherited ← withEnv env do
    pure ((← collectAxioms r.pair.outer) ++ (← collectAxioms r.pair.inner))
  let axioms ← withEnv next (collectAxioms r.decl.name)
  unless axioms.all (fun a => a != ``sorryAx && inherited.contains a) do
    throwError "new axiom or sorryAx in {r.decl.name}"
  return (next, axioms.qsort Name.quickLt)

def select (label : String) (items : Array (Pair × Frequency)) : MetaM (Array Pair) := do
  let mut results := #[]
  let env ← getEnv
  for (p, freq) in items do
    if results.size == 8 then break
    let rule? ← try
        let rule ← synthesize p (helperName results.size)
        let _ ← checked env rule.decl
        pure (some rule)
      catch _ => pure none
    emit "candidate" <| Json.mkObj [
      ("arm", toJson label), ("pair", toJson p), ("train", toJson freq), ("accepted", toJson rule?.isSome)]
    -- 公理闭包会递归访问依赖的证明体，留到两份名单冻结之后再核查。
    if rule?.isSome then results := results.push p
  if results.isEmpty then throwError "no rules selected"
  return results

structure Selection where
  support : Array Pair
  frequency : Array Pair
  deriving ToJson, FromJson, Inhabited

def learn : MetaM Selection := do
  let h ← histogram
  let popular := ranked h Frequency.support
  emit "pool" (Json.mkObj [("keys", toJson h.size), ("frequent", toJson popular.size)])
  let s ← select "support" popular
  let f ← select "frequency" (ranked h Frequency.occurrences)
  let result := Selection.mk s f
  emit "selection" (toJson result)
  return result

end Pilot
