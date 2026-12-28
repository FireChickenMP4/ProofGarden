import Search.Trial

namespace Search.Checks
open Lean Meta

theorem chain (A B : Prop) (h : A = B) (k : B = True) : A := of_eq_true (Eq.trans h k)
theorem reverse (a b c : Nat) (h : a = b) (k : c = b) : a = c := Eq.trans h (Eq.symm k)
theorem both {α β : Type} (x y : α) (z t : β) (f : α → β → Nat)
    (h : x = y) (k : z = t) : f x z = f y t := congr (congrArg f h) k
theorem point (x : Nat) : x = x := rfl
theorem premise (A : Prop) (h : A) : A := h
theorem implication (A B : Prop) (h : A → B) (k : A) : B := h k
theorem joint (A B : Prop) (ha : A) (hb : B) : B ∧ A := And.intro hb ha

set_option maxHeartbeats 0 in
run_meta do
  let s ← Pilot.loadSelection
  let arms ← models s
  let #[base, support, _] := arms | throwError "expected three arms"
  let env ← getEnv
  let fixed := common s
  let seen ← closure env (leaves ++ fixed)
  let sc : Scope := ⟨fixed, {}, seen, #[], #[], 0⟩
  for name in #[``chain, ``reverse, ``both, ``point, ``premise, ``implication, ``joint] do
    let some (.thmInfo t) := env.find? name | throwError "missing fixture"
    let a ← row sc arms `Checks t.toConstantVal false
    let b ← row sc arms.reverse `Checks t.toConstantVal false
    unless a.compress == b.compress do throwError "arm order changed {name}"
    Pilot.emit "trial" a
    if name == ``chain then
      let helper := support.rules.map (·.decl.name)
      let run := fun n => withEnv support.env <| solve t.type fixed #[] helper false n
      let hit ← run 14
      let miss ← run 13
      unless hit.hit.isSome && miss.hit.isNone && miss.stats.probes == 13 do
        throwError "incorrect prefix boundary"
      let allowed ← closure env t.type.getUsedConstants t.name seen
      let accepted ← try
        let _ ← certify t.toConstantVal allowed base (mkConst t.name)
        pure true
      catch _ => pure false
      if accepted then throwError "reused target"
  let t : ConstantVal := {name := `Checks.Unprovable, type := mkConst ``False, levelParams := []}
  Pilot.emit "trial" (← row sc arms `Checks t false)

end Search.Checks

open Lean Meta Search
namespace InstanceGuard
class Flag where
  value : Bool
@[reducible] instance enabled : Flag := ⟨true⟩
inductive Goal : Bool → Prop where
  | intro (x : Bool) : Goal x
theorem viaInstance [x : Flag] : Goal x.value := Goal.intro _
def projectionRule : TheoremVal :=
  { name := `InstanceGuard.projection, levelParams := [], value := mkConst ``viaInstance
    type := .forallE `x (mkConst ``Flag) (mkApp (mkConst ``Goal) (.proj ``Flag 0 (.bvar 0))) .instImplicit }

run_meta do
  let env ← Pilot.checked (← getEnv) projectionRule
  let x ← mkFreshExprMVar (mkConst ``Flag)
  unless ← withReducible <| approxDefEq <| isDefEq (.proj ``Flag 0 x) (mkConst ``Bool.true) do
    throwError "missing positive instance control"
  let target := mkApp (mkConst ``Goal) (mkConst ``Bool.true)
  for tryLocals in [false, true] do
    let r ← withEnv env <| solve target #[projectionRule.name] #[] #[] false (tryLocals := tryLocals)
    if r.hit.isSome then throwError "global instance solved a step"
end InstanceGuard
