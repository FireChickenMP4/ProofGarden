import Search.Layer

namespace Search.LocalChecks
open Lean Meta

def Wrapped (p : Prop) := p

theorem premise (x y : Nat) (h : x = y) : Wrapped (x = y) := h
theorem nested (x y : Nat) (h : Wrapped (x = y)) : x = y ∧ True := And.intro h trivial
theorem noise (x y : Nat) (_h : x = y) : True := trivial
theorem step (x y : Nat) (h : x = y → Wrapped (x = y)) (e : x = y) : Wrapped (x = y) := h e

universe u v
theorem first {α : Type u} (x : α) : x = x := rfl
theorem renamed (β : Type v) (z : β) : z = z := rfl
theorem singleton (b : Bool) : b = b := rfl
theorem repeatBool (c : Bool) : c = c := rfl

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let old := #[(← getConstInfo ``first).toConstantVal]
  let fresh := #[(← getConstInfo ``singleton).toConstantVal,
    (← getConstInfo ``renamed).toConstantVal, (← getConstInfo ``repeatBool).toConstantVal]
  let overlaps := Layer.overlap old fresh
  unless overlaps == #[(``renamed, ``first), (``singleton, ``repeatBool)] &&
      overlaps == Layer.overlap old fresh.reverse do
    throwError "type matches depend on binder names or order"
  unless (statements env `Init.Data.List true).size < (statements env `Init.Data.List).size do
    throwError "exact module includes descendants"
  let root := (← getConstInfo ``premise).type
  let direct ← solve root #[] #[] #[] false 1 .default true
  let screened ← solve root #[] #[] #[] false 32 .default
  let narrow ← solve root #[] #[] #[] false 32 .reducible true
  unless direct.hit.map (·.trace) == some #["@2"] && direct.stats.probes == 1 &&
      screened.hit.isNone && narrow.hit.isNone do
    throwError "local head and transparency controls failed"
  let ty := (← getConstInfo ``noise).type
  let old ← solve ty #[] #[] #[] false 1 .default
  let short ← solve ty #[] #[] #[] false 1 .default true
  let after ← solve ty #[] #[] #[] false 2 .default true
  unless old.hit.isSome && short.hit.isNone && short.stats.probes == 1 &&
      after.hit.map (·.trace) == some #["True.intro"] && after.stats.probes == 2 do
    throwError "failed local attempts were not charged"
  forallTelescope (← getConstInfo ``step).type fun xs _ => do
    let closedMenu ← menu xs logic #[] #[] false
    let openMenu ← menu xs logic #[] #[] false true
    let keys := fun (rules : Array Candidate) => rules.map fun c => (c.label, c.head)
    unless keys closedMenu.steps == keys openMenu.steps &&
        keys (closedMenu.direct.filter (!·.exactLocal)) == keys (openMenu.direct.filter (!·.exactLocal)) &&
        openMenu.steps[0]!.head == some ``Wrapped &&
        (openMenu.direct.filter (·.exactLocal)).all (·.head.isNone) do
      throwError "changed filtering on an applied or global rule"
  let some (.thmInfo t) := env.find? ``nested | throwError "nested fixture missing"
  let fixed := #[``And.intro]
  let closed ← solve t.type fixed #[] #[] false 100 .default
  let trial := fun budget => solve t.type fixed #[] #[] false budget .default true
  let hit ← trial 100
  let some h := hit.hit | throwError "failed to open a nested goal"
  let before ← trial (hit.stats.probes-1)
  let atHit ← trial hit.stats.probes
  unless closed.hit.isNone && h.trace == #["And.intro", "@2", "True.intro"] &&
      before.hit.isNone && atHit.hit.isSome do
    throwError "nested local probe boundary changed"
  let allowed ← closure env (t.type.getUsedConstants ++ leaves ++ fixed) t.name
  let _ ← certify t.toConstantVal allowed ⟨"base", env, #[]⟩ h.proof

end Search.LocalChecks
