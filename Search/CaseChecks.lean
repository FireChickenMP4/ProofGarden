import Search.CaseTrial

namespace Search.CaseChecks
open Lean Meta Carry Cases

inductive Flag : Bool → Prop | off : Flag false | on : Flag true
inductive Echo (b : Bool) : Prop | intro : Flag b → Echo b
theorem earlier : Flag true := Flag.on

def boolCase : Prop := ∀ b : Bool, Flag b
def echoCase : Prop := ∀ b : Bool, Echo b
def already : Prop := ∀ x : Nat, x = x
def unused : Prop := ∀ _ : Nat, True
def late : Prop := ∀ x : Nat, x = 0 → True
def twoKinds : Prop := ∀ (n : Nat) (xs : List Nat), xs.length = n → True
def listCase : Prop := ∀ (α : Type) (xs : List α) (ys : List α), xs = ys → ys = xs
def optCase : Prop := ∀ s : Option Bool, s = none ∨ s ≠ none
def sumCase : Prop := ∀ s : Sum Nat Bool, s = s
def prodCase : Prop := ∀ p : Nat × Nat, p.1 = p.1
def subCase : Prop := ∀ p : {n : Nat // n = 0}, p.val = 0
def andCase : Prop := ∀ p q : Prop, p ∧ q → p
def orCase : Prop := ∀ p q : Prop, p ∨ q → q ∨ p
def exCase : Prop := ∀ p : Prop, (∃ _x : Nat, p) → p

private def target (name : Name) : CoreM ConstantVal := do
  let some (.defnInfo t) := (← getEnv).find? name | throwError "missing test {name}"
  return {name, levelParams := t.levelParams, type := t.value}

private def field (j : Json) (k : String) : CoreM Json := IO.ofExcept (j.getObjVal? k)
private def requireStatus (row : Json) (arm : String) (expected : String) : CoreM Unit := do
  let value ← field (← field row arm) "status"
  unless value == toJson expected do throwError "wrong outcome for {arm}: {row}"

set_option maxHeartbeats 0 in
run_meta do
  for (name, head) in [(``boolCase, ``Bool), (``listCase, ``List), (``late, ``Nat),
      (``optCase, ``Option), (``sumCase, ``Sum), (``prodCase, ``Prod), (``subCase, ``Subtype),
      (``andCase, ``And), (``orCase, ``Or), (``exCase, ``Exists)] do
    let t ← target name
    let some p ← Cases.prepare t.type | throwError "missing split for {name}"
    p.verify t
    unless p.pivots[0]!.family == head do throwError "wrong split for {name}"
    if name == ``listCase then
      unless p.pivots == #[⟨1, ``List⟩, ⟨2, ``List⟩] do throwError "wrong variable order"
      let some q ← Cases.prepare t.type true | throwError "missing second list"
      q.verify t
      if Expr.equal p.children[0]!.type q.children[0]!.type then throwError "same slot used twice"
  let pair ← target ``twoKinds
  let some p ← Cases.prepare pair.type | throwError "missing first choice"
  let some q ← Cases.prepare pair.type true | throwError "missing last choice"
  p.verify pair
  q.verify pair
  unless p.pivots == q.pivots && p.elim == ``Nat.casesOn && q.elim == ``List.casesOn do
    throwError "unexpected alternative"
  unless (candidates (← target ``unused).type).isEmpty do throwError "unused variable selected"
  unless share 64 2 0 == 96 && share 64 2 1 == 95 && share 11 1 0 == 244 do
    throwError "allocation error"
  let seen ← closure (← getEnv) (leaves ++ #[``Flag.off, ``Flag.on, ``Echo.intro] ++ logic)
  let sc : Scope := ⟨#[``Flag.off], {}, seen, #[], #[], 0⟩
  let base ← initial sc
  let earlier := (← getConstInfo ``earlier).toConstantVal
  let lib ← promote base #[⟨earlier, mkConst ``Flag.on, #[]⟩]
  let t ← target ``boolCase
  let row ← evaluate sc base lib t
  requireStatus row "base" "exhausted"
  requireStatus row "growing" "exhausted"
  requireStatus row "parent" "incomplete"
  requireStatus row "local" "incomplete"
  requireStatus row "reuse" "solved"
  let done ← field row "reuse"
  unless (← field done "used") == toJson #[earlier.name] && (← field done "depth") == toJson 3 do
    throwError "carried fact missing"
  let some plan ← Cases.prepare t.type | throwError "missing Bool split"
  let accepted ← try
      ({plan with children := plan.children.reverse} : Plan).verify t
      pure true
    catch _ => pure false
  if accepted then throwError "reversed proofs accepted"
  let retry ← evaluate {sc with fixed := #[``Flag.on]} base base t
  let children ← IO.ofExcept (← field (← field retry "local") "parts").getArr?
  unless children.size == 2 && (← field children[0]! "status") == toJson "exhausted" &&
      (← field children[1]! "status") == toJson "solved" do throwError "lost sibling"
  let harder := {sc with fixed := #[``Echo.intro, ``Flag.off, ``Flag.on]}
  let blocked ← evaluate harder base base (← target ``echoCase)
  requireStatus blocked "local" "depth"
  unless (← field (← field blocked "local") "depth") == toJson 5 do throwError "depth accounting"
  let fast ← evaluate sc base lib (← target ``already)
  requireStatus fast "prefix" "solved"
  if (fast.getObjVal? "children").isOk then throwError "split after success"
  for name in [``andCase, ``orCase, ``exCase] do
    let result ← evaluate {sc with fixed := logic} base base (← target name)
    requireStatus result "local" "solved"

end Search.CaseChecks
