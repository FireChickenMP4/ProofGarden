import Search.Citations

namespace Search.CitationChecks
open Lean Carry Citations

universe u
inductive P : Prop | intro
theorem old {α : Type u} (x : α) : x = x := rfl
theorem skipped : P := P.intro
def mentions (_ : P) : Prop := P
theorem target : mentions skipped ∧ ((1 : Nat) = 1 ∧ (1 : Nat) = 1) :=
  ⟨skipped, old 1, old 1⟩
theorem other : mentions skipped := P.intro

private def theoremAt (name : Name) : CoreM TheoremVal := do
  let some (.thmInfo t) := (← getEnv).find? name | throwError "expected theorem {name}"
  return t

set_option maxHeartbeats 0 in
run_meta do
  let oldFact ← theoremAt ``old
  let original ← theoremAt ``target
  let sc : Scope := ⟨#[], {}, {}, #[], #[], 0⟩
  let lib ← promote (← initial sc) #[⟨oldFact.toConstantVal, oldFact.value, #[]⟩]
  let bank := ({} : NameSet).insert ``old |>.insert ``skipped
  unless references bank original.value == #[``old, ``skipped] &&
      references bank original.type == #[``skipped] do
    throwError "repeated reference or type boundary"
  let row ← inspectProof lib bank original
  unless (row.getObjVal? "replaced").toOption == some (toJson #[``old]) &&
      (row.getObjVal? "expandedHash").isOk do
    throwError "stored substitution missing"
  let otherProof ← theoremAt ``other
  let single ← inspectProof lib bank otherProof
  unless (single.getObjVal? "expandedHash").isOk == false &&
      references bank otherProof.type == #[``skipped] &&
      (references bank otherProof.value).isEmpty do
    throwError "statement-only reference counted as a replacement"

end Search.CitationChecks
