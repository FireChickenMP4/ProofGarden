import Search.Repair

namespace Search.RepairChecks
open Lean Carry

inductive Token : Nat → Prop | intro (n : Nat) : Token n
theorem token (n : Nat) : Token n := Token.intro n
theorem zero : Token 0 := Token.intro 0
theorem target (n : Nat) (_h : Token n) : Token n ∧ Token n := ⟨token n, token n⟩
theorem mixed : Token 0 ∧ Token 1 := ⟨token 0, token 1⟩
theorem same (n : Nat) : n = n := rfl
theorem bare : ∀ n : Nat, n = n := same

private def theoremAt (n : Name) : CoreM TheoremVal := do
  let some (.thmInfo t) := (← getEnv).find? n | throwError "need theorem {n}"
  return t

private def field (j : Json) (key : String) : CoreM Json :=
  IO.ofExcept (j.getObjVal? key)

private def sites (j : Json) : CoreM (Array Json) := do
  IO.ofExcept (← field j "sites").getArr?

set_option maxHeartbeats 0 in
run_meta do
  let sc : Scope := ⟨#[], {}, {}, #[], #[], 0⟩
  let base ← initial sc
  let old ← theoremAt ``token
  let lib ← promote base #[⟨old.toConstantVal, old.value, #[]⟩]
  let t ← theoremAt ``target
  let plain ← Repair.attempt sc base t ``token
  let changed ← Repair.attempt sc lib t ``token
  let again ← Repair.attempt sc base t ``token
  let hits ← sites changed
  unless plain == again && (← field plain "complete") == toJson false &&
      (← field changed "complete") == toJson true && hits.size == 1 &&
      (← field hits[0]! "used") == toJson #[``token] do
    throwError "ambient proof, shared application or alias misuse"
  let someFixed := {sc with fixed := #[``zero]}
  let part ← Repair.attempt someFixed base (← theoremAt ``mixed) ``token
  let rows ← sites part
  unless (← field part "complete") == toJson false && rows.size == 2 &&
      (← field rows[0]! "status") == toJson "solved" &&
      (← field rows[1]! "status") == toJson "exhausted" do
    throwError "partial insertion counted as a pair"
  let whole ← Repair.attempt sc base (← theoremAt ``bare) ``same
  let row := (← sites whole)[0]!
  unless (← field row "args") == toJson 0 && (← field row "trace") == toJson ["Eq.refl"] do
    throwError "bare citation did not introduce its own binder"

end Search.RepairChecks
