import Search.CaseFit

namespace Search.CaseFitChecks
open Lean Meta Carry Cases

structure Box (α : Type) where
  x : α

theorem unpack (x : α) : (Box.mk x).x = x := rfl

-- 只用 Lean 自带的列表，复现空列表分支中合一器给参数填入额外证明的现象。
def emptyTail : Prop := ∀ {α : Type} (h : ([] : List α).tail ≠ []),
    ([] : List α).tail.getLast h = ([] : List α).getLast h

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let seen ← closure env (leaves ++ #[``unpack])
  let sc : Scope := ⟨#[], {}, seen, #[], #[], 0⟩
  let t := (← getConstInfo ``unpack).toConstantVal
  let lib ← promote (← initial sc) #[⟨{t with name := `Fixture.unpack}, mkConst ``unpack, #[]⟩]
  let alias := Name.num `Search.Carried 0
  let simple : ConstantVal := {name := `Fixture.simple, type := t.type, levelParams := []}
  let positive ← directPair sc lib simple lib.allowed alias
  unless positive == (← Reach.one sc lib simple #[] alias 1) &&
      (positive.getObjVal? "status").toOption == some (toJson "solved") do
    throwError "direct use changed"
  let some (.defnInfo info) := env.find? ``emptyTail | throwError "missing control"
  let child : ConstantVal := {name := `Fixture.child, type := info.value, levelParams := []}
  let allowed ← closure env child.type.getUsedConstants child.name lib.allowed
  let step ← withEnv lib.env <| MetaM.run' (forceFirst child.type sc.fixed #[] alias 1)
  let some hit := step.result.hit | throwError "missing inferred constant"
  let extra := hit.proof.getUsedConstants.filter fun n => n != alias && !allowed.contains n
  unless extra == #[``List.getLast.proof_3] do throwError "different inferred dependency"
  let rejected ← try
      let _ ← Carry.check lib sc.seen child hit.proof #[alias]
      pure false
    catch e => pure ((← e.toMessageData.toString) == "unexpected constant List.getLast.proof_3")
  unless rejected do throwError "dependency audit changed"
  let row ← directPair sc lib child allowed alias
  unless (row.getObjVal? "status").toOption == some (toJson "outside") &&
      (row.getObjVal? "outside").toOption == some (toJson extra) &&
      !(row.getObjVal? "proofHash").isOk do
    throwError "unexpected proof credit"

end Search.CaseFitChecks
