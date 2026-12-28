import Search.Reach

namespace Search.ReachChecks
open Lean Meta Carry Reach

inductive Origin : Prop | start
inductive Mid : Prop | intro
inductive Other : Prop | intro
inductive Goal : Prop | intro

theorem transit (_ : Origin) : Mid := Mid.intro
theorem useful (_ : Mid) : Goal := Goal.intro
theorem stranded (_ : Other) : Goal := Goal.intro
theorem unknown (_ : Nat) : Goal := Goal.intro
def Wrapped := Goal
theorem wrapped : Wrapped := Goal.intro

private def asFact (n : Name) : MetaM Fact := do
  let t := (← getConstInfo n).toConstantVal
  return ⟨{t with name := Name.str `Fixture n.toString}, mkConst n, #[]⟩

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let fixed := #[``transit, ``Origin.start]
  let helpers := #[``stranded, ``useful, ``unknown, ``wrapped, ``Other.intro]
  let seen ← closure env (fixed ++ helpers ++ leaves)
  let sc : Scope := ⟨fixed, {}, seen, #[], #[], 0⟩
  let lib ← promote (← initial sc) (← helpers.mapM asFact)
  let alias := fun i => Name.num `Search.Carried i
  let t : ConstantVal := {name := `Fixture.goal, type := mkConst ``Goal, levelParams := []}
  let baseline ← solve t.type fixed #[] #[] false 256 .default true
  if baseline.hit.isSome then throwError "synthetic baseline unexpectedly closed"
  let run := fun i n => withEnv lib.env <| MetaM.run' (forceFirst t.type fixed #[] (alias i) n)
  -- 只有两步余量时先走到 Mid 再到 Origin。重试扣费，回溯不能丢掉指定根。
  let first ← run 1 256
  let some h := first.result.hit | throwError "missed positive control"
  unless first.passesHead && first.pending == some 1 && first.result.wave == 3 &&
      first.result.stats.probes == 4 &&
      h.trace == #[(alias 1).toString, toString ``transit, toString ``Origin.start] do
    throwError "unexpected first-root path"
  let _ ← one sc lib t #[] (alias 1) 4
  let cut ← run 1 3
  unless cut.result.hit.isNone && cut.result.stats.probes == 3 do throwError "budget leak"
  -- 另一条旧事实能填这个孔，但它不能进入基线的子目标菜单。
  let blocked ← run 0 256
  unless blocked.pending == some 1 && blocked.result.hit.isNone do throwError "borrowed a second fact"
  let withHelp ← withEnv lib.env <| MetaM.run' (forceFirst t.type fixed #[alias 4] (alias 0))
  unless withHelp.result.hit.isSome do throwError "weak two-fact control"
  let onlyData ← run 2 256
  unless onlyData.pending == some 0 && onlyData.result.hit.isNone do throwError "unfilled data"
  let bypass ← run 3 1
  unless !bypass.passesHead && bypass.pending == some 0 && bypass.result.hit.isSome do
    throwError "head bypass skipped"
  let _ ← one sc lib t #[] (alias 3) 1
  -- 即使原目标可直接证明，指定的首步失败时也必须记作失败。
  let noFallback ← withEnv lib.env <| MetaM.run' (forceFirst (mkConst ``True) fixed #[] (alias 1))
  unless noFallback.pending.isNone && noFallback.result.hit.isNone &&
      noFallback.result.stats.probes == 1 do throwError "direct fallback"
  let final ← run 1 4
  unless final.result.hit.any (fun x => Expr.equal h.proof x.proof) do throwError "candidate interference"
  let choices := #[``Origin.start, ``stranded, ``Goal.intro]
  let events ← IO.mkRef #[]
  let observed ← solve t.type #[] choices #[] false 2 .default true (some (recorder choices events))
  let plain ← solve t.type #[] choices #[] false 2 .default true
  let some hit := plain.hit | throwError "no ordinary search"
  let records ← events.get
  unless observed.hit.any (fun x => Expr.equal hit.proof x.proof && hit.trace == x.trace) &&
      observed.stats.probes == 2 && plain.stats.probes == 2 && records.size == 3 &&
      (records[0]!.getObjVal? "kind").toOption == some (toJson "screened") &&
      (records[1]!.getObjVal? "pending").toOption == some (toJson 1) &&
      (records[2]!.getObjVal? "before").toOption == some (toJson 1) do
    throwError "observer changed a run"
  let rejected ← IO.mkRef #[]
  let eqOne := mkApp3 (mkConst ``Eq [levelOne]) (mkConst ``Nat) (mkRawNatLit 0) (mkRawNatLit 1)
  let _ ← solve eqOne #[] #[] #[] false 1 .default true (some (recorder #[``Eq.refl] rejected))
  let records ← rejected.get
  unless records.size == 1 && (records[0]!.getObjVal? "kind").toOption == some (toJson "rejected") do
    throwError "a failed unification must count"

end Search.ReachChecks
