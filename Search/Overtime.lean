import Search.Trial
import Mathlib.Logic.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Fin.Basic

open Lean Meta Search

/- 仅延长放开局部假设后，在 1,024 次时基线与覆盖前置恰好一方成功的两题。
   另从头跑到首次成功的前一步和当步，再直接比较展开项，连绑定名也核对。 -/
set_option maxHeartbeats 0 in
run_meta do
  let selection ← Pilot.loadSelection
  let sc ← scope selection #[`Mathlib.Logic.Basic, `Mathlib.Order.Basic, `Mathlib.Data.Set.Basic,
    `Mathlib.Data.List.Basic, `Mathlib.Data.Option.Basic, `Mathlib.Data.Fin.Basic]
  let base : Model := ⟨"base", ← getEnv, #[]⟩
  let support ← prepare "support" selection.support
  for (name, b, s) in [(``List.take_one_drop_eq_of_lt_length, 1026, 368), (``List.get_reverse, 62, 1401)] do
    let some (_, t) := sc.answers.find? (fun item => item.2.name == name)
      | throwError "missing statement {name}"
    let allowed ← closure (← getEnv) t.type.getUsedConstants name sc.seen
    let facts := retrieve sc.index t.type
    let replay := fun (m : Model) (first : Nat) => do
      let helpers := m.rules.map (·.decl.name)
      let run := fun n => withEnv m.env <| MetaM.run'
        (solve t.type sc.fixed facts helpers false n .default true)
      let large ← run 2048
      let some hit := large.hit | throwError "not solved at double budget"
      let before ← run (first-1)
      let exactHit ← run first
      unless large.stats.probes == first && before.stats.probes == first-1 && before.hit.isNone &&
          exactHit.stats.probes == first && exactHit.hit.any (fun h => Expr.equal hit.proof h.proof) do
        throwError "first hit changed for {m.label} on {name}"
      certify t allowed m hit.proof
    let left ← replay base b
    let right ← replay support s
    unless Expr.equal left right do throwError "different expanded terms for {name}"
    Pilot.emit "extended" <| Json.mkObj [
      ("name", toJson name), ("base", toJson b), ("support", toJson s),
      ("expanded", toJson (← ppExpr left).pretty)]
