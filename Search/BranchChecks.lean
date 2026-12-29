import Search.Branch

namespace Search.BranchChecks
open Lean Meta Carry Branch

inductive Point | a | b | c
inductive Edge : Point → Point → Prop
  | first : Edge .a .b
  | stay : Edge .a .a
  | finish : Edge .b .c
  | compose {x y z : Point} : Edge x y → Edge y z → Edge x z

inductive Extra : Prop | done
theorem dataHole (_ : Nat) : Edge .a .b := Edge.first
theorem anotherStep (_ : Extra) : Edge .a .b := Edge.first
theorem goal (h : Edge .b .c) : Edge .a .c := Edge.compose Edge.first h

private def asFact (n : Name) : MetaM Fact := do
  let t := (← getConstInfo n).toConstantVal
  return ⟨{t with name := Name.str `Fixture n.toString}, mkConst n, #[]⟩

set_option maxHeartbeats 0 in
run_meta do
  let fixed := #[``Edge.compose, ``Extra.done]
  let helpers := #[``Edge.stay, ``Edge.first, ``dataHole, ``anotherStep]
  let seen ← closure (← getEnv) (fixed ++ helpers ++ leaves)
  let sc : Scope := ⟨fixed, {}, seen, #[], #[], 0⟩
  let base ← initial sc
  let lib ← promote base (← helpers.mapM asFact)
  let t := (← getConstInfo ``goal).toConstantVal
  let plain ← Carry.attempt sc base t
  unless plain.fact.isNone do throwError "baseline solved the fixture"
  let ref ← IO.mkRef ({} : Survey)
  let tried ← IO.mkRef false
  let fork := fun (p : Checkpoint) => do
    if p.path == #[toString ``Edge.compose] then
      tried.set true
      -- 第一个子目标决定两个边共用的中点。停在 a 时右边仍是原题。
      for i in [:helpers.size] do
        let cut ← p.probeStored (alias i) 1
        unless cut.pending.isSome && cut.result.stats.probes == 1 && cut.result.hit.isNone do
          throwError "one-probe cutoff"
      let good ← p.probeStored (alias 1) 2
      let wrong ← p.probeStored (alias 0)
      let data ← p.probeStored (alias 2)
      let extra ← p.probeStored (alias 3)
      let again ← p.probeStored (alias 1) 2
      unless wrong.pending == some 0 && wrong.result.hit.isNone && data.pending == some 0 &&
          data.result.hit.isNone && extra.pending == some 1 && extra.result.hit.isNone do
        throwError "sibling, budget, data or extra step leaked"
      let some hit := good.result.hit | throwError "missed the shared intermediate"
      unless p.queue.length == 2 && good.result.stats.probes == 2 &&
          hit.trace == #[toString ``Edge.compose, (alias 1).toString, "@0"] &&
          again.result.hit.any (fun h => Expr.equal hit.proof h.proof) do
        throwError "order or restoration changed the proof"
    sample lib.nextId ref p
  let mixed ← Carry.attempt sc {base with env := lib.env} t false none (some fork)
  let data ← ref.get
  unless (← tried.get) && mixed.row == plain.row && data.nodes.any (fun n =>
      n.path == #[toString ``Edge.compose] && n.wave == 2 && n.slots == 1 &&
      n.holes && n.visits.size == 1 && n.stored.matchesFound.size == 4 &&
      (n.stored.matchesFound.filter (·.result.hit.isSome)).size == 1) do
    throwError "fork changed baseline or lost a repeated prefix"
  -- 连同完整路径、实际别名依赖及内核复核一起测试。
  let row ← survey sc base lib t
  unless (row.getObjVal? "outcome").toOption == some plain.row do
    throwError "invalid original row"
  let zero ← IO.mkRef ({} : Survey)
  let _ ← withEnv lib.env <| MetaM.run' <|
    solve t.type fixed #[] #[] false 1 .default true none (some (sample lib.nextId zero))
  unless (← zero.get).nodes.isEmpty do throwError "fork outside the budget"
  Pilot.emit "branchExample" <| Json.mkObj [("labels", toJson helpers), ("row", row)]

end Search.BranchChecks
