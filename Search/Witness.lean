import Search.Trial

open Lean Meta Search

/- 先固定检索和原始头符号，再改动组合引理。单条组重新编号为零，但沿用相同的组合。 -/
set_option maxHeartbeats 0 in
run_meta do
  let s ← Pilot.loadSelection
  let sc ← scope s Pilot.heldOut
  let some (_, t) := sc.answers.find? (fun x => x.2.name == ``BitVec.zero_shiftLeft)
    | throwError "missing witness"
  let env ← getEnv
  let allowed ← closure env t.type.getUsedConstants t.name sc.seen
  let facts := retrieve sc.index t.type
  let some pair := s.support[7]? | throwError "missing eighth pair"
  unless pair == ⟨``Eq.trans, 5, ``congrArg⟩ && facts.contains ``Nat.zero_shiftLeft do
    throwError "witness inputs changed"
  let base : Model := ⟨"base", env, #[]⟩
  let one ← prepare "one" #[pair]
  let others ← prepare "others" (s.support.extract 0 7)
  let full ← prepare "support" s.support
  for m in #[base, one, others, full] do
    for last in [false, true] do
      if last && m.rules.isEmpty then continue
      let result ← testArm m t allowed sc.fixed facts last true 16384 .default
      Pilot.emit "witness" <| Json.mkObj [
        ("arm", toJson m.label), ("last", toJson last), ("result", result)]
  -- 同一题在两侧的独立运行，检查用最大预算一次搜索后截取前缀的计数方法。
  for (m, first) in [(one, 44), (full, 648)] do
    let names := m.rules.map (·.decl.name)
    for budget in [first-1, first] do
      let r ← withEnv m.env <| MetaM.run' (solve t.type sc.fixed facts names false budget .default)
      unless r.stats.probes == budget && r.hit.isSome == (budget == first) do
        throwError "budget prefix changed at {budget}"
      if let some h := r.hit then
        let _ ← certify t allowed m h.proof
