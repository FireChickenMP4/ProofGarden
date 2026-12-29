import Search.Carry
import Mathlib.Data.List.EditDistance.Defs
import Mathlib.Data.Part

namespace Search.CaseExamples
open Lean
universe u v w

/-- 拆开可选值后，每一支都只剩按定义相等的两边。 -/
theorem roundTrip {α : Type u} (o : Option α) : (o : Part α).toOption = o := by
  fail_if_success rfl
  cases o <;> rfl

variable {α : Type u} {β : Type v} {δ : Type w} [AddZeroClass δ] [Min δ]
  {C : Levenshtein.Cost α β δ}

theorem insertFirst (y : β) (ys : List β) :
    levenshtein C [] (y :: ys) = C.insert y + levenshtein C [] ys := by
  fail_if_success rfl
  cases ys <;> rfl

theorem suffix (ys : List β) :
    (suffixLevenshtein C [] ys).val = [levenshtein C [] ys] := by
  fail_if_success rfl
  cases ys <;> rfl

-- 手写演示与存档搜索分开。比对两边题面，并检查依赖闭包中是否出现原题。
set_option maxHeartbeats 0 in
run_meta do
  for (demo, original) in [(``roundTrip, ``Part.to_ofOption),
      (``insertFirst, ``levenshtein_nil_cons), (``suffix, ``suffixLevenshtein_nil')] do
    let t := (← getConstInfo demo).toConstantVal
    let old := (← getConstInfo original).toConstantVal
    unless Layer.signature t == Layer.signature old do throwError "statement mismatch {demo}"
    let _ ← closure (← getEnv) #[demo] original

#print axioms roundTrip
#print axioms insertFirst
#print axioms suffix

-- 事后延长三道新增题的原库搜索。分别核对原预算、四倍预算和全部三步路径。
set_option maxHeartbeats 0 in
run_meta do
  let sc ← scope (← Pilot.loadSelection) #[]
  let base ← Carry.initial sc
  for (n, stop) in [(``Part.to_ofOption, 1057), (``levenshtein_nil_cons, 1511),
      (``suffixLevenshtein_nil', 1113)] do
    let t := (← getConstInfo n).toConstantVal
    let names := retrieve base.index t.type
    let orig ← Carry.attempt sc base t
    Pilot.emit "ordinary" <| Json.mkObj [("name", toJson n), ("outcome", orig.row)]
    for budget in [1024, 16384] do
      let r ← solve t.type sc.fixed names #[] false budget .default true
      unless r.hit.isNone && r.wave == 3 && r.stats.probes == min stop budget do
        throwError "ordinary search changed for {n}"

end Search.CaseExamples
