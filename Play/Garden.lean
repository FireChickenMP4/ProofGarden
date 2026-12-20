import Reuse.Search
import Reuse.Facts
import Reuse.Chain
import Reuse.Repeat

/- 在编辑器里把光标放到 garden?，可以看到 Lean 建议的证明。
   在项目目录运行 lake env lean Play/Garden.lean 也会打印建议。 -/
open Lean Meta Elab Tactic Garden

namespace Garden.Search

elab "garden?" cap:(num)? : tactic => withMainContext <| focus do
  let goal ← getMainGoal
  unless (← getMainTarget).isAppOf ``Garden.Preserves do
    throwError "请先引入外层参数，把目标化成 Preserves P step"
  let budget := cap.map (·.getNat) |>.getD 64
  if budget > 256 then throwError "本练习的预算上限为 256"
  let rules := #[``refill_ok, ``double_ok, ``push_ok, ``mirror_ok,
    ``swap_ok, ``bump_ok, ``chain, ``repeat_ok]
  let facts ← rules.mapM fun n => indexFact n
  let log ← IO.mkRef ({} : Log)
  let ok ← search facts #[] budget log #[]
  let result ← log.get
  unless ok do
    if result.limit then throwError "已用完 {budget} 格预算，仍有目标待证"
    throwError "现有规则在 {result.events.size} 格后用尽。可以找反例或补充证明"
  let proof ← instantiateMVars (.mvar goal)
  if result.script.all (·.startsWith "apply ") then
    Meta.Tactic.TryThis.addExactSuggestion (← getRef) proof
  else
    let parts := result.script.toList.map (·.replace "intro s hs" "intro s _hs")
    let script := "(" ++ String.intercalate "; " parts ++ ")"
    Meta.Tactic.TryThis.addSuggestion (← getRef) { suggestion := script }

end Garden.Search

-- 先猜猜：从补货证明里拿出的两个引理，能帮列表做什么？
theorem mirrorPush (n x : Nat) :
    Preserves occupied (times n (follow mirror (push x))) := by
  garden?

-- 两段循环有各自的计数。试试将 15 改成 14，看搜索停在哪里。
example (n m k : Nat) :
    Preserves balanced (follow (times n swap) (times m (bump k))) := by
  fail_if_success garden? 14
  garden? 15

-- 中途可以归零，最后再补 1 仍然成立。这里会退回到点态证明。
example (k : Nat) : Preserves positive (follow (debit k) (refill 1)) := by
  garden?

-- 预算不足时，上面的命题依然为真。下面的命题则有明确反例。
example : ¬ Preserves positive (debit 1) := by
  have witness : positive 1 := Nat.zero_lt_succ 0
  intro h
  exact Nat.lt_irrefl 0 (h 1 witness)

#print axioms mirrorPush
