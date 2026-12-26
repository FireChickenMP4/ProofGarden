import Pilot.Bench

open Lean Meta Pilot

-- 用参数化的等式检查宇宙、绑定变量、嵌套替换与共享子项。
theorem chainExample {α : Sort u} {a b c d e : α}
    (ab : a = b) (bc : b = c) (cd : c = d) (de : d = e) : a = e :=
  Eq.trans (Eq.trans (Eq.trans ab bc) cd) de

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let models ← prepareModels
  unless models.all (·.rules.size == 8) do throwError "wrong budget"
  let rule ← synthesize ⟨``Eq.trans, 4, ``Eq.trans⟩ `ChainFold
  let (extended, _) ← auditRule env rule
  let .thmInfo t ← getConstInfo ``chainExample | throwError "missing fixture"
  let packed := pack #[rule] t.value
  let _ ← replay extended t packed
  let orig := count env t.value true
  let post := count extended packed
  unless orig.pairs.getD rule.pair 0 == 2 && orig.size.calls == 3 && post.size.calls == 2 do
    throwError "overlapping pairs"
  unless Expr.equal (unpack #[rule] packed) t.value do throwError "round trip"
  unless !auditBody #[] t.value packed do throwError "unregistered helper"
  let nested := mkApp2 (mkConst ``And.intro) t.value t.value
  let twice := count env nested true
  unless twice.size.calls == 6 && twice.size.tree == 2 * orig.size.tree + 3 &&
      twice.size.dag == orig.size.dag + 3 && twice.pairs.getD rule.pair 0 == 4 do
    throwError "shared expression multiplicity"
  -- 即使有等式连接两个参数，仍要求精确还原各自的语法。
  let bad := { rule with args := rule.args.set! 1 rule.args[2]! }
  unless Expr.equal (pack #[bad] t.value) t.value do throwError "accepted wrong projection"
  let wrong := { rule.decl with type := mkConst ``False }
  if (env.addDeclCore 0 (.thmDecl wrong) none).isOk then throwError "invalid declaration"
  unless eligible? env (mkConst ``Eq.trans) == none do throwError "partial application"
  let a := mkLambda `x .default (mkConst ``Nat) (mkBVar 0)
  let b := mkLambda `y .default (mkConst ``Nat) (mkBVar 0)
  let c := mkLambda `x .implicit (mkConst ``Nat) (mkBVar 0)
  unless !sameTerm a b && sameTerm a b true && !sameTerm a c true do throwError "binder test"
  let hi := Pair.mk ``Eq.trans 4 ``Eq.trans
  let lo := Pair.mk ``Eq.trans 5 ``Eq.symm
  let h : Histogram := (({} : Histogram).insert lo ⟨3, 10⟩).insert hi ⟨4, 4⟩
  let h := h.insert ⟨``Eq.symm, 3, ``Eq.symm⟩ ⟨2, 999⟩
  unless (ranked h Frequency.support).map Prod.fst == #[hi, lo] &&
      (ranked h Frequency.occurrences).map Prod.fst == #[lo, hi] do throwError "wrong rank"
  IO.println "[完成] 内核负例、两组引理、排名、精确还原与共享计数"
