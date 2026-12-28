import Search.Carry

namespace Search.CarryChecks
open Lean Meta Carry

/-- 每次只能往前走一格。三步内先走到二，再分别借前一批的证明走到四、六和八。 -/
inductive Step : Nat → Prop where
  | start : Step 0
  | advance {n : Nat} : Step n → Step n.succ

private def problem (n : Nat) : ConstantVal :=
  {name := Name.num `Check.Stage n, levelParams := [], type := mkApp (mkConst ``Step) (mkRawNatLit n)}

theorem hint : True := True.intro
def Uses (_h : True) : Prop := True
theorem dependent : Uses hint := True.intro

private def mustFail (action : CoreM Unit) : CoreM Unit := do
  let ok ← try
    action
    pure true
  catch _ => pure false
  if ok then throwError "invalid proof accepted"

set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let fixed := #[``Step.start, ``Step.advance]
  let seen ← closure env (fixed ++ leaves)
  let sc : Scope := ⟨fixed, {}, seen, #[], #[], 0⟩
  let base ← initial sc
  -- 同批另一题的类型可以含有某个声明名。两种入库顺序应得到相同的可用依赖。
  let make := fun name => do
    let t := (← getConstInfo name).toConstantVal
    return (← Carry.check base seen t (mkConst ``True.intro) #[]).1
  let left ← make ``dependent
  let right ← make ``hint
  for batch in [#[left, right], #[right, left]] do
    let book ← promote base batch
    unless book.allowed.contains ``hint && book.allowed.contains ``Uses do
      throwError "incomplete dependency closure"
    mustFail do
      let _ ← Carry.check book seen right.source (mkConst ``hint) #[]
  mustFail do
    let self := { left.source with name := ``hint }
    let _ ← promote base #[{ left with source := self }]
  let mut growing := base
  let mut seed := base
  for i in [1:5] do
    let t := problem (2*i)
    let a ← attempt sc base t
    let b ← attempt sc seed t
    let c ← attempt sc growing t
    let some f := c.fact | throwError "missing link {i}"
    unless a.fact.isSome == (i == 1) && b.fact.isSome == (i <= 2) &&
        f.ancestors.size == i-1 do
      throwError "incorrect carry depth {i}"
    if i > 1 then
      unless f.ancestors[0]! == (problem (2*i-2)).name do throwError "missing parent"
    let next ← promote growing #[f]
    let some alias := next.aliases.find? t.name | throwError "alias missing"
    unless (env.find? t.name).isNone && (env.find? alias).isNone &&
        expand next (mkConst alias) == f.expanded do
      throwError "unexpected dependencies"
    mustFail do
      let _ ← promote next #[f]
    mustFail do
      let _ ← Carry.check next seen (problem (2*i+10)) (mkConst alias) #[]
    growing := next
    if i == 1 then seed := next
  let poly := (← getConstInfo ``Eq.refl).toConstantVal
  let source := {poly with name := `Check.Poly}
  let f : Fact := ⟨source, mkConst ``Eq.refl (poly.levelParams.map mkLevelParam), #[]⟩
  let next ← promote base #[f]
  let some alias := next.aliases.find? source.name | throwError "missing universe fixture"
  unless expand next (mkConst alias [levelZero]) == mkConst ``Eq.refl [levelZero] do
    throwError "universe parameters not substituted"

end Search.CarryChecks
