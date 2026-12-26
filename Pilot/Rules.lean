import Pilot.Terms

namespace Pilot
open Lean Meta

/-- 位置表从外层与内层的显式证明项中取参数，包括 Lean 自动填入的参数。 -/
structure Rule where
  pair : Pair
  decl : TheoremVal
  body : Expr
  args : Array Nat
  levels : Array Nat
  deriving Inhabited

private def strip : Expr → Expr
  | .lam _ _ b _ => strip b
  | e => e

/-- 只从两个常量的类型合成通用引理。训练样本仅决定选择哪条边。 -/
def synthesize (p : Pair) (name : Name) : MetaM Rule := withNewMCtxDepth do
  let f ← mkConstWithFreshMVarLevels p.outer
  let g ← mkConstWithFreshMVarLevels p.inner
  let (xs, _, _) ← forallMetaTelescope (← inferType f)
  let (ys, _, result) ← forallMetaTelescope (← inferType g)
  let some hole := xs[p.slot]? | throwError "invalid slot"
  unless ← isDefEq (← inferType hole) result do throwError "incompatible types"
  if ← hole.mvarId!.isAssigned then throwError "assigned slot"
  hole.mvarId!.assign (mkAppN g ys)
  let value ← instantiateMVars (mkAppN f xs)
  -- 连同参数类型中的宇宙层级一起代入，避免生成多余的独立宇宙。
  for id in (← getMVars value) do instantiateMVarDeclMVars id
  let abs ← abstractMVars value
  let body := strip abs.expr
  let inner := body.getAppArgs[p.slot]!
  let actual := body.getAppArgs ++ inner.getAppArgs
  let us := (body.getAppFn.constLevels! ++ inner.getAppFn.constLevels!).toArray
  let mut args := #[]
  for i in [:abs.numMVars] do
    let some pos := actual.findIdx? (· == mkBVar (abs.numMVars - 1 - i))
      | throwError "hidden parameter"
    args := args.push pos
  let mut levels := #[]
  for param in abs.paramNames do
    let some pos := us.findIdx? (· == mkLevelParam param) | throwError "hidden universe"
    levels := levels.push pos
  let decl : TheoremVal := {
    name, levelParams := abs.paramNames.toList, type := ← inferType abs.expr, value := abs.expr
  }
  return ⟨p, decl, body, args, levels⟩

def Rule.expand (r : Rule) (us : List Level) (xs : Array Expr) : Expr :=
  (r.body.instantiateLevelParams r.decl.levelParams us).instantiateRev xs

private def eraseNames (e : Expr) : Expr :=
  bottomUp (fun
    | .forallE _ d b i => .forallE .anonymous d b i
    | .lam _ d b i => .lam .anonymous d b i
    | .letE _ t v b n => .letE .anonymous t v b n
    | other => other) e

/-- 附加实验只擦除绑定名。保留元数据、绑定方式、所有参数和变量指向。 -/
def sameTerm (a b : Expr) (rename := false) : Bool :=
  Expr.equal a b || (rename && a == b && Expr.equal (eraseNames a) (eraseNames b))

def Rule.pack? (r : Rule) (e : Expr) (rename := false) : Option Expr := do
  guard (e.isAppOfArity r.pair.outer r.body.getAppNumArgs)
  let outer := e.getAppArgs
  let inner := outer[r.pair.slot]!
  guard (inner.isAppOfArity r.pair.inner r.body.getAppArgs[r.pair.slot]!.getAppNumArgs)
  let src := outer ++ inner.getAppArgs
  let levels := (e.getAppFn.constLevels! ++ inner.getAppFn.constLevels!).toArray
  let us := (r.levels.map (levels[·]!)).toList
  let args := r.args.map (src[·]!)
  -- 共享参数和依赖参数都必须逐项重建。证明无关性会让单纯的类型比较过宽。
  guard (sameTerm (r.expand us args) e rename)
  return mkAppN (mkConst r.decl.name us) args

def pack (rules : Array Rule) (value : Expr) (rename := false) : Expr :=
  bottomUp (fun e => Id.run do
    if e.isApp then
      for rule in rules do
        if let some term := rule.pack? e rename then return term
    return e) value

def unpack (rules : Array Rule) (value : Expr) : Expr :=
  bottomUp (fun e => Id.run do
    for rule in rules do
      if e.isAppOfArity rule.decl.name rule.args.size then
        return rule.expand e.getAppFn.constLevels! e.getAppArgs
    return e) value

/-- 单独走内核的声明检查接口。返回的新环境只在当前进程中使用。 -/
def checked (env : Environment) (t : TheoremVal) : CoreM Environment := do
  if t.value.hasSorry || t.type.hasSorry then throwError "sorry in {t.name}"
  match env.addDeclCore 0 (.thmDecl t) none with
  | .ok next => return next
  | .error ex => throwKernelException ex

end Pilot
