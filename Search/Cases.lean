import Search.Reach

namespace Search.Cases
open Lean Meta Carry

structure Pivot where
  slot : Nat
  family : Name
  deriving Inhabited, ToJson, BEq

def proofHeads : Array Name := #[``And, ``Or, ``Exists]
def dataHeads : Array Name := #[``List, ``Option, ``Nat, ``Bool, ``Sum, ``Prod, ``Subtype]

/-- 按题面的原始顺序选点。只看句法头和之后的依赖关系，连声明名也无需传入。 -/
def candidates (ty : Expr) (slot := 0) (out : Array Pivot := #[]) : Array Pivot :=
  match ty with
  | .forallE _ domain rest _ =>
    let family := domain.consumeMData.getAppFn.constName?.getD .anonymous
    let ok := proofHeads.contains family || (dataHeads.contains family && rest.hasLooseBVar 0)
    candidates rest (slot+1) (if ok then out.push ⟨slot, family⟩ else out)
  | _ => out

structure Child where
  ctor : Name
  type : Expr
  deriving Inhabited

structure Plan where
  pivots : Array Pivot
  elim : Name
  children : Array Child
  combine : Expr
  deriving Inhabited

/-- 在坐标处截断原命题。之后的参数、前提和结论一起成为消去子的 motive。 -/
def prepare (ty : Expr) (lastChoice := false) : MetaM (Option Plan) := do
  let pivots := candidates ty
  let some picked := pivots[if lastChoice then pivots.size-1 else 0]? | return none
  forallTelescope ty fun xs goal => do
    let some x := xs[picked.slot]? | throwError "binder missing"
    let before := xs.extract 0 picked.slot
    let after ← mkForallFVars (xs.extract (picked.slot+1) xs.size) goal
    let motive ← mkLambdaFVars #[x] after
    let dom := (← inferType x).consumeMData
    let family ← getConstInfoInduct picked.family
    let elim := mkCasesOnName picked.family
    unless dom.getAppFn.isConstOf picked.family && dom.getAppNumArgs == family.numParams &&
        family.numIndices == 0 do throwError "unexpected elimination parameters {picked.family}"
    let lvls := dom.getAppFn.constLevels!
    -- Or 和 Exists 的消去目标限于 Prop，其余的 motive 层级取零。
    let levels := if (← getConstInfo elim).levelParams.length == lvls.length then lvls else .zero :: lvls
    let fn := mkApp2 (mkAppN (mkConst elim levels) dom.getAppArgs) motive x
    let mut ty ← inferType fn
    let mut children : Array Child := #[]
    for ctor in family.ctors do
      let .forallE _ sub tail _ := ty | throwError "missing constructor case {ctor}"
      if tail.hasLooseBVars then throwError "dependent minor premise {ctor}"
      -- 只约去 motive 的应用，保留原来的定义供求解器按同一透明度处理。
      let child ← forallTelescope sub fun fields result =>
        mkForallFVars (before ++ fields) result.headBeta
      if child.hasLooseBVars || child.hasFVar || child.hasMVar then throwError "open child {ctor}"
      children := children.push ⟨ctor, child⟩
      ty := tail
    unless children.size == 1 || children.size == 2 do throwError "unsupported arity"
    let decls := children.map fun c => (c.ctor, fun _ => pure c.type)
    let combine ← withLocalDeclsD decls fun hs =>
      mkLambdaFVars (hs ++ before.push x) (mkAppN fn (hs.map fun h => mkAppN h before))
    if combine.hasFVar || combine.hasMVar || combine.hasLooseBVars then throwError "open eliminator"
    return some ⟨pivots, elim, children, combine⟩

/-- 即便搜索未成功，也要求内核独立核对每一条拆题规则能从分支恢复原命题。 -/
def Plan.verify (p : Plan) (t : ConstantVal) : CoreM Unit := do
  let ty := p.children.foldr (fun c rest => mkForall `part .default c.type rest) t.type
  let _ ← Pilot.checked (← getEnv) {
    name := `Search.CaseRuleCheck, levelParams := t.levelParams, type := ty, value := p.combine }

/-- 允许当前拆题实际引入的构造子和消去子，求解器本身仍沿用原来的候选菜单。 -/
def Plan.extend (p : Plan) (lib : Library) (target : Name) : CoreM Library := do
  let allowed ← closure (← getEnv) (#[p.elim] ++ p.children.map (·.ctor)) target lib.allowed
  return {lib with allowed}

end Search.Cases
