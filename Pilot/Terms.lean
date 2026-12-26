import Lean
import Std

/- 只读官方 .olean 中的证明项。所有统计按声明所在模块分组。 -/
namespace Pilot
open Lean

def train : Array Name := #[`Init.Data.Nat, `Init.Data.List]
def heldOut : Array Name := #[
  `Init.Data.Int, `Init.Data.Fin, `Init.Data.Array, `Init.Data.Option,
  `Init.Data.BitVec, `Std.Data.DHashMap, `Std.Data.HashMap, `Std.Data.HashSet]

def family (env : Environment) (root : Name) : Array TheoremVal := Id.run do
  let mut out := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if root.isPrefixOf name then
      for c in data.constants do
        if let .thmInfo t := c then out := out.push t
  return out.qsort fun a b => Name.quickLt a.name b.name

structure Pair where
  outer : Name
  slot : Nat
  inner : Name
  deriving BEq, Hashable, Inhabited, ToJson, FromJson

def Pair.key (p : Pair) : String := s!"{p.outer}/{p.slot}/{p.inner}"

private def arity : Expr → Nat
  | .forallE _ _ b _ => arity b + 1
  | _ => 0

/-- 候选仅取两个完整的公开定理应用。训练和评估共用同一套可选头符号。 -/
def eligible? (env : Environment) (e : Expr) : Option Name := do
  let .const c _ := e.getAppFn | none
  guard (!c.isInternalDetail)
  let some (.thmInfo t) := env.find? c | none
  guard (arity t.type == e.getAppNumArgs)
  let idx ← env.getModuleIdxFor? c
  let mod := env.header.moduleNames[idx.toNat]!
  guard (!heldOut.any (·.isPrefixOf mod))
  return c

def children : Expr → Array Expr
  | .app f a => #[f, a]
  | .lam _ d b _ | .forallE _ d b _ => #[d, b]
  | .letE _ t v b _ => #[t, v, b]
  | .mdata _ b | .proj _ _ b => #[b]
  | _ => #[]

structure Graph where
  ids : ExprStructMap Nat := {}
  nodes : Array Expr := #[]
  deriving Inhabited

private partial def indexTerm (e : Expr) : StateM Graph Unit := do
  if (← get).ids.contains e then return
  for child in children e do indexTerm child
  modify fun g => { ids := g.ids.insert e g.nodes.size, nodes := g.nodes.push e }

structure Size where
  calls : Nat := 0
  tree : Nat := 0
  dag : Nat := 0
  deriving Inhabited, BEq, ToJson

def Size.plus (a b : Size) : Size :=
  ⟨a.calls + b.calls, a.tree + b.tree, a.dag + b.dag⟩

structure Counts where
  size : Size := {}
  pairs : Std.HashMap Pair Nat := {}
  uses : Std.HashMap Name Nat := {}
  deriving Inhabited

/-- 将相同子项合并，再按逆拓扑顺序传播重数，避免直接展开共享证明。 -/
def count (env : Environment) (e : Expr) (mine := false) (helpers : Array Name := #[]) : Counts := Id.run do
  let g := ((indexTerm e).run {}).2
  let mut times := (Array.mkArray g.nodes.size 0).set! (g.nodes.size - 1) 1
  let mut tree := 0
  let mut calls := 0
  let mut pairs : Std.HashMap Pair Nat := {}
  let mut uses : Std.HashMap Name Nat := {}
  for j in [:g.nodes.size] do
    let i := g.nodes.size - 1 - j
    let term := g.nodes[i]!
    let m := times[i]!
    tree := tree + m
    for child in children term do
      let k := g.ids[ExprStructEq.mk child]!
      times := times.set! k (times[k]! + m)
    if let .const name _ := term then
      if let some (.thmInfo _) := env.find? name then
        calls := calls + m
        if helpers.contains name then uses := uses.insert name (uses.getD name 0 + m)
    if mine && term.isApp then
      if let some outer := eligible? env term then
        for arg in term.getAppArgs, slot in [:term.getAppNumArgs] do
          if let some inner := eligible? env arg then
            let key := Pair.mk outer slot inner
            pairs := pairs.insert key (pairs.getD key 0 + m)
  return ⟨⟨calls, tree, g.nodes.size⟩, pairs, uses⟩

/-- 在开放项上做自底向上的纯语法替换。变换只依赖当前表达式，保留绑定结构。 -/
partial def bottomUp (f : Expr → Expr) (term : Expr) : Expr :=
  ((visit term).run {}).1
where
  visit (e : Expr) : StateM (ExprStructMap Expr) Expr := do
    if let some t := (← get)[ExprStructEq.mk e]? then return t
    let t ← match e with
      | .app fn a => pure (e.updateApp! (← visit fn) (← visit a))
      | .lam _ d b _ => pure (e.updateLambdaE! (← visit d) (← visit b))
      | .forallE _ d b _ => pure (e.updateForallE! (← visit d) (← visit b))
      | .letE _ t v b _ => pure (e.updateLet! (← visit t) (← visit v) (← visit b))
      | .mdata _ b => pure (e.updateMData! (← visit b))
      | .proj _ _ b => pure (e.updateProj! (← visit b))
      | _ => pure e
    let t := f t
    modify (·.insert e t)
    return t

end Pilot
