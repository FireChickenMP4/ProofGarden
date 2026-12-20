import Lean
import Reuse.Core

open Lean

namespace Garden.Policy

structure Choice where
  -- x 表示子树已经能够闭合，rx 与 sxx 表示留给父节点吸收的一个操作。
  pending : String := "x"
  prefer : Option Name := none
  visits : Nat := 1
  deriving Inhabited

def ready (pattern : String) (visits : Nat) : Choice :=
  {prefer := some (Name.str `Garden ("packed_" ++ pattern)), visits}

/- 只读取操作，不展开具体的水量或回文定义。返回当前节点作为独立目标时的
   首选规则，以及作为子树时是否保留根节点。每次查询都计入重新遍历的节点。 -/
partial def plan (action : Expr) : Choice := Id.run do
  let a := action.consumeMData
  let args := a.getAppArgs
  if a.isAppOfArity ``Garden.times 3 then
    let child := plan args[2]!
    let visits := 1 + child.visits
    if child.pending == "x" then
      return {pending := "rx", prefer := some `Garden.repeat_ok, visits}
    return ready ("r" ++ child.pending) visits
  if a.isAppOfArity ``Garden.follow 3 then
    let left := plan args[1]!
    let right := plan args[2]!
    let visits := 1 + left.visits + right.visits
    if left.pending == "x" && right.pending == "x" then
      return {pending := "sxx", prefer := some `Garden.chain, visits}
    return ready ("s" ++ left.pending ++ right.pending) visits
  return {}

def select (target : Expr) : Choice :=
  if target.isAppOf ``Garden.Preserves then plan target.appArg!
  else {visits := 0}

end Garden.Policy
