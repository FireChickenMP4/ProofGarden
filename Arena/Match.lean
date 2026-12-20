import Lean
import Reuse.Core

open Lean Meta

namespace Garden.Match

/- 模板来自已核验的定理结论。只在操作位置比较结构，声明的函数参数可接收任意子树。
   第二个返回值计入洞和失败访问，便于区分检索格数与实际做过的匹配工作。 -/
partial def fits (pattern actual : Expr) : Bool × Nat := Id.run do
  let p := pattern.consumeMData
  let a := actual.consumeMData
  if p.isBVar then return (true, 1)
  let ps := p.getAppArgs
  let ts := a.getAppArgs
  if p.isAppOfArity ``Garden.times 3 && a.isAppOfArity ``Garden.times 3 then
    let (ok, cost) := fits ps[2]! ts[2]!
    return (ok, cost + 1)
  if p.isAppOfArity ``Garden.follow 3 && a.isAppOfArity ``Garden.follow 3 then
    let (ok, left) := fits ps[1]! ts[1]!
    if !ok then return (false, left + 1)
    let (ok, right) := fits ps[2]! ts[2]!
    return (ok, left + right + 1)
  return (false, 1)

def check (name : Name) (target : Expr) : MetaM (Bool × Nat) := do
  if !target.isAppOf ``Garden.Preserves then return (false, 0)
  let info ← getConstInfo name
  let result := info.type.getForallBody
  unless result.isAppOf ``Garden.Preserves do throwError "非保性质定理 {name}"
  return fits result.appArg! target.appArg!

end Garden.Match
