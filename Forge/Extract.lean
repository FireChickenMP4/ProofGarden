import Lean
import Reuse.Facts
import Reuse.Chain
import Reuse.Repeat

/- 从已检查的证明项取结构。保留组合与循环，把业务单步的证明当作参数。 -/
namespace Forge
open Lean

partial def structureOf (e : Expr) : CoreM String := do
  match e.consumeMData with
  | .lam _ _ body _ => structureOf body
  | t =>
    let args := t.getAppArgs
    let some name := t.getAppFn.constName? | throwError "unexpected expression {t}"
    if name == ``Garden.chain then
      return "s" ++ (← structureOf args[args.size-2]!) ++ (← structureOf args.back)
    if name == ``Garden.repeat_ok then
      return "r" ++ (← structureOf args.back)
    unless #[``Garden.refill_ok, ``Garden.double_ok, ``Garden.mirror_ok, ``Garden.push_ok,
        ``Garden.swap_ok, ``Garden.bump_ok].contains name do
      throwError "unknown proof step {name}"
    return "x"

elab "#structure_of " name:ident : command => do
  let .thmInfo info ← getConstInfo name.getId | throwError "expected theorem"
  let pattern ← Elab.Command.liftCoreM <| structureOf info.value
  IO.println s!"TREE {name.getId} {pattern}"

end Forge
