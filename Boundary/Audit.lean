import Lean
import Reuse.Core
import Reuse.Chain
import Reuse.Repeat
import Arena.Model
import Boundary.Minimum

/- 核对导出文件中实际定理的类型、证明项和最少调用数定理的输入。
   只接受本项目生成的显式定理应用树。数学下界由 Minimum.least 给出。 -/
namespace Garden.PlanAudit
open Lean Boundary Boundary.Tree

partial def treeLiteral (e : Expr) : CoreM Tree := do
  let t := e.consumeMData
  if t.isConstOf ``Tree.x then return x
  if t.isAppOfArity ``Tree.r 1 then return r (← treeLiteral t.appArg!)
  if t.isAppOfArity ``Tree.s 2 then
    return s (← treeLiteral t.appFn!.appArg!) (← treeLiteral t.appArg!)
  throwError "预期一个显式操作树"

partial def ruleList (e : Expr) : CoreM (List Tree) := do
  let t := e.consumeMData
  if t.isAppOfArity ``List.nil 1 then return []
  if t.isAppOfArity ``List.cons 3 then
    return (← treeLiteral t.appFn!.appArg!) :: (← ruleList t.appArg!)
  throwError "预期模板列表"

partial def action (e : Expr) (pattern : Bool) : CoreM Tree := do
  let t := e.consumeMData
  if t.isAppOfArity ``Garden.times 3 then return r (← action t.appArg! pattern)
  if t.isAppOfArity ``Garden.follow 3 then
    return s (← action t.appFn!.appArg! pattern) (← action t.appArg! pattern)
  if pattern && t.isBVar then return x
  if !pattern && #[``Garden.pour, ``Garden.exchange, ``Garden.frame, ``Garden.echoList].any
      (fun name => t.isConstOf name) then return x
  throwError "出现模板语法以外的操作"

def goalShape (type : Expr) (pattern : Bool) : CoreM Tree := do
  let goal := type.getForallBody.consumeMData
  unless goal.isAppOfArity ``Garden.Preserves 3 do throwError "预期保持性命题"
  action goal.appArg! pattern

def code : Tree → String
  | x => "x"
  | r a => "r" ++ code a
  | s a b => "s" ++ code a ++ code b

def ruleName : Tree → Name
  | r x => ``Garden.repeat_ok
  | s x x => ``Garden.chain
  | p => Name.str `Garden ("packed_" ++ code p)

def loops : Tree → Nat
  | x => 0
  | r a => 1 + loops a
  | s a b => loops a + loops b

partial def count (ps : List Tree) (goal : Tree) (e : Expr) : CoreM Nat := do
  let t := e.consumeMData
  let some name := t.getAppFn.constName? | throwError "预期显式定理应用"
  if goal == x then
    unless #[``Garden.pour_ok, ``Garden.exchange_ok, ``Garden.frame_ok, ``Garden.echoList_ok].contains name &&
        t.isConst do throwError "单步操作应引用对应事实"
    return 1
  let .thmInfo rule ← getConstInfo name | throwError "预期组合定理"
  let p ← goalShape rule.type true
  unless p != x && (Minimum.library ps).contains p do throwError "调用未列入目录的模式"
  unless name == ruleName p do throwError "组合定理名称与目录不一致"
  let some holes := split p goal | throwError "定理形状与当前操作不符"
  let args := t.getAppArgs
  -- 每个调用携带状态类型、性质、循环次数，以及每个洞的一对操作和证明参数。
  unless args.size == 2 + loops p + 2 * holes.length do throwError "组合定理参数数量与目录不一致"
  let start := if name == ``Garden.repeat_ok then 3 else 2
  for a in args.extract start (start + loops p) do
    unless a.consumeMData.isBVar do throwError "循环次数应来自程序绑定的变量"
  let mut calls := 1
  for sub in holes, proof in args.extract (args.size - holes.length) args.size do
    calls := calls + (← count ps sub proof)
  return calls

partial def body : Expr → Expr
  | .lam _ _ e _ => body e
  | e => e

def audit (proof program rules : Name) (claimed : Nat) : CoreM Unit := do
  let .thmInfo info ← getConstInfo proof | throwError "预期具体定理"
  let .defnInfo literal ← getConstInfo program | throwError "预期具体操作树"
  let .defnInfo menu ← getConstInfo rules | throwError "预期具体目录"
  let ps ← ruleList menu.value
  let t ← treeLiteral literal.value
  unless (← goalShape info.type false) == t do throwError "证书与实际目标的操作树不同"
  let n ← count ps t (body info.value)
  unless n == claimed do throwError "实际定理调用数为 {n}，声明值为 {claimed}"
  unless n == Minimum.cost ps t do throwError "该目录中存在更短推导"
  IO.println s!"CHECKED {proof} {n}"

elab "#verify_plan " proof:ident " with " program:ident " in " rules:ident " calls " n:num : command =>
  Elab.Command.liftCoreM <| audit proof.getId program.getId rules.getId n.getNat

end Garden.PlanAudit
