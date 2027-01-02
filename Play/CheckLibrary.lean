import Capacity.Check
import Capacity.Suite

/- 先运行 python3 tools/research.py run profiles。随后只改 candidate 一行，
   用 lake env lean Play/CheckLibrary.lean 查看结果。
   x 是洞，r 是循环，s 是串联，u 缩写 s x x。
   容量四最多可以打包四个内部节点。先检查库长，再用九套最短测试中的第一套筛查。 -/
namespace Garden.Play
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum Garden.Capacity

def candidate := [r (r x), s (r u) x, s x (r u)]

def inspectFour (mixed : List Tree) : String :=
  let ps := series 2 4 ++ mixed
  if ps.length > 24 then
    s!"[超长] 共 {ps.length} 条，容量四的最小库只有 24 条。"
  else match firstMissSuite nineSuites4[0]! ps with
    | none => "[通过] 七套最小库之一，所有规模都达到最佳最坏值。"
    | some t => s!"[反例] {encode t} 需要 {cost ps t} 次，目标为 {worst 4 (size t)} 次。"

-- 第一行是自己的候选，第二行是把默认示例中的双层循环换成三层循环的固定对照。
#eval inspectFour candidate
#eval inspectFour [r (r (r x)), s (r u) x, s x (r u)]

-- 这些固定对照独立于上面可以编辑的 candidate。
#guard (shapes 4).length == 121
#guard nineSuites4[0]!.length == 29
#guard sevenOptima4.all fun ps => (firstMiss 4 ps).isNone
#guard sevenOptima4.all fun ps => (firstMissSuite nineSuites4[0]! ps).isNone
#guard inspectFour [r (r (r x)), s (r u) x, s x (r u)] == "[反例] srrsxxx 需要 7 次，目标为 6 次。"
#guard (inspectFour [x, x, x, x]).startsWith "[超长]"

end Garden.Play
