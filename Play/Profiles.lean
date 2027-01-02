import Capacity.Examples
import Capacity.Four

/- 先在仓库根目录运行 python3 tools/research.py run profiles，之后可反复改动下方例子，
   用 lake env lean Play/Profiles.lean 查看结果。x 表示一次原子事实的调用。 -/
namespace Garden.Play
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum Garden.Eight Garden.Capacity

def compare (t : Tree) (libs : List (List Tree)) := libs.map fun lib => cost lib t

-- 每条新增模板可容纳两到三个内部节点。对比同一棵树和同一规模的最坏值。
def nested := r (r x)
#eval compare nested [eight, fixed]
#guard compare nested [eight, fixed] = [3, 2]
#guard compare (s (s x x) x) [eight, fixed] = [4, 4]
#guard worst 3 2 = 4

-- 容量为四时，两种最小库各有擅长的题目。试着交换两次操作的顺序。
def above := compact 0 2
def inside := compact 1 1
def first := r (s x (s x x))
def second := s (r x) x
#eval compare first [above, inside]
#eval compare second [above, inside]
#guard compare first [above, inside] = [4, 5]
#guard compare second [above, inside] = [4, 3]

-- 改动 exampleTree 后重跑最后一条命令，观察前两列与最坏上限的距离。
def exampleTree := s x (r (r (s x x)))
#eval (compare exampleTree [above, inside], worst 4 (size exampleTree))
end Garden.Play
