# 保持语义，换一种写法

假设另一个项目用 `batch n f` 表示连续消费 n 次相同的事件，用 `g ∘ f` 表示先 f 再 g。原来的知识库只认识 `times` 和 `follow`。能把已有证明接过来吗？

[Model.lean](Model.lean) 引入两种新状态。第一种要求命中数不超过请求总数。第二种要求列表的全部元素为偶数。每种状态各有两条已经证明的单步事实。两个领域各有六种组合方式，合计 12 个目标。下方五组都要在原目标下重放成功才算解出。

| 转换方式 | 通过 | 普通 Lean 脚本 |
|---|---:|---|
| 直接搜索 | 2/12 | [direct](evidence/direct.lean) |
| 只将函数组合换成 follow | 2/12 | [comp](evidence/comp.lean) |
| 只将 foldl 循环换成 times | 6/12 | [fold](evidence/fold.lean) |
| 两者都换 | 12/12 | [both](evidence/both.lean) |
| 两者都换，移除 chain 和 repeat_ok | 2/12 | [bothWithoutExtras](evidence/bothWithoutExtras.lean) |

## 把两种顺序对齐

`g ∘ f = follow f g` 可以直接用 `rfl`。改写脚本中写了 `comp_eq_follow`，Lean 生成的证明项却可能省去它。这也是为什么实验要从证明项提取依赖。

对于循环，`foldl` 先在输入上执行 f，`times` 最后执行 f。用归纳得到 `times n f (f s) = f (times n f s)`，再把归纳假设用在变化后的起点上。完整证明为 [batch_eq_times](Model.lean)，递归公理为 `Quot.sound`。

[等价性复核](evidence/Equivalence.lean) 比较了完整的状态变换函数。只证明两边保持同一不变量有漏洞。例如先插入零再删表头，与先删表头再插入零，都保持全偶数性质，在空列表上却分别得到空列表和单元素列表。见 `order_matters`。

## 结果能说明多少

- 人指定两条通用转换，Python 按同一个组合结构生成不同的查询。搜索器沿用第一轮的规则、顺序与 64 格上限，不主动做归纳。发生转换时给 `simp only` 预留一格。没有把人工寻找转换的时间计入格数。
- 每个转换目标和原目标都经过 Lean 等价性检查。成功时，把改写和搜索脚本合在一起，独立重放，再检查原目标的证明依赖和公理。双转换组中各有 10 题直接引用了 `chain`、`repeat_ok`，其中 8 题同时引用两者。
- 这里的搜索器按操作符召回引理。结果对命名和表达式结构十分敏感。两种新领域由本项目自行构造，不能外推到真实项目的总体成功率。程序没有自动发现等价桥梁。

在项目根目录运行 `python3 tools/research.py run transfer`，即可重新构建、重放和核对 [原始记录](evidence/transfer.json)。每题的 `record.audit` 针对搜索查询，`record.final` 针对最终业务命题。测试还会故意颠倒操作顺序、删掉必要的改写、误导入已移除的引理，确认这些错误会被发现。
