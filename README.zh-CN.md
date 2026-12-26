# ProofGarden · 今天的证明，明天能用吗？

[English](README.md) | [零基础入门](docs/first-proof.zh-CN.md) | [互动选库](docs/choice.html) | [研究笔记](Capacity/README.md) | [开放问题](docs/open-problems.md)

## 摘要

如果每个规模都要追平完整库最难那道题，至少要保留多少条引理？<br>
我们把证明拆成单步操作、循环和有先后顺序的串联。<br>
模板最多打包三个内部节点时，28 条中只需 8 条。<br>
只有容量四有多种最小选法。从 118 条里挑 24 条，恰好有七种选法。<br>
Lean 4 验证了所有正容量的分类。这里数的是指定语法里的定理调用，搜索耗时和任意 Lean 证明的长度另算。

第一次接触可以先看[水箱例子](docs/first-proof.zh-CN.md)。下载仓库后，用浏览器打开[选库实验](docs/choice.html)，拖动滑块看看循环多了会发生什么。想复验新结论，运行 `python3 profiles.py`，再运行 `lake env lean Play/Profiles.lean`。下面保留最初五轮实验的操作指南。

## 真实证明能折叠吗？

程序从 2,644 道自然数和列表定理中学习组合。按覆盖的定理数挑八条引理，在 3,005 道留出的 Lean 题目中折叠了 959 道。按总出现次数挑，只折叠了 109 道，却省下更多展开引用。换到六个 Mathlib 模块，在 1,745 道题中分别折叠了 296 道和 25 道。

运行 `python3 pilot.py --example`，亲眼看一条证明从 4 次定理引用降到 3 次。这里的八条是实验预算。[从两张纸条开始读懂折叠](Pilot/lesson.zh-CN.md) | [实验数据与方法](Pilot/README.md)

## 离线实验台

**先动一个旋钮。** 下载后打开[选库图](docs/atlas.html)，把题目规模固定在 7。依次输入循环权重 0.01、0.1、0.5 和 2，最省调用的库会从 F 换到 A，再换到 B，最后回到 F。切到“加第九条规则”，固定权重 0.1，在规模 8 和 9 之间来回切换。两道问题都能看到题目分布如何改变选择。

**规模 64 还是太小吗？** 回到容量四，点“试试规模 64，α = 0.6”。眼下 B 的平均调用更少。保持权重不动，只要把规模增大到一定程度，F 就会胜出。[极限证明](docs/long-run.md)给出了原因。这个结论用有理数程序辅助验证，具体从哪个规模开始一直赢仍待确定。

**先打开 [离线实验台](index.html)。** 页面已包含全部数据，无需启动服务。把主动归纳从关闭切换成两层，再到“实验方法”把对比指标从搜索耗时切换成总格数。看看哪一组领先，为什么顺序会变。

也可以从[搜索成本](index.html#arena)开始。每道题给 40 格，用相同的 28 条引理，长模板优先。直接试，原先抽样的 256 题只证明 11 题。尝试前先核对循环和串联的位置，可以证明全部 256 题。下方配对样例默认选用两条引理。打开回文列表 162 原搜索的第 12 格，看它把一个安全操作拆成了哪两步。

**抽样全过之后，去找漏掉的题。** [第五轮](Boundary/README.md)枚举同样大小的 41,586 种形状，找出 8 种超限结构。换两个场景，16 题都要 42 格。保留相同引理，先看子树再安排组合，最慢的一题在第 39 格完成。Lean 还证明了在这套语法下，任何固定排序都有自己的反例。

**[三条引理](Boundary/Minimum.md)解决了另一个问题。** 只要求至多八个内部节点的所有题统一控制在 13 次调用以内，3 条就够，少一条都不行。摘要中的 8 条还必须在每个规模单独达到最好的最坏值。比如七个内部节点时，3 条库最难的题要用 12 次，8 条库只用 11 次。

从一个库存例子出发。补货不会把正库存变成零。把两次补货接起来，第一步交给第二步的是一份“库存依然为正”的证据。如果换成列表，反转之后再插入，能不能把同一个证明拿来用？

```lean
example (n x : Nat) :
    Preserves occupied (times n (follow mirror (push x))) := by
  exact repeat_ok n (chain mirror_ok (push_ok x))
```

这行证明来自本地搜索器给出的建议。把它从右向左读，`mirror_ok` 和 `push_ok` 分别保证非空，`chain` 把两步接起来，`repeat_ok` 把一轮推广到任意轮。两条通用引理都不需要知道列表的元素、库存的单位或加法的规则。

## 先玩五分钟

在 `ProofGarden` 根目录打开终端。准备好 [lean-toolchain](lean-toolchain) 指定的 Lean 4.12.0 和配套的 Lake，确保终端能直接运行 `lean` 和 `lake`。先用第一条命令核对版本。运行实验脚本另需 Python 3.10 以上版本，只用标准库。

```fish
lean --version
lake build
lake env lean Play/Garden.lean
```

1. 打开 [Play/Garden.lean](Play/Garden.lean)。把第二个例子的 `garden? 15` 改成 `garden? 14`，再运行最后一行。你会看到预算不足。把它改回 15，Lean 就能给出证明。
2. 读 [Reuse/Story.lean](Reuse/Story.lean) 的 `debit_refuted`。从 1 扣 1 会变成 0。这里有明确反例，增加预算帮不上忙。
3. 再看 `follow (debit k) (refill 1)`。中途库存可以归零，但补 1 后肯定为正。试图用 `chain` 会要求中间也为正，条件过强。打开 [C 组重放文件](evidence/C.lean)，找到 `proof_repair`，看看最后的证明选了什么。
4. 对 Rattle 的契约更感兴趣，可以直接读 [最大值实验](Play/README.md)。把函数改成恒返回 255，观察验证器究竟接受了什么。
5. 如果另一个项目把循环写成 `List.foldl` 呢？看[第二轮迁移实验](Transfer/README.md)。它给出了 12 个新目标、两条适配证明，以及一个把操作顺序写反仍能通过弱规格的例子。
6. 打开[提取页](index.html#forge)，默认选中 6 个内部节点的第 801 题。看两次 `packed_srxrx` 怎样把 9 次调用缩成 5 次。切到“当前范围最优”，再观察同一道题。可以直接展开独立 Lean 文件，把代码拿到空目录检查。[最优性证明](Play/Optimal.lean)解释了这道题用历史库为什么至少要 5 次调用。

## 自己出一道题

在项目根目录用 `seq(a,b)` 表示先做 a 再做 b，用 `loop(a)` 表示做任意次 a。水量题可用 `pour` 和 `exchange`，回文题可用 `frame` 和 `echoList`。每次出现 `loop` 都引入一个独立的自然数参数。

```fish
python3 compose.py 'loop(seq(loop(pour),loop(exchange)))'
python3 compose.py 'seq(loop(frame),loop(echoList))' --library all --output Example.lean
```

[生成器](compose.py)会在固定语法中选择少用定理调用的组合，提交 Lean 检查。`--library` 可选 `plain`、`history`、`prior`、`trio`、`all`，默认 `history`。导出的文件只需要 Lean 4.12.0，包含所有必要定义和实际用到的模板，已有文件会保留。第一行命令的原证明要调用 6 次定理，规划后只要 4 次。

想核对“4 次已经最少”，运行 `python3 compose.py --certificate --output Certified.lean`。文件同时包含目标证明、所选库的完整模式清单、调用数下界和实际证明项检查。可以把它移到空目录，单独运行 `lean Certified.lean`。

## 目前能说什么

主集有 12 题，来自库存、列表和双计数器三个领域，每个领域各有四种操作结构。另有 3 题专门检查反例、回溯和多余的引理。每题最多 64 格。表内数字是通过 Lean 检查且独立重放成功的主任务数。

| 可用的归纳脚本 | A 基础策略 | B 加六条单步事实 | C 再加两条通用引理 |
|---|---:|---:|---:|
| 不主动归纳 | 3 | 3 | 12 |
| 最多一层 | 9 | 9 | 12 |
| 最多两层 | 12 | 12 | 12 |

**先看最下面一行。** 允许基线做两层归纳后，通过率差距消失了。三组在主任务上分别花了 112、161、126 格。A2 总格数最少，C2 召回次数更多，实际试的脚本最少，搜索也最快。要判断复用有无价值，得说清楚关心的是尝试次数、机器开销，还是读者需要自己重建的推理。

再看第一行。给 C 去掉 `chain`，还剩 9 题能解。去掉 `repeat_ok`，只剩 3 题。C 的 9 道主任务直接引用了 `chain`，其中只有 3 道在移除后失去证明。**证明引用了某个引理，和当前搜索器少了它就解不出来，是两件事。**

第一轮是手工设计的结构化小实验。通用引理由人指定并在 Lean 中证明，搜索器是确定性的。题目与接口一起设计，包含许多结构相似的题。实验程序没有调用或训练语言模型。详见 [实验协议与计量](METHOD.md)。

**再让程序从旧证明里自己选引理。** [第三轮实验](Forge/README.md)从 C 组的 12 份主集证明中提取出两条通用引理。在另两个领域的 21,696 个合成目标中，14,522 份证明用更少的定理调用完成。总调用数下降 8.09%。但固定建库成本后，132 种组合里有 100 种能省下更多调用。旧题常见的结构有用，选库时还要考虑新题长什么样。这些结果只覆盖指定的操作语法。

132 组都已通过 Lean 的共享环境核验。历史库按调用数排第 101，按源码字节排第 42，按证明项节点数排第 87。换一个指标，排第一的组合也会变。可以在提取页切换指标，查看单题、全体和各组名次。

[第四轮](Arena/README.md)把检索和失败尝试也计入预算。换成 8 个内部节点的操作树和两个新领域，历史模板排在原库前面时，40 格内比原库多证明 14 题，却又失去 47 题。在这批题上，筛选策略对通过数的影响超过了两条引理本身。结构筛选是在分析失败之后加的，同一批题用于复测。格数只衡量搜索动作。每题上限提到 96 格后，相同历史库、相同顺序，两种策略都解完 256 题。八轮本机搜索和审计合计中位数从 22.74 秒降至 4.23 秒。

## 跑一遍或从中断处继续

```fish
python3 lab.py
python3 check.py
```

- `lab.py` 和 `check.py` 会优先使用相对项目根目录的 `../../work/lean-4.12.0-linux/bin/lean`，找不到时使用 `PATH`。运行前请确认该位置的工具链可信并与终端版本一致。每组通过搜索、独立重放和审计后写入 `.runs/`。中断后再运行同一命令，完整的组直接复用。修改源码、题库、预算或工具链后会切换断点。
- `check.py` 构建项目、运行测试、验证练习和计量摘要，重跑最初的 11 组与迁移实验，比较[原始结果](evidence/results.json)及普通 Lean 证明。第三轮检查候选库、规划值和样例批次。计时数据随机器和负载波动，另行采样。
grep: warning: stray \ before -
- `python3 check.py --full` 忽略第三、四轮断点，另从头检查全部目标、候选库、搜索轨迹和第五轮边界。还会逐项比对成本并重算规模 64 以内的选库图。机器限速时可能需要两小时左右。要分步运行或断点续跑，见[第三轮说明](Forge/README.md)和[第四轮说明](Arena/README.md)。单独复测第五轮用 `python3 boundary.py`。随附结果记录了 Linux x86_64 的 Lean 4.12.0 正式版，脚本严格比较完整版本字符串。
- 只想检查一组证明可运行 `lake env lean evidence/C.lean`。文件只导入所需定义与引理，脱离搜索器仍能运行。
- 阅读器可由 `python3 reader.py` 从证据重新生成。`python3 reader.py --check` 校验页面与数据一致。若有 Node.js 18+，验收还会检查预算截取、重放文本、导航状态、生成证明和独立文件。打开页面本身无需 Node.js。
- 试试小预算 `python3 lab.py --budget 10 --export .runs/ten`。导出目录须为新目录。改题时复制项目，编辑 [cases.json](cases.json)，保留 `debit` 对照题，用 `python3 lab.py --fresh` 生成新结果。原快照对应原题库。

## 代码从哪里读

| 要看什么 | 入口 |
|---|---|
| 定义和六条领域事实 | [Core](Reuse/Core.lean) 与 [Facts](Reuse/Facts.lean) |
| 两步如何组合，循环如何证明 | [Chain](Reuse/Chain.lean) 与 [Repeat](Reuse/Repeat.lean) |
| 如何找候选、回退、检查是否引用 | [Search](Reuse/Search.lean) |
| 如何隔离分组、保存断点与重放 | [lab.py](lab.py) |
| 如何检验预算曲线、测量同等通过率的成本 | [measure.py](measure.py) |
| 换了表示后怎样接上原来的证明 | [Transfer](Transfer/README.md) |
| 从证明中找模板、生成和测量新证明 | [Forge](Forge/README.md) |
| 如何证明这组规则下已经不能更短 | [Optimal.lean](Play/Optimal.lean) |
| 检索、试错和结构筛选各花多少 | [Arena](Arena/README.md) |
| 固定排列的反例和动态选择的上界 | [Boundary](Boundary/README.md) |
| 自定义最优证书、最小库和实测取舍 | [Minimum](Boundary/Minimum.md) |
| 八条库的唯一性与奇数规模的差距 | [Profile.lean](Boundary/Profile.lean) |
| 任意容量的最坏值与最小库 | [Capacity](Capacity/README.md) |
| 为什么只有容量四例外 | [平局方程](Capacity/NoTie.lean)和[完整分类](Capacity/Classification.lean) |
| 七套库的平均成本与分界 | [计算方法](docs/choice.md)和[逐题核对](profiles.py) |
| 121 道题为何只需查 29 道，第九条引理该选哪条 | [有限验证](docs/finite.md)、[最小测试集](small_suite.py)和[权重分界](ninth_thresholds.py) |
| 怎样比较规模 64 的全部题形，哪些结论适用于任何规模 | [选库图](docs/atlas.html)、[整数递推](docs/horizon.md)和[循环结构定理](Capacity/LoopCosts.lean) |
| 继续增加规模，胜者的出场顺序还会变吗 | [大规模下的稳定性及分界收敛速度](docs/uniform.md) |

工具链准备好后可以离线运行。文件中的 `#probe` 用于本地可信项目，Lean 代码与 Python 代码都可以执行本机操作，请只运行自己信任的源码。引用时请使用 [CITATION.cff](CITATION.cff) 并注明实际运行的 Git 提交。
