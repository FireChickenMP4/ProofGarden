# ProofGarden

[![验证](https://github.com/FireChickenMP4/ProofGarden/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/FireChickenMP4/ProofGarden/actions/workflows/verify.yml) · [English](README.md) · [研究索引](docs/README.md)

**基于 Lean 4 的证明复用形式化与实证研究。**

ProofGarden 研究可复用证明模板对推导代价、证明项压缩和有预算证明搜索的影响。仓库包含限定语法下的形式化结果，以及基于 Lean 和 Mathlib 的可复现实验，并非通用自动定理证明器。

研究的核心区分是：压缩已有证明，不等于能在固定搜索预算内找到更多证明。

## 主要结果

- **限定证明语法。** 容量三的 28 个额外模板中选取 8 个即可在每个规模达到完整库的最坏代价；容量四的 118 个候选中，恰有七组最小的 24 个模板库。这些是限定语法中的结论，已通过 Lean 形式化验证。[分类证明](Capacity/README.md)
- **证明项压缩。** 选取八个按覆盖度排序的模板，可折叠 3,005 个留出 Lean 证明项中的 959 个；按出现次数排序则为 109 个。训练集包含 2,644 个 Nat/List 声明。折叠已有证明并不意味着新增搜索覆盖。[实验](Pilot/README.md)
- **有预算证明搜索。** 在 reducible 透明度下，六个 Mathlib 模块优先尝试学习到的模板、每题预算 256 probes，覆盖从 61 降至 51。2,483 个预留 Lean 目标上，五组搜索在 reducible 设置下均解出相同的 10 个，在后来 default 透明度设置下均解出相同的 414 个。[实验](Search/README.md)
- **跨题迁移及分解。** 691 个后续目标中，携带旧证明改变 230 个检索列表，但仍解出相同的 138 个。另一个 1,197 个目标的实验中，分情况搜索新增 3 个解决目标，原有库已可完成这三题。[迁移](Search/CARRY-RESULTS.md) · [分解](Search/CASES-RESULTS.md)

形式化分类针对独立填充子树的显式树形推导，代价为具名规则调用次数，并不计量任意 Lean 证明。实证比较受所用语料、确定性搜索程序、匹配规则与预算约束；probe 是候选尝试次数，而非实际耗时。更多形式化陈述、配对比较及负结果参见[研究索引](docs/README.md)。

[历史技术报告](docs/report.md) · [报告 PDF](docs/ProofGarden.pdf) · [搜索协议](Search/PROTOCOL.md) · [实验记录](Search/README.md)

## 复现

环境：Lean 4.12.0（含 Lake）、Python 3.10+，可选 Node.js 18+ 验证已归档的阅读器。原归档编译器为 Linux x86-64 版本。

```sh
python3 tools/research.py archive
python3 tools/research.py smoke
python3 tools/research.py regular
python3 tools/research.py full
```

archive 核验冻结证据及重算报告；smoke 执行小规模 Lean 验证；regular 为全仓常规复现；full 为代价较高的历史重放。参见[复现指南](docs/reproduce.md)了解各自范围和 Mathlib 独立实验命令。

## 仓库结构

- Capacity、Reuse、Play：限定语法、形式证明和示例。
- Forge、Pilot、Arena、Boundary、Transfer、Search：Lean 实现、实验协议及记录。
- [scripts/](scripts/)：核心、实验、搜索、分析和验证脚本。
- [evidence/](evidence/)：正式归档证据。
- [docs/](docs/)：论文工作稿及方法笔记。
- [tests/](tests/) 与 [tools/](tools/)：测试和统一复现入口。
- [archive/](archive/)：以往展示材料与离线实验台，和研究文档分开维护。

## 研究状态及引用

公开技术报告为历史研究工作材料，并非经过同行评审的出版物。仓库保留对应的形式化陈述、方法及实验记录。AI 助手参与代码、证明和写作。

引用软件请参见 [CITATION.cff](CITATION.cff)，并记录所使用的准确 Git 提交与工具链版本。[贡献指南](CONTRIBUTING.md) · [Apache-2.0](LICENSE)。
