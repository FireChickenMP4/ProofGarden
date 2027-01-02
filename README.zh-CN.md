# ProofGarden · 今天的证明，明天能用吗？

**学到一条新引理以后，究竟会不会真的多解出一道题？**

ProofGarden 是一个基于 Lean 4 的开放研究项目，有两条相互联系但不同的主线：研究最小可复用证明模板库，以及研究在有预算的定理搜索中，学来的引理是否能提高新题覆盖率。

[English](README.md) · [从水箱例子五分钟入门](docs/first-proof.zh-CN.md) · [技术报告](docs/report.md) · [复现指南](docs/reproduce.md) · [离线互动实验台](index.html)

## 已得到的发现

| 研究问题 | 经核验的证据 |
| --- | --- |
| 最小可复用库有多小？ | 在限定的单步、循环、顺序组合语法中，容量三的 28 个候选只需选 8 个；容量四的 118 个候选恰有七种最小 24 个模板的选法。[Lean 分类证明](Capacity/README.md) |
| 学到的捷径能否缩短真实证明？ | 八条模板预算下，按覆盖度选择能折叠 3,005 道留出题中的 959 道，按出现次数选择为 109 道。[折叠实验](Pilot/README.md) |
| 学到的引理会多解新题吗？ | 在 reducible 透明度下，六个 Mathlib 模块先试学到的引理，每题 256 次尝试预算的解题数从 61 降至 51；2,483 道预留 Lean 题中，五组搜索在 reducible 设置下均解出相同的 10 道，在后来 default 透明度设置下均解出相同的 414 道。[搜索实验](Search/README.md) |
| 能否通过旧证明或中间目标获得额外覆盖？ | 691 道后续题中，积累旧证明改变 230 道题的检索候选，却仍解出相同 138 道。另有 1,197 道题的分情况搜索新增 3 道，原库就能获得这些增益。[迁移实验](Search/CARRY-RESULTS.md) · [分情况搜索](Search/CASES-RESULTS.md) |

**为什么负面结果同样重要？** 一个引理可以替换现有证明的部分步骤，却不一定会让有限预算的搜索器找到原来找不到的证明。确定性语料、保留的记录、配对预算和内核复核使两件事能够分开检验。结果不代表其他强搜索器、神经系统或所有 Lean 证明的上限；探测次数也不是运行耗时。

## 动手试试

安装 Lean 4.12.0（含 Lake）、Python 3.10+；可选 Node.js 18+ 验证互动阅读器。与已归档编译器版本比较时使用 Linux x86-64。无需模型 API 或密钥。

```sh
python3 profiles.py
lake env lean Play/Profiles.lean
```

前 3 行输出应为 `[3, 2]`、`[4, 5]`、`[4, 3]`。

也可以直接在本地打开 [离线阅读器](index.html) 和 [互动选库](docs/choice.html)，不需要启动服务器。

## 复现

```sh
python3 tools/research.py archive   # 归档完整性和数字复算
python3 tools/research.py smoke     # 小型 Lean 证明及搜索检查
python3 tools/research.py regular   # 原有全仓常规测试
```

`full` 模式重跑历史完整套件，可能需要一小时以上；并不等于重新采集所有 Mathlib 语料。[复现矩阵](docs/reproduce.md) 列出范围、版本、证据校验与独立真实实验命令。

## 仓库结构

- Capacity、Reuse、Play：语法、形式证明、分类及练习。
- Forge、Pilot：模板学习和真实证明折叠。
- Arena、Boundary：搜索成本与最短证明证书。
- [Search/](Search/README.md)：证明搜索、迁移、分情况及协议与结果。
- [evidence/](evidence/)：归档证据及独立 Lean 证明。
- [docs/](docs/) 与 [index.html](index.html)：技术报告、PDF 和交互实验。
- [tools/research.py](tools/research.py)、[tests/](tests/)：统一复现入口与测试。

根目录原有 Python 实验驱动保持原路径，避免破坏依赖和证据校验。[中文版历史完整指南](README.zh-CN.history.md) 保留了原有实验、详细说明和链接。

## 研究状态

开放研究不等于期刊同行评审，技术报告属于进行中的研究。AI 助手参与了代码、证明和写作；具体结论以归档记录、可复算过程和 Lean 内核检查为依据。

阅读 [方法](METHOD.md)、[开放问题](docs/open-problems.md) 与 [贡献指南](CONTRIBUTING.md)。引用使用 [CITATION.cff](CITATION.cff)，请保存具体 Git 提交与工具链版本。[Apache-2.0](LICENSE)。
