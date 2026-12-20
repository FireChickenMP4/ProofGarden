# 恒返回 255，能通过最大值验证吗？

在 `ProofGarden` 目录运行下面的 fish 命令。文件只用 Lean 4.12 自带的 Init。

```fish
lean Play/Contracts.lean
```

默认结果为 `(2, 2, 255)`，依次对应输入 `(1, 2)`、`(2, 1)` 和 `(255, 2)`。先看文件末尾的三个 `#guard`，猜猜把 `candidate` 换成 `ceiling` 会怎样。下面的命令只修改送进 Lean 的文本，原文件保持原样。

```fish
string replace 'candidate : Picker := larger' 'candidate : Picker := ceiling' < Play/Contracts.lean | lean --stdin
```

再把命令里的 `ceiling` 换成 `first` 和 `second`。这三个实验各有一条检查报错。

| 候选实现 | 唯一失败的条件 | 一个能暴露问题的输入 |
| --- | --- | --- |
| `ceiling` 恒返回 255 | 结果来自输入 | (1, 2) |
| `first` 只返回左边 | 结果至少和右边一样大 | (1, 2) |
| `second` 只返回右边 | 结果至少和左边一样大 | (2, 1) |

每个反例对**所有输入**都满足另外两条，文件开头的定理证明了这一点。三个条件因此各有用处。

## 三条一起，足够吗？

看 `compare_outputs`。如果实现 f 的结果来自输入，实现 g 的结果大于等于两个输入，就有 `f a b ≤ g a b`。当两者都满足完整契约时，交换 f 与 g 就得到反向不等式。于是每对输入的结果都相等。

`unique` 对任意两个合规实现证明了上述结论，不依赖公理。`larger_ok` 给出一个合规实现，`agrees` 由此把每个合规实现与它逐点联系起来。Lean 4.12 对 `agrees` 列出了标准公理 `propext`。

## 再试一次

试试一个只照顾样例的实现。它在 `a = 1` 时选右边，其余时候选左边。

```fish
string replace 'candidate : Picker := larger' 'candidate : Picker := fun a b => if a = 1 then b else a' < Play/Contracts.lean | lean --stdin
```

三个 `#guard` 都通过。输入 `(3, 4)` 却会返回 3。样例只检查选中的输入，`correct` 里的全称量词要求覆盖每一对输入。
