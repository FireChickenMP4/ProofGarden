# ProofGarden

[中文指南](README.zh-CN.md) | [从倒水开始，五分钟读懂](docs/first-proof.zh-CN.md) | [Research notes](Capacity/README.md) | [Open problems](docs/open-problems.md)

## Abstract

How small can a library of reusable lemmas be while matching a full library on the hardest problem of every size?<br>
ProofGarden models a proof as a tree of actions, loops and ordered sequences.<br>
With at most three operations per template, **8 of 28** extra templates suffice, and the minimum set is unique.<br>
At capacity four, **24 of 118** suffice, with at least two different minimum sets.<br>
Lean 4 checks these results for named calls in the explicit grammar. Individual proofs, search time and arbitrary Lean proofs have different costs.

## One example

A transfer between two tanks preserves total water. Repeating that transfer any number of times also preserves it. Nest two loops and the ordinary proof calls three theorems.

```lean
repeat_ok n (repeat_ok m pour_ok)
```

A lemma that handles both loops at once brings the count down to two.

```lean
packed_rrx n m pour_ok
```

The minimum eight-template library omits this shortcut. Why can it still match the full library? At the same size, composing three actions costs at least four calls in either library. That harder example sets the maximum. [Try both cases in Lean](Play/Profiles.lean).

## Reproduce the result

Use the official **Lean 4.12.0** release with Lake, Python 3.10+ and a trusted checkout. The archived experiments compare the full compiler version on Linux x86_64. Python uses the standard library. The runners prefer `../../work/lean-4.12.0-linux/bin/lean` if present, then use `PATH`.

```fish
lean --version
python3 profiles.py
lake env lean Play/Profiles.lean
```

The first three lines from the last command should be `[3, 2]`, `[4, 5]` and `[4, 3]`. Change `exampleTree` to try another tree. To export a self-contained Lean proof and its minimum-call certificate, run the following from the project root if `Nested.lean` does not already exist.

```fish
python3 compose.py 'loop(loop(pour))' --library all --certificate --output Nested.lean
lean Nested.lean
```

The exporter covers five historical libraries. The newer eight-template and capacity-four comparisons are in [Play/Profiles.lean](Play/Profiles.lean).

## Choose a path

| Question | Start here |
|---|---|
| How do the proofs work? | [Technical report](docs/report.md) and [PDF](docs/ProofGarden.pdf) |
| What is the exact worst case at any capacity? | [Counting argument and formal results](Capacity/README.md) |
| How can an algorithm certify that a derivation is shortest? | [Minimum.lean](Boundary/Minimum.lean) and [Audit.lean](Boundary/Audit.lean) |
| How do we extract patterns from old proofs? | [Forge](Forge/README.md) and [the extraction code](Forge/Extract.lean) |
| Do shorter proofs reduce search effort? | [Arena](Arena/README.md) and [bounded search](Boundary/README.md) |
| Where can I explore the data offline? | Open [index.html](index.html) locally after cloning. The Chinese reader covers the original five experiments. |

Run `python3 check.py` for the regular suite. Install Node.js 18+ to include viewer tests. `python3 check.py --full` also replays the larger experiments and compares 1,034,252 minimum costs across four capacity-three libraries. Allow about an hour or more, depending on hardware. Timing samples are checked against the archive.

## Research in progress

The [formal statements](Capacity/README.md) and experimental tables cover a restricted grammar. The broader counting proof for minimum libraries beyond capacity eight is a draft. The experiments use deterministic programs. An AI assistant helped develop the code, proofs and exposition.

Questions and counterexamples are welcome in [Discussions](https://github.com/FireChickenMP4/ProofGarden/discussions). See [Contributing](CONTRIBUTING.md) for checks and how to report a mismatch. Cite the software using [CITATION.cff](CITATION.cff) and record the commit used. [Apache-2.0](LICENSE).
