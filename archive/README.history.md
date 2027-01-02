# ProofGarden: The Science of Proof Reuse

[中文指南](README.zh-CN.md) | [从倒水开始，五分钟读懂](docs/first-proof.zh-CN.md) | [选库实验](docs/choice.html) | [Research notes](Capacity/README.md) | [Open problems](docs/open-problems.md)

## Abstract

How small can a library of reusable lemmas be while matching a full library on the hardest problem of every size?<br>
ProofGarden models a proof as a tree of actions, loops and ordered sequences.<br>
With up to three internal nodes per template, **8 of 28** extra templates suffice.<br>
Only capacity four has multiple minimum libraries. **Exactly seven** choices of **24 out of 118** work.<br>
Lean 4 checks the classification at every positive capacity for named calls in this grammar. A shorter proof can still take longer to find.

## Folding real Lean proofs

Which shortcuts travel from one theorem to another? We learned pairs of calls from 2,644 Nat and List proofs. Choosing eight pairs by the number of distinct training theorems let us fold **959 of 3,005** held-out Lean proofs. Choosing by total occurrences reached **109**, yet saved more references overall. A separate test on six Mathlib modules reached **296 of 1,745** versus **25**.

Run `python3 pilot.py --example` to see both forms of `Fin.lt_irrefl`. Lean checks the new proof, and expanding the helper recovers the original term. [Results, controls and limitations](Pilot/README.md) · [中文实验课](Pilot/lesson.zh-CN.md)

## Can the same lemmas help find a proof?

With 256 attempts per statement, putting the eight support-ranked lemmas first reduced solves from **61 to 51** on the six Mathlib modules. Letting Lean unfold more definitions produced one extra solution in the development set at 1,024 attempts. On **2,483** reserved Lean statements, all five searches then solved the same **414**. The one extra Mathlib solution in that setting disappeared as a gain when the baseline could try a previously filtered hypothesis. [Inspect the evidence](Search/README.md) or open the [offline budget explorer](docs/search.html) locally.

On [810 statements from 47 more Mathlib modules](Search/LOCAL-RESULTS.md), with default unfolding and every local proof offered, the five searches solved the same **149** at 256 probes. No combination appeared in a finished proof. On the six earlier modules, changing the hypothesis filter alone brought the baseline from **276 to 295** at that budget.

[Can today's proof help tomorrow?](Search/CARRY-RESULTS.md) We passed verified proofs to later modules. Across 691 later statements, the growing library changed 230 retrieval lists. All three libraries solved the same 138 statements. No finished proof used a newly carried fact.

On 553 unsolved statements, earlier proofs matched [no initial goal](Search/REACH-RESULTS.md) but matched [intermediate goals on 538 statements](Search/BRANCH-RESULTS.md). None finished with direct closers alone. Given the original solutions afterwards, Lean accepted [substitutions in four Mathlib proofs](Search/CITATION-RESULTS.md). The base solver also [filled all four gaps](Search/REPAIR-RESULTS.md). [Try a two-step example](docs/search.html#branch) (Chinese).

What if the searcher chooses the split itself? On [1,197 new Mathlib statements](Search/CASES-RESULTS.md), one case split raised the solve count from **253 to 256** at 256 probes per statement. All three gains came from two modules and worked with the original library. Adding earlier proofs gave no further wins. [Replay the branches](docs/cases.html) (Chinese).

## One example in the tree model

A transfer between two tanks preserves total water. Repeating that transfer any number of times also preserves it. Nest two loops and the ordinary proof calls three theorems.

```lean
repeat_ok n (repeat_ok m pour_ok)
```

A lemma that handles both loops at once brings the count down to two.

```lean
packed_rrx n m pour_ok
```

The minimum eight-template library omits this shortcut. Why can it still match the full library? At the same size, composing three actions costs at least four calls in either library. That harder example sets the maximum. [Try both cases in Lean](Play/Profiles.lean).

**Try the seven libraries.** Open [the offline comparison](docs/choice.html) in a browser after cloning. Each library has the same worst case. Changing how often loops occur changes which library wins on average. The [calculation](docs/choice.md) uses all 41,586 shapes with eight internal nodes.

**Test your own choice.** Edit the three patterns in [CheckLibrary.lean](Play/CheckLibrary.lean). After `python3 profiles.py`, run `lake env lean Play/CheckLibrary.lean`. The checker caps the library at 24 extra rules and tries 29 carefully chosen shapes, stopping at the first failure. Passing certifies every size. Lean proves [why 28 tests cannot suffice](Capacity/SuiteLower.lean) when choosing from the 121 shapes through size four.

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
| Why is four the only exception? | [Catalan equality](Capacity/NoTie.lean) and [classification](Capacity/Classification.lean) |
| Can 29 tests replace 121? Which ninth rule should I add? | [Minimum test suites and exact switches](docs/finite.md) |
| Can the same library win, lose and win again? | [Interactive chart for sizes 2 to 64](docs/atlas.html) and [exact calculation](docs/horizon.md) |
| Can a winner at size 64 still lose in the long run? | [Three reversals](docs/limit.md) and [the limiting winners for all positive weights](docs/long-run.md) |
| Does the order of winners eventually stabilize? | [A uniform large-size argument and the rate of convergence](docs/uniform.md) |
| How can an algorithm certify that a derivation is shortest? | [Minimum.lean](Boundary/Minimum.lean) and [Audit.lean](Boundary/Audit.lean) |
| How do we extract patterns from old proofs? | [Forge](Forge/README.md) and [the extraction code](Forge/Extract.lean) |
| Do shorter proofs reduce search effort? | [Arena](Arena/README.md) and [bounded search](Boundary/README.md) |
| Where can I explore the data offline? | Open [index.html](index.html) locally after cloning. The Chinese reader covers the original five experiments. |

Run `python3 check.py` for the regular suite. Install Node.js 18+ to include viewer tests. `python3 check.py --full` also replays the larger tree experiments, compares 2,278,564 individual cost entries across four replays and rebuilds the chart through size 64. Allow about an hour or more, depending on hardware. Timing samples are checked against the archive. Both suites check the search records and small fixtures. The full suite also replays the BitVec ablation and all Lean targets solved by any arm in each setting. The [folding](Pilot/README.md) and [search](Search/README.md) studies have separate commands for rerunning entire corpora.

## Research in progress

The [formal statements](Capacity/README.md) cover a restricted grammar. The [classification](Capacity/Classification.lean) holds at every size. The [distribution comparison](docs/choice.md) fixes a particular size and sampling model. The workloads are deterministic. AI assistants helped develop the code, proofs and exposition.

Questions and counterexamples are welcome in [Discussions](https://github.com/FireChickenMP4/ProofGarden/discussions). See [Contributing](CONTRIBUTING.md) for checks and how to report a mismatch. Cite the software using [CITATION.cff](CITATION.cff) and record the commit used. [Apache-2.0](LICENSE).
