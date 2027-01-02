# Open problems

A useful first contribution can be a single tree, a correction to a quantifier, or a paper we should cite. Please include the cost measure and explain which choices the planner can make. [Discussions](https://github.com/FireChickenMP4/ProofGarden/discussions) accepts questions in Chinese and English.

## 1. When does the final order of winners start?

At capacity four, the [seven optimal libraries](../Capacity/FourAll.lean) share the best worst-case cost at every size. Under the uniform distribution on size-eight trees, F has the lowest mean. Increasing the relative weight of loops changes the preferred library twice at that size. The [calculation](choice.md) explains both thresholds.

At size seven, the order is F, A, B, F. At size nine, B wins even at very small positive weights. The [finite-state calculation](horizon.md) gives just one switch, B to F, at every size from 20 through 64. The [uniform argument](uniform.md) proves eventual stability of this order and convergence of the switch at rate $O(1/n)$. Does size 20 already suffice? [Explore the chart](../archive/exhibits/docs/atlas.html).

The [limiting costs](long-run.md) switch winners once near 0.589732.
At weight 0.6, B wins at size 64 and [F eventually wins](limit.md).
Can we give an explicit size after which F keeps winning at this weight?

## 2. How few tests are enough?

[Classification.lean](../Capacity/Classification.lean) proves a finite criterion. If a library uses at most the theoretical minimum number of templates, the small shapes through its capacity suffice to check optimality for every size.

At capacity four the [minimum is 29 tests](finite.md) among the 121 available shapes. Exactly nine minimum suites work. Can one give a formula for other capacities, or a smaller suite using tests above the capacity?

## 3. How much does one more slot buy?

At capacity three, [enumerating all 20 eligible ninth rules](../scripts/analysis/ninth_rule_d3.py) gives a finite answer. Across the 52,465 shapes of sizes zero through eight, the eight-template library costs 563,610 calls. Adding the double loop `rrx` saves 16,617 calls. The runners-up `srxx` and `sxrx` each save 12,243. Giving each size from one through eight equal weight also puts `rrx` first.

At size eight, weighting each shape by α raised to its loop count gives [two exact switches](finite.md), near 0.688087 and 13.059740. There is an extra switch at size nine, but [all sizes from 16 through 64](horizon.md) follow the size-eight order. The [large-size argument](uniform.md) gives the same order eventually. Can we prove it for every size from 16 onward? The savings count calls only. A larger library can require more comparisons during search.

## 4. Do mined patterns transfer outside this grammar?

The [first transfer experiment](../Pilot/README.md) folds pairs of named theorem calls in completed Lean and Mathlib proofs. Counting distinct training theorems reached more targets. Ranking by total occurrences saved more expanded references, but the Mathlib ordering reversed after removing one influential proof.

Can a library selected before search help discover proofs? Freeze the project split and the rule budget before tuning. Count unrepresentable targets, charge extraction and checking, and compare against a baseline with the same budget for induction and simplification.

A useful negative result would show exactly which recurring proof step cannot be expressed with independent holes. Avoid silently dropping unrepresentable targets from the denominator.

[Contribution guide](../CONTRIBUTING.md) | [Technical report](report.md) | [中文入门](first-proof.zh-CN.md)
