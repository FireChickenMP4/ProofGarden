# Open problems

A useful first contribution can be a single tree, a correction to a quantifier, or a paper we should cite. Please include the cost measure and explain which choices the planner can make. [Discussions](https://github.com/FireChickenMP4/ProofGarden/discussions) accepts questions in Chinese and English.

## 1. Does the preferred library stabilize as size grows?

At capacity four, the [seven optimal libraries](../Capacity/FourAll.lean) share the best worst-case cost at every size. Under the uniform distribution on size-eight trees, F has the lowest mean. Increasing the relative weight of loops changes the preferred library twice at that size. The [calculation](choice.md) explains both thresholds.

**Try this.** Run `python3 distribution_d4.py --max-size 9 --json` and compare totals by loop count with size eight. A proof that the same libraries keep winning for every sufficiently large size would require an argument beyond enumeration. A single reversal at another size would already test the conjecture.

## 2. How few tests are enough?

[Classification.lean](../Capacity/Classification.lean) proves a finite criterion. If a library uses at most the theoretical minimum number of templates, the small shapes through its capacity suffice to check optimality for every size.

Can one certify the same result with a much smaller subset of shapes? As a first case, for capacity four try removing one size-four test and look for a list of 24 rules that passes every remaining test but fails on the omitted shape. Preserve the exact order of the two children.

## 3. How much does one more slot buy?

At capacity three, [enumerating all 20 eligible ninth rules](../ninth_rule_d3.py) gives a finite answer. Across the 52,465 shapes of sizes zero through eight, the eight-template library costs 563,610 calls. Adding the double loop `rrx` saves 16,617 calls. The runners-up `srxx` and `sxrx` each save 12,243. Giving each size from one through eight equal weight also puts `rrx` first.

Run `python3 ninth_rule_d3.py` to see how the winner changes at size eight when each shape has weight α raised to its loop count. At α = 0.5 the mirror pair wins, at α = 1 the double loop wins, and at α = 20 the triple loop wins. Where exactly do the winners change for positive α? Do the same rules win at larger sizes? The savings count calls only. A larger library can require more comparisons during search.

## 4. Do mined patterns transfer outside this grammar?

The [first transfer experiment](../Pilot/README.md) folds pairs of named theorem calls in completed Lean and Mathlib proofs. Counting distinct training theorems reached more targets. Ranking by total occurrences saved more expanded references, but the Mathlib ordering reversed after removing one influential proof.

Can a library selected before search help discover proofs? Freeze the project split and the rule budget before tuning. Count unrepresentable targets, charge extraction and checking, and compare against a baseline with the same budget for induction and simplification.

A useful negative result would show exactly which recurring proof step cannot be expressed with independent holes. Avoid silently dropping unrepresentable targets from the denominator.

[Contribution guide](../CONTRIBUTING.md) | [Technical report](report.md) | [中文入门](first-proof.zh-CN.md)
