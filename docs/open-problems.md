# Open problems

A useful first contribution can be a single tree, a correction to a quantifier, or a paper we should cite. Please include the cost measure and explain which choices the planner can make. [Discussions](https://github.com/FireChickenMP4/ProofGarden/discussions) accepts questions in Chinese and English.

## 1. Which of two optimal libraries would you keep?

**Start here.** With capacity four, `compact 0 2` and `compact 1 1` each use 24 templates. The first wins on `r(s(x,s(x,x)))`. The second wins on `s(r(x),x)`. Reproduce the reversal with [Play/Profiles.lean](../Play/Profiles.lean).

**Question.** Given a distribution over trees, which library has the smaller expected cost? Try the uniform distribution on all ordered trees of each fixed size, then change the probability of loops. Report ties and both directions of improvement. State how you sample shapes. Matching the maximum alone says little about the mean.

## 2. Are there other minimum libraries at capacity four?

[Four.lean](../Capacity/Four.lean) gives two witnesses. It leaves open whether they exhaust the 24-template solutions. A candidate has to contain all 21 pure sequence templates. The remaining three are the interesting part.

A counterexample to one candidate only needs a single tree. A positive answer for a new candidate must cover **every** size. Passing the tests of size at most four is a useful filter.

For a concrete starting point, add `rrx`, `srsxxx` and `sxrsxx` to the 21 pure patterns. This triple survived a Python screen through size eight. Here is the whole check in Python, run from the project root. The witness search prints the first failure, or `None`. The result is finite evidence.

```python
import controls, forge

pool = [w for n in range(2, 5) for w in forge.shapes(n)]
rules = [w for w in pool if "r" not in w] + ["rrx", "srsxxx", "sxrsxx"]
controls.END = 8
cost = controls.costs(controls.build_index(rules), rules)
print(next((w for n in range(1, 9) for w in forge.shapes(n)
            if cost[w] > n + 1 + max(1, (2*n+1)//5)), None))
```

## 3. Formalize the counting bound

[The general argument](../Capacity/README.md) assigns fractional weight to trees with one loop. Lean checks the upper bound for all capacities and independent lower certificates through eight. The general lower bound on the number of mixed templates remains a formalization project.

A small first step is to show that the number of contexts with one distinguished leaf is the number of ordered binary trees multiplied by their leaf count. A second is to formalize the two ways of completing a mixed pattern with one cut. Rational weights can be scaled to integers for a fixed capacity.

## 4. Do mined patterns transfer outside this grammar?

Pick a source of real proofs before tuning the miner. Document the license and freeze a train/test split by project or theorem family. Count how many targets can be represented at all. Include the cost of extracting rules and checking their proofs. Compare against a baseline with a similar budget for induction and simplification.

A useful negative result would show exactly which recurring proof step cannot be expressed with independent holes. Avoid silently dropping unrepresentable targets from the denominator.

[Contribution guide](../CONTRIBUTING.md) | [Technical report](report.md) | [中文入门](first-proof.zh-CN.md)
