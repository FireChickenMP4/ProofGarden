# How small can a proof library be?

## A question about reuse

Imagine a verifier that proves an operation keeps a property true. One theorem joins two safe operations. Another repeats a safe operation any number of times. We can save work by packaging common combinations of these two rules into new lemmas. Which combinations are worth keeping?

**Abstract.** We ask for the smallest library that matches a complete library on its hardest target at every size. A target is an ordered tree of actions, loops and sequences. Its cost is the fewest named theorem calls in an explicit derivation. We give a tight worst-case formula for every positive template capacity, and a construction that attains it with far fewer templates. Lean 4 checks the formula and the construction. It also verifies that the minimum set at capacity three has eight members and is unique. Raising the capacity to four changes that conclusion. Two distinct minimum sets of size 24 exist.

### The difference between a maximum and a single proof

Consider two nested loops around one transfer of water between tanks. The transfer preserves the total. Applying the loop theorem twice gives three calls including the transfer fact. A dedicated double-loop rule saves one call.

| Two internal nodes | Eight templates | All 28 |
|---|---:|---:|
| Two nested loops | 3 | 2 |
| Sequence of three actions | 4 | 4 |
| Maximum over all six shapes | 4 | 4 |

Even an ideal rule for the sequence leaves three action facts to pay for. It therefore costs at least four calls. Both libraries reach that ceiling. One does so while omitting the double-loop shortcut.

**Scope.** The grammar is deliberately small. The result concerns explicit derivations with independent subtrees. It leaves open how to select lemmas for unrestricted mathematics, a particular workload or a prover facing a time limit.

## What the checker measures

A tree has one of three forms. An action is a leaf, written `x`. A loop `r(t)` has one child. A sequence `s(a,b)` has two ordered children. Size counts the internal nodes. A loop counts once, regardless of its iteration count.

A pattern is a tree whose leaves are holes. A pattern call consumes the connected group of internal nodes at a matching root, then fills each hole with a fresh derivation. Action facts and pattern calls cost one each, including repeats. The basic single loop and single sequence are always available. Capacity d allows extra patterns of sizes 2 through d.

### From a program to a certificate

The term `repeat_ok n (chain pour_ok exchange_ok)` contains four named calls. The extra pattern `rsxx` packages the loop and sequence, reducing the count to three. This measure charges for using the packaged theorem. Building it is a separate expense.

For a fixed library L, let c(L,t) be the fewest calls for t. The dynamic program tries each matching root pattern, sums the minimum costs at its holes, adds one, then takes the smallest result. A leaf costs one. Every nonempty pattern consumes at least its root, so the subproblems shrink.

**Proof obligation.** A feasible cost is witnessed by a derivation. Optimality also requires ruling out every cheaper derivation. [Minimum.lean](../Boundary/Minimum.lean) proves both directions for this recurrence. For generated certificates, [Audit.lean](../Boundary/Audit.lean) separately checks the explicit theorem names, arguments, nested goals and call count in the generated term.

The model forgets the identities of the actions and loop counts. Lean checks the actual target. The model's lower bound applies only to its own derivations, which exclude semantic shortcuts, new axioms of the grammar, sharing and arbitrary rewriting.

## A tight worst-case bound

Let W(d,n) be the maximum of c(L,t) over all size-n trees when L contains every pattern through capacity d. Each target may choose its own plan. For every positive d, the size-zero tree `x` costs 1. For n greater than zero, Lean verifies the following formula.

**W(d,n) = n + 1 + max(1, floor((2n + 1) / (d + 1))).**

### A witness for the lower bound

Place marks on internal nodes so that every pair is at least d edges apart. A connected block of at most d nodes cannot contain two such marks. Each mark therefore requires a different call.

A binary spine with alternating arm lengths floor((d - 1) / 2) and floor(d / 2) packs k marks into floor((d + 1)k / 2) internal nodes. A zero-length arm marks its attachment point. Take k = floor((2n + 1) / (d + 1)) and pad to size n. The resulting pure binary tree has n + 1 leaves. Even if k is zero, a tree with at least one internal node needs an internal call.

### A construction for the upper bound

Process the tree from the bottom. Keep the block at the current root open. If joining both children and their parent exceeds d, close the larger child. If both children are full, close both. A loop has one child.

The proof tracks the size of the open block and the number of blocks already closed. On even capacities, a split between two half-full children can close one short block. The larger remainder compensates for it. [Cutting.lean](../Capacity/Cutting.lean) proves the bound with this adjustment. [Packing.lean](../Capacity/Packing.lean) constructs the hard tree, which works for every library under the same capacity limit.

## What a minimum library keeps

A pure sequence tree of size n has n + 1 action leaves. For sizes from 2 to d the full library needs just one more call. Every matching library must therefore include the exact shape of every such pure sequence tree.

Now choose p and q with 0 ≤ p ≤ q and p + q = d - 2. Add loops above pure sequence trees of sizes 1 through q. Also take pure sequence trees of sizes 1 through p and insert a loop at any one leaf. These additions suffice for every target size. The [sparse construction](../Capacity/Sparse.lean) retains an alternative fill when absorbing a loop into a parent might be necessary.

| Capacity | Full library | Pure rules | Mixed rules | Minimum total |
|---:|---:|---:|---:|---:|
| 2 | 6 | 2 | 0 | 2 |
| 3 | 28 | 7 | 1 | 8 |
| 4 | 118 | 21 | 3 | 24 |
| 5 | 512 | 63 | 5 | 68 |
| 6 | 2,318 | 195 | 10 | 205 |
| 7 | 10,876 | 624 | 16 | 640 |
| 8 | 52,462 | 2,054 | 30 | 2,084 |

### Where uniqueness breaks

At capacity three, two mirror-image trees force the same eighth rule, a loop over a sequence. At capacity four, (p,q) = (0,2) and (1,1) both work. Trying to keep just two mixed rules forces a pair that fails on `s(x,r(r(s(x,x))))`. It takes seven calls with that pair. The full library guarantees six.

For capacities 5 through 8, the [certificates](../Capacity/Examples.lean) give test trees with disjoint sets of usable mixed rules. Every test forces one different rule. A separate [counting argument](../Capacity/README.md) proposes the general minimum by charging fractional weights to single-loop targets. The general lower bound on library size beyond capacity eight remains a paper argument.

## What the experiments add

### Three, eight or twenty-eight?

At capacity three, a uniform ceiling of 13 calls through size eight requires just three extra templates. Requiring the best ceiling at every size needs eight. For odd n at least three, the three-template library spends one extra call on its worst target. At even sizes its worst value ties the full library.

At size eight the three maxima agree. The sums over all 41,586 ordered shapes still differ.

| Library | Worst calls | Total calls | Mean per tree |
|---|---:|---:|---:|
| Three templates | 13 | 501,831 | 12.07 |
| Eight templates | 13 | 460,446 | 11.07 |
| All 28 | 13 | 392,599 | 9.44 |

These are model costs, with each shape weighted once. Lean and Python agreed on 1,034,252 individual minimum values for four libraries, including a seven-template control, over all shapes of sizes 0 through 9.

### A separate search experiment

In a [search experiment](../Boundary/Minimum.md) on 272 Lean targets from two domains, both planners solved all targets within 40 search actions per target. Moving from three to 28 templates reduced calls in 260 cases and tied in 12. Total calls fell from 3,316 to 2,626 while the modeled number of candidate evaluations rose from 29,900 to 120,660. Neither measure gives elapsed time.

The extra 16 targets were deliberately chosen from failures of an earlier ordering. This comparison illustrates a mechanism. It cannot estimate a success rate on unseen mathematical problems. The eight-template library was evaluated in the shape census, outside that original two-arm search experiment.

## Context and reproducibility

### Related work

With all patterns available, grouping internal nodes into bounded connected blocks is the unit-weight case of a tree partition problem. Kundu and Misra gave a linear algorithm for a given weighted tree [1]. Minimum-cost covering by a dictionary of patterns is also central to instruction selection [2]. These precedents motivate the distinction between solving one instance and choosing a small dictionary for all sizes.

Stitch discovers abstractions that compress a program corpus [3]. REFACTOR learns to extract theorems from Metamath proofs [4]. Proof-Refactor studies modularity and reuse in generated Lean proofs [5]. Here the question is how many explicit templates preserve each size's worst value. The literature comparison is selective. Establishing priority would require a broader review of extremal tree partition and pattern selection results.

### Reproduction

Use the official Linux x86_64 release of Lean 4.12.0 and Python 3.10 or newer. From the repository root, run `python3 profiles.py` to check the theorems. Add `--full` for the complete four-library census. Run `python3 check.py --full` to include historical experiments. Install Node.js 18 or newer for reader checks. Timing samples are verified from the archive.

ProofGarden uses deterministic workloads. AI assistance was used for development and exposition. This working report has not undergone peer review. Cite the [software](../CITATION.cff) and include the Git commit used.

### References

[1] Kundu and Misra. [A Linear Tree Partitioning Algorithm](https://doi.org/10.1137/0206012). 1977.

[2] Aho, Ganapathi and Tjiang. [Code generation using tree matching and dynamic programming](https://doi.org/10.1145/69558.75700). 1989.

[3] Bowers et al. [Top-Down Synthesis for Library Learning](https://arxiv.org/abs/2211.16605). 2022 preprint.

[4] Zhou et al. [REFACTOR: Learning to Extract Theorems from Proofs](https://arxiv.org/abs/2402.17032). 2024 preprint.

[5] Fu et al. [Proof-Refactor: Refactoring Generated Formal Proofs into Modular Artifacts](https://arxiv.org/abs/2606.03743). 2026 preprint.
