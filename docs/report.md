# How small can a proof library be?

## A question about reuse

Imagine a verifier that proves an operation keeps a property true. One theorem joins two safe operations. Another repeats a safe operation any number of times. We can save work by packaging common combinations of these two rules into new lemmas. Which combinations are worth keeping?

**Abstract.** How many reusable rules does a proof library need to match the complete library on its hardest target at every size? We count named calls in explicit derivations over ordered trees of actions, loops and sequences. We give an exact worst-case bound and the minimum library size at every positive template capacity. Up to permutation, the minimum library is unique except at capacity four. There, precisely seven sets of 24 rules work. Lean 4 checks these theorems. A separate experiment shows how the best choice among the seven depends on the distribution of targets.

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

For capacities 5 through 8, the [certificates](../Capacity/Examples.lean) give test trees with disjoint sets of usable mixed rules. Every test forces a different rule. [General.lean](../Capacity/General.lean) proves the minimum-size formula for all capacities from two onward. Capacity one needs no extra rules. The two threshold choices at capacity four account for only two of its seven optima.

[FourAll.lean](../Capacity/FourAll.lean) checks the remaining possibilities. Finite lists of states summarize the costs available to a parent. Proving that the list covers a leaf and stays valid after every loop and sequence turns the finite certificates into an upper bound for trees of any size.

## Why four is the exception

Write C(i) for the number of pure ordered binary trees with i internal nodes. Each has i + 1 leaves, giving A(i) = (i + 1) C(i) ways to distinguish one leaf. For d at least two, the minimum library size is the number of pure rules plus the following sum.

**Sum of min(A(i), C(d - 1 - i)) for i = 1 to d - 2.**

### Counting the mixed rules

Fix positive i and j with i + j = d - 1. Put a loop over a size-j binary tree into a distinguished leaf of a size-i tree. Each of the A(i) C(j) targets allows at most two internal calls. One block must contain the loop and a sequence node. Charge its rule a weight of 1 / max(A(i), C(j)). The layer contributes min(A(i), C(j)).

For d at least seven, the [counting proof](../Capacity/README.md) bounds the total weight of any rule by one. From eight onward, a rule spanning both sides of the loop falls strictly short. The remaining choices are the endpoints of a complete bipartite graph in each layer. A cover must contain all endpoints on at least one side. A unique smaller side forces the choice.

### Ruling out a tie

[NoTie.lean](../Capacity/NoTie.lean) proves A(i) = C(j) for positive i only at i = 1 and j = 2. For i at least four, a tie forces j = i + k and 3^k at most m = i + 1. The Catalan recurrence then puts 2m times 4^k times C(i), divided by C(j), strictly between the consecutive integers 2m + 3k and 2m + 3k + 1. A tie would make it an integer.

To see the rounding step, define f(t) by subtracting (2m + 3t) C(i + t) from 2m times 4^t times C(i). Initially f(0) = 0. At n = i + t put g = 4 C(n) - C(n + 1). The recurrence gives (2n + 1) g = 3 C(n + 1) and f(t + 1) = 4 f(t) + (t + 1) g.

For t through k, induction bounds (2i + 1) f(t) by (2t^2 + 4t) C(i + t). For k at least two, 2k^2 + 4k + 2 is at most twice 3^k. For k = 1 use i at least four directly. Thus f(k) lies strictly between zero and C(j).

Small capacities have [separate proofs](../Capacity/MidUnique.lean). The [classification](../Capacity/Classification.lean) also yields a finite test. For a list no longer than the stated minimum, checking the bound on every target through size d suffices for all sizes.

## Seven libraries, three winners

At capacity four all seven sets contain the same 21 pure rules. The [complete list](../Capacity/FourAll.lean) differs in the three remaining slots. At size eight all seven have a worst cost of 12 calls. The table counts each of the 41,586 ordered shapes once.

| ID | Three mixed patterns | Total calls | Mean |
|---|---|---:|---:|
| A | rsxx, rsxsxx, rssxxx | 436,976 | 10.5078 |
| B | rsxx, srxx, sxrx | 431,123 | 10.3670 |
| C | rsxx, srsxxx, sxrx | 436,060 | 10.4857 |
| D | rsxx, srxx, sxrsxx | 436,060 | 10.4857 |
| E | rsxx, srsxxx, sxrsxx | 440,462 | 10.5916 |
| F | rrx, srsxxx, sxrsxx | 429,831 | 10.3360 |
| G | rrsxx, srsxxx, sxrsxx | 436,870 | 10.5052 |

### What makes the winner change?

Give each shape with r loops a weight of a to the power r. At a = 1 every shape is equally likely. F then saves 1,292 calls over B in total. The two tie on 25,382 shapes. F wins on 8,356 and loses on 7,848.

When loops are rare, A wins by packaging a loop above a sequence. B wins in the middle. F gains when nested loops are common enough. At zero only pure sequences remain and all seven tie.

The [calculation](choice.md) groups costs by loop count. Comparing the resulting polynomials leaves two positive crossover points. Their locations are specific to this size and weighting model. Lean and Python agree on 367,255 minimum costs for the seven libraries through size eight. The polynomial comparison uses those data and exact rational checks.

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

Use the official Linux x86_64 release of Lean 4.12.0 and Python 3.10 or newer. Run `python3 tools/research.py run profiles` from the project root to check the theorems. Add `--full` for both shape comparisons. Run `python3 tools/research.py run distribution_d4` for the seven libraries or `python3 tools/research.py run check --full` to include historical experiments. Install Node.js 18 or newer for reader checks. Timing samples are verified from the archive.

ProofGarden uses deterministic workloads. AI assistants helped develop the code, proofs and exposition. This working report has not undergone peer review. Cite the [software](../CITATION.cff) and include the Git commit used.

### References

[1] Kundu and Misra. [A Linear Tree Partitioning Algorithm](https://doi.org/10.1137/0206012). 1977.

[2] Aho, Ganapathi and Tjiang. [Code generation using tree matching and dynamic programming](https://doi.org/10.1145/69558.75700). 1989.

[3] Bowers et al. [Top-Down Synthesis for Library Learning](https://arxiv.org/abs/2211.16605). 2022 preprint.

[4] Zhou et al. [REFACTOR: Learning to Extract Theorems from Proofs](https://arxiv.org/abs/2402.17032). 2024 preprint.

[5] Fu et al. [Proof-Refactor: Refactoring Generated Formal Proofs into Modular Artifacts](https://arxiv.org/abs/2606.03743). 2026 preprint.
