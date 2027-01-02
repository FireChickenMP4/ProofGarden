# Which library wins as the workload changes?

[Open the interactive chart](../archive/exhibits/docs/atlas.html) after downloading the repository.
Choose a size and try the weights 0.01, 0.1, 0.5 and 2 at size seven.
The lowest average cost moves from **F to A to B and back to F**.
A measurement at just the first, third and fourth weights would miss A.

We use the same ordered trees and call cost as the [Lean model](../Boundary/Minimum.lean).
A loop or sequence counts as one internal node. At fixed size $n$, give a tree
with $r$ loops weight $a^r$, where $a\ge0$ and $0^0=1$. Every comparison below
uses the full set of shapes of that size. The weight describes a hypothetical
workload. There is no estimate of how often a shape occurs in Lean projects.

## What changes

At capacity four, compare the [seven minimum libraries A through G](choice.md).
They share a worst-case bound for every size. The table lists the libraries
with lowest **mean** cost from small to large positive weight. Adjacent
winners tie at each switch in these rows. Decimal values are approximate.

| Size | Winners in order | Switches |
|---:|---|---|
| 5 | A, F | 0.313253 |
| 7 | F, A, B, F | 0.034323, 0.306002, 0.757555 |
| 8 | A, B, F | 0.007638, 0.814006 |
| 9 | B, F | 0.589640 |
| 19 | A, B, F | 0.038236, 0.661464 |
| 20 | B, F | 0.659427 |
| 64 | B, F | 0.609795 |

At **every integer size from 20 through 64** there is just one switch,
from B to F. At smaller sizes ties can include a library that wins on
neither side. At $n=3,a=1$, B, C, D and F tie, with F winning just below
and B just above. The computation keeps those isolated ties.

For capacity three, add one of the 20 eligible rules to the unique
eight-rule optimum. The two mirror rules `srxx` and `sxrx` tie throughout.
At sizes 6, 9, 12 and 15 a different mirror pair, `rssxxx` and `rsxsxx`,
wins for sufficiently small positive weights. At each size from **16
through 64** the order is `srxx` / `sxrx`, then `rrx`, then `rrrx`.
For instance, at size 64 the switches are near 0.675857 and 10.736685.
At zero all choices in each experiment tie because all trees with positive
weight are pure sequences.

These are finite ranges. The [uniform large-size argument](uniform.md)
establishes the eventual order without determining its starting size.
The [limiting comparison](long-run.md) covers every
positive weight held fixed as size grows. At [three fixed weights](limit.md)
a winner at size 64 eventually loses. The separate [single-loop identities and all-loop result](finite.md)
apply without an upper size cutoff. The chart covers sizes 2 through 64.
Its horizontal axis is logarithmic, from 0.001 to 100. The input also
accepts smaller nonnegative weights. The calculation covers all positive
real weights, including those outside the chart.

## How to count without listing the trees

For a subtree $t$ write $c(t)$ for its minimum cost in the chosen library.
For every proper rooted subpattern $p$ of a library rule, retain the value

$$
s_p(t)=c(t)-\sum_{u\text{ filling a hole of }p} c(u)
$$

when $p$ matches at the root of $t$. Otherwise record a missing value.
Each hole contributes once, even when two fillings are identical.
The hole pattern itself has score zero.

At a loop or sequence node, start with the cost of the immediate children.
For each matching extra rule add up the child scores for its child patterns.
The best such sum, or zero for the ordinary one-node rule, gives

$$
\delta=1-\max\big(0,\text{ all matching sums}\big),\qquad
c(t)=\sum_{\text{children }u}c(u)+\delta.
$$

A matching subpattern's new score is $\delta$ plus its own child-score sum.
A leaf costs one. This proves the recurrence by induction, since every
derivation starts by matching a root rule. An increment can be negative.

If the maximum rule size is $d$, the score of a matching pattern is at
most its internal size, by the one-node bound $\delta\le1$. Hence each
matching sum is at most $d-1$ and $2-d\le\delta\le1$. A matching pattern
of size $k$ has score at least $(2-d)k$ by the same induction. The vector
of scores therefore has finitely many possible values. Starting at the leaf,
close under loops and ordered pairs of states. Merge states only when
applying a loop, or combining with any partner on either side, gives the
same increment and the same successor class. Refine until stable. The 28
libraries here require between three and nine classes each after merging.

For each size and state count trees by loop count using a polynomial.
Adding a loop multiplies by the variable. Combining two children multiplies
their polynomials. For the sum of costs of all pairs, two classes with
counts $N_L,N_R$ and total costs $C_L,C_R$ contribute

$$
C_LN_R+N_LC_R+\delta N_LN_R.
$$

The first two terms can be summed over states before pairing. The last term
uses the transition for each pair. This is the recurrence in [horizon.py](../scripts/analysis/horizon.py).

As an independent count check, remove the $r$ loops. The remaining ordered
binary skeleton has $b=n-r$ sequence nodes and $2b+1$ positions at which
to reinsert chains of loops, including above the root. The multiplicity is

$$
N_{n,r}=\frac{\binom{2b}{b}}{b+1}\binom{2b+r}{r}.
$$

For speed, substitute a power of two exceeding $(2m+1)\sum_r N_{m,r}$
for the variable, where $m$ is the largest requested size. There are at
most $2m+1$ individual calls per tree, and wrapping a tree in a loop injects
each size into the next. Thus every final count and cost coefficient fits
in one digit in this base. Intermediate contributions may be negative.
Only complete nonnegative polynomials are unpacked.

## Certifying every positive weight

The denominator $\sum_r N_{n,r}a^r$ is common and strictly positive. Compare
the integer cost numerators directly. [envelope.py](../scripts/analysis/envelope.py) groups
identical polynomials, then drops any that are coefficientwise worse than
another with at least one strict coefficient. This is strict on the whole
open positive axis.

If two groups remain and their difference starts negative and changes
sign once in coefficient order, divide by the power of the last negative
term. The result increases strictly from a negative value or negative
infinity to positive infinity. This isolates a unique switch. Bisection
with integers returns either its exact value or a rational bracket of
width below $10^{-10}$.

When this test is inconclusive, split the positive axis at 1. For a current
polynomial $P$ with common degree bound $d$, the two children use

$$
(2+x)^dP\big(x/(2+x)\big),\qquad P(1+2x),\quad x>0.
$$

Both preserve order on their respective intervals. Repeat recursively
and compare all surviving choices at every split point. In the coordinate
$t=a/(1+a)$ each split bisects the current interval. If a comparison
remains unresolved after the depth limit, the verifier raises an error.
All comparisons through size 64 finish. This procedure makes no general
promise for polynomials with repeated roots.

## Reproduce

- `python3 tools/research.py run horizon --max-size 9` prints the first sizes and rational brackets.
- `python3 tools/research.py run horizon --json` emits all coefficients, counts, transitions and winners through size 64.
- `python3 tools/research.py run horizon --check` rebuilds the [chart data](../archive/exhibits/docs/atlas-data.js) in memory and checks exact equality. It also compares counts and cost sums with direct enumeration for every library, size and loop count through size eight.
- `node tests/atlas.cjs` checks the independent BigInt evaluation in the viewer, including rational endpoints, ties and size 64.

The [Lean replay](../scripts/core/profiles.py) separately checks the direct Python
costs against individual trees at small sizes. The finite-state algorithm
and interval subdivision are implemented in Python. Their correctness
argument is given above. They have no Lean proof in this repository.

[Open questions](open-problems.md) | [Why the ninth rule changes at size eight](finite.md)
