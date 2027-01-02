# How many templates are necessary?

This note explains the Lean-checked counts and classification. Start with the [water-tank example in Chinese](../docs/first-proof.zh-CN.md) or the [project overview](../README.md). The [seven-library comparison](../docs/choice.md) asks a separate question about average cost.

## Statements and scope

An action is a leaf $x$. A loop $r(t)$ has one child. A sequence $s(a,b)$ has two ordered children. Size counts internal nodes. Each leaf occurrence costs one call. Each application of a nonempty connected root pattern also costs one call, plus the costs of filling its holes independently. The one-node rules are always available. A library supplies extra patterns with 2 through $d$ internal nodes. Call $d$ the capacity.

Let $c_L(t)$ be the least call count in this grammar and $W_L(n)$ the maximum of $c_L$ over all size-$n$ trees. We may plan separately for every tree. A library matches the full library if these maxima agree for every $n$. A match need not minimize the cost of each individual proof.

| Result | Scope | Evidence |
|---|---|---|
| Exact full-library maximum | Every $d\ge1$ and $n\ge0$ | [Lean](Catalog.lean), `catalog_worst` |
| Sufficient family of smaller libraries | Every threshold pair below | [Lean](Library.lean), `compact_worst` |
| All pure sequence patterns are required | Every $d$ | [Lean](Catalog.lean), `mandatory` |
| Minimum library size and uniqueness | $d=3$ | [Lean](../Boundary/Profile.lean), `unique_minimum` |
| All seven minimum libraries | $d=4$ | [Lean](FourAll.lean), `four_classification` |
| General minimum-size formula | $d\ge2$ | [Lean](General.lean), `general_lower`, `general_minimal` |
| The only positive-index equality $A_i=C_j$ | $(i,j)=(1,2)$ | [Lean](NoTie.lean), `catalan_tie_iff` |
| Classification up to permutation and finite criterion | Every $d\ge1$ | [Lean](Classification.lean), `classification`, `unique_iff`, `finite_criterion` |
| Executable test and returned witness | Any positive $d$ with length at most $M_d$ | [Lean](Check.lean), `firstMiss_some`, `firstMiss_iff` |

**The exception.** At capacity four exactly seven different minimum libraries work. At every other positive capacity the minimum is unique, including the empty extra library at capacity one. For any list of at most the minimum length, testing the upper bound on every shape of sizes $0$ through $d$ suffices to certify optimality at **all** sizes. The length hypothesis matters. See [the classification](Classification.lean).

The [formal minimum](../Boundary/Minimum.lean) counts named calls in explicit tree derivations. There is no sharing between holes. Reassociation, semantic simplification, arbitrary new theorems and wall time are outside the model.

## The full library

For $d\ge1$, the worst value is $W(0)=1$ and, for $n>0$,

$$
W(n)=n+1+\max\left(1,\left\lfloor\frac{2n+1}{d+1}\right\rfloor\right).
$$

**Why some tree costs this much.** In [Packing.lean](Packing.lean), a template cannot cover two marked internal nodes at distance at least $d$. A spine with alternating side arms of lengths $\lfloor(d-1)/2\rfloor$ and $\lfloor d/2\rfloor$ packs $k$ marks into $\lfloor(d+1)k/2\rfloor$ internal nodes. A zero-length arm marks its attachment point. Set $k=\lfloor(2n+1)/(d+1)\rfloor$ and pad the tree with single sequence nodes. All internal nodes are binary, so there are $n+1$ leaves. A nonempty tree also needs at least one internal call. The same witness works against every capacity-$d$ library.

**Why this suffices.** [Cutting.lean](Cutting.lean) keeps an open root block at each subtree. Join the child blocks with the parent if they fit. On overflow cut the larger child loose, paying one call. If both children have size $d$, close both. A loop has only one child. If a subtree has $n$ internal nodes, $i$ closed blocks and an open block of size $a$, the proof maintains

$$
(d+1)i+2a\le 2n+\delta(a),\qquad i>0\ \Longrightarrow\ (d+1)i+d\le2n.
$$

Here $\delta(a)=1$ only when $d$ is even and $2a>d$, and is zero otherwise. This handles the split of two equal half-capacity children. The second inequality pays for closing the root within the stated bound. A tree with loops has at most $n+1$ leaves.

## Smaller libraries

Write $C_j=\binom{2j}{j}/(j+1)$ for the number of ordered pure binary trees of size $j$. The root split gives the Catalan recurrence $C_0=1$, $C_{j+1}=\sum_{v=0}^j C_v C_{j-v}$. A context is a pure binary tree with one distinguished leaf. There are $A_i=(i+1)C_i$ contexts of size $i$.

For $d\ge2$, choose nonnegative thresholds $p\le q$ with $p+q=d-2$. The [construction](Library.lean) uses three disjoint families.

1. All pure sequence patterns of sizes $2$ through $d$.
2. A loop above a pure sequence tree of size $1$ through $q$.
3. A pure context of size $1$ through $p$ with a loop at the distinguished leaf.

[Sparse.lean](Sparse.lean) proves sufficiency. When the binary block under a loop is small, absorb it into the loop. If closing a larger block leaves too little room in the cost bound, retain a second derivation exposing that loop to a parent. The inequality $p+q=d-2$ guarantees that when the second derivation is needed at the root, its context fits the third family. The proof tracks the alternative through runs of consecutive loops as well as binary joins.

The first family is mandatory. At $2\le n\le d$, a pure sequence tree already spends $n+1$ calls on leaves and has only one call left. Only its exact pattern can cover it in one call.

| Capacity | Full | Pure required | Extra mixed | Minimum | One choice $(p,q)$ |
|---:|---:|---:|---:|---:|---|
| 2 | 6 | 2 | 0 | 2 | (0,0) |
| 3 | 28 | 7 | 1 | 8 | (0,1) |
| 4 | 118 | 21 | 3 | 24 | (0,2) or (1,1) |
| 5 | 512 | 63 | 5 | 68 | (1,2) |
| 6 | 2,318 | 195 | 10 | 205 | (1,3) |
| 7 | 10,876 | 624 | 16 | 640 | (2,3) |
| 8 | 52,462 | 2,054 | 30 | 2,084 | (2,4) |

At capacity 4 the two threshold choices differ on where to put the loop. Four single-loop trees force a hypothetical two-rule supplement to have exactly the two shapes $s(r(s(x,x)),x)$ and its mirror. These fail on $s(x,r(r(s(x,x))))$, which costs 7 calls against a target of 6. At capacities 5 through 8 the [finite certificates](Examples.lean) give sets of 5, 10, 16 and 30 test trees. Each tree needs a mixed rule, and [no two tests can use the same one](Obstructions.lean). Bitmaps speed up the disjointness check. A collision between different tests would make the certificate fail. The [full classification](FourAll.lean) finds five further optima outside this threshold family. [MidUnique.lean](MidUnique.lean) proves uniqueness at capacities 2, 5, 6 and 7.

## A general counting argument

[Catalan.lean](Catalan.lean) counts contexts and proves the Catalan step by a tree bijection. [General.lean](General.lean) scales the fractions below to natural numbers before double counting. The proof uses the product of the layer denominators as a common multiple.

At capacity one, $M_1=0$. For $d\ge2$ the minimum number of extra patterns is

$$
M_d=\sum_{j=2}^{d} C_j+\sum_{i=1}^{d-2} \min\{A_i,C_{d-1-i}\}.
$$

**Upper bound.** Let $p$ be the last index with $A_i\le C_{d-1-i}$, or zero if none. The left side increases and the right side decreases. The qualifying indices form an initial segment. Each satisfies $i<d-1-i$, so $q=d-2-p$ is at least $p$. The two mixed families of the construction have exactly the size of the second sum.

**Lower bound for $d\ge7$.** For each $i,j\ge1$ with $i+j=d-1$, fill the distinguished leaf of a size-$i$ context with a loop over a size-$j$ binary tree. There are $A_i C_j$ distinct targets of this type. Give each weight $1/\max(A_i,C_j)$. The total weight is the second sum.

Every such target has $d$ leaves and a budget of $d+2$ calls. Its internal nodes must form one or two connected blocks. Exactly one block contains the loop. It must also contain a sequence node, since removing the loop alone would leave nonempty parts above and below it. Assign the target's weight to the mixed pattern used there, choosing any one successful derivation.

Fix a mixed pattern with $a$ binary nodes above the loop (including side branches) and $b$ below it. Patterns with multiple loops cannot occur. Put $e=d-1-a-b$. If $e=0$, the pattern covers only its own target. Otherwise the second block contains all $e$ missing nodes, all binary. Count the possible completions.

- **Below.** For $a>0$, attach a size-$e$ tree at one of $b+1$ lower holes. Its weight contribution is at most $U=(b+1)C_e/\max(A_a,C_{b+e})$. Set $U=0$ if $a=0$.
- **Above.** For $b>0$, attach a size-$e$ tree at any of the $a$ ordinary upper holes, or put the entire mixed pattern in a size-$e$ context. The resulting bound is $V=(a+e+1)C_e/\max(A_{a+e},C_b)$. Set $V=0$ if $b=0$.

This accounts for either orientation of the cut. Counting a completion more than once only increases the upper bound. For $a=0$ or $b=0$, the one surviving term is at most 1 by inspection. For $a,b>0$,

$$
U\le\frac{(b+1)C_e}{C_{b+e}},\qquad
V\le\frac{C_e}{C_{a+e}}.
$$

The first bound decreases with $b$ and the second with $a$, by $C_{m+1}/C_m=(4m+2)/(m+2)$. When $e\ge4$, their sum is at most $3C_e/C_{e+1}=3(e+2)/(4e+2)\le1$. For the remaining cases use $a+b+e\ge6$.

| $e$ | Condition | Bound for $U$ | Bound for $V$ |
|---:|---|---:|---:|
| 3 | $b\ge2$ | $15/42$ | $5/14$ |
| 3 | $b=1$, $a\ge2$ | $10/14$ | $5/42$ |
| 2 | $b\ge2$ | $6/14$ | $2/5$ |
| 2 | $b=1$, $a\ge3$ | $4/5$ | $2/42$ |
| 1 | $b\ge3$ | $4/14$ | $1/2$ |
| 1 | $b=2$, $a\ge3$ | $3/5$ | $1/14$ |
| 1 | $b=1$, $a\ge4$ | $2/70$ | $1/42$ |

The last row uses $A_a\ge A_4=70$ in the original denominator for $U$. Each row gives $U+V\le1$. Each mixed pattern therefore takes at most one unit of weight. Adding the mandatory pure patterns proves the bound. Capacities below 7 follow from the small cases above. Capacity 1 requires no extra templates.

### When does the formula force a unique choice?

For $d\ge8$, every genuinely two-sided mixed pattern ($a,b>0$) takes strictly less than one unit of weight. The small-$e$ rows are strict. Equality in the estimate for $e\ge4$ would require $e=4$ and $a=b=1$, hence $d=7$. A full-size single-target pattern also has weight below one. There is no slack in a minimum solution, so every mixed rule there must be one-sided.

For a fixed $i,j$ the targets form a complete bipartite graph on the $A_i$ upper contexts and the $C_j$ lower trees. Each allowed one-sided rule fixes an endpoint. To cover all edges, one side must be selected in full, since omitting a vertex on both sides would miss the edge joining them. Thus a strict inequality in every layer forces the unique minimum set. This is the role of `general_unique_no_tie` in [General.lean](General.lean).

### The only tie

For $i\ge1$, [NoTie.lean](NoTie.lean) proves that $(i+1)C_i=C_j$ holds exactly when $(i,j)=(1,2)$. The tie belongs to $d=i+j+1=4$. For $d\ge8$ this removes the hypothesis in the preceding argument. The five extra optima at capacity four require a separate analysis because the strict weight estimates only apply at larger capacities.

Here is the arithmetic. A tie forces $j>i$. Check $i=1,2,3$ using the values $1,2,5,14,42$ and strict growth. Otherwise set $m=i+1$ and $j=i+k$, with $k>0$. Each Catalan ratio from $i\ge4$ is at least three. Under the tie hypothesis, $3^k\le m$.

For $0\le t\le k$, write

$$
2m\,4^t C_i=(2m+3t)C_{i+t}+f_t.
$$

Set $u=2i+1$ and $B_t=2t^2+4t$. We have $B_t<u$ throughout. For $k=1$ this follows from $i\ge4$. For $k\ge2$, induction gives $B_k+2\le 2\cdot3^k\le2m$.

Start with $f_0=0$. Put $n=i+t$ and $g=4C_n-C_{n+1}$. The Catalan step gives $(2n+1)g=3C_{n+1}$, so $g>0$ and $ug\le3C_{n+1}$. Substitution gives

$$
f_{t+1}=4f_t+(t+1)g.
$$

In particular $f_t>0$ for $t>0$. Inductively $uf_t\le B_t C_n$, since the next step satisfies

$$
uf_{t+1}\le B_t(C_{n+1}+g)+3(t+1)C_{n+1}
\le (B_t+3+3(t+1))C_{n+1}\le B_{t+1}C_{n+1}.
$$

Hence $0<f_k<C_j$. Under a tie, $C_j=m C_i$ divides the left side of the defining equation for $f_k$. This is impossible with a strictly positive remainder below $C_j$.

### Why testing small shapes can suffice

At the minimum length the lower-bound proof already forces the list into one of the classified permutation classes using only targets through size $d$. Each class has a separate all-size upper-bound proof. This gives the finite criterion. It gives no such guarantee for a longer list or for a sample of the small shapes.

[Try a list of three extra mixed patterns](../Play/CheckLibrary.lean) at capacity four. After `python3 tools/research.py run profiles`, run `lake env lean Play/CheckLibrary.lean`. Changing one rule in the supplied library makes it fail on `srrsxxx`. The checker uses the first of [nine suites of 29 tests](Suite.lean). Each works for every library of length at most 24. Among suites drawn in advance from the 121 trees through size four, [29 is necessary and the nine are exhaustive up to permutation](SuiteLower.lean). See the [disjoint failure sets](../docs/finite.md) for a short explanation.

## Reproduce

From the project root with the pinned Lean release and Python on the path, run `python3 tools/research.py run profiles`. It rebuilds the formal proofs, audits the listed axioms, checks the counts of small libraries, and compares minimum costs on small trees. It also checks all nine suites and 31 lower-bound witnesses against Python. `python3 tools/research.py run profiles --full` checks each of 258,563 shapes through size nine for four capacity-three libraries, 52,465 shapes through size eight for all seven capacity-four optima, and 41,586 size-eight shapes for the baseline and each possible ninth rule. These comparisons test the implementations. The worst-case theorems quantify over every size.

[Open problems](../docs/open-problems.md) · [Contribution guide](../CONTRIBUTING.md)
