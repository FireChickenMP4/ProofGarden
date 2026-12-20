# How many templates are necessary?

This note separates the parts checked by Lean from a counting argument on paper. See the [first example in Chinese](../docs/first-proof.zh-CN.md) or the [project overview](../README.md) for motivation.

## Statements and scope

An action is a leaf $x$. A loop $r(t)$ has one child. A sequence $s(a,b)$ has two ordered children. Size counts internal nodes. Each leaf occurrence costs one call. Each application of a nonempty connected root pattern also costs one call, plus the costs of filling its holes independently. The one-node rules are always available. A library supplies extra patterns with 2 through $d$ internal nodes. Call $d$ the capacity.

Let $c_L(t)$ be the least call count in this grammar and $W_L(n)$ the maximum of $c_L$ over all size-$n$ trees. We may plan separately for every tree. A library matches the full library if these maxima agree for every $n$. A match need not minimize the cost of each individual proof.

| Result | Scope | Evidence |
|---|---|---|
| Exact full-library maximum | Every $d\ge1$ and $n\ge0$ | [Lean](Catalog.lean), `catalog_worst` |
| Sufficient family of smaller libraries | Every threshold pair below | [Lean](Library.lean), `compact_worst` |
| All pure sequence patterns are required | Every $d$ | [Lean](Catalog.lean), `mandatory` |
| Minimum library size and uniqueness | $d=3$ | [Lean](../Boundary/Profile.lean), `unique_minimum` |
| Minimum size and at least two different optima | $d=4$ | [Lean](Four.lean), `four_lower`, `four_optima` |
| Minimum size | $5\le d\le8$ | [Lean](Examples.lean), `minimal5` through `minimal8` |
| General minimum-size formula beyond those instances | $d\ge9$ | Counting argument below, pending formalization |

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

At capacity 4 the two choices differ on where to put the loop. Four single-loop trees force a hypothetical two-rule supplement to have exactly the two shapes $s(r(s(x,x)),x)$ and its mirror. These fail on $s(x,r(r(s(x,x))))$, which costs 7 calls against a target of 6. At capacities 5 through 8 the [finite certificates](Examples.lean) give sets of 5, 10, 16 and 30 test trees. Each tree needs a mixed rule, and [no two tests can use the same one](Obstructions.lean). Bitmaps speed up the disjointness check. A collision between different tests would make the certificate fail.

## A general counting argument

**Status.** The following fractional counting argument is a mathematical draft. Lean independently checks the small capacities above and the construction for every capacity. No claim of historical priority is intended.

For $d\ge2$ the proposed minimum number of extra patterns is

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

This consequence is also a paper argument. For $d\ge8$, every genuinely two-sided mixed pattern ($a,b>0$) takes strictly less than one unit of weight. The small-$e$ rows are strict. Equality in the estimate for $e\ge4$ would require $e=4$ and $a=b=1$, hence $d=7$. A full-size single-target pattern also has weight below one. There is no slack in a minimum solution, so every mixed rule there must be one-sided.

For a fixed $i,j$ the targets form a complete bipartite graph on the $A_i$ upper contexts and the $C_j$ lower trees. Each allowed one-sided rule fixes an endpoint. To cover all edges, one side must be selected in full, since omitting a vertex on both sides would miss the edge joining them. Thus a strict inequality in every layer forces the unique minimum set. If a tie occurs, choosing either side in that layer yields two threshold constructions. This conditional statement leaves the arithmetic question of possible ties open.

## Reproduce

From the project root with the pinned Lean release and Python on the path, run `python3 profiles.py`. It compiles the formal proofs, checks the listed axiom dependencies, constructs the small libraries, compares their lengths to independent binary-tree counts, and checks a sample of minimum costs. `python3 profiles.py --full` extends the last comparison to all 258,563 shapes through size 9 for four capacity-3 libraries. Neither command formally verifies the fractional counting argument.

[Open problems](../docs/open-problems.md) · [Contribution guide](../CONTRIBUTING.md)
