# Two finite questions about proof libraries

The first result is proved in Lean for the ordered tree model. The second
uses an exact finite computation and a polynomial argument. Both have
independent Python checks using only the standard library.

## How many tests suffice at capacity four?

Suppose a library has at most 24 extra rules. Each test asks if the minimum
cost on **one** chosen tree meets the full library's worst-case bound at that
size. All tests must be chosen in advance from the 121 trees of sizes 0 through
4. A suite succeeds if every library passing it is optimal at every size.
The budget and the restriction on the available tests matter.

**The minimum is 29 tests. There are exactly nine minimum suites.** In Lean,
[`suite4_lower` and `suite4_min_iff`](../Capacity/SuiteLower.lean) cover all
test lists, including repetitions, up to permutation. For a candidate library,
[`firstMissSuite_iff`](../Capacity/Suite.lean) justifies stopping at the
first failed test. Run `python3 tools/research.py run small_suite` for a second check. Each numbered line lists
the eight mixed tests to add to the 21 pure sequence tests of sizes 2 to 4.

| Take | Tests |
|---|---|
| All 21 | Pure sequence trees of sizes 2, 3 and 4 |
| All six | `srssxxxx`, `srsxsxxx`, `sxrssxxx`, `sxrsxsxx`, `srrsxxx`, `sxrrsxx` |
| One of three | `srsxxsxx`, `ssrsxxxx`, `sxsrsxxx` |
| One of three | `ssxrsxxx`, `ssxxrsxx`, `sxsxrsxx` |

### Why 28 cannot work

For a bad library write down every test that rejects it. Any valid suite
must meet that failure set. The [witness generator](../scripts/analysis/small_suite.py)
constructs 31 explicit libraries and checks them using [the original dynamic
program](../scripts/experiments/controls.py). The first 25 each fail exactly one different test,
forcing the 19 pure size-three and size-four tests and the six mixed tests
in the table. The next four have these failure sets.

| Library | All failures |
|---|---|
| A | `rrsxsxx`, `rsxsxx`, `sxsxx` |
| B | `rrssxxx`, `rssxxx`, `ssxxx` |
| C | the three options in the third row of the table |
| D | the three options in the fourth row |

The 29 sets are pairwise disjoint. A single test can reject at most one of
these 29 libraries. Two more witnesses fail on
`{sxsxrrx, sxsxrx, sxsxx}` and `{ssrrxxx, ssrxxx, ssxxx}` respectively.
At size 29 every choice is already allocated to one of the disjoint blocks.
The extra witnesses force `sxsxx` in A and `ssxxx` in B. This leaves just the
three choices in C times the three choices in D.

The [Lean proof](../Capacity/SuiteLower.lean) only needs the proposed
failure sets to contain all failures, plus a proof that each witness is
outside the seven optimal classes. It reuses bounds on unchanged subtrees
and checks explicit derivations for the remaining cases. The separate
numerical replay checks the exact failure sets.

### Why all nine work

The verifier also computes the inclusion-minimal libraries passing a suite.
For a target tree it lists all ways of matching a root rule and recursively
filling the holes. Each plan records its cost and the **set** of extra rules
it used. Repeated uses cost a call each but occupy only one library slot.
The possible root rules cover every derivation in this grammar. The ordinary
one-node rules are free to include. A leaf always costs one.

Keep only the sets meeting the bound. A library passes this target exactly
when it contains one such set. To add another test, union every current set
with every passing set for that test. Discard supersets of already sufficient
sets and anything exceeding 24 rules. These deletions are safe because union
preserves inclusion and can never reduce cardinality. Pure tests force the
corresponding templates individually, a fact the script also checks.

Only rules of sizes 2 through 4 can affect these tests. Larger rules cannot
match and duplicate entries add no power. For **each** of the nine suites,
this procedure returns exactly the seven [known optimal libraries](../Capacity/FourAll.lean),
each already of length 24. There is no room for extra or repeated rules.
This proves sufficiency by finite computation.

A subtle distinction follows. All minimum suites share 27 tests, but only
25 occur in **every** valid suite. Removing either pure size-two test from
the full set of 121 still leaves exactly the same seven passing libraries.
The verifier checks these two larger suites separately. In Lean,
[`mandatory_validSuite4_iff` and `mandatory_shortestSuite4_iff`](../Capacity/Mandatory.lean)
identify both intersections. To see the idea, omit `sxsxx` from the full
test set. Its 20 remaining pure tests of sizes two to four force 20 rules.
If the omitted pattern were missing from the library too, six one-loop
tests would force at least five further rules. Only four slots are free.
The mirror argument handles `ssxxx`.

## Which ninth rule wins at size eight?

Start with the unique capacity-three library of eight extra rules. Weight
each size-eight tree with $r$ loops by $a^r$ for a real $a \ge 0$, using
$0^0=1$. Choose one of 20 new rules to maximize mean calls saved. Run
`python3 tools/research.py run ninth_thresholds --json` for the integer totals and comparisons.

| Weight | Winners |
|---|---|
| $a=0$ | all 20 |
| $0<a<a_1$ | `srxx`, `sxrx` |
| $a=a_1$ | `srxx`, `sxrx`, `rrx` |
| $a_1<a<a_2$ | `rrx` |
| $a=a_2$ | `rrx`, `rrrx` |
| $a>a_2$ | `rrrx` |

The [enumeration](../scripts/analysis/ninth_rule_d3.py) groups all 41,586 trees by loop count.
With Lean 4.12.0, `python3 tools/research.py run profiles --full` compares the minimum costs
from [Lean](../Capacity/Counts.lean) and Python for each of these trees
in 21 libraries, including the baseline. It also compares all 31 witnesses
on the 121 small trees. This checks the input costs to the polynomial
calculation. The root argument below is on paper.

The denominator is common and positive because 1,430 trees have no loops.
The numerator for each candidate is a polynomial whose coefficient of $a^r$
is the sum saved on those trees. At zero every saving vanishes. Reflection
exchanges `srxx` and `sxrx` while preserving loop count and the base library.
The [checker](../scripts/analysis/ninth_thresholds.py) verifies equality of their vectors and
eliminates 16 candidates by coefficient-wise dominance with at least one
strict inequality.

For the remaining three distinct scores, subtract successive numerators.
After removing factors $a$ and $a^2$ respectively, the differences are

$$
P(a)=-1133-476a+548a^2+2166a^3+1791a^4+550a^5+83a^6+4a^7,
$$

$$
Q(a)=-1380-3246a-2622a^2-846a^3-62a^4+11a^5.
$$

The functions $P(a)/a$ and $Q(a)/a^4$ are strictly increasing for $a>0$.
Every negative power has a negative coefficient and every positive power
has a positive coefficient. Rational evaluation gives opposite signs at
the endpoints of each of these disjoint intervals.

* $0.68808711 < a_1 < 0.68808712$ for the unique positive root of $P$.
* $13.05974002 < a_2 < 13.05974003$ for the unique positive root of $Q$.

This certifies the order for every positive real weight, including both
ties. The two loop-only candidates both save four calls on the all-loop
tree at size eight. It is the next coefficient, from trees with seven
loops, that decides their order for large finite weights.

**One extension beyond the table.** At any fixed size $n \ge 9$, the triple
loop eventually wins as $a$ grows. The all-loop tree gives it
$2\lfloor n/3\rfloor$ savings against $\lfloor n/2\rfloor$ for the double loop
and zero for every other candidate. The first quantity is strictly larger
for $9 \le n \le 14$, and increasing $n$ by six increases the gap by one.
Lean proves [the strict comparison on the all-loop tree](../Capacity/LoopCosts.lean)
for every such $n$. In particular, the triple-loop rule leaves $n \bmod 3$
individual calls for leftover loops. This gives a strictly positive leading
coefficient in each comparison of savings. It
does not give a common threshold in $n$ or count switches at other sizes.

## What if a tree contains just one loop?

For the [seven capacity-four libraries](choice.md), write $c_X$ for the
minimum cost of using library $X$ on the same tree. Lean proves the
[pointwise identities](../Capacity/LoopCosts.lean) $c_C+c_D=c_B+c_E$ and
$c_F=c_G$ on **every** tree with at most one loop, at any size.

The loop, if present, can be the left child of a sequence or its right
child. It cannot occupy both positions. Hence one orientation of mixed
templates is unavailable throughout the tree. Ignoring those templates
leaves two pairs of identical choices among B, C, D and E. F and G differ
only in templates with two loops. The [transfer lemma](../Capacity/Matching.lean)
explains why deleting rules that match nowhere preserves minimum cost.

[Open questions](open-problems.md) | [Capacity-four mean costs](choice.md) | [Tests](../tests/test_finite.py)
