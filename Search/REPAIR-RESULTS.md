# What changes when the gap is known?

Given the exact place and type of a missing step, local retrieval found
the cited fact for **all four target and source pairs** involving three
distinct stored facts. Only one fact made it into a repair. The base
solver filled those same four gaps by itself.
Across all 44 earlier references, every setup repaired **the same 10
pairs**. The rest of each proof was supplied throughout.

[中文导读](learning.zh-CN.md#如果只挖掉这一步) |
[Plan](REPAIR.md) | [Direct references](CITATION-RESULTS.md) |
[Offline budget explorer](../archive/exhibits/docs/repair.html) (Chinese)

## From the statement to one step

In the original growing search, none of these four pairs appeared
on the corresponding shortlist. Querying the same growing index with
the type of the missing application brought all four into the top eight.

| Given proof | Earlier reference | Local rank in growing | Base repair | Growing repair |
|---|---|---:|---|---|
| `List.destutter_is_chain'` | `List.chain'_nil` | 1 | `of_eq_true`, `Eq.refl` | `List.chain'_nil` |
| `Computation.corec_eq` | `Stream'.tail_cons` | 3 | `Eq.refl` | `Eq.refl` |
| `Stream'.Seq.corec_eq` | `Stream'.tail_cons` | 6 | `Eq.refl` | `Eq.refl` |
| `Stream'.Seq.map_id` | `Stream'.map_id` | 1 | `Eq.refl` | `Eq.refl` |

For the empty-list case the query keys are `List.Chain'` and
`List.nil`. The checked alias for the first result closed it in one
probe. Base needed two. In the last three cases reflexivity already
succeeded on the first probe, before the solver tried the retrieved
facts. The 256-probe run gave each of these visits the same cap.

## All earlier references

We hid one cited name per original proof at a time. A pair is one
target and one earlier source. A repair must replace every selected
application of that name. An identical open expression can share a
replacement. The 44 pairs on 33 targets produced 48 visits per setup.
Pairs on a single target are separate interventions.

**Parent** uses the original base shortlist for the whole statement.
**Local** queries the same base index with the inferred gap type.
**Growing** queries with the same gap type and adds the earlier
reconstructed facts to that index. The last two isolate the effect
of adding the facts at a known gap.

| Sample | Pairs | Visits | Pairs repaired by each | Parent probes | Local probes | Growing probes |
|---|---:|---:|---:|---:|---:|---:|
| All later citations | 44 | 48 | 10 | 9,727 | 9,631 | 9,756 |
| On baseline misses | 43 | 47 | 10 | 9,500 | 9,411 | 9,536 |
| With a stored source | 4 | 4 | 4 | 5 | 5 | 4 |

There were no paired gains or losses in any row. All ten successes
had one visit each. The six other successes involved
`Opposite.op_injective` or `Opposite.unop_injective` in four proofs
about singleton sets. Those general facts had not entered the library.
The solver filled their specific uses with congruence, a hypothesis
introduced inside the gap and, in two cases, symmetry.

Growing retrieved at least one stored fact on 28 visits. It used one
on just the empty-list visit. Relative to local, one visit saved one
probe, six took 126 extra probes combined and 41 were unchanged.
The six costlier repairs had the same successful rule traces. A
change in the number of probes does not measure wall time.

## Budget sensitivity

After seeing the results we inspected shorter prefixes. A budget here
applies separately to **each** gap. The solver stops on success, and
the cap only truncates the search. We checked each successful trace
again at its recorded first success, and failure one probe earlier
whenever that earlier budget is positive. Those checks are outside the
probe totals above.

| Per-gap cap | Parent or local pairs repaired | Growing pairs repaired |
|---|---:|---:|
| 1 | 3 | 4 |
| 2 to 8 | 4 | 4 |
| 9 to 13 | 8 | 4 |
| 14 to 194 | 8 | 8 |
| 195 to 246 | 10 | 8 |
| 247 to 248 | 10 | 9 |
| 249 to 256 | 10 | 10 |

The apparent advantage at one probe depends on the single empty-list
case. These small, related samples are development examples. They
cannot estimate the effect of a new policy on unseen theorems.

## Inspect and reproduce

The first four commands use Python 3.10+ and the [archive](../evidence/search/repair.json.gz).
They validate the [digest](repair.json), match the 44 pairs to the
original audit and recompute the retrieval lists from signature keys.
The smoke test needs Lean 4.12.0. The last command needs the
[external modules](LOCAL-RESULTS.md#inspect-and-reproduce).

```fish
python3 tools/research.py run repair
python3 tools/research.py run repair --check
python3 tools/research.py run repair --json
python3 tools/research.py run repair --name "List.destutter_is_chain'"
python3 tools/research.py run repair --smoke
python3 tools/research.py run repair --recheck $mathlib
```

Lean traverses each original term with its binders open. The given
context can supply parameters in a gap's type. Surrounding proofs do
not enter the menu. The gap itself can introduce local hypotheses.
For each arm the kernel checks the whole modified value against the
unchanged type, then checks it again after expanding fresh aliases.
Unfilled applications remain intact on incomplete pairs. Even on a
successful pair the type and other dependencies may still refer to
the source. A local repair supplies neither a way to find the gap
from scratch nor a new whole-theorem solution.
