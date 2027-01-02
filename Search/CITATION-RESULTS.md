# Did the earlier facts occur in the recorded proofs?

**Yes, on 4 of 553 baseline misses.** The original Mathlib proofs
directly mention three earlier theorems that our searcher had proved
independently. In all four cases Lean accepted the recorded proof after
substituting the reconstructed facts, and again after expanding them.
We supplied the rest of each proof. **This gives zero new search wins.**

[中文导读](learning.zh-CN.md#翻开原解以后) |
[Audit plan](CITATIONS.md) | [Search](CARRY-RESULTS.md) |
[Branch experiment](BRANCH-RESULTS.md) | [Filling the gaps](REPAIR-RESULTS.md)

## One empty list

`List.destutter_is_chain'` checks a property of adjacent elements after
processing a list. Mathlib separates empty lists from nonempty ones.
The empty case uses `List.chain'_nil`. With no adjacent pair to check,
it is already done. Our searcher had proved that fact in round 2. It
never reached a matching use of it in the recorded branches for the
round 3 statement. The nonempty case invokes a different theorem,
`List.destutter'_is_chain'`, in the target's own module. The searcher
did not have that theorem in its menu.

| Round | Recorded proof | Earlier fact replaced | Steps that reconstructed the fact |
|---|---|---|---|
| 3 | `List.destutter_is_chain'` | `List.chain'_nil` | `of_eq_true`, `Eq.refl` |
| 3 | `Computation.corec_eq` | `Stream'.tail_cons` | `Eq.refl` |
| 4 | `Stream'.Seq.corec_eq` | `Stream'.tail_cons` | `Eq.refl` |
| 4 | `Stream'.Seq.map_id` | `Stream'.map_id` | `Eq.refl` |

All three facts came from round 2. **Zero of the four pairs** occurred
in the growing search's lists of up to eight candidates for the
corresponding statement. Even when we bypassed retrieval and tried every stored fact
at the [recorded intermediate goals](BRANCH-RESULTS.md), none of these
exact target and source pairs matched. A different stored fact could
match elsewhere on the same statement. The earlier **538** counts
statements with *any* match.

## Which comparisons were possible?

A pair counts one target and one exact declaration name appearing
anywhere in its recorded proof term. Repeated occurrences count once.
The catalogue contains 1,510 eligible names in 64 modules before removing
77 overlaps. No earlier excluded name occurred. The table shows **pairs
/ distinct targets**. Each row includes only the retained later targets.

| Round | Targets | Earlier | Earlier and stored | Baseline misses | Earlier on misses | Earlier and stored on misses |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 453 | 21 / 13 | 0 / 0 | 368 | 21 / 13 | 0 / 0 |
| 3 | 158 | 10 / 8 | 2 / 2 | 130 | 9 / 7 | 2 / 2 |
| 4 | 80 | 13 / 12 | 2 / 2 | 55 | 13 / 12 | 2 / 2 |
| Total | 691 | 44 / 33 | 4 / 4 | 553 | 43 / 32 | 4 / 4 |

Of the 43 earlier pairs on misses, 39 on 30 targets referred to facts
the search had not reconstructed. Two targets occur in both groups.
Across all 691 statements the 44 pairs use 27 distinct earlier facts.
Just one earlier name also occurs in the statement type, `Nat.find_spec`
in `Fin.nat_find_mem_find`. It was outside the stored set. There were
no other statement-type edges into the catalogue.

The original authors could only refer to imported modules and their
own work so far. The searcher saw the whole earlier library. Among
the 104,008 target and stored fact combinations, only 13,871 were from
modules the target imported directly or indirectly. These covered 417
targets. On misses the corresponding numbers are 10,753 of 82,519,
covering 335 targets. Of 677 stored entries in growing retrieval lists,
91 followed the original imports. On misses this drops to 60 of 483.
These are exposure counts, with no assertion of relevance.

Within the same module there were 764 pairs on 384 targets, including
749 on 370 misses. The split deliberately withholds the entire round.
This is a different pool of possible facts, with different availability
and ordering. Comparing raw counts cannot measure the effect of adding
those facts to search.

## What was verified?

We froze the search results before reading the recorded answers for
this audit. In separate Lean processes, we rebuilt the earlier libraries
from their statements and checked the original values of all 691
theorems under fresh names. For each direct stored reference we preserved
its universe arguments and replaced every occurrence by the checked
alias. We checked the modified value against the unchanged type, then
expanded the aliases and checked again in the original environment.
None of the replaced names remained directly in the expanded values.
Other references, including helpers in the original module, were allowed.

This counts constants even in implicit arguments and annotations. It
misses uses hidden behind other definitions or auxiliary proofs. A
reference does not establish necessity. Absence does not preclude a
different proof. These cases can guide further development. They cannot
serve as fresh evaluation data for a strategy learned from them.

## Inspect and reproduce

With Python 3.10+ the first four commands read the pinned
[archive](../evidence/search/citations.json.gz), check its
[digest](citations.json), and recompute the intersections. The name
view prints the two sets and the replacement record. Individual term
hashes are Lean diagnostics. The SHA-256 covers the canonical JSON.

```fish
python3 tools/research.py run citations
python3 tools/research.py run citations --check
python3 tools/research.py run citations --json
python3 tools/research.py run citations --name "List.destutter_is_chain'"
python3 tools/research.py run citations --smoke
python3 tools/research.py run citations --recheck $mathlib
```

The smoke test needs Lean 4.12.0 and no external library. For the last
command, [prepare the four rounds](LOCAL-RESULTS.md#inspect-and-reproduce).
It checks the selected imports against source and compiled headers, then
regenerates and compares every row. Only the replay performs the external
kernel checks. `python3 tools/research.py run citations --run $mathlib` emits the new
records and digest independently of the archived citation rows.
