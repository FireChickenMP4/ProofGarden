# An earlier proof matched. What was left to prove?

On **538 of 553** previously unsolved Mathlib statements, a stored
proof matched at least one intermediate goal. **None finished the
statement** with only direct closers left. The original menu also
finished none under the same intervention. This result tests one
particular way of finishing a branch.

[中文导读](learning.zh-CN.md#对上了还差什么) |
[Offline exercise](../archive/exhibits/docs/search.html#branch) |
[Diagnostic plan](BRANCH.md) | [First-step study](REACH-RESULTS.md) |
[What the recorded proofs used](CITATION-RESULTS.md)

## Compare two choices at the same point

We replayed the original 256-probe base search. A path here means a
statement paired with the labels of the successful applications leading
to a live intermediate goal. We took the first visit to that path with
a probe and a non-direct step still available. There were 5,629 eligible
visits to 4,856 paths. All 553 statements had at least one.

At each point, we restored the same Lean state before trying each
candidate. **Base** used the original menu, including direct closers.
**Stored** tried every earlier admitted proof, including those absent
from the original retrieval. Both menus bypassed the initial head
filter. Each choice could use only direct closers afterwards, even if a
longer continuation would fit the original depth limit. All sibling
goals and data assignments still had to be completed. Results never
entered the library.

| Round | Statements | Paths | Statements with a stored match | Paths with a stored match | Stored matches | Stored completions |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 368 | 3,177 | 362 | 494 | 1,606 | 0 |
| 3 | 130 | 1,173 | 124 | 153 | 1,272 | 0 |
| 4 | 55 | 506 | 52 | 84 | 786 | 0 |
| All | 553 | 4,856 | 538 | 731 | 3,664 | 0 |

A single path can match several candidates. Every stored match happened
with another entry in the goal queue. In 3,534 cases the application
created no new propositional goals. This still leaves the old queue and
possibly unknown data. Only 13 of the 3,664 matches involved a source
that appeared in that statement's original growing retrieval.

## Two budgets, the same outcome

The full scan gives each candidate its own 256-probe allowance, including
the first probe. The prefix instead spends up to 256 probes per path
and menu, in original order for base and admission order for stored.
It stops at the first complete proof. We reconstructed this prefix from
the individual costs, including the cost of a truncated final candidate.

| Menu | Choices | Matches | Full probes | Prefix probes |
|---|---:|---:|---:|---:|
| Base | 133,943 | 23,195 | 175,010 | 175,010 |
| Stored | 729,891 | 3,664 | 735,329 | 735,306 |

In both comparisons all 4,856 paths and all 553 statements were unsolved
by both menus. The other three cells (base only, stored only, both) were
zero. No individual choice reached its own cap. The original searches
spent a further 139,828 probes to supply the paths. Even the prefix
comparison allows many restarts per statement. It does not measure
end-to-end efficiency.

## What matched?

We checked the following pattern **after** seeing the results. The
731 paths with a stored match were exactly the paths where the direct
rule `Eq.refl` matched. One stored proof, `Opposite.unop_op`, also
matched exactly those paths. At each shared path these two applications
added zero propositional goals and cost the same number of probes
including their continuations. [Lean checks the type reduction](RootExamples.lean).
The records do not establish equality of all metavariable assignments.

Of the 3,664 matches, 3,663 came from stored facts whose own reconstruction
used just `Eq.refl`. This counts applications, including repeated uses of
the same source. There were 37 distinct matching sources. A theorem
proved by reflexivity can still have an informative type.

The exception is worth reading. On `List.nthLe_tail`, after 116 probes
and an application of `Eq.trans`, the earlier `List.IsPrefix.get_eq`
matched. It added a premise and the branch failed. The earlier result
compares the **same index** in a prefix and a longer list. The target
compares **shifted indices** in a tail and the original list.
For `[4, 7, 9]`, index zero of its tail is index one of the original,
yet `[7, 9]` is not a prefix of `[4, 7, 9]`.

[The worked example](BranchExample.lean) checks this counterexample
and proves the general statement by cases on the list. It checks that
the type agrees with both `List.nthLe_tail` and `List.getElem_tail`.
The former is a deprecated alias in this Mathlib version. The hand
proof was written after inspection and is outside the scores. The
example illustrates the mismatch without claiming that the searcher
chose those concrete substitutions.

## What this test can miss

A different decomposition, several stored steps, or another non-direct
step after the choice could change the result. Only paths reached by
this base search were sampled. The [synthetic control](BranchChecks.lean)
needs a stored step to set a shared intermediate value before a local
hypothesis can close its sibling. It succeeds on its second probe, fails
with one probe and rejects a wrong intermediate, missing data and an
extra premise. The [interactive exercise](../archive/exhibits/docs/search.html#branch)
replays those cases separately from the Mathlib observations.

## Inspect and reproduce

The first four commands require only Python 3.10+. The hashes in
[branch.json](branch.json) cover the canonical, uncompressed JSON rows
in [the archive](../evidence/search). In `decisions`, each character
corresponds to one choice. A match is `M` or `m`, a rejection `X` or
`x`. Lowercase means the usual head check would have filtered it.
Match indices are zero-based. For base, concatenate `direct` and
`steps`. For stored, use `stored_order` from the named report.
The JSON summary includes the paired path and statement tables, separate
post hoc comparisons in `reflexivity`, and counts by source.

```fish
python3 tools/research.py run branch_report
python3 tools/research.py run branch_report --check
python3 tools/research.py run branch_report --json
python3 tools/research.py run branch_report --name List.nthLe_tail
python3 tools/research.py run branch --smoke
node tests/branch.cjs
```

The smoke test uses Lean 4.12.0 and checks the records embedded in the
exercise. For external replay, [prepare all four rounds](LOCAL-RESULTS.md#inspect-and-reproduce).
The short recheck includes the worked example, every completed proof
and the first statement for each matching source in each round. Here
that selects 10, 6 and 6 statements. For all rejections as well, run
the loop and compare the reported `sha256` values with the three pins.

```fish
python3 tools/research.py run branch_report --recheck $mathlib
set out (mktemp -d "$HOME/proofgarden-branch.XXXXXX")
for i in 2 3 4
    python3 tools/research.py run branch --run --round $i --mathlib $mathlib > "$out/branch-$i.json"
end
```

A single probe may involve extensive unfolding. In particular, allow
extra time for `Computation.get_bind` and `Computation.length_bind`.
A partial run cannot supply a score.
