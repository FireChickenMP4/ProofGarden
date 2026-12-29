# Did the recorded Mathlib proofs use the earlier facts?

This is a **retrospective analysis** after freezing the [search](CARRY-RESULTS.md),
[first-step](REACH-RESULTS.md) and [branch](BRANCH-RESULTS.md) records.
We already know their outcomes, the import split, and several individual
examples. We specify this audit before collecting the reference counts.
It reads the original proof terms in a separate process. Those terms and
the resulting labels cannot enter the search, retrieval or scoring of
the frozen runs. These statements are now development data.

## Scope

Use the 453, 158 and 80 retained later targets, including all 553
baseline misses. The source catalogue is the 1,510 eligible declarations
of the four rounds, before the 68 and 9 type overlaps are removed.
Identify sources by exact declaration name. Never credit a discarded
name to its representative. Classify a source for each target as:

* an earlier representative admitted to the growing library,
* an earlier representative that was not reconstructed,
* an earlier excluded overlap, or
* a declaration in the target's own round.

The last group is a descriptive comparison. Same-round declarations
were unavailable to the searcher even when their original module used
them. A same-round edge must stay within the target module. A cross-round
edge must follow the target module's import closure. Verify module
membership against the frozen inventories. Compare the selected
modules' direct import edges in the compiled headers with the pinned
source graph. Count available stored target-source pairs both with and
without this import restriction. The searcher itself saw the whole
earlier library.

## Measurements

Take the set of named constants occurring anywhere in the stored
theorem value and separately the set in its statement type. Intersect
each with the catalogue. Count each target-source pair at most once per
set, regardless of frequency. Report value edges, type edges and their
intersection. A value edge can arise in a binder annotation, implicit
argument or generated term. It establishes neither a deliberate invocation
in source code nor mathematical necessity. No traversal through other
declarations, aliases or generated auxiliaries.

The main count is **baseline misses with a direct value edge to a
stored fact**. Also count this for all later statements, for all earlier
representatives, and for the subset of stored edges present in the
original growing retrieval. Compare path coverage on the exact same
target and source using only the already frozen branch records. Report
the number of distinct targets as well as pairs. Never interpret a
missing edge as impossibility of an alternative proof.

## Substitution control

On each target with at least one stored value edge, replace every direct
occurrence of those stored sources in the recorded value, preserving
universe arguments, by the corresponding checked aliases. Check the
result against the unchanged type in the extended kernel environment.
Expand the aliases to the recomputed proofs and check again without
those aliases. Require exact alias membership, a closed term and the
absence of the replaced direct references after expansion. Also recheck
the original recorded proofs. The rest of each proof is supplied by
Mathlib throughout this control. It is a test of reuse inside an existing
proof and cannot count as finding it. If no target qualifies, report
zero rather than changing the definition.

Require a synthetic positive example, including a repeated occurrence,
an unpromoted source and a name in the statement type. Fail on any
missing row, import inconsistency, failed replay or kernel rejection.
