# Can a proof searcher choose a case split from the statement alone?

We have already seen the [recorded proofs](CITATION-RESULTS.md) and
[repairs](REPAIR-RESULTS.md) for the 691 retained targets in rounds 2
through 4. Those are **development data**. In particular we know that
one empty-list case admits a stored fact. The new task supplies no
decomposition, hole, source identity, original proof term or target name
to the search policy. A hit must prove the entire statement.

This plan fixes the selection rule and policies after seeing the import
graph and before inspecting the new search outcomes. It tests a
deterministic rule, with no learned scoring model.

## A new evaluation set

Use the same Linux Lean 4.12.0 release, Mathlib v4.12.0 checkout and
[old dependency closure](CARRY.md). Add all 64 old modules to that
closure. Parse the headers of all 4,845 files under `Mathlib/`. Take
every module outside the closure with all direct imports in the closure,
except the top-level directories `Lean`, `Tactic`, `Util`, `Deprecated`,
`Testing` and `Mathport`. This leaves 33 modules. Extend the closure by
these 33, then take one further layer restricted to `Mathlib/Data` (five
modules). Combine the 38 modules into **one** evaluation batch. No new
target can be promoted during this experiment.

Use the [same eligibility and type comparison](CARRY.md#stage-boundaries).
Compare against the prior 7,394 signatures and the 1,510 eligible names
in the four old rounds, including overlaps. Within the new batch keep
the lexicographically first printed name per new type. Include modules
with zero targets in the inventory. Freeze the complete header digest,
selected module lists, direct imports, exclusions, signature digest,
representatives and ordered membership before running searches. Report
the pooled total, each selection layer and per-module counts. This is a
dependency-selected sample with shared foundations. Type deduplication
cannot remove every mathematical equivalent.

## One autonomous split

Use the existing [menu and search order](METHOD.md) with default
transparency, open local proof assumptions, the guarded instance
mechanism, up to eight retrieved facts and no composed helpers.
Use **256 probes per whole target per policy**. The original menu has
the 2,644 training statements and the fixed block. The growing index
adds exactly the already checked facts available at the corresponding
old boundary (118, 203 or 231) or all 256 after round four for the new
batch. Rebuild each history and verify its admission order, outcomes
and expanded proofs. No new search result feeds back into the index.

1. Inspect the leading syntactic binders in order. Eligible proof
   binders have head `And`, `Or` or `Exists`. Eligible data binders
   have head `List`, `Option`, `Nat`, `Bool`, `Sum`, `Prod` or
   `Subtype` and occur in the remainder of the statement, including
   later binder types. Ignore metadata at the head. No unfolding or
   use of theorem names for this choice. Pick the first eligible binder.
2. If there is none, use the original base run throughout. Otherwise
   start all splitting policies with the same original base prefix of
   at most 64 probes, up to three non-direct steps. Stop on success.
   On failure charge one probe and one non-direct step for a single
   `casesOn` application. An early exhaustion leaves its unused probes
   available. No second split, induction hypothesis or simplifier.
3. The motive retains all later binders and the conclusion. Generate
   one child per constructor in declaration order, specializing the
   motive and keeping earlier binders and constructor arguments. Run the
   solver afresh on each closed child statement. Divide the remaining
   probes equally with a possible extra probe for the first child.
   Search all children, including after a failed sibling. No transfer of
   unused allowances. Give each child at most two non-direct steps.
4. Check every successful child individually. Assemble the entire term
   from the eliminator and the child proofs if all succeeded. Recheck
   it at the original type. Count it only if the two remaining
   non-direct steps suffice **in total**, using the sum of first
   successful waves. Report a complete but over-depth assembly separately.
   The ordinary limit of three non-direct steps thus applies to the whole
   accepted derivation. A completed child alone earns no target credit.

## Comparisons

* **Base** and **growing** run the ordinary whole-statement searches
  without a split. Reproduce their old rows on the development set.
* **Parent** splits as above and keeps the base retrieval for the
  original statement on every child.
* **Local** changes only that retrieval to a query of the original
  index with the child's own full type.
* **Reuse** changes only the child index from local to growing.
  The unsplit prefix, division of the budget and choice of binder stay
  identical. The growing control without a split queries its own index
  from the start.

On the new batch, ask first whether parent gains more targets than
it loses relative to base. This tests the split policy **including**
its allocation of work. Compare local with parent for query choice,
then reuse with local for the added library. Count a transfer only on a
reuse win over local with a checked alias in the final term. Separately
report whether that target also defeats both ordinary searches. Report
each split arm versus base, paired wins and losses, probe totals,
selected binders, failed and completed branches, partial uses, and
retrieval versus actual use of stored facts. Use all retained targets
as denominators. Count each target once per comparison.

A probe counts a candidate trial or the split itself. Index construction,
ranking, head screening, term assembly and kernel checks are outside
that measure. The cap does not equalize time or memory. Extra library
construction used earlier compute.

## Rejection and replay

The imported environment contains the original declarations. Check
transitive dependencies as in [the library study](CARRY.md), allowing
the selected core eliminators and constructors. The solver only gets
the fixed and retrieved menu, its syntactic locals and the one chosen
eliminator. Reject accidental target dependencies, unapproved aliases,
changed admission history, open terms, incorrect assembly or kernel
failure. Verify stored uses both as fresh declarations and after
expansion in the original kernel environment. Never count a crash,
timeout or failed audit as a miss.

Use synthetic success and failure controls, including a case where
a carried fact is essential under this menu. Validate child retrieval
from signature keys independently. Freeze implementation and data
selection before opening the new outcomes. Report corrections and
post hoc analyses separately. Never retune budgets, pivot choices or
the module boundary based on evaluation results.
