# Trial 2. Can a learned pair help find a proof?

This is a bounded reconstruction experiment on existing statements. A success
is a fresh proof term that the Lean kernel accepts at the original type.
No original proof term is supplied as a solution, hint, or scoring function.
The target declarations remain present in the imported environment. This is
neither a test of mathematical novelty nor a chronological benchmark.

## Split before search

Use the Linux x86-64 Lean 4.12.0 release and the [Trial 1 split](../Pilot/PROTOCOL.md).
Keep the same two ordered groups of eight [pairs](../Pilot/selection.json).
The common bank is the 2,644 public-by-name Nat/List training theorems.
Use the same name filter on all eight held-out families (3,005 statements).
These families were previously used to study compression. No Trial 1 test
body, pair match, proof length or compression result is an input here.

1. Before sampling, take the transitive declaration dependencies of the bank
   and every fixed building block of all arms, including their types and
   bodies. Set aside any target in that closure for **all** arms. Publish
   the excluded names and counts. This preparation may traverse the bodies
   of dependencies, so those declarations cannot serve as unseen answers.
2. Sort remaining names by the hex SHA-256 of the UTF-8 string
   `ProofGarden/search/v1/` followed by the full printed name, breaking ties
   by name. Use the first 256 as a development pilot. The rest are reserved
   for confirmation. Publish a digest of the split before examining pilot
   outcomes. Also freeze a separate digest over eligible signatures sorted by
   name (name, universe parameters, Lean expression debug string and structural
   hash). This checks for drift of the stated problems in the pinned build.
   Test implementation changes on fixtures or the pilot first.
3. As a separate extension, the six fixed Mathlib modules from Trial 1 may
   be run with the same lists and settings, after the Lean pilot. Report
   separately. Shared dependencies and earlier inspection of the compression
   results preclude claims of independence.

## What the solver may use

Introduce the leading syntactic universal quantifiers and implications.
Give the solver the resulting local hypotheses and goal, without the target
name. Each arm gets the same fixed logical rules, **both** components of
every learned pair, and up to eight training facts retrieved once per
statement by shared constant names in their types. Ignore ubiquitous logical
heads in the overlap score, require positive overlap, prefer more shared
names, then a stable name order. No retrieval from the test families.

Use full theorem applications with unification and bounded backtracking.
Parameters can be inferred while closing proof premises. No unrestricted
lemma lookup, simp set, automatic instance search as a proof strategy, or
external prover. Free introductions and retrieval are common preprocessing.
One search probe attempts one candidate at one open goal, including a failed
attempt. Record successes at the first probe where a complete proof is
found. Charge repeated probes during iterative deepening. No refund after
backtracking. Compare prefixes of the same search at **64, 256, 1,024**
probes, with **256** primary. Also cap the total number of non-leaf rule
applications in a candidate derivation at three. Report the precise order
and filtering implemented before evaluating the pilot.

Three primary arms, in this order for reporting:

* **base** uses just the common resources.
* **support** adds the eight pairs ranked by distinct training statements.
* **frequency** adds the eight pairs ranked by expanded occurrences.

Insert the extra candidates as a block before the common non-leaf rules.
Leave the relative order of all common candidates unchanged. Also test
appending the block as an order sensitivity check. These arms compare adding
specific rules to this solver. They do not isolate the benefit of learning
over a random choice of rules. A probe is an accounting unit, not a fixed
amount of CPU time.

## Acceptance and reporting

Run at trust level zero. Check the learned declarations, then kernel-check
each solution as a new theorem. Expand helper uses and check again in the
original environment. Reject unresolved metavariables, sorry, use of the
answer itself (including transitive use), unapproved dependencies and axioms
outside propext, Classical.choice and Quot.sound. Abort on audit or execution
errors. Report exhausted searches and cap hits in the denominator. Never
treat a crashed run as a negative result.

For each arm and budget report solved counts, paired gains, losses, overlap,
and how many successes actually invoke a learned rule. Distinguish faster
success within a budget from a solution the baseline never reaches within
1,024 probes. Publish enough information to reproduce individual witnesses,
including new losses. A positive pilot is a reason to test the reserved
split, not an estimate of the chance of solving arbitrary Lean problems.
A null pilot also warrants checking how often each ingredient is usable.
