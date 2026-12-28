# Can a reconstructed proof help find the next one?

This is a prospective test of carrying verified facts forward. The
[local-hypothesis comparison](LOCAL.md) already fixed the first layer and
its original 810 statements. Its runs were in progress when we specified
this study. We have seen the import graph, the first layer's signature
overlap counts, and the earlier six-module results. We have not inspected
search outcomes for any of the new modules.

## Stage boundaries

Continue the same Mathlib v4.12.0 import rule. In each round take every
remaining module under `Mathlib/Data` whose direct imports were all present
**before** that round. Add the whole round to the available modules, then
repeat. The successive rounds have 47, 14, 2 and 1 modules. No further
module qualifies. The order is one of dependency, without a chronological
claim.

Use exact module membership, the public-by-name filter and the common
dependency exclusion of the [previous study](LOCAL.md). Run the first
round on its full denominator so the results can be compared directly
with its independent run. Promote only the 742 representatives with new
types. In later rounds test and promote only the new representatives.
Compare with all prior eligible types and the original 2,644, 3,005 and
1,745 lists, ignoring binder names and standardizing universe parameter
names in declaration order. Keep the lexicographically first printed name
within a round. Record the exclusions before opening the results.

## Three libraries

Fix default transparency, open local hypotheses, the common logical
rules, up to three steps and **256 probes per target per library**.
Use the same [retrieval score and tie break](METHOD.md) everywhere.
Allow at most eight retrieved facts in total. A new fact can displace
an old one. There is no extra block of two-call helpers in this test.

* **Base** uses the 2,644 original training statements.
* **Seed** adds the eligible proofs found in the first round, then
  freezes. In the first round itself it coincides with base.
* **Growing** adds eligible proofs found by growing in every earlier
  round. It coincides with seed through the second round. Promote
  successes even if the baseline also solved the same statement.

Only the statement type and a fresh, checked proof may cross a stage
boundary. Do not promote failures or expose a solution to other targets
in the same round. Use the original printed name for breaking retrieval
ties. Give the solver the new proof under a separate declaration.
All successful uses must survive replacement by the reconstructed
proof, with earlier replacements already expanded, and kernel checking in
the environment without the added declarations. Audit the dependency
boundary as in [Trial 2](PROTOCOL.md), enlarged by the signatures of
the checked earlier facts. Check the target name transitively. Preserve
the identities of directly used carried facts so a chain can be traced.

The setup uses a shared imported environment containing the original
declarations. Only the growing library and its index change between
rounds. This is an experiment with access to checked lemmas under a
fixed search and retrieval policy. It does not update model weights.

## What counts as evidence?

1. **One transfer.** In round two, does growing solve at least one
   statement that base misses, with a carried fact present in the
   successful proof? Also report paired losses and the net count.
2. **A chain.** In rounds three and four, does growing solve a statement
   missed by both base and seed, using an earlier proof which itself used
   a first-round fact, directly or through intermediate carried proofs?
   Distinguish chains where each intermediate proof after the first
   round was itself a gain over base.
3. **Diagnostics.** For each round show the number of changed retrieval
   lists, how often a carried lemma is used, paired gains and losses,
   and total probes. Report a chain in a deliberately constructed fixture
   separately from evidence on Mathlib. A retrieval change alone or a
   win on the fixture cannot answer the first two questions.

Count each theorem once per comparison. Treat crashes and failed audits
as invalid runs. Do not relax the budget or add modules after inspecting
results. The limited sample, overlapping foundations, cost of earlier
rounds and absence of a random-library control constrain generalization.
