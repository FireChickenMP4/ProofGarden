# Did any earlier proof fit the next statement?

This is a **post hoc diagnostic** on the [four completed rounds](CARRY-RESULTS.md).
We already know which 230 growing lists changed, that none of the 287
solutions used a carried fact and that generic constants often determined
the ranking. We have seen the statements and final paths. We fixed the
following questions before inspecting the new per-candidate traces and
forced applications.

## Freeze the library

Use the original split, exact order and 256-probe open/default settings.
Reconstruct all eligible earlier growing successes from their statements
at each round boundary. Compare the regenerated rows with the archive.
Use only newly checked proofs under their fresh aliases. Keep the 118,
203 and 231 available facts in their original order for rounds 2, 3 and
4. Neither diagnostic can promote its own results. There is no within-round
access. Keep the original training bank, imports, guarded instance search,
dependency audit and double kernel checks.

## Observe the original menu

Replay both base and growing on all 230 later statements whose growing
list differs from base. Require identical old and new rows for each
arm, including unsuccessful searches. For every retrieved entry, log
each visit with a step slot and budget left. Distinguish a free head
rejection, a charged failure to unify and a successful application.
For applications record the number of newly pending propositional goals.
An application can leave data unknown or other goals outstanding even
when this number is zero.

Count both distinct target-fact pairs and individual events, separating
root applications from later applications. A list entry can be screened
at one goal and tried at another. Distinguish any match from use in a
kernel-checked proof. Report the original training entries on the same
statements as a descriptive comparison. These are different candidates
and the search paths can differ.

## Offer every earlier fact first

For **every** later statement and **every** previously admitted fact,
start an independent search with the designated fact as the only possible
first step. Include statements already solved, facts with no shared key,
and candidates outside the top eight. There are 53,454 + 32,074 + 18,480
= **104,008 pairs**, including **82,519** on the 553 baseline misses.

Introduce the usual leading binders. Record whether the ordinary
syntactic head test would pass, then offer the designated fact even
if the test would reject it. Charge one probe and consume one step.
If unification succeeds, keep that assignment fixed. On its remaining
goals use the **base** menu for this target, with no carried facts.
Try zero, one and two further non-direct steps across all subgoals,
restoring the root assignment between passes. Count every child probe,
including retries. Stop at the first closed proof or 256 probes for
this pair. Require actual use of the designated alias and compare
the expanded proof to the original target type in the kernel.

The main question is whether **any baseline miss** admits a checked
proof of this form. Count targets once and report pair counts separately.
Split successes by top-eight membership and by whether the old head
filter would pass. A success outside the top eight identifies a missed
opportunity for this forced procedure. It does not predict the result
of changing the ranking alone. Give all failures and all attempts their
actual costs. A timeout or failed audit invalidates the affected run.

Each pair gets its own budget. This is an exhaustive scan of initial
choices for a bounded, incomplete continuation. It cannot establish
a gain at equal total cost. A negative result still leaves open later
applications, different unification, multiple carried facts and deeper
proofs. A synthetic positive control must succeed independently of
what happens on Mathlib.
