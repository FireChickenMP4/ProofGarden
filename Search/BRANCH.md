# Can a stored proof finish a branch?

This is a post hoc diagnostic on the [same statements](REACH-RESULTS.md).
We know the previous results, including the ten matches after transitivity.
We fixed the following procedure before collecting the new node records.

## Where to intervene

Replay the 368, 130 and 55 **base misses** in rounds two through four.
Use the same open/default base search with 256 probes, up to three
non-direct applications and all the original history checks. Require
the entire base row to agree with the old run. Rebuild only the 118,
203 and 231 eligible earlier proofs respectively. Keep all three
libraries fixed throughout this diagnostic.

Take each non-root visit to a live goal **before** trying a candidate,
provided there is at least one non-direct step and one probe left.
For a given statement take the first such visit per exact sequence of
successful candidate labels. Record the wave, remaining steps, probes
already used, queue length, presence of expression metavariables and
later eligible visits to the same path. Keep statements with no such
path in the denominator.

## Two menus at the same point

Fork from that precise Lean state, including local variables, shared
metavariables, the original proof term and all remaining siblings.
At the next position independently try every entry of each menu.

* **Base** uses the original direct candidates followed by the original
  steps, including the statement's original eight or fewer retrieved facts.
* **Stored** uses every earlier admitted alias in admission order,
  including those outside the original growing retrieval.

Charge one probe even when the usual syntactic head check would reject
the candidate. Record the check. After that single application, permit
**only direct base closers** for any new goals and all remaining siblings.
This deliberately tests a final non-direct step even if more steps
were available. An exact local or direct closer at the fork also gets
only direct closers afterwards. Use an independent limit of 256 probes
per choice, including failed attempts. Roll back after each choice.
No fork can alter the original search or enter the library.

Require a closed proof of the entire statement. Audit the actual
dependencies, check the proof with and without aliases in the kernel and
require exactly the designated alias in the stored arm. An inconclusive
or interrupted job cannot supply a scored row.

## What counts

The primary question is whether any baseline miss is solved by stored
at some selected path and by base at **none** of its selected paths.
Count the four paired outcomes by statement and by path. Report
matches separately from checked proofs. Also compare the first 256
additional probes per path for each menu, in the specified order,
stopping at its first checked proof. Derive this prefix from the actual
costs of the independent choices. Report costs of the full scan as well.

The full scan gives different menus different amounts of work. The
prefix comparison equalizes a local allowance, not the cost of searching
a whole statement. Neither procedure tests a new end-to-end solver.
A negative result leaves open other prefixes, more non-direct steps,
multiple stored facts, different libraries and different unification.

A synthetic control must need a stored fact after a split, share an
unknown with a remaining sibling and pass both kernel checks. Tests
must also reject an unresolved sibling, unresolved data and an
over-budget continuation.
