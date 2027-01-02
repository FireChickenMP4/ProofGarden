# Can the same eight lemmas help find a proof?

The one extra solution in a development run **did not repeat** on 2,483
reserved Lean statements. Under the original matching rules, trying the
eight support-ranked lemmas first cost **10 of 61** baseline solutions on
six Mathlib modules at the primary budget. All ten returned at the largest
budget. The effect depends on where search stops.

[中文导读](lesson.zh-CN.md) | [Offline explorer](../archive/exhibits/docs/search.html) |
[Protocol](PROTOCOL.md) | [Search order](METHOD.md) |
[Unfolding follow-up](FOLLOWUP.md) | [Prefix control](ORDER.md)

**Later experiments.** [Testing local hypotheses](LOCAL-RESULTS.md)
repeats both settings with a different filter and brings in 810 statements
from 47 more modules. [Carrying proofs forward](CARRY-RESULTS.md)
changed 230 retrieval lists in the next three rounds. None of the
completed proofs used a carried declaration.

We then [checked intermediate goals](BRANCH-RESULTS.md) and
[hid one reference at a time](REPAIR-RESULTS.md). Finally we let the
searcher [choose a case split from the statement](CASES-RESULTS.md).
This added three solutions on 1,197 new statements. The original library
sufficed for all three.

## What changed since the folding study?

In [Trial 1](../Pilot/README.md) we rewrote finished proofs. Here the
solver sees a statement and tries to build a term from scratch. The arms
of each comparison get **both components** of every learned rule, fixed
logic, local hypotheses and up to eight facts retrieved by signature
overlap from the same 2,644 Nat and List theorems. Only augmented arms
get the composed rules.

* **S** uses the eight combinations seen in the most distinct training
  theorems. **F** uses the eight most frequent combinations. Both insert
  the [frozen list](../Pilot/selection.json) before ordinary steps.
  **S last** and **F last** append it. Direct closers always go first.
* A probe tries one candidate at one goal. Repeated attempts cost again.
  The limit applies to each statement in each arm. Passes allow zero
  through three non-direct steps in the whole term. Every successful
  proof is checked at the original type and checked again after expansion
  of helpers, at trust level zero. No proof text or score from Trial 1
  enters the search.
* Of 3,005 Lean statements, 266 in the transitive dependencies of common
  resources were set aside for every arm. A fixed name hash split the
  rest into 256 development and 2,483 confirmation statements. The six
  Mathlib modules give a separate 1,745. See the [manifest](split.json)
  for exclusions, signature digests and module counts.
* The original setting uses Lean's `reducible` transparency. The
  exploratory `default` setting lets the unifier unfold more definitions.
  We fixed the [follow-up question](FOLLOWUP.md) before looking at the
  reserved results for this change. Results from different settings should
  be compared to their own baselines.

## Results

Entries are solved statements at **64 / 256 / 1,024** probes. The middle
budget was primary. Each denominator includes searches that exhausted
their paths or hit the limit. “Direct” counts successes before any
non-direct step in the base arm at 1,024.

| Match | Statements | Direct | Base | S | F | S last | F last |
|---|---|---:|---:|---:|---:|---:|---:|
| reducible | Pilot (256) | 1 | 1 / 1 / 1 | 1 / 1 / 1 | 1 / 1 / 1 | 1 / 1 / 1 | 1 / 1 / 1 |
| reducible | Confirmation (2,483) | 7 | 10 / 10 / 10 | 10 / 10 / 10 | 10 / 10 / 10 | 10 / 10 / 10 | 10 / 10 / 10 |
| reducible | Mathlib (1,745) | 16 | 61 / 61 / 61 | 51 / 51 / 61 | 56 / 61 / 61 | 56 / 61 / 61 | 59 / 61 / 61 |
| default | Pilot (256) | 40 | 44 / 44 / 44 | 43 / 43 / 45 | 44 / 44 / 44 | 44 / 44 / 45 | 44 / 44 / 44 |
| default | Confirmation (2,483) | 395 | 414 / 414 / 414 | 414 / 414 / 414 | 414 / 414 / 414 | 414 / 414 / 414 | 414 / 414 / 414 |
| default | Mathlib (1,745) | 231 | 276 / 276 / 279 | 265 / 268 / 280 | 270 / 276 / 279 | 270 / 276 / 279 | 273 / 276 / 278 |

These are paired results. On Lean, equal counts in a row at the same
budget always correspond to identical sets. On Mathlib, every departure
from base is a pure loss except the two S comparisons detailed below.
See `python3 tools/research.py run search_report --json` for the exact names.

* **Lean confirmation.** In the original setting, S found a proof of
  `Fin.val_congr` on probe 13 and base on probe 17. The advantage lasts
  only through budget 16. In the follow-up, 395 of the 414 baseline
  solutions are direct. Two final S proofs call helpers. Neither adds
  a solve at 1,024, so the predeclared follow-up criterion failed.
* **Mathlib, original setting.** At 256, S kept 51, gained zero and lost
  ten. One example is `List.get_length_sub_one`, found on probe 38 by
  base and 708 by S. At 1,024 the solved sets coincide, but base spent
  983,300 probes versus 1,730,131 for S. Base exhausted 1,143 unsuccessful
  searches early. All 1,684 S failures ran to the cap. Of 1,729 statements
  where some S rule matched, only one used a helper in the finished term.
* **Mathlib, default matching.** At 256, S kept 265, gained three
  (`List.getElem_attach`, `List.get_attach` and
  `List.take_one_drop_eq_of_lt_length`) and lost eleven. Base finds
  those three on probes 489, 563 and 811, compared with 230, 243 and
  248 for S. At 1,024, S retains all 279 base solves and adds exactly
  `Set.mem_singleton_of_eq`. F last loses one. The one extra S success
  comes with 1,508,068 total probes versus 807,020 for base.

## Why the development result was interesting

In the default pilot, S lost `Array.getElem?_eq_data_get?` at 256
(probe 36 for base, 665 for S). At 1,024 it recovered this proof and
added `BitVec.zero_shiftLeft`. S last added the same statement.
The post hoc [one-statement experiment](Witness.lean) gives the following
first-success probes at a separate cap of 16,384.

| Available S rules | First | Last |
|---|---:|---:|
| Eighth alone | 44 | 248 |
| All eight | 648 | 952 |
| First seven | Hit cap | Hit cap |

Base exhausted its three-step search after 1,536 probes. The eighth rule
puts `congrArg` in argument 5 of `Eq.trans` (zero-based, counting implicit
arguments). All four successes expand to the same displayed term.
[BitVec.lean](BitVec.lean) redeclares the theorem under its original name
using only two foundational imports. A human can drop a reflexive equality
and prove it with just `congrArg (BitVec.ofNat w) (Nat.zero_shiftLeft n)`.
The solver had both ingredients and still missed that instantiation.

**The rule that helped search was absent from the earlier fold.** In
Trial 1, S reduced this proof from 21 theorem references to 16 using
rules 1, 4, 4, 6 and 7 (one-based, shown in sorted order). Joining the two
archives by theorem name after search gives another way to see the
distinction. Among the 2,483 confirmation statements, S had folded 821.
Of the 414 found by S with default matching, only 37 belonged to those
821. Neither of the two final proofs that used a helper used one also
recorded in its old fold. This comparison depends on the reference proof
and on the path chosen at the first success.

Over both settings and all three sets, 31 final proofs among the four
augmented arms used a helper at 1,024. These are repeated measurements
on just 17 distinct statements. **None used a helper that the same list
had used to fold the same reference proof.** This counts the actual
bottom-up fold and the first proof found, without making a claim about
other possible folds or proofs.

## What explains the extra Mathlib solution?

`Set.mem_singleton_of_eq` asks for `x ∈ ({y} : Set α)` given `H : x = y`.
S composed its first three helpers, finishing at probe 523. Base exhausted
its available paths at 444. [Singleton.lean](Singleton.lean) rebuilds the
expanded proof with just the definitions module. It also checks that
**H alone is a proof**. Membership in this singleton reduces to equality.

The solver's syntactic filter sees `Membership.mem` and `Eq` as distinct
heads and skips H before unification. In a post hoc control we let the
unifier try local hypotheses as given. All five arms then closed this
statement on probe 1 with H. The original six runs retain the filter.
To repeat the control, turn on the new switch in [Engine.lean](Engine.lean).

```fish
python3 tools/research.py run search --unfold --try-locals --mathlib /path/to/mathlib4 --explain Set.mem_singleton_of_eq --budget 1
```

## Can the two searches share a budget?

The **prefix** control lets base try up to 64 probes, then restarts S
on failure with whatever remains. We charge repeated attempts. This
post hoc policy is replayed from first-hit times and actual stopping
costs. No extra proof is synthesized. On original Mathlib at 256 it
recovers all 61 base solutions, spending 431,746 probes versus 417,644
for base alone. On the default pilot at 1,024 it keeps the extra BitVec
solution, now at probe 712.

On default Mathlib at 256, this control met its loss-prevention
criterion. It kept all 276 baseline statements. It also gave up all
three gains. Their restart times are 294, 307 and 312. The union
contains 279 statements, yet **no single cutoff** in this restart
family solves more than 276. At 1,024 the prefix solves 280.

We also swept all fixed integer cutoffs **after** the experiments. On
original Mathlib at 256, exactly the cutoffs from 63 through 256 recover
the entire union of the two sets of solutions. On the default pilot at
1,024 the corresponding range is 0 through 376. These are descriptive
ranges on the recorded problems.

For a budget B and a cutoff k between 0 and B, let b and a be first-hit
times of base and S respectively, using a value larger than B for no hit.
Let d be the actual stopping cost of base. A win occurs if
`b ≤ k` or `min(k,d) + a ≤ B`. When `d+a ≤ B` no cutoff misses. Otherwise
exactly the integers from `max(0,B+1-a)` up to but excluding `min(B+1,b)`
miss. Counting these intervals finds all best cutoffs in time linear in
the number of statements plus B. [Prefix.lean](Prefix.lean) proves the
interval identity, containment in the union and a tight worst-case bound.
For arbitrary independent traces, protecting every base hit by probe x
and every S hit by probe y with one fixed cutoff requires at least
x+y probes, and that budget suffices. This bound concerns the restart policy. It does not describe
solvers that share information.

## Reproduce or inspect

Use Python 3.10+ from the repository root. The first commands need no Lean.
The viewer opens locally with its adjacent JavaScript and CSS files.

```fish
python3 tools/research.py run search_report
python3 tools/research.py run search_report --order
python3 tools/research.py run search_report --name Fin.val_congr
python3 tools/research.py run search_report --check
node tests/search.cjs
```

`--json` on the report prints paired gains, losses and overlap at each
budget, final helper usage, stopping reasons, comparisons to old folds
and the best cutoff intervals (inclusive endpoints). `--viewer` emits
the offline data. [Archived records](../evidence/search) are gzip files
containing UTF-8 JSON. The six arrays hold every row, including failures,
retrieved names, counters and successful rule paths. The two `fold-*`
objects are the Trial 1 evaluation events without timings. We check their
[original fingerprints](../Pilot/replay.json), each ordered problem list
and the SHA-256 of the canonical JSON for each [search array](replay.json).
Expression hashes are diagnostics. They cannot certify a proof.

With official Linux x86_64 Lean 4.12.0 on the path, inspect the split,
run the fixtures, or reconstruct selected proofs.

```fish
python3 tools/research.py run search --split
python3 tools/research.py run search --smoke
python3 tools/research.py run search --unfold --explain BitVec.zero_shiftLeft --budget 648
python3 tools/research.py run search --witness
python3 tools/research.py run search_report --recheck
```

`--recheck` reruns **all five arms** on each statement solved by any arm
in the corresponding setting and compares complete rows. For the six
external modules, prepare the [pinned Mathlib checkout](../Pilot/README.md)
and pass `--mathlib /path/to/mathlib4` as well. This also checks the two
singleton proofs. The regular `check.py`
checks the archive, fixtures and, if Node is installed, the viewer.
`check.py --full` also runs the ablation and the Lean-only hit replay.

To include every failure, allow several hours and run the full trials
separately. Each prints a digest to compare with [replay.json](replay.json).
Add `--json` for the raw rows and digest. A crash or timeout invalidates a
run. A partial output is never scored.

```fish
python3 tools/research.py run search --run pilot
python3 tools/research.py run search --run confirm
python3 tools/research.py run search --run mathlib --mathlib /path/to/mathlib4
python3 tools/research.py run search --unfold --run pilot
python3 tools/research.py run search --unfold --run confirm
python3 tools/research.py run search --unfold --run mathlib --mathlib /path/to/mathlib4
```

The original runs used the fixed engine before the command-line
transparency switch was added. In the second copy we replaced
`withReducible` in the solver with `withTransparency .default`. Batching
allowed interrupted runs to resume from complete groups. The joined
row lists are the inputs to this report. The two pilot settings and
the trials with any success in each setting have a separate replay
with the integrated runner.

## Limits

The imported environment contains the original declarations. The search
menu excludes them and the checker rejects direct or transitive use of
the target in a proof. Earlier folding results were already known, and
the modules share dependencies. The experiment tests bounded reconstruction
of existing statements, with no chronological or statistical independence
claim. The solver lacks induction, a simplifier and general instantiation.
It uses a particular order and probe accounting, with no wall-clock claim.
We tested two selected lists without a random-list control. Neither a
general benefit from learning nor recursive self-improvement follows.
