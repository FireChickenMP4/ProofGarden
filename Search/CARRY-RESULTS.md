# The library grew. Did the new proofs help?

Across **691 later statements**, carrying reconstructed proofs forward
changed the top eight for **230** statements. None of the completed proofs
used a carried declaration. All three libraries solved the same **138**
later statements. The experiment found neither a first transfer in round
two nor a chain in rounds three and four.

[中文导读](learning.zh-CN.md) | [Plan fixed before inspecting the outcomes](CARRY.md) |
[First layer](LOCAL-RESULTS.md) | [Search implementation](Carry.lean)

## How a proof enters the next round

Take every remaining module under `Mathlib/Data` whose direct imports are
already available. Advance all such modules at once. Four rounds exhaust
this rule from the chosen starting imports. This orders dependencies, with
no claim about when the theorems were written. The first round contains the
same 810 statements as the local-hypothesis study. All 810 are searched,
but only one representative per new type may enter the library. In round
two, 9 of 462 eligible statements repeat a type and are set aside. The
remaining two rounds have no such exclusions. See the [first inventory](layer.json)
and [later inventories](rounds.json).

**Base** indexes the original training set. **Seed** adds the 118
representative proofs reconstructed in round one and freezes. **Growing**
also admits its successes at later round boundaries. There are 203
additional facts available to growing in round three and 231 in round
four. The menu always takes at most eight retrieved statements. The
eight composed helpers from the previous trial are absent. Every arm
uses default transparency, open local hypotheses, at most three
non-direct steps and a cap of 256 probes per statement. Earlier rounds
also consume probes. Identical starting libraries share a run in round
one, as do seed and growing in round two.

An admitted fact has the type of the original theorem and a fresh
kernel-checked proof under a new name. Earlier proofs are expanded before
promotion. Every success must also pass the kernel in the original
environment after expansion. We check the target transitively and
reject original ancestors in an expanded proof. The imported environment
still contains the source declarations. The menu and dependency checks
enforce the access restrictions.

## Results

Changes compare an ordered retrieval list to base. Uses count distinct
successful proofs calling at least one earlier alias. All paired gain and
loss counts are zero, including in the later rounds against seed. The
successful rule traces agree across all three arms.

| Round | Modules | Searched | Solved by each | Seed changed | Growing changed | Growing uses | Base probes | Seed probes | Growing probes |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 47 | 810 | 149 | 0 | 0 | 0 | 166,103 | 166,103 | 166,103 |
| 2 | 14 | 453 | 85 | 156 | 156 | 0 | 93,667 | 93,701 | 93,701 |
| 3 | 2 | 158 | 28 | 36 | 44 | 0 | 32,516 | 32,580 | 32,595 |
| 4 | 1 | 80 | 25 | 13 | 30 | 0 | 13,837 | 13,837 | 13,748 |
| Total | 64 | 1,501 | 287 | 205 | 230 | 0 | 306,123 | 306,221 | 306,147 |

The first round repeats the earlier study and includes 68 duplicate
types. Adding the two studies' denominators would double-count it.
The [synthetic fixture](CarryChecks.lean) does form a four-stage chain
when the only available step advances a counter. That is a check of
the mechanism. All empirical counts above come from Mathlib.

## What was retrieved?

In growing, carried facts occupied 677 retrieval slots across 230 changed
lists. Of those statements, 62 closed directly, before the solver tried
any retrieved step. Only one further statement succeeded, `List.get_zip`,
using the existing `List.getElem_zip`. Of the remaining 167, 157 reached
the probe cap and ten exhausted their paths. Entering a list does not tell
us whether a fact was tried, matched or appeared on an abandoned path.
The [follow-up replay](REACH-RESULTS.md) records those attempts and
tests every earlier fact as a first step.

A post hoc check helps explain one frequent retrieval. Round one proved
`Bundle.TotalSpace.mk.sizeOf_spec` by reflexivity. The fact appeared on
110 round-two lists. In **23** cases its only shared key with the goal
was `Nat`. In the other 87, all shared keys came from `Nat`, addition,
numerals or their instances. For example, `Countable.exists_injective_nat`
has keys `Countable`, `Function.Injective` and `Nat`. It retrieved the
size theorem first on a one-key tie. The [ranking rule](METHOD.md)
gives each shared constant the same weight and breaks ties by original
printed name. No list was edited after seeing this example.

This result concerns one fixed retriever, a small search procedure and a
particular module graph. It leaves open whether more relevant retrieval,
different representation or stronger search would help. It also does
not estimate the effects of changing model weights or of using a random
library. The unit of cost is an attempted rule. On `Computation.get_bind`,
even a single reflexivity attempt can involve expensive unfolding.

## Verify or rerun

Use the [toolchain and module preparation](LOCAL-RESULTS.md#inspect-and-reproduce)
from the preceding experiment. The first two commands need only Python
3.10+. In the JSON report, each round under `transfer` includes the
retrieved parents and their shared-key counts under `retrieval`.

```fish
python3 tools/research.py run premises --check
python3 tools/research.py run premises --json
python3 tools/research.py run carry --smoke
python3 tools/research.py run premises --recheck --rounds $mathlib
python3 tools/research.py run carry --split --mathlib $mathlib
python3 tools/research.py run carry --run --mathlib $mathlib
```

* The offline check reads the [rows](../evidence/search/carry.json.gz),
  [signature keys](../evidence/search/carry-keys.json.gz) and
  [digests](premises.json). It reconstructs all three rankings for all
  1,501 rows in Python. The key inventory includes 2,643 training
  statements because `List.length_reverse` already occurs in the fixed
  block. All 1,510 eligible new signatures are present, including the nine
  skipped in round two.
* The hit replay reconstructs the module and signature inventories and
  passes only the names of targets solved by at least one arm. It recomputes
  the proofs, keeps the original round boundaries and checks every resulting
  row. The initial 810 base results are also compared against the separate
  open-policy run, including all failures at the 256-probe cutoff.
* The full run includes every unsuccessful search. Compare its `sha256`
  with `carry` in the digest file. Pass `--explain List.get_zip` in place
  of `--run` to display the statement and proof after a complete run.

An initial audit rejected a batch containing a reference to a peer's
statement in another signature. The [regression test](CarryChecks.lean)
checks both insertion orders against the same pre-batch closure. Two
subsequent attempts timed out. None of those partial runs was scored.
The full replay has a three-hour process limit. This leaves the probe
budget unchanged. A separate run with progress logging and a clean run
produced identical complete JSON. The first 1,263 rows also agree with
a separate two-round replay.
