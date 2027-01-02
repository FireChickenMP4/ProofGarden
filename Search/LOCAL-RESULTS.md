# When one more hypothesis changes the result

On **810 statements from 47 new Mathlib modules**, the baseline and
the search that tried eight learned lemmas first both solved **149**.
They solved the same statements. None of the new lemmas appeared in a
completed proof. The [primary test](LOCAL.md) therefore failed both
its net gain and its actual use criteria.

[中文导读](learning.zh-CN.md) | [Offline comparison](../archive/exhibits/docs/search.html) |
[Earlier search](README.md) | [Passing proofs forward](CARRY.md)

## What we changed

For the goal `x ∈ ({y} : Set α)`, the assumption `H : x = y` is already a
proof. The [earlier search](Singleton.lean) saw different head symbols
for membership and equality. It skipped H. The support-ranked library
let the solver take a 523-probe detour around that filter.

**Screened** keeps the original syntactic test. **Open** offers local
proofs as they stand at every goal, even if their heads differ. Trying
one costs a probe, including on failure. Applying a hypothesis as a
function still uses the filter. Retrieval, learning, depth, other filters
and kernel checks stay fixed. We knew the singleton example and the
older results when we planned the comparison. Only the new modules are
a prospective test. See the [protocol](LOCAL.md) and [fixtures](LocalChecks.lean).

## The new statements

We used exact module membership in the next layer of the Mathlib
v4.12.0 import graph. Ten of the 47 modules contributed zero statements.
Of 810 eligible names, 51 have a type matching an older statement and 17
repeat a new type. Removing both groups gives 742 representatives.
The comparison ignores binder names and standardizes universe parameter
names. Equivalent propositions can still have different syntax. The
[manifest](layer.json) lists every match and all 47 modules.

At **256 probes**, default transparency and open hypotheses, the two
searches break down as follows. A direct proof uses only local
assumptions as given or direct closers. Each row includes the failures.

| Statements | Library | Solved | Of which direct | Stopped early unsolved | Unsolved at cap | Probes spent |
|---|---|---:|---:|---:|---:|---:|
| All 810 | Base | 149 | 126 | 92 | 569 | 166,103 |
| All 810 | S first | 149 | 126 | 0 | 661 | 169,812 |
| Unique 742 | Base | 118 | 109 | 86 | 538 | 156,697 |
| Unique 742 | S first | 118 | 109 | 0 | 624 | 160,048 |

We also reran **all 4,050 searches** with a hard stop at 256. The
[short records](../evidence/search/primary-256.json.gz) agree with
the long-run prefixes on hit identity, proof paths, total probes and
stopping status. At 256, S first spends 24,900 probes on helpers and
matches one on 684 statements. None survives into a finished proof.
The difference in total probes is only 3,709 because new attempts can
displace other attempts within the cap.

S ranks pairs by distinct training theorems. F ranks by total occurrences.
For each transparency setting on this layer, all five libraries solve the
same set under both policies at all three planned budgets, **64, 256 and
1,024**. With reducible transparency this is just 19 of 810, including
5 of the 742 representatives.

A further check covers **every integer budget from 1 to 1,024**. For
each statement, none of the four augmented orders reaches a first hit
earlier than its own baseline. This follows directly by comparing the
two first-hit positions, treating a miss as 1,025. With default matching
and open hypotheses, S first delays 23 of the 149 hits and F first delays
12. Both last orders preserve the baseline hit positions. The last base
hit takes 10 probes and the last S-first hit takes 52. At 1,024, S first
has matched at least one helper on 684 statements and used one in zero
final proofs. It has spent 677,460 probes versus 422,609 for base. These
counts describe this restricted search, including its early stopping rule.

## What changed on the earlier statements?

The following are diagnostic comparisons at 256 with default transparency.
The last two columns compare S first with its **open** baseline. Counts
of both gains and losses matter.

| Set | Screened base | Screened S | Open base | Open S | Gains | Losses |
|---|---:|---:|---:|---:|---:|---:|
| Development (256) | 44 | 43 | 45 | 44 | 0 | 1 |
| Confirmation (2,483) | 414 | 414 | 418 | 418 | 0 | 0 |
| Earlier Mathlib (1,745) | 276 | 268 | 295 | 284 | 1 | 12 |

On earlier Mathlib, opening the filter gains 19 statements and loses zero
for base. For S first it gains 18 and loses two. Of the three previous S
advantages, `List.get_attach` remains. Both arms now miss
`List.getElem_attach` and `List.take_one_drop_eq_of_lt_length` at 256.
The singleton falls to H on the first probe in all five arms.

At 1,024, open base and open S first each solve **297**, with 296 in
common. S last solves 298. We doubled the cap **only on the two
disagreements between base and S first**, after seeing the results.

| Statement | First base hit | First S hit | At 1,024 |
|---|---:|---:|---|
| `List.take_one_drop_eq_of_lt_length` | 1,026 | 368 | S only |
| `List.get_reverse` | 62 | 1,401 | Base only |

[Overtime.lean](Overtime.lean) reruns each arm at 2,048, at its first hit
and one probe earlier. Lean checks both proofs at the original type and
compares the expanded expressions with `Expr.equal`, including binder names
and annotations. On each statement the terms coincide. The extended runs
are a diagnostic. The original 1,024-probe results stand, and we have no
2,048-probe result for the entire set.

## Inspect and reproduce

From the repository root with Python 3.10+ the following commands check
the archives and print paired counts, per-budget stopping reasons,
first-hit comparisons and names gained or lost. The offline viewer uses
the original [six runs](replay.json) and [ten additional runs](premises.json).
The viewer's 64-probe restart is a simulation from the recorded traces.

```fish
python3 tools/research.py run premises --check
python3 tools/research.py run premises
python3 tools/research.py run premises --json
node tests/search.cjs
```

For kernel replay use official Linux x86_64 Lean 4.12.0 and the
[pinned Mathlib checkout and dependencies](../Pilot/README.md). For the
external tests build the six older modules and the required additional
modules. The following fish commands also cover all four rounds.
Replace the checkout path. The module list comes from the frozen data.

```fish
set mathlib /path/to/mathlib4
set modules (python3 -c 'from scripts.layout import activate; activate(); import carry, pilot; print(*pilot.EXTERNAL, *(n for g in [carry.read("layer.json"), *carry.read("rounds.json")] for n in g["modules"]), sep="\n")')
pushd $mathlib
lake build $modules
popd
python3 tools/research.py run premises --recheck
python3 tools/research.py run premises --recheck --mathlib $mathlib
python3 tools/research.py run premises --recheck --layer $mathlib
```

The three rechecks rerun all five arms on each statement with at least
one success in that run. The Mathlib command also checks the two extended
runs. These are 1,174 statement and setting pairs, counting repeated
measurements separately. Run `python3 tools/research.py run premises --recheck --primary $mathlib`
for the separate full 256-probe replay. To include the all-failure
cases at 1,024 too, run each
new search below and compare the printed row digest. The six older
screened trials have their own [commands](README.md).

```fish
for mode in reducible default
    set opts
    if test $mode = default
        set opts --unfold
    end
    python3 tools/research.py run search --try-locals $opts --run pilot
    python3 tools/research.py run search --try-locals $opts --run confirm
    python3 tools/research.py run search --try-locals $opts --run mathlib --mathlib $mathlib
    python3 tools/research.py run search $opts --run layer --layer $mathlib
    python3 tools/research.py run search --try-locals $opts --run layer --layer $mathlib
end
```

For interruption recovery, add `--checkpoint` with a trusted directory
outside the repository. Only complete batches are reused, keyed by the
inputs, code, version and loaded module digests. A timeout or failed
audit invalidates the run. The search sees the original environment
under [dependency restrictions](METHOD.md). This is bounded reconstruction
of existing statements. Shared dependencies, the small rule inventory and
the lack of random-library controls limit what these results can say about
other theorem provers.
