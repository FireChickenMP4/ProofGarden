# Can the searcher find a useful split by itself?

**Yes, on three of 1,197 new Mathlib statements.** All three already
work with the original library. Letting the searcher consult additional
proofs that it found earlier gives no further solves. The three gains
come from just two modules, and all six branches close by reflexivity.

The task is to reconstruct existing theorems from their types. A fixed
rule takes the first eligible binder in declaration order. It gets no
proof skeleton, example split or target name. The imported environment
contains the original declarations. We restrict the search menu and
check each proof for dependencies on the target.

[Try five examples offline](../archive/exhibits/docs/cases.html) |
[中文导读](learning.zh-CN.md#只给题面能自己拆开吗) |
[Primary plan](CASES.md) | [Binder comparison](PIVOT.md) |
[Search records](../evidence/search) | [Report code](../scripts/search/case_report.py)

## A complete proof from the statement

Take `Part.to_ofOption`. Start with an optional value, view it as a
partial value and convert it back. Does the result equal the input?
The unknown input blocks a direct `rfl`. The searcher selects it
from the statement and creates one goal per constructor. For `none`
the two sides reduce to `none`. For `some x` they reduce to `some x`.

All three split policies spend **64 + 1 + 1 + 1 = 67 probes** here.
They try the ordinary search, pay for one case split and solve both
branches on their first attempts. Each branch gets a separate allowance
(96 and 95 probes). Lean checks both proofs and their assembly at the
original type. The combined proof uses one of the three allowed
non-direct steps. A successful branch alone never scores.

The same pattern works twice on edit distance. The searcher splits the
remaining target list in the first identity, and the target list in the
second. Both equations simplify by computation when the relevant list
constructor is known.

| New solve | Split | Ordinary probes before exhaustion | Split probes |
|---|---|---:|---:|
| `Part.to_ofOption` | Optional value | 1,057 | 67 |
| `levenshtein_nil_cons` | List tail | 1,511 | 67 |
| `suffixLevenshtein_nil'` | List | 1,113 | 67 |

The exhaustion column is a **post hoc check** on these three statements
only. The original base search misses at 256 probes and again at 1,024.
At a cap of 16,384 it exhausts its own three-step search space at the
counts above. [Three standalone proofs](CaseExamples.lean) also check
that bare `rfl` fails, that `cases` followed by `rfl` succeeds and
that each type agrees with its Mathlib counterpart. The first proof
uses no axioms. The other two depend on `propext`. These demonstrations
do not enter the solver's menu.

### Could it still do this without the original declarations?

Yes. In a second post hoc check, [the isolation runner](../scripts/search/case_isolate.py)
reads only the first 315 lines of `Mathlib/Data/Part.lean` and the first
202 lines of `Mathlib/Data/List/EditDistance/Defs.lean`. Both prefixes
end after the definitions we need and before any of the three theorems.
We check each prefix against its pinned digest. For each file we
elaborate that prefix and supply the statements as propositions.
[Lean rejects the run](CaseIsolation.lean) if either complete module
or any of the three original declarations is present in the environment.

With the split enabled and only the original library, each proof still
takes 67 probes. The unsplit base result, chosen variable, prefix, child
type hashes, candidate lists, traces, proof hashes and costs for parent
and local reproduce their archived values. A separate process imports
each complete module to check the supplied statements against the
original declarations.
The elaborated statements also agree across processes, including type
class arguments. This check covers only the three gains using the
original library. The main study includes both successful and failed
searches in the full imported environment.

## New statements

We selected 38 modules by imports and directory, after the earlier 64.
Seven yielded no eligible names. Of 1,254 names, 57 shared a type with
the prior inventory or another representative. We kept 1,197 and
searched them as one batch with no new admissions. The
[manifest](frontier.json) records both layers, direct imports,
overlaps and ordered membership digests. Shared foundations and
mathematically equivalent statements can remain.

| Policy | Solved | Gained vs base | Lost vs base | Total probes |
|---|---:|---:|---:|---:|
| Base, original library | 253 | 0 | 0 | 235,090 |
| Growing, 256 earlier proofs added | 253 | 0 | 0 | 236,251 |
| Parent, split and keep the original list | 256 | 3 | 0 | 233,243 |
| Local, retrieve again for each branch | 256 | 3 | 0 | 233,198 |
| Reuse, retrieve for each branch with earlier proofs | 256 | 3 | 0 | 233,182 |

Base and parent solve 253 in common and both miss 941. The three split
policies solve exactly the same statements. Each gets up to 256 probes
per target including the split. Candidate ranking, head screening,
kernel checks and library construction are outside this count. These
totals cannot establish a speedup.

| Selection layer | Modules | Targets | Base | Parent | Gains | Losses |
|---|---:|---:|---:|---:|---:|---:|
| All newly available modules after exclusions | 33 | 898 | 194 | 194 | 0 | 0 |
| Next available layer under `Mathlib/Data` | 5 | 299 | 59 | 62 | 3 | 0 |

In `Mathlib.Data.List.EditDistance.Defs`, solves rose from 18 to 20 out
of 33. In `Mathlib.Data.Part`, they rose from 38 to 39 out of 149.
Removing both modules leaves zero gains. The full module table,
including empty modules, is
in the `modules` field of the JSON report. The sample was selected
by dependency order. Three related examples provide limited evidence
about other libraries or more general proof search.

## Where the other splits stop

On 1,109 statements there is no eligible binder. On 10 more the
ordinary prefix already succeeds. The remaining 78 split after exactly
64 probes. Their first eligible binders are 60 natural numbers, 12
lists, four optional values and two subtypes. The subtypes have one
constructor each. The searcher generates 154 child statements.

| Policy | Solved children | Hit cap | Exhausted choices | Partly solved targets | All children solved | Over depth |
|---|---:|---:|---:|---:|---:|---:|
| Parent | 10 | 119 | 25 | 4 | 3 | 0 |
| Local | 10 | 118 | 26 | 4 | 3 | 0 |
| Reuse | 10 | 118 | 26 | 4 | 3 | 0 |

In reuse, the three monotonicity statements close the zero case with
a local hypothesis. `Levenshtein.impl_length` closes the empty-list
case by reflexivity. Each still has an unsolved sibling. Another 71
targets have no solved child at all.

The growing ordinary search changes 671 retrieval lists and uses zero
stored proofs in its solutions. After splitting, local changes 56 of
154 lists relative to parent. Reuse changes 63 relative to local.
All 63 include an earlier proof. Only two of those branches finish,
both for `Part.to_ofOption`. Reflexivity closes each before a stored
fact is needed. **No branch proof in the new batch uses an earlier
proof.**

## Development check

All 691 previously studied statements stay separate. Both ordinary
controls reproduce their earlier records exactly. On 326 statements
there is no eligible binder. Another 48 finish in the prefix. The
remaining 317 split on 179 natural numbers, 136 lists, one sum and
one existential proof, giving 633 children.

| Policy | Solved | Gains vs base | Losses vs base | Probes | Child solves | Partial targets |
|---|---:|---:|---:|---:|---:|---:|
| Base | 138 | 0 | 0 | 140,020 | N/A | N/A |
| Growing | 138 | 0 | 0 | 140,044 | N/A | N/A |
| Parent | 139 | 1 | 0 | 126,546 | 77 | 75 |
| Local | 139 | 1 | 0 | 126,368 | 78 | 76 |
| Reuse | 139 | 1 | 0 | 126,380 | 78 | 76 |

All three gain `Stream'.iterate.eq_def`. Splitting the natural number
leaves two reflexive equalities and costs 67 probes in total. No
assembly exceeds the depth limit in either cohort. Reuse changes 175
child lists relative to local. Of these, 17 branches succeed, one uses
an earlier proof and none contributes a transfer at the target level.

In `List.destutter_is_chain'` the searcher independently selects the
list. Parent spends 98 probes. Local tries two more candidates on the
nonempty branch and spends 100. Reuse keeps those 33 nonempty attempts
and uses `List.chain'_nil` to solve the empty branch in one probe
instead of two. That brings the total to 99. No policy closes the
nonempty case. We knew the [manual repair](REPAIR-RESULTS.md) when
we designed the experiment.

## First or last eligible binder?

The [secondary comparison](PIVOT.md) was specified after inspecting
16 development statements and before reading the new batch's scores.
We repeat only multi-choice cases, with the same prefix and budget.
There is no best-of-two score.

In the new batch 24 statements have multiple choices. Two close in the
prefix. Of the 22 actual switches only one changes the inductive family.
Each split policy gains zero and loses zero full statements. Under reuse
the number of completed children rises from 10 of 154 to 13 of 153,
with seven partly solved statements instead of four. The children
themselves can change when we move the split.

Of 124 multi-choice development statements, 117 switch, ten across
families. Each policy again has zero gains and zero losses. Reuse
completes 83 of 632 children and leaves 81 targets partly solved. For example,
in `List.nthLe_tail` splitting on the index leaves both children open.
Splitting on the list closes the nonempty case by reflexivity. The
empty case still needs a proof from an impossible index assumption.

## Does a stored proof fit a branch directly?

After seeing the primary evaluation outcomes we added a diagnostic.
For each first-choice child we tried **every** available earlier proof
once as its first and only step, even when the ordinary ranking or
syntactic head test would exclude it. We used the same stage-specific
admissions and verified the constructor and type digest against each
original branch. Each pair gets its own one-probe run. A successful
unification may still leave goals or missing data. A direct hit requires
the designated alias, a closed proof and the kernel check again after
expansion. These extra attempts never contribute to the scores above.

| Cohort | Children | Independent pairs | Matched pairs | Checked direct pairs | Children proved directly | Local misses with a match |
|---|---:|---:|---:|---:|---:|---:|
| New | 154 | 39,424 | 97 | 29 | 7 | 0 of 144 |
| Development | 633 | 82,678 | 366 | 113 | 58 | 0 of 555 |

**Every direct hit was on a branch the original library already solved.**
On the new batch, local used `Eq.refl` for all seven. Two of the 29
direct pairs made the top eight, for the two branches of
`Part.to_ofOption`. Both reuse searches stopped at reflexivity.
Of the seven branches, one still has an unsolved sibling.

Of the 58 development branches, local solved 55 by `Eq.refl`, two
by `Iff.rfl` and one by `of_eq_true` followed by `Eq.refl`. The last
is the known empty-list case. Of 113 direct pairs, only that one made
the top eight. The searcher used it in the branch proof. In 56
development statements with a direct hit, at least one sibling remains
open even if we consider both local and direct hits. All checked direct
pairs in both cohorts would pass the ordinary syntactic head test.

**One dependency exclusion.** The first development diagnostic stopped on
`List.getLast_tail`, in the empty-list case. Applying
`Opposite.unop_op` led Lean to instantiate its argument using
`List.getLast.proof_3`. The helper proves that the empty list equals
itself, but falls outside the allowed dependencies. We kept the original
allowlist. The diagnostic now records these inferred constants separately
before checking admissible proofs. It uses the same one-probe
`forceFirst` operation as [the earlier test](Reach.lean). The excluded
pair counts as a unification match and receives no proof credit. Local
solves this child in two probes. The other child remains open. A
[small Lean test](CaseFitChecks.lean) reproduces the extra dependency
and checks its rejection without importing Mathlib.

We captured the exception in a separate diagnostic replay. All 82,677
other development pairs were identical in the final run. The new
batch replay was byte-identical. All unrelated audit failures still
abort a run. The pinned records include the excluded pair under
`outside`. The two-by-two [offline table](../archive/exhibits/docs/cases.html#overlap)
counts a child only once even if several earlier facts prove it.

The check covers direct use at these branch roots. A longer chain,
another pivot or a different decomposition could still make an earlier
proof useful. [Lean implementation](CaseFit.lean) |
[Pair checks](../scripts/search/case_fit.py)

## Inspect and reproduce

With Python 3.10+ from the repository root, inspect the pinned archives
using the commands below. The JSON report includes per-module results,
binder families, whole-statement pairings, both binder choices, and the
direct-use diagnostic. The offline checks validate the records and
recompute rankings, charges and outcomes. Lean replay separately tests
that the search produces those records.

```fish
python3 tools/research.py run case_report --check
python3 tools/research.py run case_report
python3 tools/research.py run case_report --changes base parent
python3 tools/research.py run case_report --name Part.to_ofOption
python3 tools/research.py run case_report --name List.getLast_tail
python3 tools/research.py run case_report --json
node tests/cases.cjs
```

For Lean replay use the official Linux x86_64 release of Lean 4.12.0.
Start with the [pinned checkout](../Pilot/README.md), including its
dependencies and the [earlier modules](LOCAL-RESULTS.md#inspect-and-reproduce).
Build the 38 additional modules in the same checkout. Replace the path
in these fish commands.

```fish
set mathlib /path/to/mathlib4
set new_modules (python3 -c 'from scripts.layout import activate; activate(); import carry; d = carry.read("frontier.json"); print(*d["first"], *d["extra"], sep="\n")')
pushd $mathlib
lake build $new_modules
popd
python3 tools/research.py run case_frontier $mathlib --check
python3 tools/research.py run cases --smoke
python3 tools/research.py run case_isolate $mathlib
python3 tools/research.py run case_report --recheck $mathlib
```

The last command rebuilds histories, runs the examples and repeats both
cohorts, including missed statements, alternate binders and forced
applications. Allow time for the development statements involving
`Computation`. The repository's offline `check.py` uses the archived
records and synthetic controls without a Mathlib checkout.
