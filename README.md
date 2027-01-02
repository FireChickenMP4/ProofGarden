# ProofGarden

**When does a reusable lemma actually help solve a new theorem?**

An open Lean 4 research project on proof compression and bounded theorem
search. We study both the mathematics of small proof-template libraries
and the experimental question of whether learned lemmas increase coverage
when finding new proofs under a fixed search budget.

[简体中文](README.zh-CN.md) · [Five-minute introduction (中文)](docs/first-proof.zh-CN.md) ·
[Technical report](docs/report.md) · [Reproducibility](docs/reproduce.md) ·
[Interactive reader](index.html)

## What has been demonstrated?

| Research question | Evidence |
| --- | --- |
| **Small proof libraries.** How many reusable templates suffice to match the full library's hardest proof at every size? | In a restricted action/loop/composition grammar, 8 of 28 extra size-three templates suffice; at capacity four exactly seven minimum libraries of 24 out of 118 exist. [Lean classification](Capacity/README.md) |
| **Proof compression.** Can learned shortcuts shorten real proof terms? | Eight support-ranked pairs fold 959 of 3,005 held-out Lean proofs, compared with 109 for occurrence-ranked pairs. [Pilot](Pilot/README.md) |
| **Proof search.** Does the same learned library help find new proofs? | Under reducible transparency, leading with learned lemmas reduced coverage from 61 to 51 at 256 attempts on six Mathlib modules. On 2,483 reserved Lean statements all five searches solve the same 10 with reducible transparency and the same 414 under the later default-transparency setting. [Search experiments](Search/README.md) |
| **Transfer and decomposition.** Can newly solved facts or invented intermediate goals help? | Across 691 later statements, carrying earlier proven facts changed 230 retrieval lists without changing the 138 solutions. A separate case-split search gained three out of 1,197 targets using the original library; adding carried facts did not add further wins. [Carry](Search/CARRY-RESULTS.md) · [Case splits](Search/CASES-RESULTS.md) |

**Why publish negative results?** A proof is shorter when a shortcut replaces
part of an existing proof. New coverage requires that the shortcut make an
otherwise unsuccessful search succeed. These are different outcomes.
Deterministic workloads, preserved traces, matched search budgets and
kernel checks make the distinction testable. The evidence does not establish
a general limit on modern proof assistants or AI reasoning: the grammar,
corpora and search policies are restricted, and probes are not elapsed time.

## Try it

Install Lean **4.12.0** (with Lake), Python 3.10+, and optionally Node.js 18+
for the reader tests. The archived compiler version is Linux x86-64.
No model API or credentials are needed.

```sh
python3 profiles.py
lake env lean Play/Profiles.lean
```

Expect `[3, 2]`, `[4, 5]`, and `[4, 3]` as the first three lines.
Open [index.html](index.html) or [the template-library comparison](docs/choice.html)
locally for an interactive introduction.

## Reproduce

```sh
python3 tools/research.py archive  # verify archived files and recompute reported results
python3 tools/research.py smoke    # small Lean proof/search fixtures
python3 tools/research.py regular # existing repository-wide checks
```

For the expensive historical replay, use
`python3 tools/research.py full` (allow an hour or more). It does not
automatically rerun every Mathlib corpus. The
[reproducibility matrix](docs/reproduce.md) explains the exact scopes,
requirements, integrity checks and how to re-run larger corpora separately.

## Project map

| Location | Role |
| --- | --- |
| [Capacity/](Capacity/README.md), [Reuse/](Reuse.lean), [Play/](Play/Garden.lean) | Formal grammar, proofs, classification and examples |
| [Forge/](Forge/README.md), [Pilot/](Pilot/README.md) | Learned proof patterns and folding real proofs |
| [Arena/](Arena/README.md), [Boundary/](Boundary/README.md) | Search cost measurements and certificates |
| [Search/](Search/README.md) | Proof search, transfer, case decomposition and results |
| [evidence/](evidence/) | Archived records and small independent proofs |
| [docs/](docs/) and [index.html](index.html) | Technical report, PDF and offline interactive experiments |
| [tools/research.py](tools/research.py), [tests/](tests/) | Reproducibility entry point and tests |

The root Python files are the original experiment drivers. Their relative
imports and evidence paths are retained intentionally. The
[historical guide](README.history.md) preserves previous explanations
and links to all interactive experiments (also [中文](README.zh-CN.history.md)).

## Research status and citation

This is ongoing research, not a claim of journal peer review. The
[technical report](docs/report.md) is a working research document. AI
assistants contributed code, proofs and exposition; the reproducible
artifacts and Lean kernel checks, not a model's authority, support
specific claims.

Read the [method](METHOD.md), [open problems](docs/open-problems.md),
and [contribution guide](CONTRIBUTING.md). Cite the software via
[CITATION.cff](CITATION.cff) and record the exact commit and toolchain.
[Apache-2.0](LICENSE).
