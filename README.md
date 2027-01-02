# ProofGarden

[![Verification](https://github.com/FireChickenMP4/ProofGarden/actions/workflows/verify.yml/badge.svg?branch=main)](https://github.com/FireChickenMP4/ProofGarden/actions/workflows/verify.yml) · [中文](README.zh-CN.md) · [Research index](docs/README.md)

**Formal and empirical studies of proof reuse in Lean 4.**

ProofGarden investigates how reusable proof templates affect derivation cost,
proof-term compression and bounded proof search. The project contains formal
results for a restricted grammar and reproducible experiments on Lean and
Mathlib. It is a research artifact, not a general-purpose theorem prover.

A central distinction is that compressing an existing proof does not imply
finding more proofs under a fixed search budget.

## Principal results

- **Restricted proof grammar.** Eight of 28 additional templates at capacity
  three suffice to attain the full library's worst-case cost at every size.
  At capacity four, exactly seven minimum libraries of 24 templates exist
  among 118 candidates. These are statements about the specified grammar,
  formalized in Lean. [Classification](Capacity/README.md)
- **Proof-term compression.** Eight support-ranked templates fold 959 of
  3,005 held-out Lean proof terms, compared with 109 using occurrence-ranked
  templates. Training uses 2,644 Nat/List declarations. Folding supplied
  proofs does not establish increased search coverage. [Study](Pilot/README.md)
- **Bounded proof search.** In six Mathlib modules under reducible
  transparency, prioritizing learned templates decreases coverage from 61
  to 51 at 256 probes. On 2,483 reserved Lean statements, five search arms
  solve identical sets of 10 under reducible transparency and 414 under the
  later default-transparency setting. [Study](Search/README.md)
- **Transfer and decomposition.** Carried proofs change 230 retrieval
  lists across 691 targets without changing the 138 solutions. Case
  decomposition adds three solutions on 1,197 targets; all three are
  available to the original library. [Transfer](Search/CARRY-RESULTS.md) ·
  [Decomposition](Search/CASES-RESULTS.md)

The formal classification concerns named calls in explicit tree derivations
with independently filled holes; it does not count arbitrary Lean proofs.
The empirical comparisons are conditional on their corpora, deterministic
search procedures, matching rules and budgets. A probe is a candidate attempt,
not elapsed time. See the [research index](docs/README.md) for the formal
statements, paired controls and negative results.

[Historical technical report](docs/report.md) ·
[Report PDF](docs/ProofGarden.pdf) · [Search protocol](Search/PROTOCOL.md) ·
[Experiment records](Search/README.md)

## Reproducibility

Requirements: Lean 4.12.0 with Lake, Python 3.10+; Node.js 18+ is optional
for archived viewer tests. The archived compiler is the Linux x86-64 release.

```sh
python3 tools/research.py archive    # frozen evidence and report recomputation
python3 tools/research.py smoke      # small Lean proof/search checks
python3 tools/research.py regular    # repository-wide verification
python3 tools/research.py full       # expensive historical replay
```

The archive mode does not freshly run Lean; the full mode is not a full
Mathlib corpus reconstruction. See [reproduction guide](docs/reproduce.md)
for scopes, exact dependencies, and corpus-specific commands; run
`python3 tools/research.py list` to list the individually runnable drivers.

## Repository structure

- `Capacity/`, `Reuse/`, `Play/`: formal grammar, classification, examples.
- `Forge/`, `Pilot/`, `Arena/`, `Boundary/`, `Transfer/`, `Search/`: Lean
  implementations, study protocols and experiment-specific records.
- [scripts/](scripts/): core, experimental, search, analytical and verification
  Python drivers.
- [evidence/](evidence/): canonical empirical archives.
- [docs/](docs/): report and methodological notes.
- [tests/](tests/), [tools/](tools/): test suite and reproducibility entry point.
- [archive/](archive/): earlier presentation material and offline exhibits,
  retained apart from the research documentation.

## Research status and citation

The public technical report is historical working material, not a
peer-reviewed publication. The repository preserves the corresponding
formal statements, methods and experimental records. AI assistants
contributed code, proofs and exposition.

Cite this software using [CITATION.cff](CITATION.cff) and record the exact
Git revision and toolchain used. See [CONTRIBUTING.md](CONTRIBUTING.md) for
reproducible issue reports. Released repository contents are licensed under
[Apache-2.0](LICENSE).
