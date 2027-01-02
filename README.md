# ProofGarden
[中文](README.zh-CN.md)

ProofGarden is an experimental study of reusable proof templates and bounded
automated theorem search in Lean 4. It separates proof-term compression
from search performance and from the ability to solve previously unsolved
targets under a fixed search budget.

## Results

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

These results are conditional on the formal grammar, selected corpora,
deterministic search procedures, matching rules and budgets. A probe is a
candidate attempt, not elapsed time. The empirical comparisons do not
establish limits on other provers or learning systems.

[Technical report (working document)](docs/report.md) ·
[PDF](docs/ProofGarden.pdf) · [Method](METHOD.md) ·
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

The technical report is a working document, not a peer-reviewed publication.
AI assistants contributed code, proofs and exposition. Claims are supported
by the specified formal statements and experimental records, not model
authority. Cite the software using [CITATION.cff](CITATION.cff), including the
exact Git revision and toolchain. See [CONTRIBUTING.md](CONTRIBUTING.md) for
reproducible issue reports and [LICENSE](LICENSE) (Apache-2.0).
