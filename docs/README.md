# Research index

[Repository overview](../README.md) · [中文](../README.zh-CN.md) · [Reproduction guide](reproduce.md)

The project distinguishes formal results for a specified proof grammar from
empirical comparisons of fixed search procedures. The following index links
to the original statements, protocols and records rather than a new analysis.

## Formal results

| Research question | Statement and evidence |
| --- | --- |
| What is the minimum library matching the full library's worst-case cost at every size? | [Grammar, cost model and classification](../Capacity/README.md); [Lean classification](../Capacity/Classification.lean) |
| What exactly does a minimum-cost certificate establish? | [Minimum-cost recurrence](../Boundary/Minimum.lean); [certificate audit](../Boundary/Audit.lean) |
| How do optimal library choices depend on the target distribution? | [Seven-library comparison](choice.md); [finite-size results](finite.md); [long-run analysis](long-run.md) |
| Which questions in the specified grammar remain open? | [Open problems](open-problems.md) |

The cost in the formal grammar is the count of named calls in explicit tree
derivations. It excludes shared subterms, arbitrary rewriting, library
construction costs and wall-clock search time.

## Empirical studies

| Study | Protocol and recorded results |
| --- | --- |
| Folding known proof terms using learned pairs of calls | [Pilot](../Pilot/README.md) |
| Searching from statements with the same component facts and different candidate ordering | [Protocol](../Search/PROTOCOL.md), [paired results](../Search/README.md) |
| Local hypothesis filtering and matching transparency | [Local results](../Search/LOCAL-RESULTS.md) |
| Carrying earlier verified facts to later modules | [Transfer results](../Search/CARRY-RESULTS.md) |
| Intermediate-goal reachability, proof substitution and repair | [Reach](../Search/REACH-RESULTS.md), [branch](../Search/BRANCH-RESULTS.md), [substitution](../Search/CITATION-RESULTS.md), [repair](../Search/REPAIR-RESULTS.md) |
| Explicit case decomposition | [Protocol](../Search/CASES.md), [results](../Search/CASES-RESULTS.md) |

Equal solved counts do not in general imply equal solved sets; consult the
paired results. A successful substitution in a supplied proof is not an
independent proof discovery. A candidate probe is not a unit of elapsed
execution time. Failed searches establish neither falsity nor unprovability.

## Reproduction and historical material

- [Reproduction guide](reproduce.md): pinned toolchain, verification scopes,
  external corpus requirements and frozen archive policy.
- [Historical technical report](report.md) and [its PDF](ProofGarden.pdf):
  public working material for the formal grammar study.
- [Original small-scale experiment protocol (Chinese)](../METHOD.md).
- [Archived presentation material and offline exhibits](../archive/README.md).
- [Software citation](../CITATION.cff): record the exact Git revision used.
