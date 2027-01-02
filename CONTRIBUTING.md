# Contributing to ProofGarden

A counterexample can be a complete contribution. Start with a small tree and a claim that someone else can check. Questions in English or Chinese are welcome.

欢迎用中文或英文交流。即使不会写 Lean，也可以贡献一个能让某条猜想失效的小例子。建议写清目标、可用规则和你数出来的调用次数。

## Where to start

- Use [Discussions](https://github.com/FireChickenMP4/ProofGarden/discussions) for questions and early conjectures. Include the quantifiers. An example that beats the worst case on one tree may leave the maximum unchanged.
- Use [Issues](https://github.com/FireChickenMP4/ProofGarden/issues) for a reproducible mismatch. Include the commit, tool versions, smallest input, expected result and actual result. Remove private paths, credentials and personal details from logs.
- For a proof change, identify the precise theorem statement. Include the output of `#print axioms` on the public result and a small example at the boundary. For a bug fix, include a test that fails on the original code.

## Local checks

Use a trusted Linux x86_64 checkout with the official Lean 4.12.0 release, Lake, Python 3.10+ and Node.js 18+ for the reader tests. The archived runner prefers `../../work/lean-4.12.0-linux/bin` relative to the project root if it contains `lean`. Check that location before running the scripts. Otherwise the scripts use `PATH`.

| Change | Check from the repository root |
|---|---|
| Bounds, minimum libraries or proof costs | `python3 tools/research.py run profiles` |
| Capacity-four comparison | `python3 tools/research.py run distribution_d4 --json` prints the `census` block in [choice.html](archive/exhibits/docs/choice.html). Run `python3 -m unittest discover -s tests -p test_distribution_d4.py` to check the data. |
| Original search, examples or viewer | `python3 tools/research.py run check` |
| Proof-term folding | `python3 tools/research.py run pilot` and `python3 tools/research.py run pilot --rename`. See [external replay](Pilot/README.md) for the optional Mathlib checkout. |
| Viewer source under `archive/exhibits/reader/` | `python3 tools/research.py run reader` then `python3 tools/research.py run reader --check` and the regular checks |
| Enumeration or experimental protocol | `python3 tools/research.py run check --full` on a clean checkout |
| Documentation | Check relative links and run the examples you changed |

`lake build` builds the base library. The Python checks compile the additional proof files. The regular check includes every capacity theorem, then samples the larger experiments. The full run also compares four capacity-three libraries through size nine and all seven capacity-four optima through size eight. Both checks verify the archived timing samples. They do not remeasure the timing experiments. On GitHub, pull requests run the regular checks. Maintainers can request the full run through **Actions -> Verify ProofGarden -> Run workflow -> full**.

## Keep experiments comparable

1. Separate a new conjecture from a measured result and a theorem. State the grammar, rule costs, target selection and any tuning on the evaluation set.
2. Several historical experiments record input fingerprints. A mismatch tells readers that the archived evidence belongs to a different program. For a new experiment, use a separate module and link its protocol. If a previous experiment changes, regenerate and review the affected evidence.
3. Keep generated builds, checkpoints and private notes under `.lake/`, `.runs/` and `.local/`. Review the staged diff before committing.

Contributions are covered by the repository's [Apache-2.0 license](LICENSE). For research collaborations, discuss credit and authorship with the people involved before preparing a manuscript.
