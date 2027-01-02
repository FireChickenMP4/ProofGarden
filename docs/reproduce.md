# Reproduction guide / 复现指南

This guide describes the publicly available research snapshot at
`d07928b5131c45b06baa83d1a7f4662e1ef871cc`. Record the actual Git commit
used for a replication (it also records the precise source and archive
versions).

## Requirements and reproducibility matrix

- Python 3.10+ (standard library); Linux x86-64 Lean 4.12.0 and Lake for
  kernel replay. The [toolchain file](../lean-toolchain) pins Lean.
- Node.js 18+ enables the offline interactive viewer tests. Regular tests
  explicitly report skipping viewer tests if Node is unavailable.
- The original runners prefer an adjacent `../../work/lean-4.12.0-linux/bin`
  distribution when present, otherwise the toolchain on PATH. The unified
  entry point verifies the Lean version. See the pinned binary checksum in
  the [CI workflow](../.github/workflows/verify.yml).
- A clean [Mathlib v4.12.0 checkout, commit 809c3fb](https://github.com/leanprover-community/mathlib4/tree/809c3fb3b5c8f5d7dace56e200b426187516535a), with locked dependencies is required only
  for the corresponding Mathlib experiment replays. Follow each study's
  build and module instructions; do not use arbitrary latest Mathlib.

Run the following commands from the repository root (or use an absolute
path to tools/research.py from another directory):

| Command | Scope | Requires Lean? |
| --- | --- | --- |
| `python3 tools/research.py archive` | SHA-256 of selected canonical archived files; recompute seven public search, local, reach, branch, citation, repair and case-comparison reports | No |
| `python3 tools/research.py smoke` | Small profiles and search/case fixtures; before/after evidence digests | Yes |
| `python3 tools/research.py regular` | Existing `check.py` CI test suite, archived checks, offline integrations, selected real Lean examples and optional viewer tests | Yes |
| `python3 tools/research.py full` | Existing `check.py --full`; expensive historical replay including archived timing sample checks (an hour or longer) | Yes |

The archive command is not a full fresh proof replay; digest agreement
only certifies byte identity against the archived manifest, and numerical
checks recompute reported aggregates from those records. Mathematical
proof replay uses Lean. The full suite is not a replacement for new
independently built Mathlib corpora.

## Focused Mathlib replays

Read the exact original task protocols: [folding](../Pilot/README.md),
[search](../Search/README.md), [local hypotheses](../Search/LOCAL-RESULTS.md),
[carry](../Search/CARRY-RESULTS.md), [case decomposition](../Search/CASES-RESULTS.md).
The individual CLI commands below correspond to the original on-disk tools;
the Mathlib checkout is a separate source tree.

```sh
python3 tools/research.py run search_report --recheck --mathlib /path/to/mathlib4
python3 tools/research.py run premises --recheck --layer /path/to/mathlib4
python3 tools/research.py run case_report --recheck /path/to/mathlib4
```

Use the Mathlib commit and module build prerequisites recorded in the linked
original experiment documents. These runs may take substantial time. Use
a clean disposable checkout or new output location when running any
historical command that regenerates artifacts. Avoid comparing raw timing
across machines as if the environment is identical.

## Archive policy

[tools/archived-evidence.sha256](../tools/archived-evidence.sha256) lists a
curated selection of the already public experiment records, evidence,
reader and report PDF. It identifies the frozen snapshot, not an external
signature and not all source files. The Git commit identifies all source
files. The archive/regular/smoke/full commands verify the manifest and the
archive/smoke/regular/full commands recheck it after execution. A mismatch
fails closed.

Keep canonical inputs and records tracked at their historical paths. Do not
automatically delete archived evidence or large checked-in results. Generated
build intermediates and local scratch outputs belong out of Git; put
disposable output in ignored `repro-out/` or a separate directory. For a
new experiment, preserve the original protocol, input digest, exact
toolchain, complete logs and output manifest separately from the old evidence.
Do not rewrite the archive manifest merely to make failing checks pass.

The technical report [source](report.md) and [PDF](ProofGarden.pdf) are
public working material.

## Script relocation / 旧实验路径

The research drivers are organized under scripts/{core,experiments,search,analysis,verification}.
Run `python3 tools/research.py list` for the registry and
`python3 tools/research.py run NAME [ARGS...]` for any former root Python
driver (NAME may also include .py). No root compatibility copies are
needed. Historical experiment data and pinned protocol text are unchanged.

Some historical archives record the old root filenames and source hashes
as input identity. `scripts/layout.py` maps old logical filenames to the
new physical files. For the exact mechanically edited source versions,
`scripts/relocation-hashes.json` records both the original public source
SHA-256 and the exact relocated SHA-256. Only a byte-exact hash match to
the audited relocation-only version maps to the historical hash; an
arbitrary edit retains its actual new hash and cannot pass an old identity
check. The pinned public Git base for independent audit is
`3f87ac97743387c6e0350132a3e707be8ef76aff`. This mechanism preserves
historical hashes, not a claim of a new experiment under changed logic.
New search checkpoints fingerprint the physical current source paths and
hashes to avoid reusing the old layout's caches.

For byte-exact original tools, checkout the pinned revision separately
(`git worktree add --detach /path/to/old-layout 3f87ac97743387c6e0350132a3e707be8ef76aff`).
The historic viewer was moved to archive/exhibits; its generated homepage
and data retain their original bytes. Any linked navigation adjustments
are presentation-only. Its old embedded command examples refer to the
historical revision; translate with the run command above.
