# What happened to the proofs we retrieved?

The [four-round experiment](CARRY-RESULTS.md) produced no new solutions.
We went back to the same statements to separate two questions. Did the
searcher actually try the earlier proofs? Would any of them work as the
first step if we skipped ranking entirely?

[中文导读](learning.zh-CN.md#旧证明排到第一位会怎样) |
[Diagnostic plan](REACH.md) | [Lean replay](Reach.lean) |
[Raw records](../evidence/search) | [Report code](../scripts/search/reach_report.py)

## Follow one search

Take `Set.singleton_op`. Its goal says that taking the opposite of a
singleton set gives the singleton of the opposite element. At probe 94,
after applying transitivity, the growing searcher matched
`Opposite.unop_op`. At probe 237 it matched the same fact after symmetry
and transitivity. Both paths failed.

Why can a fact match twice without finishing the proof? Transitivity
splits `A = B` into `A = ?m` and `?m = B`. Here `?m` is an unknown
intermediate value. The theorem `unop (op x) = x` reduces to `x = x`.
Filling the first goal by reflexivity can simply set `?m` to `A`, leaving
`A = B` to prove. [A checked example](RootExamples.lean) shows the
reduction and this split. The log records the path and whether the goal
had unknowns. Exact substitutions are unavailable.

## How far did the retrieved facts get?

On the **230 statements** with a changed list, we replayed both searches
and required every original outcome to agree, including failures. One
slot is one statement paired with one fact on its list. A slot counts
once even when search visits it several times.

| Round | Carried slots | Never reached | Only filtered | Tried | Matched | Used in a finished proof |
|---|---:|---:|---:|---:|---:|---:|
| 2 | 403 | 160 | 1 | 242 | 5 | 0 |
| 3 | 197 | 23 | 0 | 174 | 0 | 0 |
| 4 | 77 | 11 | 0 | 66 | 2 | 0 |
| All | 677 | 194 | 1 | 482 | 7 | 0 |

The first three outcomes after the slot count partition the list.
Tried includes matched. A visit requires both a step and probe budget
left. The head filter is free. Of the 482 tried slots, 270 were tried
on the initial goal and none matched there.

Across 4,167 charged attempts the seven matching slots produced **ten
matches on six statements**. Every match came after `Eq.trans`, sometimes
preceded by `Eq.symm`. Every matched goal contained an expression
metavariable. Each application added zero propositional goals. The
rest of the branch could still have outstanding goals or unknown data.

For comparison, the base search tried 1,077 of its 1,656 training slots
and matched 126. The growing search tried 748 of its 1,083 training slots
and matched 116. Both used one training slot in a finished proof,
`List.getElem_zip` on `List.get_zip`. Different lists and paths make
these descriptive counts.

## Give each fact the first move

We took all 691 later statements, including the ones whose lists never
changed. For each, we gave **every** earlier admitted proof a separate
turn as the first step. We skipped the top-eight limit and the head
filter. A match could continue with the base menu for at most two further
non-direct steps. The 256 probes were **per pair**, including that first
attempt. Results never entered the library.

**None of the 82,519 pairs on the 553 baseline misses matched the
initial goal.** Of these pairs, 41,463 would have passed the usual
head test. Even the others got a full attempt. Each failed after one
probe, before the continuation could matter.

| Prior outcome | Statements | Pairs | Root matches | Checked proofs | Statements solved | Probes |
|---|---:|---:|---:|---:|---:|---:|
| Unsolved | 553 | 82,519 | 0 | 0 | 0 | 82,519 |
| Solved | 138 | 21,489 | 807 | 227 | 130 | 22,921 |

Of the 807 matches, 580 exhausted their continuations and zero ran out
of probes. All 227 successful pairs passed the ordinary head test.
Only four were in the original growing lists. The remaining 223 expose
missed alternatives on statements the base search already solved.

The 130 statements with a successful forced proof were **exactly** the
130 statements the base search solved by `Eq.refl` alone. A single
earlier fact, `Opposite.unop_op`, worked on every one of them. In the
last round, `Computation.get_pure` also worked on all 25 of these
statements. [Lean checks](RootExamples.lean) that the two equality
schemas reduce to reflexivity.

A further look at the libraries helps put this in perspective. In
rounds two through four, 104 of 118, 181 of 203 and 209 of 231 stored
proofs respectively used just `Eq.refl`. These libraries overlap. A short
proof can still have a useful type.

This is a post hoc diagnostic of one unifier on a fixed set of statements.
Changing which stored fact comes first cannot supply a missing initial
match here. The experiment leaves open what happens if another rule
creates a useful subgoal first. It also cannot measure an equal-cost
gain from trying all the alternatives.

The [next experiment](BRANCH-RESULTS.md) tries the stored proofs at
intermediate goals and checks whether the whole statement can be completed.

## Inspect and reproduce

Use Python 3.10+ for the first four commands. The per-statement record
contains the old outcomes, both event logs when retrieval changed, and
all forced pairs. Event `before` is the number of charged probes **before**
that visit. Add one for a charged attempt's probe number.

```fish
python3 tools/research.py run reach_report
python3 tools/research.py run reach_report --check
python3 tools/research.py run reach_report --json
python3 tools/research.py run reach_report --name Set.singleton_op
python3 tools/research.py run reach --smoke
python3 tools/research.py run reach_report --recheck $mathlib
```

The smoke test needs Lean 4.12.0 and includes a case where the base
search fails and the forced proof succeeds at its last allowed probe.
For `--recheck`, [prepare Mathlib](LOCAL-RESULTS.md#inspect-and-reproduce)
with the [later rounds](CARRY-RESULTS.md#verify-or-rerun) as well. This
rebuilds the earlier libraries and replays **all candidates** on each
statement where a carried fact matched in the corresponding diagnostic.
It also checks the reflexivity examples. The offline check verifies the
pinned records, order, accounting and agreement on common initial visits.
It cannot establish that every rejection was correct.

For a full rerun including every rejection, run the following and compare
each output's `sha256` with [the six digests](reach.json). Unification can
be slow even for a single probe.

```fish
set out (mktemp -d "$HOME/proofgarden-reach.XXXXXX")
for i in 2 3 4
    for mode in observe force
        python3 tools/research.py run reach --run $mode --round $i --mathlib $mathlib > "$out/$mode-$i.json"
    end
end
```
