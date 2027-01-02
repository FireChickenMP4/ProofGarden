# Learning short proof steps from Lean

Can the same eight shortcuts help many different proofs and also save the most
work in total? On the two corpora here, **the choice of score changes the
answer**. Counting distinct training theorems reached more new proofs.
Counting repeated occurrences saved more theorem references, with large
contributions from a few proofs. Both are heuristics.

[中文实验课](lesson.zh-CN.md) | [Protocol](PROTOCOL.md) | [Frozen helpers](selection.json) | [Runner](../scripts/search/pilot.py)

## A fold you can inspect

Run `python3 tools/research.py run pilot --example` from the repository root. The first learned
helper has this type and proof, with readable binder names.

```lean
theorem finish (P Q : Prop) (h : P = Q) (k : Q = True) : P :=
  of_eq_true (Eq.trans h k)
```

Lean's proof of `Fin.lt_irrefl` reduces “a is not less than itself” to “a is
at most itself” and then to truth. Its two existing intermediate proofs are
arguments to `finish`. The original body has four theorem references. The
replacement has three. Expanding the generated helper recovers the original
expression, and the kernel checks the new proof at the original type.

The helper itself costs two references. One use alone loses a reference on
balance. Reuse matters. The experiment measures compression of completed proof
terms. It does not measure how quickly a tactic could discover the proofs.

## Results

Training on Lean 4.12.0's Nat and List modules gave 2,644 targets after
filtering 1,252 of 3,896 theorem declarations by name. Of these targets, 1,916
had a candidate pair. Of 2,249 distinct keys, 615 occurred in at least three
different declarations. All sixteen top-ranked candidates passed synthesis
and checking. These two budgets of eight were chosen for comparison, without
using a capacity bound from the tree model.

* **Support** ranks by the number of training theorems containing a pair.
* **Frequency** ranks by the total number of occurrences in expanded trees.
  The pair `congrArg` with `List.length_reverse` occurs 23,927 times across
  just 14 training theorems. It heads this list, with zero uses on the first
  test set and 31 uses on the second.

The first test uses eight held-out module families. The second, chosen after
the first run, uses six exact Mathlib modules with the same frozen lists.
Both share Lean dependencies with training. Each target is checked three
times, once unchanged and once per library. No failed checks were removed.

| Corpus | All thms | Targets | Any eligible pair | Support changed | Frequency changed |
|---|---:|---:|---:|---:|---:|
| Init.Data.Int | 856 | 717 | 256 | 113 | 3 |
| Init.Data.Fin | 331 | 241 | 78 | 36 | 2 |
| Init.Data.Array | 488 | 233 | 156 | 111 | 12 |
| Init.Data.Option | 211 | 146 | 58 | 30 | 0 |
| Init.Data.BitVec | 540 | 408 | 299 | 273 | 77 |
| Std.Data.DHashMap | 1,234 | 927 | 584 | 396 | 15 |
| Std.Data.HashMap | 254 | 238 | 0 | 0 | 0 |
| Std.Data.HashSet | 107 | 95 | 0 | 0 | 0 |
| **Lean total** | **4,021** | **3,005** | **1,431** | **959** | **109** |
| Mathlib.Logic.Basic | 277 | 235 | 70 | 36 | 0 |
| Mathlib.Order.Basic | 320 | 235 | 101 | 20 | 0 |
| Mathlib.Data.Set.Basic | 669 | 529 | 171 | 55 | 1 |
| Mathlib.Data.List.Basic | 505 | 361 | 215 | 115 | 11 |
| Mathlib.Data.Option.Basic | 99 | 73 | 39 | 23 | 1 |
| Mathlib.Data.Fin.Basic | 375 | 312 | 179 | 47 | 12 |
| **Mathlib total** | **2,245** | **1,745** | **775** | **296** | **25** |

“Any eligible pair” counts targets with a raw candidate of any rank. The filter
always excludes heads defined in the eight held-out Lean families. It permits
Mathlib heads in the raw diagnostic, including local ones. The two raw rates
should therefore be read separately. Only training pairs can be used to fold.
Restricting
to the eight chosen patterns gives 1,056 and 110 potential matches on Lean,
306 and 26 on Mathlib. The stricter reconstruction test then gives the
changed counts above. All changed targets in these runs used fewer theorem
references. The two groups can overlap.

| Corpus and score | Original refs | Gross saved | Net saved | Net tree nodes saved | Net distinct nodes saved |
|---|---:|---:|---:|---:|---:|
| Lean, support | 197,285 | 9,138 | 9,122 | 1,177,073 | 9,329 |
| Lean, frequency | 197,285 | 43,661 | 43,645 | 8,531,303 | 13,740 |
| Mathlib, support | 30,526 | 2,560 | 2,544 | 379,296 | 2,792 |
| Mathlib, frequency | 30,526 | 3,667 | 3,651 | 2,226,956 | 3,619 |

A reference is one occurrence of a theorem constant in a proof value, including
implicit arguments, types inside the value, and auxiliary theorems. Count it
at every position, even when a shared subterm is stored only once. A helper
can replace several repeated arguments at once. **One fold can therefore save
more than one reference.** Gross counts include references to helpers. Net
counts charge all eight new declarations once per corpus, including unused
ones. Their types and bodies together cost 16 references in either arm.

Tree nodes count all expression constructors. Distinct nodes merge structurally
identical subexpressions within a value, counting a new helper's type separately.
Original tree and distinct counts were 30,898,234 and 663,162 for Lean,
9,052,409 and 246,765 for Mathlib. These numbers describe syntax. They do not
predict serialized bytes or runtime. In two proofs per corpus the support
library actually increased the number of distinct nodes.

## Two follow-up checks

**How fragile is the total?** Remove the single biggest contributor to the
frequency arm from both arms, still charging all helpers. On Lean,
`Std.DHashMap.Internal.exists_bucket_of_uset` accounts for 33,430 of the
43,661 gross savings. Removing it leaves 6,864 versus 10,215 net references
saved. On Mathlib, removing `List.eq_cons_of_length_one` reverses the order,
leaving 2,544 versus 2,089. This is a post hoc sensitivity check. The primary
tables include both proofs.

**What counts as identical?** The main run uses `Expr.equal`, including binder
names. In `List.join_replicate_replicate` two printed function types agree,
yet the generated names of a bound variable differ. The optional `--rename`
run erases only binder names for comparison. It retains variable indices,
binder information and metadata, checks reconstruction under that convention,
and still kernel-checks each declaration. With this change the support arm
reaches 1,028 Lean and 300 Mathlib targets, saving 9,905 and 2,722 net
references. The frequency results stay the same. No rules were retrained on
either test set. This comparison was added after seeing the strict results.

## What Lean checks

1. [Terms](Terms.lean) reads the compiled proof expressions. A rule key
   consists of two fully applied theorem names and an argument position.
   [Learn](Learn.lean) breaks score ties by the printed key. A training
   declaration contributes once to support regardless of its size.
2. [Rules](Rules.lean) unifies the inner result with the selected argument
   type, abstracts the remaining variables and checks the resulting declaration.
   Parameters and universe levels must be recoverable directly from the two
   applications. The pass walks bottom up, giving the leftmost slot priority.
   There is no search for an optimal tiling.
3. [Bench](Bench.lean) expands the replacements, compares the reconstructed
   value with the input and submits a fresh theorem at the same type to
   `Environment.addDeclCore`. It also checks that new constants are registered
   helpers whose two heads occur in the original. Each helper's transitive
   axioms must be inherited from those heads. A negative control submits
   `True.intro` at type `False` and requires rejection. All runs use `lean -t 0`.
4. The Python entry point checks the ordered selections and training digest
   before starting a separate evaluation process. [Replay hashes](replay.json)
   cover every target, per-rule counts, family totals and helper costs. They
   exclude elapsed times. A first implementation walked axiom dependencies
   during selection, including dependencies in held-out modules. Moving this
   audit after selection gave byte-identical training records. Only training
   bodies supply observations to the two scores.

## Reproduce

Use the official Linux x86_64 Lean 4.12.0 release, Python 3.10+ and a trusted
checkout. The default experiment uses only the bundled Init and Std libraries.
Run from the ProofGarden root.

```fish
python3 tools/research.py run pilot --example
python3 tools/research.py run pilot --smoke
python3 tools/research.py run pilot --train
python3 tools/research.py run pilot
python3 tools/research.py run pilot --rename
```

For the separate external probe, use [Mathlib v4.12.0](https://github.com/leanprover-community/mathlib4/tree/809c3fb3b5c8f5d7dace56e200b426187516535a)
([Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/809c3fb3b5c8f5d7dace56e200b426187516535a/LICENSE))
with its pinned dependencies and compiled modules. In that checkout, the cache
targets are the six imports in [Mathlib.lean](Mathlib.lean).

```fish
lake exe cache get Mathlib/Logic/Basic.lean Mathlib/Order/Basic.lean Mathlib/Data/Set/Basic.lean Mathlib/Data/List/Basic.lean Mathlib/Data/Option/Basic.lean Mathlib/Data/Fin/Basic.lean
```

Back in ProofGarden, substitute your checkout path.

```fish
python3 tools/research.py run pilot --mathlib /path/to/mathlib4
python3 tools/research.py run pilot --mathlib /path/to/mathlib4 --rename
```

Add `--json` to any full run to get the summary, input counts, candidate
scores, individual target results and timings. On one rate-limited CPU run,
learning took 20.7 seconds including process startup. Lean evaluation took
66.0 seconds in the family loops, including counting, folding and output.
Declaration checks within those loops took 5.93, 5.77 and 5.96 seconds for
the unchanged, support and frequency proofs respectively. The corresponding
Mathlib checks took 2.03, 1.88 and 2.04 seconds. Timers include the check for
`sorry`. The order was fixed and these single observations do not establish
a speedup.
