# Trial 1. Does a learned pair of theorem calls transfer?

This is a test of proof-term compression. It starts with completed proofs.
Finding proofs of new statements, replacing human-written source, and finding
mathematically new facts are separate questions.

## Frozen split

Use the official Lean 4.12.0 Linux x86_64 release (dc2533473114). Read the
compiled declarations via `import Lean` and `import Std`. Lean's Init and Std
are distributed under Apache-2.0. No extra packages or proof downloads.

* Develop and train on the module families `Init.Data.Nat` and `Init.Data.List`.
* Hold out `Init.Data.Int`, `Init.Data.Fin`, `Init.Data.Array`, `Init.Data.Option`,
  `Init.Data.BitVec`, `Std.Data.DHashMap`, `Std.Data.HashMap`, `Std.Data.HashSet`.

A family includes its root module and submodules by Lean name components.
Count every `thmInfo`, report the number filtered by `Name.isInternalDetail`,
and keep **every** remaining theorem in the denominator, even a constant proof
or a proof without a single eligible pair. This name filter approximates public
declarations and can include generated results. The groups share dependencies
and may refer to one another. This tests transfer across modules of a single
release, not independence of mathematical results or a chronological split.

## Learning and controls

Read only training bodies to pick rules. A key consists of two named theorem
heads and the zero-based argument slot where the inner call appears directly
inside the outer call. Include implicit arguments in the numbering. Use full
applications at the syntactic arity of each theorem. Ignore internal heads and
heads defined in held-out families. Do not unfold definitions or run tactics.
Count both occurrences and distinct training theorems. Require support in at
least three different training theorems.

Synthesize a universally quantified helper from the two theorem signatures,
without copying a surrounding proof. Require kernel acceptance. Rank usable
keys by decreasing distinct-theorem support, breaking ties by a stable key.
Use at most eight helpers. Compare with a second selection by decreasing raw
occurrences under the same support and size limits. Also run the unchanged
proof as the zero-helper control. Freeze both lists before evaluating a held-out
body. Do not optimize the lists on the evaluation results.

Apply helpers bottom up, resolving simultaneous choices by argument order.
Require structural recovery of the exact original proof by expanding helper
applications. Recheck rewritten declarations at their original types in the
kernel and audit axiom dependencies. No new axioms, tactics or proof search.
Report failures rather than dropping targets.

## Measurements

Count theorem constant occurrences in the proof value as an unfolded syntax
tree, including implicit arguments and binder annotations. Charge each helper
body once for the whole evaluation set. Report gross and net changes, changed
theorems, raw pair coverage and the denominator per family. As a second check
on the cost model count expression nodes, including the types of new helpers.
Also record extraction and verification costs separately from the deterministic
counts. Shorter terms by one metric need not check faster or take less space.
This experiment does not apply the fixed-grammar worst-case theorem to Lean.
