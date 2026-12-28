# Does screening local hypotheses change the value of a learned rule?

In [Trial 2](README.md) the eight support-ranked helpers gained one
Mathlib statement at 1,024 probes with default transparency. In that
one example, letting the baseline try the given equality solved the
problem on its first probe. This motivates a paired follow-up.

This plan precedes the full intervention runs and the inspection of search
outcomes on the new modules. We have seen Trial 2, the one-statement
control, the list of available files and their imports. The old statements
are for diagnosis. The new modules provide the prospective comparison.

## Change one filter

**Screened** is the original [search](METHOD.md). **Open** bypasses the
syntactic head filter for a proof hypothesis offered as it stands, at the
root and every subgoal. An application of a local function with fresh
arguments, a direct global closer such as `Eq.refl`, and every other rule
keep the original filter. Each additional trial costs one probe, including
on failure. Keep the guarded instance mechanism, depth limits, backtracking,
ordering, retrieval, training list, helper lists, expansion checks and
dependency exclusions unchanged. Never use the answers to rank proposals.

Run base, support first, frequency first and the two corresponding last
orders under both policies and both transparency settings. Compare 64,
**256** and 1,024 probes. For the old Lean pilot, confirmation set and
Mathlib modules reuse the six screened traces after checking their digests.
Run the open policy on all eligible statements. In particular keep targets
with no local propositions. Check that the retrieved lists agree and
recheck the success cases with Lean.

## New statements selected by imports

Use the same Mathlib v4.12.0 checkout, Lean release and pinned dependencies.
In a separate environment record all modules imported by `Search.Trial`
and the old six Mathlib modules together. Parse the headers of all
`Mathlib/Data/**/*.lean` files recursively, including files at the top
level of that directory. Take **every** module outside the old closure
whose direct imports are all inside it. Do this once, without expanding
the closure with newly selected modules. This gives 47 modules.

Import the old six, followed by all 47 in sorted order. Take declarations
by **exact** defining module. Include zero-count modules in the inventory.
Apply the same public-by-name filter and common-bank dependency exclusion
as in Trial 2. Freeze the import inventory, membership, signatures and
selection digest before inspecting search outcomes. Use the same name-hash
order as in [the original split](PROTOCOL.md). The full eligible layer is
the primary denominator, including searches that fail at the
probe cap. A process timeout, exception or failed proof audit stops the
run and cannot be scored as a failed search.

Flag any type matching a previous target or training type (the full 3,005,
1,745 and 2,644 lists) and any repeated type within the new layer. Use
Lean expression alpha equivalence after standardizing universe parameter
names by declaration order. The secondary comparison omits prior matches
and keeps the first printed name per remaining type in lexicographic order.
This check does not identify every mathematically equivalent formulation.
Dependencies and subject areas overlap with the old corpus. The target
declarations are still present in the imported environment.

## Questions fixed before reading outcomes

The **primary** comparison is on the new modules at 256 probes with
default transparency and open local hypotheses. Does support first solve
more statements than base **and** gain at least one statement whose
successful proof actually uses a helper? Require both conditions. Report
both gains and losses even if the totals tie. Use counts on this finite
population, without an independence assumption about declarations.

Also report these diagnostics separately.

1. Within each arm, how many statements are gained and lost by opening the
   filter? What happens to the number of probes spent, direct solutions
   and unsuccessful searches that run to the cap?
2. For each policy, which statements are solved exclusively by the
   augmented arm relative to its own baseline? When a screened advantage
   disappears, distinguish a newly successful base from a still-failing
   base with an unsuccessful augmented arm. A tie can hide a change in
   the identities of the solutions.
3. Repeat the comparison at the other budgets, under reducible matching,
   for frequency and last orders, on the secondary denominator, and on
   the old corpora. Keep these separate from the primary comparison.

A positive result would concern this fixed proof search. This experiment
does not change the learned list between rounds, train a language model,
or test whether successive rounds of learning improve a solver.
