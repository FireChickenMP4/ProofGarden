# Could the searcher fill a known gap?

This is an exploratory control on [known answers](CITATION-RESULTS.md).
It is specified after seeing the direct references and reconstruction
traces, before running the repairs. We expect many easy equalities in
the stored subset. There is no independent test set here.

## Units

Take all 44 earlier value pairs on 33 later targets, including 43 pairs
on the 32 baseline misses and the four pairs with successful alias
substitutions. Work on one exact source name in one original proof at a
time. Keep all other steps, including other citations. Locate maximal
applications headed by that source, including bare and partially applied
uses. Skip the inside of a selected application. Traverse with Lean
`Meta.transform` and its open-expression cache, so an identical open
expression may share a replacement. Count visits separately from pairs.

Supply the inferred type of the selected application in its original
local context. Keep surrounding variables available as parameters in
the type. Do not offer surrounding proofs as candidates. A gap whose
type itself has binders can use those binders under ordinary search
rules. This provides the decomposition, exact instantiation and place
in the proof, potentially including information implicit in the original
solution. It tests local repair only.

## Three searches

Use the existing solver with default transparency, open local hypotheses,
at most three non-direct steps and 256 probes per visited gap per arm.
Each attempt starts from fresh search state. Keep the fixed menu and
direct closers throughout. Compare the following retrieval lists.

* **Parent** keeps the original base retrieval for the whole statement.
* **Local** queries the same base index with the gap type.
* **Growing** queries the growing index at the original round boundary
  with that same gap type. Only these retrieved aliases are available.

No forced step, original cited theorem as candidate, solution trace,
or manually written repair. No adaptive changes to menus. Reconstruct
the two local rankings independently from the archived signature keys
and the gap's keys. Check the parent list against the original run.

## Counting and checks

A pair succeeds only if every gap for that name is filled, the direct
reference is gone from the resulting value, and the entire proof passes
the kernel against its unchanged type. For growing, check again after
expanding all fresh aliases. Reject an unexpected alias, a reintroduced
source, a changed gap inventory across arms or a failed kernel check.
Leave an unsolved gap unchanged for the kernel check, with the pair
counted as incomplete. Other direct or indirect dependencies in the
supplied context can remain, including a reference in a statement type.

Report full repairs and probe totals by arm on all pairs, baseline
misses and stored pairs. Compare gains and losses on identical pairs.
Count retrieved and actually used stored facts separately. Report each
of the four stored cases even if every arm agrees. A solved pair does
not mean the original theorem was found, that all its references can
be replaced simultaneously, or that its source is unnecessary in
other contexts.
