# A prefix control for search order

This optional analysis was specified after inspecting the reducible runs
and both Lean runs at default transparency. The default Mathlib extension
had started, but its outcomes had not been inspected. This control is
post hoc. It does not change any of the five original arms.

## Give the original search the first 64 probes

For a budget B, run base for at most min(B, 64) probes. Stop on success.
If it fails, use the remaining probes to restart support from its beginning.
A repeated probe is charged again. If base exhausts its finite search
earlier, only the probes it needed are charged. Run this control even
when the pilot suggested no gain. In reporting, compare it with base and
with support-first at B = 64, 256 and 1,024. In particular, check whether
it prevents losses at 256 on the default Mathlib extension.

This is a deterministic replay using two independently recorded first-hit
times. No oracle chooses a policy per statement. Its outcome follows from
the two traces because neither search inspects the initial budget except
to stop when it runs out. We do not infer CPU speedups from this replay.

All base solutions within the first min(B, 64) probes survive. When B is
at least 64, every solution support can find within B minus 64 probes
also survives. Nothing here protects a later base hit from being lost.
The choice of 64 comes from the smallest recorded budget. It is not
claimed to be optimal.

## Look between the three budgets

For a statement let b be the first probe where base succeeds, a the
corresponding probe in an augmented arm. Use 1,025 as a sentinel for no
hit within the study. If a < b, the augmented arm gains that statement
at exactly the integer budgets a through b minus one. If b < a, it loses
the statement at b through a minus one. Outside this interval the two
outcomes agree. This describes the observed budget range and says
nothing about the first possible hit beyond 1,024.

Report these intervals as an exploratory diagnostic. A statement can
take longer even if the counts at all three recorded budgets coincide.
