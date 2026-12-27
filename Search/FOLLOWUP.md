# Sensitivity to unfolding definitions

The primary [protocol](PROTOCOL.md) stays unchanged. Its 256 pilot
statements yielded the same single solution in all five arms, even
at 1,024 probes. We tried a separate copy changing only the solver's
transparency from Lean's `reducible` to `default`. This permits more
definitions to unfold during matching. It retains the guard against
implicit typeclass synthesis and the same proof checks.

In that exploratory pilot, at 256 probes the baseline solved 44,
support 43 and frequency 44. Support lost `Array.getElem?_eq_data_get?`.
At 1,024 probes support recovered that loss and gained
`BitVec.zero_shiftLeft` using the eighth helper. The two orders of the
support arm first found this proof at probes 648 and 952. These are
observations used to design a follow-up, not independent evidence for it.

## Locked before reading confirmation outcomes

Use all 2,483 reserved Lean statements. Change just the transparency
as above. Keep the retrieval, exclusions, five arms, order and all
three prefixes. In addition to the original comparison at 256, explicitly
check whether **support gains at least one statement over base at
1,024 probes using a helper**. Report losses at the same budget and
the effect of moving helpers to the end. A gain with a loss is not a
net improvement. Count direct-only hits separately so that easier
definitional reductions are not credited to a new rule.

Keep the original reducible analysis on the six Mathlib modules separate.
A default-transparency run there, if completed, is an external extension.
Record any failures to finish. Splitting jobs into smaller batches for
recovery does not change per-statement search budgets. Do not drop hard
statements or stop upon finding a second witness.

The full environment contains the original theorem declarations in both
conditions. The solver restricts how it constructs terms and checks the
expanded proof against the same dependency boundary. The hypotheses here
concern this particular search order, not mathematical necessity, model
learning in general, or speed in wall-clock seconds.
