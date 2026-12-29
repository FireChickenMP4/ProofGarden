# Does the binder choice matter?

This is a secondary sensitivity check for the [case study](CASES.md).
We specified it after a 16-statement development check, including
`List.nthLe_tail`, where the first eligible variable is a natural
number and the last one a list. We had already seen the manual case
analysis on the list. The primary runs were in progress. We had seen
the new module inventory and progress counts, without reading the new
evaluation outcomes.

Keep the original method as the primary result. Compare its **first**
eligible binder with choosing the **last** eligible binder in the same
syntactic order. Make this choice from the type, regardless of what
happens on either variable. When there are two or more choices, replay
the last choice using the same library histories, base prefix, 256-probe
total, constructor order, allocation, step limits and kernel checks.
Join the prefix and eligible variable list against the primary records.
With zero or one choice or an early success the results coincide by
construction.

Report the number of actual switches, how many change the inductive
family, and paired gains and losses for parent, local and reuse in each
cohort. Also compare local and reuse under the last-choice policy with
the same criterion for a transfer. Keep over-depth results and partial
successes outside the count of complete proofs. Never take the better
result of two trials as a solution at the original budget. The main
comparison and denominator stay fixed regardless of this diagnostic.
