# Search order for Trial 2

This fixes the implementation choices in [the protocol](PROTOCOL.md)
before opening the 256-statement pilot.

## Shared menu

[Scope.lean](Scope.lean) indexes the 2,644 training signatures, minus
any fixed candidates. For each type take its set of syntactic constant
names, ignoring Eq, HEq, Not, Iff, And, Or, True, False and Exists.
Score by the number in common with the full target type. Keep the first
eight positive scores, in decreasing score then increasing printed name.
The score uses the signature only, without term frequencies or unfolding.

The solver introduces the syntactic leading binders of the target. It
searches the resulting body with these candidates, in order.

1. **Direct** candidates are local proof assumptions in binder order
   used as given, then Eq.refl, Iff.rfl and True.intro.
2. **Step** candidates in the base arm are local proof assumptions with
   leading binders used as functions, retrieved training facts, then the
   fixed block. The block starts with Eq.symm, congrArg, congr, congrFun,
   Eq.trans, of_eq_true, eq_self, And.intro, Or.inl, Or.inr, Iff.intro,
   propext and False.elim. Append any missing components from the frozen
   lists in support then frequency order, outer before inner.
3. Each augmented arm inserts all eight of its helpers at the start
   of the step list. Its Last variant appends them instead. All global
   rules and local functions are used at full syntactic arity.

A step consumes one slot even when all its arguments are inferred. Direct
candidates consume no slots. Both cost one probe each time they are tried.
The sole free candidate filter compares syntactic heads of the current goal
and the candidate conclusion. Skip a candidate if both are constant names
and differ. A general conclusion with a variable head passes the filter.

## Search and replay

[Engine.lean](Engine.lean) performs four depth-first passes with 0, 1, 2
and 3 step slots for the **whole** derivation. It tries the direct list
before steps on every open goal. The probe counter is cumulative, including
repeated direct trials. It stops at the first closed proof, at 1,024 probes,
or when all passes finish. Hitting the cap on the last attempt without a
proof counts as a budget stop. A success on probe k is in the prefix of
length k. No step can be taken when its slots are exhausted.

Match with Lean's approximate definitional equality at reducible
transparency. Make ordinary metavariables even for instance arguments.
Set the pending instance depth above Lean 4.12's configured maximum.
This prevents the unifier from consulting the global instance table when
a projection is stuck. [A fixture](Checks.lean) checks that the same
projection can be solved outside the guard. Only the internal stuck
exception is handled as a mismatch in addition to a false match.
Try unassigned propositional premises left to right before the remaining
goals. A parameter can be inferred later through unification. Backtrack
if the final term has unresolved holes. This restricted engine cannot
perform arbitrary instantiation, induction, simplification or nested
introductions. In particular it can miss even short proofs.

[Trial.lean](Trial.lean) builds each learned block in its own environment.
Every successful term is checked as a new declaration at the exact target
type. Expanding the helpers must give a term accepted in the original
environment. Its constants must belong to the audited closure of the bank,
fixed block and target signature, with the target itself forbidden.
This is a dependency check in a full import environment. Only the
retrieved training facts are placed on the menu, even though the safety
check overapproximates that menu with the full bank.

The trace names local assumptions by zero-based binder index prefixed by
`@`, adding `*` for application. Helper indices are zero-based in the
[frozen lists](../Pilot/selection.json). A helper probe need not match, and
a match need not produce a complete proof. A helper *use* is counted from
the final term. Expression hashes are diagnostics. Acceptance depends on
kernel replay, not hash equality.
