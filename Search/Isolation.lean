import Search.Scope

namespace Search.Fixture
open Lean

theorem answer (p : Prop) (h : p) : p := h
theorem aliasProof (p : Prop) (h : p) : p := answer p h
opaque hidden (p : Prop) (h : p) : p := aliasProof p h

private def mustReject (roots : Array Name) (ban : Name) : CoreM Unit := do
  let env ← getEnv
  let accepted ← try
    let _ ← closure env roots ban
    pure true
  catch _ => pure false
  if accepted then throwError "dependency audit accepted {roots}"

run_meta do
  mustReject #[``answer] ``answer
  mustReject #[``aliasProof] ``answer
  mustReject #[``hidden] ``answer
  mustReject #[``sorryAx] ``answer
  mustReject #[`Search.Missing] ``answer
  let seen ← closure (← getEnv) #[``hidden] ``Eq.symm
  unless seen.contains ``answer do throwError "opaque dependency missing"
  let s ← Pilot.loadSelection
  for pair in s.support ++ s.frequency do
    unless (common s).contains pair.outer && (common s).contains pair.inner do
      throwError "constituent missing from baseline"
  let env ← getEnv
  let bank := statements env `Init.Data.List
  let index := indexBank bank #[]
  let reverse := indexBank bank.reverse #[]
  let ty := (← getConstInfo ``List.length_reverse).type
  let names := retrieve index ty
  unless names.size == 8 && names == retrieve reverse ty do throwError "retrieval is unstable"
  unless (retrieve index (mkConst ``True)).isEmpty do throwError "spurious retrieval"

end Search.Fixture
