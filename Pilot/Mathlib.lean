import Pilot.Bench
import Mathlib.Logic.Basic
import Mathlib.Order.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Fin.Basic

open Lean Pilot
set_option maxHeartbeats 0 in
run_meta do
  let env ← getEnv
  let models ← prepareModels
  let rename := (← IO.getEnv "PILOT_RENAME") == some "1"
  let modules := #[
    `Mathlib.Logic.Basic, `Mathlib.Order.Basic, `Mathlib.Data.Set.Basic,
    `Mathlib.Data.List.Basic, `Mathlib.Data.Option.Basic, `Mathlib.Data.Fin.Basic]
  for root in modules do
    if env.header.moduleNames.any (fun n => n != root && root.isPrefixOf n) then
      throwError "unexpected submodule under {root}"
    testFamily models root rename
