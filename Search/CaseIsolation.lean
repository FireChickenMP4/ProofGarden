import Search.CaseTrial

namespace Search.CaseIsolation
open Lean

/-- 截断环境只提供命题定义。用原题名做依赖检查，检索和拆题仍只接收题面。
    完整环境另开进程，只核对类型。 -/
def run (items : Array (Name × Name)) (isolated : Bool) : CoreM Unit := do
  let env ← getEnv
  if isolated then
    let targets := #[`Part.to_ofOption, `levenshtein_nil_cons, `suffixLevenshtein_nil']
    let modules := #[`Mathlib.Data.Part, `Mathlib.Data.List.EditDistance.Defs]
    if targets.any env.contains || modules.any env.header.moduleNames.contains then
      throwError "original declaration or module present"
  let sc ← scope (← Pilot.loadSelection) #[]
  let base ← Carry.initial sc
  for (source, target) in items do
    let some (.defnInfo d) := env.find? source | throwError "missing proposition {source}"
    let t : ConstantVal := {name := target, levelParams := d.levelParams, type := d.value}
    if isolated then
      if env.contains target then throwError "target present before search: {target}"
      let row ← Cases.evaluate sc base base t
      Pilot.emit "isolated" row
    else
      let original := (← getConstInfo target).toConstantVal
      unless Layer.signature original == Layer.signature t do throwError "statement changed: {target}"
    -- 将两个环境中同一段题面展开后的表达式逐一比较，覆盖隐式参数和类型类实例。
    Pilot.emit "statement" <| Json.mkObj [("name", toJson target),
      ("expression", toJson (reprStr (Layer.signature t)))]

end Search.CaseIsolation
