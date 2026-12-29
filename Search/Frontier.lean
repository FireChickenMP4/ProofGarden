import Search.Carry

namespace Search.Frontier
open Lean

/-- 同时检查选出的模块来自预定的导入边，和拆题无关的声明只记录题面。 -/
def headers (roots : Array Name) : CoreM Unit := do
  let env ← getEnv
  for root in env.header.moduleNames, data in env.header.moduleData do
    if roots.contains root then
      Pilot.emit "header" <| toJson (root, data.imports.map (·.module))

end Search.Frontier
