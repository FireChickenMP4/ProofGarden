import Boundary.Profile
import Capacity.FourAll

/- 原枚举器的顺序和生成器逐棵比较。先送出目录，避免把改过的库当成旧实验。 -/
open Garden.Boundary Garden.Minimum Garden.Eight

def main (args : List String) : IO Unit := do
  let (arg, limit, libs) ← match args with
    | [arg] => pure (arg, 9, [Garden.Small.trio, seven, eight, fixed])
    | [arg, "four"] => pure (arg, 8, Garden.Capacity.sevenOptima4)
    | _ => throw (IO.userError "expected a size limit and optionally four")
  let some n := arg.toNat? | throw (IO.userError "expected a natural number")
  unless n ≤ limit do throw (IO.userError "limit exceeds the replay range")
  for lib in libs do
    IO.println ("LIB " ++ String.intercalate "," (lib.map encode))
  for trees in levels n do
    for t in trees do
      let row := libs.map fun ps => toString (cost ps t)
      IO.println (encode t ++ " " ++ String.intercalate " " row)
