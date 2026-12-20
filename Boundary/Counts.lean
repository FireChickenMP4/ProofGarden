import Boundary.Profile

/- 原枚举器的顺序和生成器逐棵比较。先送出目录，避免把改过的库当成旧实验。 -/
open Garden.Boundary Garden.Minimum Garden.Eight

def main (args : List String) : IO Unit := do
  let [arg] := args | throw (IO.userError "expected one size limit")
  let some n := arg.toNat? | throw (IO.userError "expected a natural number")
  unless n ≤ 9 do throw (IO.userError "limit exceeds the replay range")
  let libs := [Garden.Small.trio, seven, eight, fixed]
  for lib in libs do
    IO.println ("LIB " ++ String.intercalate "," (lib.map encode))
  for trees in levels n do
    for t in trees do
      let row := libs.map fun ps => toString (cost ps t)
      IO.println (encode t ++ " " ++ String.intercalate " " row)
