import Capacity.SuiteLower
import Boundary.Tally

/- 独立给出测试集、下界见证及第九条规则的逐树代价。
   每项同时输出编码，避免让两种语言的遍历顺序成为隐含前提。 -/
open Garden.Boundary Garden.Minimum Garden.Capacity

private def codes (ts : List Tree) : String :=
  String.intercalate "," (ts.map encode)

def main (args : List String) : IO Unit := do
  let [arg] := args | throw (IO.userError "expected a size")
  let some n := arg.toNat? | throw (IO.userError "expected a natural number")
  unless n ≤ 8 do throw (IO.userError "size exceeds the replay range")
  IO.println s!"FIXED {codes fixed25}"
  for ts in nineSuites4 do
    IO.println s!"SUITE {codes ts}"
  let trees := shapes 4
  IO.println s!"TREES {codes trees}"
  for (ps, misses) in suiteWitnesses4 do
    let row := trees.map fun t => toString (cost ps t)
    IO.println s!"WIT {codes ps} {codes misses} {String.intercalate " " row}"
  let base := Garden.Eight.eight
  let candidates := (catalog 3).filter fun p => !base.contains p
  let libs := base :: candidates.map (· :: base)
  IO.println s!"BASE {codes base}"
  IO.println s!"EXTRA {codes candidates}"
  for t in (levels n).getLast?.getD [] do
    let row := libs.map fun ps => toString (cost ps t)
    IO.println (encode t ++ " " ++ String.intercalate " " row)
