import Boundary.Tally
import Boundary.Minimum

namespace Garden.Compare
open Garden.Boundary Garden.Minimum

/- 每次固定一个二节点模板，与全部三节点模板配对。按形状输出每个最小值，
   使相加后恰好抵消的单题误差仍能被发现。 -/
def showPairs (index : Nat) : IO Unit := do
  let rows := levels 7
  let some a := rows[2]![index]? | throw <| IO.userError "二节点模板序号越界"
  for b in rows[3]! do
    let ps := [a,b]
    for row in rows.drop 4 do
      let ns := row.map fun t => toString (cost ps t)
      IO.println ("PAIR " ++ encode a ++ " " ++ encode b ++ " " ++ String.intercalate " " ns)

end Garden.Compare
