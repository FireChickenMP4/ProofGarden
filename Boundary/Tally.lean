import Boundary.Bounds

namespace Garden.Boundary
open Tree

def encode : Tree → String
  | x => "x"
  | r a => "r" ++ encode a
  | s a b => "s" ++ encode a ++ encode b

/- 沿用第三轮的顺序。先列所有循环，再按左子树的大小列所有串联。 -/
def levels : Nat → List (List Tree)
  | 0 => [[x]]
  | n+1 =>
    let rows := levels n
    let unary := (rows.getLast?.getD []).map r
    let binaryTrees := (rows.zip rows.reverse).bind fun (left, right) =>
      left.bind fun a => right.map (s a)
    rows ++ [unary ++ binaryTrees]

def fixed : List Tree :=
  let rows := levels 3
  rows[3]! ++ rows[2]!

def showCosts : IO Unit := do
  let rules := fixed
  for row in levels 8 do
    for t in row do
      IO.println s!"{encode t} {greedy rules 8 t} {calls t}"

#eval showCosts
end Garden.Boundary
