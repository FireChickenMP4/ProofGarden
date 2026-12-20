import Boundary.Tally
import Boundary.Minimum
import Boundary.Small

namespace Garden.Compare
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

def history := [r (s x x), s (r x) (r x)]
def prior := [s (s x x) x, s x (s x (s x x))]
def ordered := [[], history, prior, Garden.Small.trio, fixed]

/- 拿具体的 28 条模板检查包含关系，消掉抽象定理中的目录前提。 -/
theorem full_covers : covers fixed = true := by decide

theorem thirteen_calls (t : Tree) (h : size t ≤ 8) : cost fixed t ≤ 13 :=
  Nat.le_trans (at_most_schedule full_covers t) (thirteen t h).2

def sample := s (s x x) (s (s x x) (s (s x x) (s x (s x x))))

theorem sharp : size sample = 8 ∧ cost fixed sample = 13 ∧
    (∀ k, Proof fixed sample k → 13 ≤ k) := by
  have e : cost fixed sample = 13 := by decide
  exact ⟨by decide, e, fun k hk => e ▸ (least fixed sample).2 k hk⟩

theorem same_worst : cost Garden.Small.trio sample = 13 ∧ cost fixed sample = 13 := by
  decide

#print axioms thirteen_calls
#print axioms sharp
#print axioms same_worst

def showMinima : IO Unit := do
  let groups := ordered
  for group in groups do
    IO.println ("LIB " ++ String.intercalate "," (group.map encode))
  for row in levels 8 do
    for t in row do
      let line := groups.map fun ps => toString (cost ps t)
      IO.println ("MIN " ++ encode t ++ " " ++ String.intercalate " " line)

#eval showMinima
end Garden.Compare
