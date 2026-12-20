import Reuse.Core

namespace Garden

structure Tank where
  left : Nat
  right : Nat
  total : Nat

def conserved (q : Tank) := q.left + q.right = q.total

def pour (q : Tank) : Tank :=
  if q.left = 0 then q else ⟨q.left - 1, q.right + 1, q.total⟩

def exchange (q : Tank) : Tank := ⟨q.right, q.left, q.total⟩

theorem pour_ok : Preserves conserved pour := by
  intro q h
  unfold conserved at *
  unfold pour
  split
  · exact h
  · dsimp
    omega

theorem exchange_ok : Preserves conserved exchange := by
  intro q h
  unfold conserved at *
  simp only [exchange, Nat.add_comm q.right]
  exact h

def palindrome (xs : List Nat) := xs.reverse = xs

def frame (xs : List Nat) := [0] ++ xs ++ [0]
def echoList (xs : List Nat) := xs ++ xs

theorem frame_ok : Preserves palindrome frame := by
  intro xs h
  unfold palindrome at *
  simp [frame, h]

theorem echoList_ok : Preserves palindrome echoList := by
  intro xs h
  unfold palindrome at *
  simp [echoList, h]

end Garden
