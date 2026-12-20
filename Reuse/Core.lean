/- 每个领域只提供单步事实。把组合与重复留给后续实验。 -/
namespace Garden

def Preserves {S : Type} (P : S → Prop) (step : S → S) : Prop :=
  ∀ s, P s → P (step s)

def follow {S : Type} (f g : S → S) (s : S) := g (f s)

def times {S : Type} (n : Nat) (f : S → S) (s : S) : S :=
  match n with
  | 0 => s
  | k + 1 => f (times k f s)

def positive (n : Nat) := 0 < n
def refill (k n : Nat) := n + k
def double (n : Nat) := n + n
def debit (k n : Nat) := n - k

def occupied (xs : List Nat) := xs ≠ []
def push (x : Nat) (xs : List Nat) := x :: xs
def mirror (xs : List Nat) := xs.reverse

def balanced (p : Nat × Nat) := p.1 = p.2
def swap (p : Nat × Nat) := (p.2, p.1)
def bump (k : Nat) (p : Nat × Nat) := (p.1 + k, p.2 + k)

end Garden
