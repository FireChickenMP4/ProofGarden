import Reuse.Chain
import Reuse.Repeat
open Garden

namespace Garden

theorem packed_rsxx {S : Type} {P : S → Prop} (n0 : Nat)
    {f2 f3 : S → S} (h2 : Preserves P f2) (h3 : Preserves P f3) :
    Preserves P (times n0 (follow f2 f3)) :=
  (repeat_ok n0 (chain h2 h3))

theorem packed_srxrx {S : Type} {P : S → Prop} (n1 : Nat) (n3 : Nat)
    {f2 f4 : S → S} (h2 : Preserves P f2) (h4 : Preserves P f4) :
    Preserves P (follow (times n1 f2) (times n3 f4)) :=
  (chain (repeat_ok n1 h2) (repeat_ok n3 h4))

end Garden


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

open Garden

theorem proof_tank_162 : ∀ (n0 : Nat) (n1 : Nat) (n2 : Nat) (n6 : Nat) (n8 : Nat), Preserves conserved (times n0 (times n1 (times n2 (follow pour (follow (times n6 (follow (times n8 exchange) pour)) exchange))))) := by
  intro n0 n1 n2 n6 n8
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_162 : ∀ (n0 : Nat) (n1 : Nat) (n2 : Nat) (n6 : Nat) (n8 : Nat), Preserves palindrome (times n0 (times n1 (times n2 (follow frame (follow (times n6 (follow (times n8 echoList) frame)) echoList))))) := by
  intro n0 n1 n2 n6 n8
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_487 : ∀ (n0 : Nat) (n1 : Nat) (n6 : Nat) (n7 : Nat), Preserves conserved (times n0 (times n1 (follow pour (follow exchange (times n6 (times n7 (follow pour (follow exchange pour)))))))) := by
  intro n0 n1 n6 n7
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_487 : ∀ (n0 : Nat) (n1 : Nat) (n6 : Nat) (n7 : Nat), Preserves palindrome (times n0 (times n1 (follow frame (follow echoList (times n6 (times n7 (follow frame (follow echoList frame)))))))) := by
  intro n0 n1 n6 n7
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_812 : ∀ (n0 : Nat) (n1 : Nat) (n3 : Nat) (n7 : Nat) (n10 : Nat), Preserves conserved (times n0 (times n1 (follow (times n3 pour) (follow exchange (times n7 (follow pour (times n10 exchange))))))) := by
  intro n0 n1 n3 n7 n10
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_812 : ∀ (n0 : Nat) (n1 : Nat) (n3 : Nat) (n7 : Nat) (n10 : Nat), Preserves palindrome (times n0 (times n1 (follow (times n3 frame) (follow echoList (times n7 (follow frame (times n10 echoList))))))) := by
  intro n0 n1 n3 n7 n10
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_1137 : ∀ (n0 : Nat) (n1 : Nat) (n5 : Nat) (n6 : Nat) (n8 : Nat), Preserves conserved (times n0 (times n1 (follow (follow pour (times n5 (times n6 exchange))) (times n8 (follow pour exchange))))) := by
  intro n0 n1 n5 n6 n8
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_1137 : ∀ (n0 : Nat) (n1 : Nat) (n5 : Nat) (n6 : Nat) (n8 : Nat), Preserves palindrome (times n0 (times n1 (follow (follow frame (times n5 (times n6 echoList))) (times n8 (follow frame echoList))))) := by
  intro n0 n1 n5 n6 n8
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_1462 : ∀ (n0 : Nat) (n1 : Nat) (n3 : Nat) (n8 : Nat) (n9 : Nat), Preserves conserved (times n0 (times n1 (follow (times n3 (follow (follow pour exchange) (times n8 (times n9 pour)))) exchange))) := by
  intro n0 n1 n3 n8 n9
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_1462 : ∀ (n0 : Nat) (n1 : Nat) (n3 : Nat) (n8 : Nat) (n9 : Nat), Preserves palindrome (times n0 (times n1 (follow (times n3 (follow (follow frame echoList) (times n8 (times n9 frame)))) echoList))) := by
  intro n0 n1 n3 n8 n9
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_1786 : ∀ (n0 : Nat) (n1 : Nat) (n5 : Nat) (n8 : Nat), Preserves conserved (times n0 (times n1 (follow (follow (follow (times n5 (follow pour (times n8 exchange))) pour) exchange) pour))) := by
  intro n0 n1 n5 n8
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_1786 : ∀ (n0 : Nat) (n1 : Nat) (n5 : Nat) (n8 : Nat), Preserves palindrome (times n0 (times n1 (follow (follow (follow (times n5 (follow frame (times n8 echoList))) frame) echoList) frame))) := by
  intro n0 n1 n5 n8
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_2111 : ∀ (n0 : Nat) (n3 : Nat) (n5 : Nat) (n6 : Nat) (n7 : Nat), Preserves conserved (times n0 (follow pour (times n3 (follow (times n5 (times n6 (times n7 (follow exchange pour)))) exchange)))) := by
  intro n0 n3 n5 n6 n7
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_2111 : ∀ (n0 : Nat) (n3 : Nat) (n5 : Nat) (n6 : Nat) (n7 : Nat), Preserves palindrome (times n0 (follow frame (times n3 (follow (times n5 (times n6 (times n7 (follow echoList frame)))) echoList)))) := by
  intro n0 n3 n5 n6 n7
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_2436 : ∀ (n0 : Nat) (n8 : Nat) (n10 : Nat) (n11 : Nat), Preserves conserved (times n0 (follow pour (follow exchange (follow (follow pour (times n8 exchange)) (times n10 (times n11 pour)))))) := by
  intro n0 n8 n10 n11
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok

theorem proof_pal_2436 : ∀ (n0 : Nat) (n8 : Nat) (n10 : Nat) (n11 : Nat), Preserves palindrome (times n0 (follow frame (follow echoList (follow (follow frame (times n8 echoList)) (times n10 (times n11 frame)))))) := by
  intro n0 n8 n10 n11
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok

theorem proof_tank_2761 : ∀ (n0 : Nat), Preserves conserved (times n0 (follow pour (follow (follow exchange pour) (follow (follow exchange (follow pour (follow exchange pour))) exchange)))) := by
  intro n0
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_2761 : ∀ (n0 : Nat), Preserves palindrome (times n0 (follow frame (follow (follow echoList frame) (follow (follow echoList (follow frame (follow echoList frame))) echoList)))) := by
  intro n0
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_3086 : ∀ (n0 : Nat) (n6 : Nat) (n9 : Nat) (n11 : Nat), Preserves conserved (times n0 (follow pour (follow (follow exchange (times n6 (follow pour (times n9 exchange)))) (times n11 pour)))) := by
  intro n0 n6 n9 n11
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok

theorem proof_pal_3086 : ∀ (n0 : Nat) (n6 : Nat) (n9 : Nat) (n11 : Nat), Preserves palindrome (times n0 (follow frame (follow (follow echoList (times n6 (follow frame (times n9 echoList)))) (times n11 frame)))) := by
  intro n0 n6 n9 n11
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok

theorem proof_tank_3411 : ∀ (n0 : Nat) (n5 : Nat) (n8 : Nat), Preserves conserved (times n0 (follow pour (follow (follow (times n5 exchange) (follow (times n8 pour) (follow exchange pour))) exchange))) := by
  intro n0 n5 n8
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_3411 : ∀ (n0 : Nat) (n5 : Nat) (n8 : Nat), Preserves palindrome (times n0 (follow frame (follow (follow (times n5 echoList) (follow (times n8 frame) (follow echoList frame))) echoList))) := by
  intro n0 n5 n8
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_3736 : ∀ (n0 : Nat) (n2 : Nat) (n9 : Nat) (n11 : Nat), Preserves conserved (times n0 (follow (times n2 pour) (follow exchange (follow pour (follow (times n9 exchange) (times n11 pour)))))) := by
  intro n0 n2 n9 n11
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok

theorem proof_pal_3736 : ∀ (n0 : Nat) (n2 : Nat) (n9 : Nat) (n11 : Nat), Preserves palindrome (times n0 (follow (times n2 frame) (follow echoList (follow frame (follow (times n9 echoList) (times n11 frame)))))) := by
  intro n0 n2 n9 n11
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok

theorem proof_tank_4061 : ∀ (n0 : Nat) (n5 : Nat), Preserves conserved (times n0 (follow (follow pour exchange) (times n5 (follow (follow pour exchange) (follow (follow pour exchange) pour))))) := by
  intro n0 n5
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_4061 : ∀ (n0 : Nat) (n5 : Nat), Preserves palindrome (times n0 (follow (follow frame echoList) (times n5 (follow (follow frame echoList) (follow (follow frame echoList) frame))))) := by
  intro n0 n5
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_4386 : ∀ (n0 : Nat) (n11 : Nat), Preserves conserved (times n0 (follow (follow pour exchange) (follow (follow (follow pour (follow exchange (times n11 pour))) exchange) pour))) := by
  intro n0 n11
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_4386 : ∀ (n0 : Nat) (n11 : Nat), Preserves palindrome (times n0 (follow (follow frame echoList) (follow (follow (follow frame (follow echoList (times n11 frame))) echoList) frame))) := by
  intro n0 n11
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_4710 : ∀ (n0 : Nat) (n12 : Nat), Preserves conserved (times n0 (follow (follow pour (follow exchange pour)) (follow exchange (follow (follow pour (times n12 exchange)) pour)))) := by
  intro n0 n12
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_4710 : ∀ (n0 : Nat) (n12 : Nat), Preserves palindrome (times n0 (follow (follow frame (follow echoList frame)) (follow echoList (follow (follow frame (times n12 echoList)) frame)))) := by
  intro n0 n12
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_5035 : ∀ (n0 : Nat) (n2 : Nat) (n4 : Nat) (n9 : Nat), Preserves conserved (times n0 (follow (times n2 (follow (times n4 pour) exchange)) (follow pour (times n9 (follow exchange pour))))) := by
  intro n0 n2 n4 n9
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_5035 : ∀ (n0 : Nat) (n2 : Nat) (n4 : Nat) (n9 : Nat), Preserves palindrome (times n0 (follow (times n2 (follow (times n4 frame) echoList)) (follow frame (times n9 (follow echoList frame))))) := by
  intro n0 n2 n4 n9
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_5360 : ∀ (n0 : Nat) (n9 : Nat) (n12 : Nat), Preserves conserved (times n0 (follow (follow (follow pour (follow exchange pour)) exchange) (times n9 (follow pour (times n12 exchange))))) := by
  intro n0 n9 n12
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_5360 : ∀ (n0 : Nat) (n9 : Nat) (n12 : Nat), Preserves palindrome (times n0 (follow (follow (follow frame (follow echoList frame)) echoList) (times n9 (follow frame (times n12 echoList))))) := by
  intro n0 n9 n12
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_5685 : ∀ (n0 : Nat), Preserves conserved (times n0 (follow (follow pour (follow (follow (follow exchange pour) exchange) pour)) (follow exchange (follow pour exchange)))) := by
  intro n0
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_5685 : ∀ (n0 : Nat), Preserves palindrome (times n0 (follow (follow frame (follow (follow (follow echoList frame) echoList) frame)) (follow echoList (follow frame echoList)))) := by
  intro n0
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_6010 : ∀ (n0 : Nat) (n2 : Nat) (n5 : Nat) (n6 : Nat) (n10 : Nat), Preserves conserved (times n0 (follow (times n2 (follow pour (times n5 (times n6 (follow exchange pour))))) (times n10 exchange))) := by
  intro n0 n2 n5 n6 n10
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_6010 : ∀ (n0 : Nat) (n2 : Nat) (n5 : Nat) (n6 : Nat) (n10 : Nat), Preserves palindrome (times n0 (follow (times n2 (follow frame (times n5 (times n6 (follow echoList frame))))) (times n10 echoList))) := by
  intro n0 n2 n5 n6 n10
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_6335 : ∀ (n0 : Nat) (n3 : Nat) (n5 : Nat), Preserves conserved (times n0 (follow (follow (times n3 pour) (times n5 (follow (follow exchange pour) exchange))) (follow pour exchange))) := by
  intro n0 n3 n5
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_6335 : ∀ (n0 : Nat) (n3 : Nat) (n5 : Nat), Preserves palindrome (times n0 (follow (follow (times n3 frame) (times n5 (follow (follow echoList frame) echoList))) (follow frame echoList))) := by
  intro n0 n3 n5
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_6660 : ∀ (n0 : Nat) (n4 : Nat) (n6 : Nat) (n7 : Nat) (n10 : Nat), Preserves conserved (times n0 (follow (follow (follow (times n4 pour) (times n6 (times n7 exchange))) pour) (times n10 exchange))) := by
  intro n0 n4 n6 n7 n10
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_6660 : ∀ (n0 : Nat) (n4 : Nat) (n6 : Nat) (n7 : Nat) (n10 : Nat), Preserves palindrome (times n0 (follow (follow (follow (times n4 frame) (times n6 (times n7 echoList))) frame) (times n10 echoList))) := by
  intro n0 n4 n6 n7 n10
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_6985 : ∀ (n0 : Nat) (n2 : Nat) (n4 : Nat), Preserves conserved (times n0 (follow (times n2 (follow (times n4 (follow pour exchange)) (follow pour (follow exchange pour)))) exchange)) := by
  intro n0 n2 n4
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_6985 : ∀ (n0 : Nat) (n2 : Nat) (n4 : Nat), Preserves palindrome (times n0 (follow (times n2 (follow (times n4 (follow frame echoList)) (follow frame (follow echoList frame)))) echoList)) := by
  intro n0 n2 n4
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_7310 : ∀ (n0 : Nat) (n9 : Nat) (n10 : Nat), Preserves conserved (times n0 (follow (follow pour (follow exchange (follow (follow pour (times n9 (times n10 exchange))) pour))) exchange)) := by
  intro n0 n9 n10
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_7310 : ∀ (n0 : Nat) (n9 : Nat) (n10 : Nat), Preserves palindrome (times n0 (follow (follow frame (follow echoList (follow (follow frame (times n9 (times n10 echoList))) frame))) echoList)) := by
  intro n0 n9 n10
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_7634 : ∀ (n0 : Nat) (n6 : Nat) (n7 : Nat) (n9 : Nat), Preserves conserved (times n0 (follow (follow (follow pour exchange) (times n6 (times n7 (follow (times n9 pour) exchange)))) pour)) := by
  intro n0 n6 n7 n9
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_7634 : ∀ (n0 : Nat) (n6 : Nat) (n7 : Nat) (n9 : Nat), Preserves palindrome (times n0 (follow (follow (follow frame echoList) (times n6 (times n7 (follow (times n9 frame) echoList)))) frame)) := by
  intro n0 n6 n7 n9
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_7959 : ∀ (n0 : Nat) (n4 : Nat), Preserves conserved (times n0 (follow (follow (follow (times n4 (follow pour exchange)) pour) (follow (follow exchange pour) exchange)) pour)) := by
  intro n0 n4
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_7959 : ∀ (n0 : Nat) (n4 : Nat), Preserves palindrome (times n0 (follow (follow (follow (times n4 (follow frame echoList)) frame) (follow (follow echoList frame) echoList)) frame)) := by
  intro n0 n4
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_8284 : ∀ (n0 : Nat) (n11 : Nat), Preserves conserved (times n0 (follow (follow (follow pour (follow exchange (follow pour (follow exchange (times n11 pour))))) exchange) pour)) := by
  intro n0 n11
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_8284 : ∀ (n0 : Nat) (n11 : Nat), Preserves palindrome (times n0 (follow (follow (follow frame (follow echoList (follow frame (follow echoList (times n11 frame))))) echoList) frame)) := by
  intro n0 n11
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_8609 : ∀ (n2 : Nat) (n3 : Nat) (n4 : Nat) (n9 : Nat), Preserves conserved (follow pour (times n2 (times n3 (times n4 (follow (follow exchange pour) (times n9 (follow exchange pour))))))) := by
  intro n2 n3 n4 n9
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_8609 : ∀ (n2 : Nat) (n3 : Nat) (n4 : Nat) (n9 : Nat), Preserves palindrome (follow frame (times n2 (times n3 (times n4 (follow (follow echoList frame) (times n9 (follow echoList frame))))))) := by
  intro n2 n3 n4 n9
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_8934 : ∀ (n2 : Nat) (n3 : Nat) (n6 : Nat) (n8 : Nat), Preserves conserved (follow pour (times n2 (times n3 (follow (follow (times n6 (follow (times n8 exchange) pour)) exchange) pour)))) := by
  intro n2 n3 n6 n8
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_8934 : ∀ (n2 : Nat) (n3 : Nat) (n6 : Nat) (n8 : Nat), Preserves palindrome (follow frame (times n2 (times n3 (follow (follow (times n6 (follow (times n8 echoList) frame)) echoList) frame)))) := by
  intro n2 n3 n6 n8
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_9259 : ∀ (n2 : Nat) (n6 : Nat) (n7 : Nat), Preserves conserved (follow pour (times n2 (follow exchange (follow (times n6 (times n7 (follow pour (follow exchange pour)))) exchange)))) := by
  intro n2 n6 n7
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_9259 : ∀ (n2 : Nat) (n6 : Nat) (n7 : Nat), Preserves palindrome (follow frame (times n2 (follow echoList (follow (times n6 (times n7 (follow frame (follow echoList frame)))) echoList)))) := by
  intro n2 n6 n7
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_9584 : ∀ (n2 : Nat) (n6 : Nat) (n12 : Nat), Preserves conserved (follow pour (times n2 (follow (follow exchange (times n6 pour)) (follow (follow exchange pour) (times n12 exchange))))) := by
  intro n2 n6 n12
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_9584 : ∀ (n2 : Nat) (n6 : Nat) (n12 : Nat), Preserves palindrome (follow frame (times n2 (follow (follow echoList (times n6 frame)) (follow (follow echoList frame) (times n12 echoList))))) := by
  intro n2 n6 n12
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_9909 : ∀ (n2 : Nat) (n5 : Nat), Preserves conserved (follow pour (times n2 (follow (follow (times n5 (follow exchange pour)) (follow exchange pour)) (follow exchange pour)))) := by
  intro n2 n5
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_9909 : ∀ (n2 : Nat) (n5 : Nat), Preserves palindrome (follow frame (times n2 (follow (follow (times n5 (follow echoList frame)) (follow echoList frame)) (follow echoList frame)))) := by
  intro n2 n5
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_10234 : ∀ (n2 : Nat) (n5 : Nat) (n8 : Nat) (n10 : Nat), Preserves conserved (follow pour (times n2 (follow (follow (times n5 (follow exchange (times n8 pour))) (times n10 exchange)) pour))) := by
  intro n2 n5 n8 n10
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_10234 : ∀ (n2 : Nat) (n5 : Nat) (n8 : Nat) (n10 : Nat), Preserves palindrome (follow frame (times n2 (follow (follow (times n5 (follow echoList (times n8 frame))) (times n10 echoList)) frame))) := by
  intro n2 n5 n8 n10
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_10558 : ∀ (n4 : Nat) (n6 : Nat) (n12 : Nat), Preserves conserved (follow pour (follow exchange (times n4 (follow (times n6 pour) (follow (follow exchange pour) (times n12 exchange)))))) := by
  intro n4 n6 n12
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_10558 : ∀ (n4 : Nat) (n6 : Nat) (n12 : Nat), Preserves palindrome (follow frame (follow echoList (times n4 (follow (times n6 frame) (follow (follow echoList frame) (times n12 echoList)))))) := by
  intro n4 n6 n12
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_10883 : ∀ (n11 : Nat), Preserves conserved (follow pour (follow exchange (follow pour (follow exchange (follow pour (follow (times n11 exchange) (follow pour exchange))))))) := by
  intro n11
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_10883 : ∀ (n11 : Nat), Preserves palindrome (follow frame (follow echoList (follow frame (follow echoList (follow frame (follow (times n11 echoList) (follow frame echoList))))))) := by
  intro n11
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_11208 : ∀ (n5 : Nat) (n8 : Nat) (n9 : Nat) (n11 : Nat), Preserves conserved (follow pour (follow exchange (follow (times n5 pour) (follow (times n8 (times n9 exchange)) (times n11 pour))))) := by
  intro n5 n8 n9 n11
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok

theorem proof_pal_11208 : ∀ (n5 : Nat) (n8 : Nat) (n9 : Nat) (n11 : Nat), Preserves palindrome (follow frame (follow echoList (follow (times n5 frame) (follow (times n8 (times n9 echoList)) (times n11 frame))))) := by
  intro n5 n8 n9 n11
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok

theorem proof_tank_11533 : Preserves conserved (follow pour (follow exchange (follow (follow pour (follow (follow exchange pour) exchange)) (follow pour (follow exchange pour))))) := by
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_11533 : Preserves palindrome (follow frame (follow echoList (follow (follow frame (follow (follow echoList frame) echoList)) (follow frame (follow echoList frame))))) := by
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_11858 : ∀ (n5 : Nat) (n11 : Nat), Preserves conserved (follow pour (follow exchange (follow (times n5 (follow (follow (follow pour exchange) (times n11 pour)) exchange)) pour))) := by
  intro n5 n11
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_11858 : ∀ (n5 : Nat) (n11 : Nat), Preserves palindrome (follow frame (follow echoList (follow (times n5 (follow (follow (follow frame echoList) (times n11 frame)) echoList)) frame))) := by
  intro n5 n11
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_12183 : ∀ (n3 : Nat) (n5 : Nat) (n6 : Nat) (n8 : Nat), Preserves conserved (follow pour (follow (times n3 exchange) (times n5 (times n6 (follow (times n8 pour) (follow exchange pour)))))) := by
  intro n3 n5 n6 n8
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_12183 : ∀ (n3 : Nat) (n5 : Nat) (n6 : Nat) (n8 : Nat), Preserves palindrome (follow frame (follow (times n3 echoList) (times n5 (times n6 (follow (times n8 frame) (follow echoList frame)))))) := by
  intro n3 n5 n6 n8
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_12508 : ∀ (n3 : Nat) (n9 : Nat) (n11 : Nat), Preserves conserved (follow pour (follow (times n3 exchange) (follow (follow pour (follow (times n9 exchange) (times n11 pour))) exchange))) := by
  intro n3 n9 n11
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_12508 : ∀ (n3 : Nat) (n9 : Nat) (n11 : Nat), Preserves palindrome (follow frame (follow (times n3 echoList) (follow (follow frame (follow (times n9 echoList) (times n11 frame))) echoList))) := by
  intro n3 n9 n11
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_12833 : ∀ (n7 : Nat) (n9 : Nat), Preserves conserved (follow pour (follow (follow exchange pour) (follow (times n7 (follow (times n9 exchange) pour)) (follow exchange pour)))) := by
  intro n7 n9
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_12833 : ∀ (n7 : Nat) (n9 : Nat), Preserves palindrome (follow frame (follow (follow echoList frame) (follow (times n7 (follow (times n9 echoList) frame)) (follow echoList frame)))) := by
  intro n7 n9
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_13158 : ∀ (n5 : Nat) (n7 : Nat) (n10 : Nat), Preserves conserved (follow pour (follow (follow exchange (times n5 pour)) (times n7 (follow (follow (times n10 exchange) pour) exchange)))) := by
  intro n5 n7 n10
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_13158 : ∀ (n5 : Nat) (n7 : Nat) (n10 : Nat), Preserves palindrome (follow frame (follow (follow echoList (times n5 frame)) (times n7 (follow (follow (times n10 echoList) frame) echoList)))) := by
  intro n5 n7 n10
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_13482 : ∀ (n11 : Nat) (n12 : Nat), Preserves conserved (follow pour (follow (follow (follow exchange pour) exchange) (follow (follow pour (times n11 (times n12 exchange))) pour))) := by
  intro n11 n12
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_13482 : ∀ (n11 : Nat) (n12 : Nat), Preserves palindrome (follow frame (follow (follow (follow echoList frame) echoList) (follow (follow frame (times n11 (times n12 echoList))) frame))) := by
  intro n11 n12
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_13807 : ∀ (n7 : Nat) (n9 : Nat) (n10 : Nat), Preserves conserved (follow pour (follow (follow (follow exchange pour) (times n7 exchange)) (times n9 (times n10 (follow pour exchange))))) := by
  intro n7 n9 n10
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_13807 : ∀ (n7 : Nat) (n9 : Nat) (n10 : Nat), Preserves palindrome (follow frame (follow (follow (follow echoList frame) (times n7 echoList)) (times n9 (times n10 (follow frame echoList))))) := by
  intro n7 n9 n10
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_14132 : ∀ (n5 : Nat) (n11 : Nat) (n12 : Nat), Preserves conserved (follow pour (follow (follow exchange (times n5 (follow pour (follow exchange pour)))) (times n11 (times n12 exchange)))) := by
  intro n5 n11 n12
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_14132 : ∀ (n5 : Nat) (n11 : Nat) (n12 : Nat), Preserves palindrome (follow frame (follow (follow echoList (times n5 (follow frame (follow echoList frame)))) (times n11 (times n12 echoList)))) := by
  intro n5 n11 n12
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_14457 : ∀ (n12 : Nat), Preserves conserved (follow pour (follow (follow (follow exchange (follow (follow pour exchange) pour)) exchange) (times n12 (follow pour exchange)))) := by
  intro n12
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_14457 : ∀ (n12 : Nat), Preserves palindrome (follow frame (follow (follow (follow echoList (follow (follow frame echoList) frame)) echoList) (times n12 (follow frame echoList)))) := by
  intro n12
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_14782 : ∀ (n10 : Nat) (n13 : Nat), Preserves conserved (follow pour (follow (follow exchange (follow pour (follow (follow exchange (times n10 pour)) exchange))) (times n13 pour))) := by
  intro n10 n13
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok

theorem proof_pal_14782 : ∀ (n10 : Nat) (n13 : Nat), Preserves palindrome (follow frame (follow (follow echoList (follow frame (follow (follow echoList (times n10 frame)) echoList))) (times n13 frame))) := by
  intro n10 n13
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok

theorem proof_tank_15107 : ∀ (n5 : Nat) (n6 : Nat) (n9 : Nat), Preserves conserved (follow pour (follow (follow (follow (times n5 (times n6 exchange)) pour) (times n9 exchange)) (follow pour exchange))) := by
  intro n5 n6 n9
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_15107 : ∀ (n5 : Nat) (n6 : Nat) (n9 : Nat), Preserves palindrome (follow frame (follow (follow (follow (times n5 (times n6 echoList)) frame) (times n9 echoList)) (follow frame echoList))) := by
  intro n5 n6 n9
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_15432 : ∀ (n3 : Nat) (n11 : Nat), Preserves conserved (follow pour (follow (times n3 (follow exchange (follow pour (follow exchange (follow (times n11 pour) exchange))))) pour)) := by
  intro n3 n11
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_15432 : ∀ (n3 : Nat) (n11 : Nat), Preserves palindrome (follow frame (follow (times n3 (follow echoList (follow frame (follow echoList (follow (times n11 frame) echoList))))) frame)) := by
  intro n3 n11
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_15757 : ∀ (n5 : Nat), Preserves conserved (follow pour (follow (follow exchange (times n5 (follow (follow pour exchange) (follow pour (follow exchange pour))))) exchange)) := by
  intro n5
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_15757 : ∀ (n5 : Nat), Preserves palindrome (follow frame (follow (follow echoList (times n5 (follow (follow frame echoList) (follow frame (follow echoList frame))))) echoList)) := by
  intro n5
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_16082 : ∀ (n9 : Nat) (n10 : Nat), Preserves conserved (follow pour (follow (follow exchange (follow (follow (follow pour (times n9 (times n10 exchange))) pour) exchange)) pour)) := by
  intro n9 n10
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_16082 : ∀ (n9 : Nat) (n10 : Nat), Preserves palindrome (follow frame (follow (follow echoList (follow (follow (follow frame (times n9 (times n10 echoList))) frame) echoList)) frame)) := by
  intro n9 n10
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_16406 : ∀ (n12 : Nat), Preserves conserved (follow pour (follow (follow (follow (follow exchange pour) exchange) (follow (follow pour (times n12 exchange)) pour)) exchange)) := by
  intro n12
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_16406 : ∀ (n12 : Nat), Preserves palindrome (follow frame (follow (follow (follow (follow echoList frame) echoList) (follow (follow frame (times n12 echoList)) frame)) echoList)) := by
  intro n12
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_16731 : ∀ (n4 : Nat) (n5 : Nat), Preserves conserved (follow pour (follow (follow (times n4 (times n5 (follow exchange (follow pour (follow exchange pour))))) exchange) pour)) := by
  intro n4 n5
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_16731 : ∀ (n4 : Nat) (n5 : Nat), Preserves palindrome (follow frame (follow (follow (times n4 (times n5 (follow echoList (follow frame (follow echoList frame))))) echoList) frame)) := by
  intro n4 n5
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_17056 : ∀ (n11 : Nat), Preserves conserved (follow pour (follow (follow (follow (follow exchange (follow pour (follow exchange (times n11 pour)))) exchange) pour) exchange)) := by
  intro n11
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_17056 : ∀ (n11 : Nat), Preserves palindrome (follow frame (follow (follow (follow (follow echoList (follow frame (follow echoList (times n11 frame)))) echoList) frame) echoList)) := by
  intro n11
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_17381 : ∀ (n1 : Nat) (n3 : Nat) (n5 : Nat) (n8 : Nat), Preserves conserved (follow (times n1 pour) (times n3 (follow (times n5 (follow exchange (times n8 pour))) (follow exchange pour)))) := by
  intro n1 n3 n5 n8
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_17381 : ∀ (n1 : Nat) (n3 : Nat) (n5 : Nat) (n8 : Nat), Preserves palindrome (follow (times n1 frame) (times n3 (follow (times n5 (follow echoList (times n8 frame))) (follow echoList frame)))) := by
  intro n1 n3 n5 n8
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_17706 : ∀ (n1 : Nat) (n6 : Nat) (n9 : Nat) (n10 : Nat), Preserves conserved (follow (times n1 pour) (follow exchange (follow (times n6 pour) (follow (times n9 (times n10 exchange)) pour)))) := by
  intro n1 n6 n9 n10
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_17706 : ∀ (n1 : Nat) (n6 : Nat) (n9 : Nat) (n10 : Nat), Preserves palindrome (follow (times n1 frame) (follow echoList (follow (times n6 frame) (follow (times n9 (times n10 echoList)) frame)))) := by
  intro n1 n6 n9 n10
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_18031 : ∀ (n1 : Nat), Preserves conserved (follow (times n1 pour) (follow (follow exchange pour) (follow exchange (follow (follow pour exchange) (follow pour exchange))))) := by
  intro n1
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_18031 : ∀ (n1 : Nat), Preserves palindrome (follow (times n1 frame) (follow (follow echoList frame) (follow echoList (follow (follow frame echoList) (follow frame echoList))))) := by
  intro n1
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_18356 : ∀ (n1 : Nat) (n4 : Nat) (n5 : Nat) (n7 : Nat) (n10 : Nat), Preserves conserved (follow (times n1 pour) (follow (times n4 (times n5 (follow (times n7 exchange) pour))) (times n10 exchange))) := by
  intro n1 n4 n5 n7 n10
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_18356 : ∀ (n1 : Nat) (n4 : Nat) (n5 : Nat) (n7 : Nat) (n10 : Nat), Preserves palindrome (follow (times n1 frame) (follow (times n4 (times n5 (follow (times n7 echoList) frame))) (times n10 echoList))) := by
  intro n1 n4 n5 n7 n10
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_18681 : ∀ (n1 : Nat), Preserves conserved (follow (times n1 pour) (follow (follow exchange (follow (follow pour (follow exchange pour)) (follow exchange pour))) exchange)) := by
  intro n1
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_18681 : ∀ (n1 : Nat), Preserves palindrome (follow (times n1 frame) (follow (follow echoList (follow (follow frame (follow echoList frame)) (follow echoList frame))) echoList)) := by
  intro n1
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_19006 : ∀ (n4 : Nat) (n5 : Nat) (n8 : Nat) (n9 : Nat), Preserves conserved (follow (follow pour exchange) (times n4 (times n5 (follow (follow (times n8 (times n9 pour)) exchange) pour)))) := by
  intro n4 n5 n8 n9
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_19006 : ∀ (n4 : Nat) (n5 : Nat) (n8 : Nat) (n9 : Nat), Preserves palindrome (follow (follow frame echoList) (times n4 (times n5 (follow (follow (times n8 (times n9 frame)) echoList) frame)))) := by
  intro n4 n5 n8 n9
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_19330 : ∀ (n6 : Nat) (n7 : Nat) (n12 : Nat), Preserves conserved (follow (follow pour exchange) (follow pour (times n6 (times n7 (follow (follow exchange pour) (times n12 exchange)))))) := by
  intro n6 n7 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_19330 : ∀ (n6 : Nat) (n7 : Nat) (n12 : Nat), Preserves palindrome (follow (follow frame echoList) (follow frame (times n6 (times n7 (follow (follow echoList frame) (times n12 echoList)))))) := by
  intro n6 n7 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_19655 : ∀ (n10 : Nat), Preserves conserved (follow (follow pour exchange) (follow pour (follow (follow exchange (follow (times n10 pour) (follow exchange pour))) exchange))) := by
  intro n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_19655 : ∀ (n10 : Nat), Preserves palindrome (follow (follow frame echoList) (follow frame (follow (follow echoList (follow (times n10 frame) (follow echoList frame))) echoList))) := by
  intro n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_19980 : ∀ (n6 : Nat) (n9 : Nat) (n12 : Nat), Preserves conserved (follow (follow pour exchange) (follow (follow (times n6 pour) exchange) (times n9 (follow pour (times n12 exchange))))) := by
  intro n6 n9 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_19980 : ∀ (n6 : Nat) (n9 : Nat) (n12 : Nat), Preserves palindrome (follow (follow frame echoList) (follow (follow (times n6 frame) echoList) (times n9 (follow frame (times n12 echoList))))) := by
  intro n6 n9 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_20305 : ∀ (n8 : Nat), Preserves conserved (follow (follow pour exchange) (follow (follow (follow pour (times n8 (follow exchange pour))) exchange) (follow pour exchange))) := by
  intro n8
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_20305 : ∀ (n8 : Nat), Preserves palindrome (follow (follow frame echoList) (follow (follow (follow frame (times n8 (follow echoList frame))) echoList) (follow frame echoList))) := by
  intro n8
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_20630 : ∀ (n9 : Nat) (n12 : Nat), Preserves conserved (follow (follow pour exchange) (follow (follow (follow (follow pour (times n9 exchange)) pour) (times n12 exchange)) pour)) := by
  intro n9 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_20630 : ∀ (n9 : Nat) (n12 : Nat), Preserves palindrome (follow (follow frame echoList) (follow (follow (follow (follow frame (times n9 echoList)) frame) (times n12 echoList)) frame)) := by
  intro n9 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_20955 : ∀ (n1 : Nat) (n2 : Nat) (n5 : Nat) (n6 : Nat), Preserves conserved (follow (times n1 (times n2 pour)) (follow (times n5 (times n6 exchange)) (follow pour (follow exchange pour)))) := by
  intro n1 n2 n5 n6
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_20955 : ∀ (n1 : Nat) (n2 : Nat) (n5 : Nat) (n6 : Nat), Preserves palindrome (follow (times n1 (times n2 frame)) (follow (times n5 (times n6 echoList)) (follow frame (follow echoList frame)))) := by
  intro n1 n2 n5 n6
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_21280 : ∀ (n1 : Nat) (n8 : Nat) (n9 : Nat) (n10 : Nat), Preserves conserved (follow (times n1 (follow pour exchange)) (follow pour (follow (times n8 (times n9 (times n10 exchange))) pour))) := by
  intro n1 n8 n9 n10
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_21280 : ∀ (n1 : Nat) (n8 : Nat) (n9 : Nat) (n10 : Nat), Preserves palindrome (follow (times n1 (follow frame echoList)) (follow frame (follow (times n8 (times n9 (times n10 echoList))) frame))) := by
  intro n1 n8 n9 n10
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_21605 : ∀ (n3 : Nat) (n5 : Nat), Preserves conserved (follow (follow pour (times n3 exchange)) (times n5 (follow (follow (follow (follow pour exchange) pour) exchange) pour))) := by
  intro n3 n5
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_21605 : ∀ (n3 : Nat) (n5 : Nat), Preserves palindrome (follow (follow frame (times n3 echoList)) (times n5 (follow (follow (follow (follow frame echoList) frame) echoList) frame))) := by
  intro n3 n5
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_21930 : ∀ (n6 : Nat) (n7 : Nat) (n10 : Nat), Preserves conserved (follow (follow pour (follow exchange pour)) (times n6 (times n7 (follow (follow (times n10 exchange) pour) exchange)))) := by
  intro n6 n7 n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_21930 : ∀ (n6 : Nat) (n7 : Nat) (n10 : Nat), Preserves palindrome (follow (follow frame (follow echoList frame)) (times n6 (times n7 (follow (follow (times n10 echoList) frame) echoList)))) := by
  intro n6 n7 n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_22255 : Preserves conserved (follow (follow pour (follow exchange pour)) (follow (follow exchange (follow (follow pour (follow exchange pour)) exchange)) pour)) := by
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_22255 : Preserves palindrome (follow (follow frame (follow echoList frame)) (follow (follow echoList (follow (follow frame (follow echoList frame)) echoList)) frame)) := by
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_22579 : ∀ (n2 : Nat) (n8 : Nat), Preserves conserved (follow (follow (times n2 pour) exchange) (follow (follow pour (times n8 (follow exchange pour))) (follow exchange pour))) := by
  intro n2 n8
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_22579 : ∀ (n2 : Nat) (n8 : Nat), Preserves palindrome (follow (follow (times n2 frame) echoList) (follow (follow frame (times n8 (follow echoList frame))) (follow echoList frame))) := by
  intro n2 n8
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_22904 : ∀ (n10 : Nat) (n12 : Nat), Preserves conserved (follow (follow (follow pour exchange) pour) (follow (follow exchange pour) (times n10 (follow (times n12 exchange) pour)))) := by
  intro n10 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_22904 : ∀ (n10 : Nat) (n12 : Nat), Preserves palindrome (follow (follow (follow frame echoList) frame) (follow (follow echoList frame) (times n10 (follow (times n12 echoList) frame)))) := by
  intro n10 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_23229 : ∀ (n1 : Nat) (n2 : Nat) (n7 : Nat), Preserves conserved (follow (times n1 (times n2 (follow pour exchange))) (follow (times n7 pour) (follow exchange (follow pour exchange)))) := by
  intro n1 n2 n7
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_23229 : ∀ (n1 : Nat) (n2 : Nat) (n7 : Nat), Preserves palindrome (follow (times n1 (times n2 (follow frame echoList))) (follow (times n7 frame) (follow echoList (follow frame echoList)))) := by
  intro n1 n2 n7
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_23554 : ∀ (n1 : Nat) (n7 : Nat) (n9 : Nat) (n11 : Nat), Preserves conserved (follow (times n1 (follow (follow pour exchange) pour)) (times n7 (follow (times n9 exchange) (times n11 pour)))) := by
  intro n1 n7 n9 n11
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok

theorem proof_pal_23554 : ∀ (n1 : Nat) (n7 : Nat) (n9 : Nat) (n11 : Nat), Preserves palindrome (follow (times n1 (follow (follow frame echoList) frame)) (times n7 (follow (times n9 echoList) (times n11 frame)))) := by
  intro n1 n7 n9 n11
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok

theorem proof_tank_23879 : ∀ (n5 : Nat), Preserves conserved (follow (follow pour (follow exchange (times n5 pour))) (follow (follow (follow exchange pour) exchange) (follow pour exchange))) := by
  intro n5
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_23879 : ∀ (n5 : Nat), Preserves palindrome (follow (follow frame (follow echoList (times n5 frame))) (follow (follow (follow echoList frame) echoList) (follow frame echoList))) := by
  intro n5
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_24204 : ∀ (n2 : Nat) (n4 : Nat) (n11 : Nat), Preserves conserved (follow (follow (times n2 pour) (times n4 exchange)) (follow pour (follow exchange (follow (times n11 pour) exchange)))) := by
  intro n2 n4 n11
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_24204 : ∀ (n2 : Nat) (n4 : Nat) (n11 : Nat), Preserves palindrome (follow (follow (times n2 frame) (times n4 echoList)) (follow frame (follow echoList (follow (times n11 frame) echoList)))) := by
  intro n2 n4 n11
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_24529 : Preserves conserved (follow (follow (follow pour exchange) (follow pour exchange)) (follow (follow (follow pour (follow exchange pour)) exchange) pour)) := by
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_24529 : Preserves palindrome (follow (follow (follow frame echoList) (follow frame echoList)) (follow (follow (follow frame (follow echoList frame)) echoList) frame)) := by
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_24854 : ∀ (n14 : Nat), Preserves conserved (follow (follow (follow pour (follow exchange pour)) exchange) (follow (follow pour exchange) (follow pour (times n14 exchange)))) := by
  intro n14
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_24854 : ∀ (n14 : Nat), Preserves palindrome (follow (follow (follow frame (follow echoList frame)) echoList) (follow (follow frame echoList) (follow frame (times n14 echoList)))) := by
  intro n14
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_25179 : ∀ (n1 : Nat) (n2 : Nat) (n4 : Nat), Preserves conserved (follow (times n1 (times n2 (follow (times n4 pour) exchange))) (follow (follow pour (follow exchange pour)) exchange)) := by
  intro n1 n2 n4
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_25179 : ∀ (n1 : Nat) (n2 : Nat) (n4 : Nat), Preserves palindrome (follow (times n1 (times n2 (follow (times n4 frame) echoList))) (follow (follow frame (follow echoList frame)) echoList)) := by
  intro n1 n2 n4
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_25503 : ∀ (n1 : Nat) (n10 : Nat), Preserves conserved (follow (times n1 (follow (follow pour (follow exchange pour)) exchange)) (follow (times n10 pour) (follow exchange pour))) := by
  intro n1 n10
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_25503 : ∀ (n1 : Nat) (n10 : Nat), Preserves palindrome (follow (times n1 (follow (follow frame (follow echoList frame)) echoList)) (follow (times n10 frame) (follow echoList frame))) := by
  intro n1 n10
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_25828 : ∀ (n4 : Nat) (n6 : Nat) (n12 : Nat), Preserves conserved (follow (follow pour (follow (times n4 exchange) (times n6 pour))) (follow exchange (follow pour (times n12 exchange)))) := by
  intro n4 n6 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_25828 : ∀ (n4 : Nat) (n6 : Nat) (n12 : Nat), Preserves palindrome (follow (follow frame (follow (times n4 echoList) (times n6 frame))) (follow echoList (follow frame (times n12 echoList)))) := by
  intro n4 n6 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_26153 : ∀ (n2 : Nat) (n9 : Nat), Preserves conserved (follow (follow (times n2 pour) (follow (follow exchange pour) exchange)) (times n9 (follow pour (follow exchange pour)))) := by
  intro n2 n9
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_26153 : ∀ (n2 : Nat) (n9 : Nat), Preserves palindrome (follow (follow (times n2 frame) (follow (follow echoList frame) echoList)) (times n9 (follow frame (follow echoList frame)))) := by
  intro n2 n9
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_26478 : ∀ (n12 : Nat), Preserves conserved (follow (follow (follow pour (follow exchange pour)) (follow exchange pour)) (follow (follow (times n12 exchange) pour) exchange)) := by
  intro n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_26478 : ∀ (n12 : Nat), Preserves palindrome (follow (follow (follow frame (follow echoList frame)) (follow echoList frame)) (follow (follow (times n12 echoList) frame) echoList)) := by
  intro n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_26803 : ∀ (n5 : Nat), Preserves conserved (follow (follow (follow pour (follow (times n5 exchange) pour)) exchange) (follow (follow pour exchange) (follow pour exchange))) := by
  intro n5
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_26803 : ∀ (n5 : Nat), Preserves palindrome (follow (follow (follow frame (follow (times n5 echoList) frame)) echoList) (follow (follow frame echoList) (follow frame echoList))) := by
  intro n5
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_27128 : ∀ (n1 : Nat) (n2 : Nat) (n4 : Nat) (n6 : Nat) (n9 : Nat), Preserves conserved (follow (times n1 (times n2 (follow (times n4 pour) (times n6 exchange)))) (follow (times n9 pour) exchange)) := by
  intro n1 n2 n4 n6 n9
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_27128 : ∀ (n1 : Nat) (n2 : Nat) (n4 : Nat) (n6 : Nat) (n9 : Nat), Preserves palindrome (follow (times n1 (times n2 (follow (times n4 frame) (times n6 echoList)))) (follow (times n9 frame) echoList)) := by
  intro n1 n2 n4 n6 n9
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_27453 : ∀ (n1 : Nat) (n8 : Nat), Preserves conserved (follow (times n1 (follow (follow (follow pour exchange) pour) (times n8 exchange))) (follow (follow pour exchange) pour)) := by
  intro n1 n8
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_27453 : ∀ (n1 : Nat) (n8 : Nat), Preserves palindrome (follow (times n1 (follow (follow (follow frame echoList) frame) (times n8 echoList))) (follow (follow frame echoList) frame)) := by
  intro n1 n8
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_27778 : ∀ (n12 : Nat) (n13 : Nat), Preserves conserved (follow (follow pour (follow exchange (follow pour (follow exchange (follow pour exchange))))) (times n12 (times n13 pour))) := by
  intro n12 n13
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok

theorem proof_pal_27778 : ∀ (n12 : Nat) (n13 : Nat), Preserves palindrome (follow (follow frame (follow echoList (follow frame (follow echoList (follow frame echoList))))) (times n12 (times n13 frame))) := by
  intro n12 n13
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok

theorem proof_tank_28103 : ∀ (n5 : Nat) (n11 : Nat), Preserves conserved (follow (follow pour (follow (follow (times n5 (follow exchange pour)) exchange) pour)) (times n11 (follow exchange pour))) := by
  intro n5 n11
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_28103 : ∀ (n5 : Nat) (n11 : Nat), Preserves palindrome (follow (follow frame (follow (follow (times n5 (follow echoList frame)) echoList) frame)) (times n11 (follow echoList frame))) := by
  intro n5 n11
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_28427 : ∀ (n2 : Nat) (n3 : Nat) (n10 : Nat), Preserves conserved (follow (follow (times n2 (times n3 pour)) (follow (follow exchange pour) exchange)) (times n10 (follow pour exchange))) := by
  intro n2 n3 n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_28427 : ∀ (n2 : Nat) (n3 : Nat) (n10 : Nat), Preserves palindrome (follow (follow (times n2 (times n3 frame)) (follow (follow echoList frame) echoList)) (times n10 (follow frame echoList))) := by
  intro n2 n3 n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_28752 : ∀ (n14 : Nat), Preserves conserved (follow (follow (follow pour (follow (follow exchange pour) exchange)) (follow pour exchange)) (follow pour (times n14 exchange))) := by
  intro n14
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_28752 : ∀ (n14 : Nat), Preserves palindrome (follow (follow (follow frame (follow (follow echoList frame) echoList)) (follow frame echoList)) (follow frame (times n14 echoList))) := by
  intro n14
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_29077 : Preserves conserved (follow (follow (follow pour (follow exchange (follow (follow pour exchange) pour))) exchange) (follow pour (follow exchange pour))) := by
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_29077 : Preserves palindrome (follow (follow (follow frame (follow echoList (follow (follow frame echoList) frame))) echoList) (follow frame (follow echoList frame))) := by
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_29402 : ∀ (n13 : Nat), Preserves conserved (follow (follow (follow (follow (follow pour (follow exchange pour)) exchange) pour) exchange) (follow (times n13 pour) exchange)) := by
  intro n13
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_29402 : ∀ (n13 : Nat), Preserves palindrome (follow (follow (follow (follow (follow frame (follow echoList frame)) echoList) frame) echoList) (follow (times n13 frame) echoList)) := by
  intro n13
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_29727 : ∀ (n1 : Nat) (n6 : Nat), Preserves conserved (follow (times n1 (follow pour (follow (follow (times n6 exchange) pour) (follow exchange pour)))) (follow exchange pour)) := by
  intro n1 n6
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_29727 : ∀ (n1 : Nat) (n6 : Nat), Preserves palindrome (follow (times n1 (follow frame (follow (follow (times n6 echoList) frame) (follow echoList frame)))) (follow echoList frame)) := by
  intro n1 n6
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_30052 : ∀ (n1 : Nat) (n3 : Nat) (n8 : Nat) (n11 : Nat), Preserves conserved (follow (times n1 (follow (times n3 (follow (follow pour exchange) (times n8 pour))) exchange)) (times n11 pour)) := by
  intro n1 n3 n8 n11
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok

theorem proof_pal_30052 : ∀ (n1 : Nat) (n3 : Nat) (n8 : Nat) (n11 : Nat), Preserves palindrome (follow (times n1 (follow (times n3 (follow (follow frame echoList) (times n8 frame))) echoList)) (times n11 frame)) := by
  intro n1 n3 n8 n11
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok

theorem proof_tank_30377 : ∀ (n3 : Nat) (n8 : Nat), Preserves conserved (follow (follow pour (times n3 (follow (follow (follow exchange (times n8 pour)) exchange) pour))) (follow exchange pour)) := by
  intro n3 n8
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_30377 : ∀ (n3 : Nat) (n8 : Nat), Preserves palindrome (follow (follow frame (times n3 (follow (follow (follow echoList (times n8 frame)) echoList) frame))) (follow echoList frame)) := by
  intro n3 n8
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_30702 : ∀ (n5 : Nat) (n8 : Nat) (n12 : Nat), Preserves conserved (follow (follow pour (follow (follow (times n5 exchange) pour) (times n8 (follow exchange pour)))) (times n12 exchange)) := by
  intro n5 n8 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_30702 : ∀ (n5 : Nat) (n8 : Nat) (n12 : Nat), Preserves palindrome (follow (follow frame (follow (follow (times n5 echoList) frame) (times n8 (follow echoList frame)))) (times n12 echoList)) := by
  intro n5 n8 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_31027 : ∀ (n2 : Nat) (n4 : Nat) (n6 : Nat), Preserves conserved (follow (follow (times n2 pour) (times n4 (follow (times n6 (follow exchange pour)) exchange))) (follow pour exchange)) := by
  intro n2 n4 n6
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_31027 : ∀ (n2 : Nat) (n4 : Nat) (n6 : Nat), Preserves palindrome (follow (follow (times n2 frame) (times n4 (follow (times n6 (follow echoList frame)) echoList))) (follow frame echoList)) := by
  intro n2 n4 n6
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_31351 : Preserves conserved (follow (follow (follow pour exchange) (follow (follow (follow (follow pour exchange) pour) exchange) pour)) (follow exchange pour)) := by
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_31351 : Preserves palindrome (follow (follow (follow frame echoList) (follow (follow (follow (follow frame echoList) frame) echoList) frame)) (follow echoList frame)) := by
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_31676 : ∀ (n2 : Nat) (n8 : Nat) (n9 : Nat) (n11 : Nat), Preserves conserved (follow (follow (times n2 (follow (follow pour exchange) pour)) (times n8 (times n9 exchange))) (times n11 pour)) := by
  intro n2 n8 n9 n11
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok

theorem proof_pal_31676 : ∀ (n2 : Nat) (n8 : Nat) (n9 : Nat) (n11 : Nat), Preserves palindrome (follow (follow (times n2 (follow (follow frame echoList) frame)) (times n8 (times n9 echoList))) (times n11 frame)) := by
  intro n2 n8 n9 n11
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok

theorem proof_tank_32001 : ∀ (n8 : Nat) (n10 : Nat), Preserves conserved (follow (follow (follow pour (follow exchange (follow pour (times n8 exchange)))) (times n10 pour)) (follow exchange pour)) := by
  intro n8 n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_32001 : ∀ (n8 : Nat) (n10 : Nat), Preserves palindrome (follow (follow (follow frame (follow echoList (follow frame (times n8 echoList)))) (times n10 frame)) (follow echoList frame)) := by
  intro n8 n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_32326 : ∀ (n2 : Nat) (n13 : Nat), Preserves conserved (follow (follow (times n2 (follow pour (follow (follow (follow exchange pour) exchange) pour))) exchange) (times n13 pour)) := by
  intro n2 n13
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok

theorem proof_pal_32326 : ∀ (n2 : Nat) (n13 : Nat), Preserves palindrome (follow (follow (times n2 (follow frame (follow (follow (follow echoList frame) echoList) frame))) echoList) (times n13 frame)) := by
  intro n2 n13
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok

theorem proof_tank_32651 : ∀ (n6 : Nat), Preserves conserved (follow (follow (follow (follow pour exchange) (times n6 (follow pour (follow exchange pour)))) exchange) (follow pour exchange)) := by
  intro n6
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_32651 : ∀ (n6 : Nat), Preserves palindrome (follow (follow (follow (follow frame echoList) (times n6 (follow frame (follow echoList frame)))) echoList) (follow frame echoList)) := by
  intro n6
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_32976 : ∀ (n5 : Nat) (n8 : Nat) (n12 : Nat), Preserves conserved (follow (follow (follow (follow (follow (times n5 pour) exchange) (times n8 pour)) exchange) pour) (times n12 exchange)) := by
  intro n5 n8 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok

theorem proof_pal_32976 : ∀ (n5 : Nat) (n8 : Nat) (n12 : Nat), Preserves palindrome (follow (follow (follow (follow (follow (times n5 frame) echoList) (times n8 frame)) echoList) frame) (times n12 echoList)) := by
  intro n5 n8 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok

theorem proof_tank_33301 : ∀ (n1 : Nat) (n2 : Nat) (n6 : Nat) (n7 : Nat), Preserves conserved (follow (times n1 (times n2 (follow (follow pour (times n6 (times n7 exchange))) (follow pour exchange)))) pour) := by
  intro n1 n2 n6 n7
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_33301 : ∀ (n1 : Nat) (n2 : Nat) (n6 : Nat) (n7 : Nat), Preserves palindrome (follow (times n1 (times n2 (follow (follow frame (times n6 (times n7 echoList))) (follow frame echoList)))) frame) := by
  intro n1 n2 n6 n7
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_33626 : ∀ (n1 : Nat) (n8 : Nat) (n11 : Nat), Preserves conserved (follow (times n1 (follow pour (follow (follow exchange pour) (times n8 (follow exchange (times n11 pour)))))) exchange) := by
  intro n1 n8 n11
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_33626 : ∀ (n1 : Nat) (n8 : Nat) (n11 : Nat), Preserves palindrome (follow (times n1 (follow frame (follow (follow echoList frame) (times n8 (follow echoList (times n11 frame)))))) echoList) := by
  intro n1 n8 n11
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_33951 : ∀ (n1 : Nat) (n7 : Nat) (n9 : Nat), Preserves conserved (follow (times n1 (follow (follow pour exchange) (follow (times n7 pour) (times n9 (follow exchange pour))))) exchange) := by
  intro n1 n7 n9
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_33951 : ∀ (n1 : Nat) (n7 : Nat) (n9 : Nat), Preserves palindrome (follow (times n1 (follow (follow frame echoList) (follow (times n7 frame) (times n9 (follow echoList frame))))) echoList) := by
  intro n1 n7 n9
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_34275 : ∀ (n1 : Nat) (n3 : Nat) (n6 : Nat), Preserves conserved (follow (times n1 (follow (times n3 (follow pour (times n6 (follow exchange pour)))) (follow exchange pour))) exchange) := by
  intro n1 n3 n6
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_34275 : ∀ (n1 : Nat) (n3 : Nat) (n6 : Nat), Preserves palindrome (follow (times n1 (follow (times n3 (follow frame (times n6 (follow echoList frame)))) (follow echoList frame))) echoList) := by
  intro n1 n3 n6
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_34600 : ∀ (n1 : Nat) (n6 : Nat) (n9 : Nat), Preserves conserved (follow (times n1 (follow (follow pour (follow (times n6 (follow exchange (times n9 pour))) exchange)) pour)) exchange) := by
  intro n1 n6 n9
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_34600 : ∀ (n1 : Nat) (n6 : Nat) (n9 : Nat), Preserves palindrome (follow (times n1 (follow (follow frame (follow (times n6 (follow echoList (times n9 frame))) echoList)) frame)) echoList) := by
  intro n1 n6 n9
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_34925 : ∀ (n3 : Nat) (n6 : Nat) (n7 : Nat) (n8 : Nat), Preserves conserved (follow (follow pour (times n3 (follow exchange (times n6 (times n7 (times n8 (follow pour exchange))))))) pour) := by
  intro n3 n6 n7 n8
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_34925 : ∀ (n3 : Nat) (n6 : Nat) (n7 : Nat) (n8 : Nat), Preserves palindrome (follow (follow frame (times n3 (follow echoList (times n6 (times n7 (times n8 (follow frame echoList))))))) frame) := by
  intro n3 n6 n7 n8
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_35250 : ∀ (n5 : Nat) (n8 : Nat) (n9 : Nat) (n10 : Nat), Preserves conserved (follow (follow pour (follow exchange (times n5 (follow pour (times n8 (times n9 (times n10 exchange))))))) pour) := by
  intro n5 n8 n9 n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_35250 : ∀ (n5 : Nat) (n8 : Nat) (n9 : Nat) (n10 : Nat), Preserves palindrome (follow (follow frame (follow echoList (times n5 (follow frame (times n8 (times n9 (times n10 echoList))))))) frame) := by
  intro n5 n8 n9 n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_35575 : Preserves conserved (follow (follow pour (follow exchange (follow (follow pour (follow (follow (follow exchange pour) exchange) pour)) exchange))) pour) := by
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_35575 : Preserves palindrome (follow (follow frame (follow echoList (follow (follow frame (follow (follow (follow echoList frame) echoList) frame)) echoList))) frame) := by
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_35900 : ∀ (n5 : Nat) (n11 : Nat), Preserves conserved (follow (follow pour (follow (follow (times n5 exchange) pour) (follow exchange (follow (times n11 pour) exchange)))) pour) := by
  intro n5 n11
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_35900 : ∀ (n5 : Nat) (n11 : Nat), Preserves palindrome (follow (follow frame (follow (follow (times n5 echoList) frame) (follow echoList (follow (times n11 frame) echoList)))) frame) := by
  intro n5 n11
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_36225 : Preserves conserved (follow (follow pour (follow (follow (follow exchange (follow (follow pour exchange) pour)) exchange) (follow pour exchange))) pour) := by
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_36225 : Preserves palindrome (follow (follow frame (follow (follow (follow echoList (follow (follow frame echoList) frame)) echoList) (follow frame echoList))) frame) := by
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_36550 : ∀ (n5 : Nat) (n6 : Nat) (n7 : Nat) (n8 : Nat), Preserves conserved (follow (follow pour (follow (follow (times n5 (times n6 (times n7 (times n8 exchange)))) pour) exchange)) pour) := by
  intro n5 n6 n7 n8
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_36550 : ∀ (n5 : Nat) (n6 : Nat) (n7 : Nat) (n8 : Nat), Preserves palindrome (follow (follow frame (follow (follow (times n5 (times n6 (times n7 (times n8 echoList)))) frame) echoList)) frame) := by
  intro n5 n6 n7 n8
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_36875 : ∀ (n2 : Nat) (n5 : Nat), Preserves conserved (follow (follow (times n2 pour) (follow (times n5 (follow exchange pour)) (follow (follow exchange pour) exchange))) pour) := by
  intro n2 n5
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_36875 : ∀ (n2 : Nat) (n5 : Nat), Preserves palindrome (follow (follow (times n2 frame) (follow (times n5 (follow echoList frame)) (follow (follow echoList frame) echoList))) frame) := by
  intro n2 n5
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_37199 : ∀ (n10 : Nat), Preserves conserved (follow (follow (follow pour exchange) (follow pour (follow (follow exchange (times n10 (follow pour exchange))) pour))) exchange) := by
  intro n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_37199 : ∀ (n10 : Nat), Preserves palindrome (follow (follow (follow frame echoList) (follow frame (follow (follow echoList (times n10 (follow frame echoList))) frame))) echoList) := by
  intro n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_37524 : ∀ (n2 : Nat) (n6 : Nat) (n9 : Nat) (n10 : Nat), Preserves conserved (follow (follow (times n2 (follow pour exchange)) (times n6 (follow pour (times n9 (times n10 exchange))))) pour) := by
  intro n2 n6 n9 n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_37524 : ∀ (n2 : Nat) (n6 : Nat) (n9 : Nat) (n10 : Nat), Preserves palindrome (follow (follow (times n2 (follow frame echoList)) (times n6 (follow frame (times n9 (times n10 echoList))))) frame) := by
  intro n2 n6 n9 n10
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_37849 : ∀ (n3 : Nat) (n9 : Nat), Preserves conserved (follow (follow (follow (times n3 pour) exchange) (follow (follow pour (times n9 exchange)) (follow pour exchange))) pour) := by
  intro n3 n9
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_37849 : ∀ (n3 : Nat) (n9 : Nat), Preserves palindrome (follow (follow (follow (times n3 frame) echoList) (follow (follow frame (times n9 echoList)) (follow frame echoList))) frame) := by
  intro n3 n9
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_38174 : ∀ (n13 : Nat), Preserves conserved (follow (follow (follow pour (follow exchange (follow pour exchange))) (follow pour (follow exchange (times n13 pour)))) exchange) := by
  intro n13
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_38174 : ∀ (n13 : Nat), Preserves palindrome (follow (follow (follow frame (follow echoList (follow frame echoList))) (follow frame (follow echoList (times n13 frame)))) echoList) := by
  intro n13
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_38499 : ∀ (n2 : Nat) (n5 : Nat), Preserves conserved (follow (follow (times n2 (follow pour (times n5 (follow exchange pour)))) (follow (follow exchange pour) exchange)) pour) := by
  intro n2 n5
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_38499 : ∀ (n2 : Nat) (n5 : Nat), Preserves palindrome (follow (follow (times n2 (follow frame (times n5 (follow echoList frame)))) (follow (follow echoList frame) echoList)) frame) := by
  intro n2 n5
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_38824 : ∀ (n8 : Nat) (n10 : Nat) (n11 : Nat), Preserves conserved (follow (follow (follow (follow pour (follow exchange pour)) (times n8 exchange)) (times n10 (times n11 pour))) exchange) := by
  intro n8 n10 n11
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_38824 : ∀ (n8 : Nat) (n10 : Nat) (n11 : Nat), Preserves palindrome (follow (follow (follow (follow frame (follow echoList frame)) (times n8 echoList)) (times n10 (times n11 frame))) echoList) := by
  intro n8 n10 n11
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_39149 : ∀ (n2 : Nat) (n7 : Nat), Preserves conserved (follow (follow (times n2 (follow (follow pour (follow (times n7 exchange) pour)) exchange)) (follow pour exchange)) pour) := by
  intro n2 n7
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_39149 : ∀ (n2 : Nat) (n7 : Nat), Preserves palindrome (follow (follow (times n2 (follow (follow frame (follow (times n7 echoList) frame)) echoList)) (follow frame echoList)) frame) := by
  intro n2 n7
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_39474 : ∀ (n5 : Nat) (n12 : Nat), Preserves conserved (follow (follow (follow (follow pour (times n5 exchange)) (follow (follow pour exchange) pour)) (times n12 exchange)) pour) := by
  intro n5 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_39474 : ∀ (n5 : Nat) (n12 : Nat), Preserves palindrome (follow (follow (follow (follow frame (times n5 echoList)) (follow (follow frame echoList) frame)) (times n12 echoList)) frame) := by
  intro n5 n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_39799 : ∀ (n2 : Nat) (n3 : Nat) (n4 : Nat), Preserves conserved (follow (follow (times n2 (times n3 (times n4 (follow (follow pour (follow exchange pour)) exchange)))) pour) exchange) := by
  intro n2 n3 n4
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_39799 : ∀ (n2 : Nat) (n3 : Nat) (n4 : Nat), Preserves palindrome (follow (follow (times n2 (times n3 (times n4 (follow (follow frame (follow echoList frame)) echoList)))) frame) echoList) := by
  intro n2 n3 n4
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_40123 : ∀ (n2 : Nat) (n7 : Nat), Preserves conserved (follow (follow (times n2 (follow (follow pour (follow (times n7 (follow exchange pour)) exchange)) pour)) exchange) pour) := by
  intro n2 n7
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_40123 : ∀ (n2 : Nat) (n7 : Nat), Preserves palindrome (follow (follow (times n2 (follow (follow frame (follow (times n7 (follow echoList frame)) echoList)) frame)) echoList) frame) := by
  intro n2 n7
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_40448 : ∀ (n7 : Nat) (n11 : Nat), Preserves conserved (follow (follow (follow pour (follow (follow exchange (times n7 (follow pour exchange))) (times n11 pour))) exchange) pour) := by
  intro n7 n11
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_40448 : ∀ (n7 : Nat) (n11 : Nat), Preserves palindrome (follow (follow (follow frame (follow (follow echoList (times n7 (follow frame echoList))) (times n11 frame))) echoList) frame) := by
  intro n7 n11
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_40773 : ∀ (n3 : Nat) (n7 : Nat), Preserves conserved (follow (follow (follow (times n3 (follow pour exchange)) (times n7 (follow pour (follow exchange pour)))) exchange) pour) := by
  intro n3 n7
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_40773 : ∀ (n3 : Nat) (n7 : Nat), Preserves palindrome (follow (follow (follow (times n3 (follow frame echoList)) (times n7 (follow frame (follow echoList frame)))) echoList) frame) := by
  intro n3 n7
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok

theorem proof_tank_41098 : ∀ (n12 : Nat), Preserves conserved (follow (follow (follow (follow pour (follow (follow (follow exchange pour) exchange) pour)) (times n12 exchange)) pour) exchange) := by
  intro n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.repeat_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok

theorem proof_pal_41098 : ∀ (n12 : Nat), Preserves palindrome (follow (follow (follow (follow frame (follow (follow (follow echoList frame) echoList) frame)) (times n12 echoList)) frame) echoList) := by
  intro n12
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.repeat_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok

theorem proof_tank_41423 : ∀ (n4 : Nat) (n8 : Nat), Preserves conserved (follow (follow (follow (follow (times n4 (follow pour exchange)) (times n8 (follow pour exchange))) pour) exchange) pour) := by
  intro n4 n8
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok
  apply Garden.exchange_ok
  apply Garden.pour_ok

theorem proof_pal_41423 : ∀ (n4 : Nat) (n8 : Nat), Preserves palindrome (follow (follow (follow (follow (times n4 (follow frame echoList)) (times n8 (follow frame echoList))) frame) echoList) frame) := by
  intro n4 n8
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.chain
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.repeat_ok
  apply Garden.chain
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
  apply Garden.echoList_ok
  apply Garden.frame_ok
