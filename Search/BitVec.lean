prelude
import Init.Data.BitVec.Basic
import Init.Data.Nat.Lemmas

/- 复用原题的全名，让任何意外导入的同名答案在声明时直接冲突。
   第一条是第八条引理展开后的证明。第二条单独检查省去中间等式的手工简化。 -/
theorem BitVec.zero_shiftLeft {w : Nat} (n : Nat) : 0#w <<< n = 0#w :=
  Eq.trans (Eq.refl (0#w <<< n)) (congrArg (BitVec.ofNat w) (Nat.zero_shiftLeft n))

theorem Search.direct {w : Nat} (n : Nat) : 0#w <<< n = 0#w :=
  congrArg (BitVec.ofNat w) (Nat.zero_shiftLeft n)

#print axioms BitVec.zero_shiftLeft
#print axioms Search.direct
