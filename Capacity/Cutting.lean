import Capacity.Packing

/- 完整目录允许一次收拢至多 d 个相连的内部节点。自底向上把尚未收拢的
   根模式交给父节点。这里构造可行推导，不要求每个局部选择都最优。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

variable {d n m a b i j : Nat} {ps : List Tree} {p q t : Tree}

/- n 个内部节点已有 i 次闭合调用，根还留着 a 个内部节点。
   当 d 为偶数且两边恰好各有 d/2 个节点时，必须先切出一个偏小的块。
   新根的余量将超过半数，故给这种状态一分临时额度。 -/
def bonus (d a : Nat) := if d % 2 = 0 ∧ d < 2*a then 1 else 0

def Space (d n a i : Nat) : Prop :=
  a ≤ d ∧ (d+1)*i + 2*a ≤ 2*n + bonus d a

def Account (d n a i : Nat) : Prop :=
  Space d n a i ∧ (0 < i → (d+1)*i + d ≤ 2*n)

theorem Space.paid (ha : Space d n a i) : (d+1)*i ≤ 2*n := by
  unfold Space bonus at ha
  split at ha <;> omega

theorem Space.join (ha : Space d n a i) (hb : Space d m b j) (fits : a+b+1 ≤ d) :
    Space d (n+m+1) (a+b+1) (i+j) := by
  have credit : bonus d a + bonus d b ≤ bonus d (a+b+1) := by
    unfold bonus
    split <;> split <;> split <;> omega
  unfold Space at *
  rw [Nat.mul_add]
  omega

private theorem empty (d : Nat) : Account d 0 0 0 := by simp [Account,Space]

private theorem keep (ha : Account d n a i) (hb : Account d m b j) (fits : a+b+1 ≤ d) :
    Account d (n+m+1) (a+b+1) (i+j) := by
  refine ⟨ha.1.join hb.1 fits,?_⟩
  have := ha.1.paid
  have := hb.1.paid
  unfold Account at ha hb
  rw [Nat.mul_add]
  omega

theorem cut (ha : Space d n a i) (hb : Space d m b j)
    (order : b ≤ a) (over : d < a+b+1) (space : b < d) :
    Account d (n+m+1) (b+1) (i+j+1) := by
  have credit : d+1 + bonus d a + bonus d b ≤ 2*a + bonus d (b+1) := by
    unfold bonus
    split <;> split <;> split <;> omega
  have enough : 2*d + bonus d a + bonus d b ≤ 2*a+2*b+1 := by
    unfold bonus
    split <;> split <;> omega
  unfold Account
  unfold Space at *
  rw [Nat.mul_succ,Nat.mul_add]
  omega

theorem cut_both (pos : 1 ≤ d) (ha : Space d n d i) (hb : Space d m d j) :
    Account d (n+m+1) 1 (i+j+2) := by
  have credit : 2 * bonus d d ≤ d := by
    unfold bonus
    split <;> omega
  unfold Account
  unfold Space at *
  rw [Nat.mul_succ,Nat.mul_succ,Nat.mul_add]
  omega

private theorem finish_top (all : Complete d ps) (h : Fill ps p t i) (lo : 1 ≤ size p)
    (hi : size p ≤ d) : Proof ps t (i+1) := by
  exact .call (all _ lo hi) (by intro e; rw [e,size] at lo; omega) h

private def Piece (ps : List Tree) (d : Nat) (t : Tree) :=
  ∃ p i, Fill ps p t (tips t + i) ∧ Account d (size t) (size p) i

private theorem loops (pos : 1 ≤ d) (all : Complete d ps) (a : Piece ps d t) :
    Piece ps d (r t) := by
  obtain ⟨p,i,h,ha⟩ := a
  by_cases fits : size p + 1 ≤ d
  · exact ⟨r p,i,.loop h,keep ha (empty d) fits⟩
  · have e : size p = d := Nat.le_antisymm ha.1.1 (by omega)
    have pr := finish_top all h (by omega) ha.1.1
    exact ⟨r x,i+1,.loop (.hole pr),cut ha.1 (empty d).1 (by omega) (by omega) pos⟩

private theorem sequence (pos : 1 ≤ d) (all : Complete d ps)
    {l r : Tree} (left : Piece ps d l) (right : Piece ps d r) : Piece ps d (s l r) := by
  obtain ⟨p,i,pl,ha⟩ := left
  obtain ⟨q,j,pr,hb⟩ := right
  have hpa := ha.1.1
  have hqb := hb.1.1
  by_cases fits : size p + size q + 1 ≤ d
  · refine ⟨s p q,i+j,?_,keep ha hb fits⟩
    rw [tips,show tips l+tips r+(i+j) = tips l+i+(tips r+j) by omega]
    exact .seq pl pr
  by_cases both : size p = d ∧ size q = d
  · have a := finish_top all pl (by omega) hpa
    have b := finish_top all pr (by omega) hqb
    rw [both.1] at ha
    rw [both.2] at hb
    refine ⟨s x x,i+j+2,?_,cut_both pos ha.1 hb.1⟩
    rw [tips,show tips l+tips r+(i+j+2) = tips l+i+1+(tips r+j+1) by omega]
    exact .seq (.hole a) (.hole b)
  by_cases order : size q ≤ size p
  · have a := finish_top all pl (by omega) hpa
    refine ⟨s x q,i+j+1,?_,?_⟩
    · rw [tips,show tips l+tips r+(i+j+1) = tips l+i+1+(tips r+j) by omega]
      exact .seq (.hole a) pr
    · simpa only [size,Nat.zero_add] using cut ha.1 hb.1 order (by omega) (by omega)
  · have b := finish_top all pr (by omega) hqb
    refine ⟨s p x,i+j+1,?_,?_⟩
    · rw [tips,show tips l+tips r+(i+j+1) = tips l+i+(tips r+j+1) by omega]
      exact .seq pl (.hole b)
    · rw [size,size,size,Nat.add_zero,Nat.add_comm i j,Nat.add_comm (size l) (size r)]
      exact cut hb.1 ha.1 (by omega) (by omega) (by omega)

private theorem build (pos : 1 ≤ d) (all : Complete d ps) (t : Tree) : Piece ps d t := by
  induction t with
  | x => exact ⟨x,0,.hole .atom,empty d⟩
  | r a ha => exact loops pos all ha
  | s a b ha hb => exact sequence pos all ha hb

theorem Account.enough (h : Account d n a i) (nonzero : n ≠ 0) : i+1 ≤ blocks d n := by
  rw [blocks,if_neg nonzero]
  by_cases cutUsed : 0 < i
  · apply Nat.le_trans _ (Nat.le_max_right _ _)
    apply (Nat.le_div_iff_mul_le (by omega : 0 < d+1)).mpr
    rw [Nat.mul_comm,Nat.mul_succ]
    have := h.2 cutUsed
    omega
  · omega

theorem cutting (pos : 1 ≤ d) (all : Complete d ps) (t : Tree) :
    cost ps t ≤ tips t + blocks d (size t) := by
  by_cases zero : size t = 0
  · rw [zero_tree zero]
    exact Nat.le_trans ((least ps x).2 _ (plain ps x)) (by simp [size,tips,blocks])
  obtain ⟨p,i,fill,h⟩ := build pos all t
  have le := h.enough zero
  by_cases emptyTop : size p = 0
  · rw [zero_tree emptyTop] at fill
    cases fill with
    | hole pr => exact Nat.le_trans ((least ps t).2 _ pr) (by omega)
  · have pr := finish_top all fill (by omega) h.1.1
    exact Nat.le_trans ((least ps t).2 _ pr) (by omega)

theorem exact_worst (pos : 1 ≤ d) (lim : Limited d ps) (all : Complete d ps) (n : Nat) :
    Garden.Eight.Worst ps n (worst d n) := by
  have hi (a : Tree) (e : size a = n) : cost ps a ≤ worst d n := by
    have h := cutting pos all a
    have := tip_bound a
    unfold worst
    rw [e] at h this
    omega
  obtain ⟨t,sz,hard⟩ := hard_tree pos n
  exact ⟨hi,t,sz,Nat.le_antisymm (hi _ sz) (hard ps lim)⟩

#print axioms cutting
#print axioms exact_worst
end Garden.Capacity
