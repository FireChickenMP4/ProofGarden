import Boundary.Unique

/- 任意容量的下界。在一棵纯串联树上标记若干内部节点。
   只要两两之间至少隔 d 条边，大小 ≤ d 的模板最多覆盖一个标记。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

def Limited (d : Nat) (ps : List Tree) : Prop :=
  ∀ p ∈ library ps, size p ≤ d

def Complete (d : Nat) (ps : List Tree) : Prop :=
  ∀ p, 1 ≤ size p → size p ≤ d → p ∈ library ps

def blocks (d n : Nat) := if n = 0 then 0 else max 1 ((2*n+1)/(d+1))
def worst (d n : Nat) := n+1 + blocks d n

/- 最后一个参数是最近标记到根的距离下界。空树（单个叶子）允许任意下界。
   mark 在根处放标记，fork 将两组标记组合起来。 -/
inductive Pack (d : Nat) : Tree → Nat → Nat → Prop where
  | leaf : Pack d x 0 h
  | mark : Pack d b k hb → d ≤ hb+1 → Pack d (s x b) (k+1) 0
  | fork : Pack d a j ha → Pack d b k hb → d ≤ ha+hb+2 →
           h ≤ ha+1 → h ≤ hb+1 → Pack d (s a b) (j+k) h

variable {ps : List Tree} {d i k h : Nat} {t : Tree}

private theorem leaf_cost {p : Tree} (pr : Fill ps p x i) : 1 ≤ i := by
  cases pr with
  | hole h => exact (Garden.Eight.tip_budget h).1

/- 一个填洞过程若还欠一个标记，当前开放的根模板必须足够大，能到达该标记。
   这比对已闭合的推导直接归纳多保留了一条距离信息。 -/
private def Debt (d : Nat) (p t : Tree) (i : Nat) : Prop :=
  ∀ {k h}, Pack d t k h → size p ≤ d →
    tips t + k ≤ i ∨ (tips t + k ≤ i+1 ∧ h+1 ≤ size p)

theorem packing (lim : Limited d ps) (pr : Proof ps t i) :
    ∀ {k h}, Pack d t k h → tips t + k ≤ i := by
  refine Proof.rec
    (motive_1 := fun a j _ => ∀ {k h}, Pack d a k h → tips a + k ≤ j)
    (motive_2 := fun p a j _ => Debt d p a j) ?_ ?_ ?_ ?_ ?_ pr
  · intro k h pk
    cases pk
    exact Nat.le_refl 1
  · intro p a j m _ _ ih k h pk
    rcases ih pk (lim _ m) with ok|⟨le,_⟩ <;> omega
  · intro a j _ ih k h pk _
    exact .inl (ih pk)
  · intro p a j _ _ k h pk _
    cases pk
  · intro p a j q b l left _ ih ig k h pk cap
    rw [size] at cap
    rw [tips]
    cases pk with
    | mark pb dist =>
      have enough := leaf_cost left
      rw [tips]
      rcases ig pb (by omega) with ok|⟨_,bad⟩
      · exact .inr ⟨by omega,by rw [size]; omega⟩
      · omega
    | fork pa pb dist ha hb =>
      rw [size]
      rcases ih pa (by omega) with lo|⟨lo,hl⟩ <;>
        rcases ig pb (by omega) with ro|⟨ro,hr⟩ <;> omega

/- 见证树由一条主干和交替长短的侧枝组成。奇数容量下两种长度相同。
   两个相邻标记之间的路径恰好有 d 条边。 -/
def arm : Nat → Tree
  | 0 => x
  | n+1 => s x (arm n)

def depth (d k : Nat) := if k%2 = 0 then d/2 else (d-1)/2

def brush (d : Nat) : Nat → Tree
  | 0 => x
  | k+1 => s (arm (depth d (k+1))) (brush d k)

theorem arm_size (n : Nat) : size (arm n) = n ∧ tips (arm n) = n+1 := by
  induction n <;> simp_all [arm,size,tips] <;> omega

private theorem arm_mark (d n : Nat) : Pack d (arm (n+1)) 1 n := by
  induction n with
  | zero => exact .mark (.leaf (h := d)) (by omega)
  | succ n ih =>
    exact .fork (.leaf (h := d+n+1)) ih (by omega) (by omega) (by omega)

theorem brush_mark (pos : 1 ≤ d) (k : Nat) : Pack d (brush d k) k (depth d k) := by
  induction k with
  | zero => exact .leaf
  | succ k ih =>
    rw [brush]
    have bounds : depth d k + depth d (k+1) + 1 = d ∧ depth d (k+1) ≤ depth d k + 1 := by
      unfold depth
      split <;> split <;> omega
    cases e : depth d (k+1) with
    | zero => exact .mark ih (by omega)
    | succ n =>
      rw [Nat.add_comm k 1]
      exact .fork (arm_mark d n) ih (by omega) (by omega) (by omega)

theorem brush_size (pos : 1 ≤ d) (k : Nat) :
    size (brush d k) = (d+1)*k/2 ∧ tips (brush d k) = size (brush d k) + 1 := by
  induction k with
  | zero => simp [brush,size,tips]
  | succ k ih =>
    rw [brush,size,tips,(arm_size _).1,(arm_size _).2,Nat.mul_succ]
    have parity := Nat.mul_mod (d+1) k 2
    unfold depth
    split <;> by_cases hk : k%2 = 0
    all_goals
      first | rw [hk,Nat.mul_zero] at parity |
        rw [show k%2 = 1 by omega,Nat.mul_one] at parity
      omega

private theorem pad {n : Nat} (base : Pack d t k h)
    (sz : tips t = size t + 1) (le : size t ≤ n) :
    ∃ a, size a = n ∧ tips a = n+1 ∧ Pack d a k h := by
  suffices grow : ∀ j, ∃ a, size a = size t + j ∧ tips a = size t+j+1 ∧ Pack d a k h by
    simpa only [Nat.add_sub_of_le le] using grow (n-size t)
  intro j
  induction j with
  | zero => exact ⟨t,rfl,sz,base⟩
  | succ j ih =>
    obtain ⟨a,sa,ta,pa⟩ := ih
    refine ⟨s x a,by simp [size,sa,Nat.add_assoc],by simp [tips,ta]; omega,?_⟩
    simpa only [Nat.zero_add] using
      (Pack.fork (.leaf (h := d+h)) pa (by omega) (by omega) (by omega) :
        Pack d (s x a) (0+k) h)

theorem hard_tree (pos : 1 ≤ d) (n : Nat) :
    ∃ t, size t = n ∧ ∀ ps, Limited d ps → worst d n ≤ cost ps t := by
  let k := (2*n+1)/(d+1)
  have fit : size (brush d k) ≤ n := by
    rw [(brush_size pos k).1]
    have le : (d+1)*k ≤ 2*n+1 := Nat.mul_div_le _ _
    omega
  obtain ⟨t,sz,leaves,marks⟩ := pad (brush_mark pos k) (brush_size pos k).2 fit
  refine ⟨t,sz,?_⟩
  intro ps lim
  have pr := (least ps t).1
  have counted := packing lim pr marks
  have paid := (Garden.Eight.tip_budget pr).1
  have eq := (Garden.Eight.tip_budget pr).2.1
  unfold worst blocks
  split
  · omega
  · have ne : cost ps t ≠ tips t := by
      intro e
      rw [eq e,size] at sz
      omega
    change n + 1 + max 1 k ≤ _
    omega

#print axioms packing
#print axioms hard_tree
end Garden.Capacity
