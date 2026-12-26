import Capacity.FourAll
import Capacity.Matching

/- 任意规模上的两类结构性代价结论：
   1. 树中至多含一个循环节点 `r` 时，容量四七组最优库在代价上满足
      `c_C t + c_D t = c_B t + c_E t` 与 `c_F t = c_G t`。
   2. 容量三基准库 `Garden.Eight.eight` 添加 `catalog 3` 中新规则时，
      对长度 `n ≥ 9` 的全循环链，三连循环 `r (r (r x))` 严格最优。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

/-! ## 一、单循环树上容量四最优库的代价恒等式 -/

/-- 统计目标树中循环构造子 `r` 的出现次数。 -/
def loops : Tree → Nat
  | x => 0
  | r a => loops a + 1
  | s a b => loops a + loops b

/-- 按 `sevenOptima4` 原顺序 A..G 给出的七组容量四最优库。 -/
def libA : List Tree := series 2 4 ++ [r u, r v, r w]
def libB : List Tree := series 2 4 ++ [r u, s (r x) x, s x (r x)]
def libC : List Tree := series 2 4 ++ [r u, s (r u) x, s x (r x)]
def libD : List Tree := series 2 4 ++ [r u, s (r x) x, s x (r u)]
def libE : List Tree := series 2 4 ++ [r u, s (r u) x, s x (r u)]
def libF : List Tree := series 2 4 ++ [r (r x), s (r u) x, s x (r u)]
def libG : List Tree := series 2 4 ++ [r (r u), s (r u) x, s x (r u)]

/-- 具名库列表与目录定义 `sevenOptima4` 严格一致。 -/
theorem sevenOptima4_named :
    [libA, libB, libC, libD, libE, libF, libG] = sevenOptima4 := rfl

def c_A (t : Tree) : Nat := cost libA t
def c_B (t : Tree) : Nat := cost libB t
def c_C (t : Tree) : Nat := cost libC t
def c_D (t : Tree) : Nat := cost libD t
def c_E (t : Tree) : Nat := cost libE t
def c_F (t : Tree) : Nat := cost libF t
def c_G (t : Tree) : Nat := cost libG t

private theorem loops_le_of_matchesRoot {p t : Tree}
    (h : matchesRoot p t = true) : loops p ≤ loops t := by
  induction p generalizing t with
  | x => exact Nat.zero_le _
  | r p ih =>
    cases t with
    | r a =>
      simp only [matchesRoot] at h
      simp only [loops]
      exact Nat.succ_le_succ (ih h)
    | x | s _ _ => simp [matchesRoot] at h
  | s p q ihp ihq =>
    cases t with
    | s a b =>
      simp only [matchesRoot, Bool.and_eq_true] at h
      simp only [loops]
      exact Nat.add_le_add (ihp h.1) (ihq h.2)
    | x | r _ => simp [matchesRoot] at h

private theorem loops_le_of_matchesSubtree {p t : Tree}
    (h : matchesSubtree p t = true) : loops p ≤ loops t := by
  induction t with
  | x => exact loops_le_of_matchesRoot h
  | r a ih =>
    simp only [matchesSubtree, Bool.or_eq_true] at h
    rcases h with hr | hs
    · exact loops_le_of_matchesRoot hr
    · have := ih hs
      simp only [loops]
      omega
  | s a b iha ihb =>
    simp only [matchesSubtree, Bool.or_eq_true] at h
    rcases h with (hr | hla) | hlb
    · exact loops_le_of_matchesRoot hr
    · have := iha hla
      simp only [loops]
      omega
    · have := ihb hlb
      simp only [loops]
      omega

private theorem not_matchesSubtree_of_loops_lt {p t : Tree}
    (h : loops t < loops p) : matchesSubtree p t = false := by
  cases hm : matchesSubtree p t with
  | false => rfl
  | true =>
    have := loops_le_of_matchesSubtree hm
    omega

private theorem matchesSubtree_mono {p q : Tree}
    (h : ∀ t, matchesRoot p t = true → matchesRoot q t = true) :
    ∀ t, matchesSubtree p t = true → matchesSubtree q t = true
  | x, hm => h x hm
  | r a, hm => by
    simp only [matchesSubtree, Bool.or_eq_true] at hm ⊢
    exact hm.imp (h (r a)) (matchesSubtree_mono h a)
  | s a b, hm => by
    simp only [matchesSubtree, Bool.or_eq_true] at hm ⊢
    rcases hm with (hr | ha) | hb
    · exact .inl (.inl (h (s a b) hr))
    · exact .inl (.inr (matchesSubtree_mono h a ha))
    · exact .inr (matchesSubtree_mono h b hb)

private theorem matchesSubtree_s_ru_false {t : Tree}
    (h : matchesSubtree (s (r x) x) t = false) :
    matchesSubtree (s (r u) x) t = false := by
  cases hm : matchesSubtree (s (r u) x) t with
  | false => rfl
  | true =>
    have hq : matchesSubtree (s (r x) x) t = true :=
      matchesSubtree_mono (fun a ha => by
        cases a with
        | s l f =>
          cases l <;> simp [matchesRoot] at ha ⊢
        | x | r _ => simp [matchesRoot] at ha) t hm
    rw [h] at hq
    cases hq

private theorem matchesSubtree_s_xru_false {t : Tree}
    (h : matchesSubtree (s x (r x)) t = false) :
    matchesSubtree (s x (r u)) t = false := by
  cases hm : matchesSubtree (s x (r u)) t with
  | false => rfl
  | true =>
    have hq : matchesSubtree (s x (r x)) t = true :=
      matchesSubtree_mono (fun a ha => by
        cases a with
        | s l f =>
          cases f <;> simp [matchesRoot] at ha ⊢
        | x | r _ => simp [matchesRoot] at ha) t hm
    rw [h] at hq
    cases hq

/-- 唯一循环节点的父节点不能同时在左支和右支挂出 `r`，故 `s (r x) x` 与 `s x (r x)` 至少有一个在整树中不匹配。 -/
private theorem single_loop_sided {t : Tree} (h : loops t ≤ 1) :
    matchesSubtree (s (r x) x) t = false ∨ matchesSubtree (s x (r x)) t = false := by
  induction t with
  | x => exact .inl rfl
  | r a _ =>
    left
    have ha0 : loops a = 0 := by simp [loops] at h; omega
    have hna : matchesSubtree (s (r x) x) a = false :=
      not_matchesSubtree_of_loops_lt (by simp [loops, ha0])
    simp [matchesSubtree, matchesRoot, hna]
  | s a b iha ihb =>
    have hab : loops a + loops b ≤ 1 := by simpa [loops] using h
    have hzero : loops a = 0 ∨ loops b = 0 := by omega
    rcases hzero with ha0 | hb0
    · have hrootL : matchesRoot (s (r x) x) (s a b) = false := by
        cases a with
        | r c => simp [loops] at ha0
        | x | s _ _ => rfl
      have hsubAL : matchesSubtree (s (r x) x) a = false :=
        not_matchesSubtree_of_loops_lt (by simp [loops, ha0])
      cases b with
      | r c =>
        left
        have hc0 : loops c = 0 := by simp [loops] at hab; omega
        have hnc : matchesSubtree (s (r x) x) c = false :=
          not_matchesSubtree_of_loops_lt (by simp [loops, hc0])
        rw [matchesSubtree, hrootL, hsubAL, matchesSubtree, hnc]
        rfl
      | x =>
        left
        rw [matchesSubtree, hrootL, hsubAL]
        rfl
      | s b1 b2 =>
        have hsubAR : matchesSubtree (s x (r x)) a = false :=
          not_matchesSubtree_of_loops_lt (by simp [loops, ha0])
        rcases ihb (by omega) with hL | hR
        · left
          rw [matchesSubtree, hrootL, hsubAL, hL]
          rfl
        · right
          rw [matchesSubtree, hsubAR, hR]
          rfl
    · have hrootR : matchesRoot (s x (r x)) (s a b) = false := by
        cases b with
        | r c => simp [loops] at hb0
        | x | s _ _ => simp [matchesRoot]
      have hsubBR : matchesSubtree (s x (r x)) b = false :=
        not_matchesSubtree_of_loops_lt (by simp [loops, hb0])
      cases a with
      | r c =>
        right
        have hc0 : loops c = 0 := by simp [loops] at hab; omega
        have hnc : matchesSubtree (s x (r x)) c = false :=
          not_matchesSubtree_of_loops_lt (by simp [loops, hc0])
        rw [matchesSubtree, hrootR, hsubBR, matchesSubtree, hnc]
        rfl
      | x =>
        right
        rw [matchesSubtree, hrootR, hsubBR]
        rfl
      | s a1 a2 =>
        have hsubBL : matchesSubtree (s (r x) x) b = false :=
          not_matchesSubtree_of_loops_lt (by simp [loops, hb0])
        rcases iha (by omega) with hL | hR
        · left
          rw [matchesSubtree, hsubBL, hL]
          rfl
        · right
          rw [matchesSubtree, hrootR, hsubBR, hR]
          rfl

/-- 若两库仅在各自不匹配 `t` 的单条规则上有差异，则它们在 `t` 上代价相同。 -/
private theorem cost_eq_of_dead {a b t : Tree} {xs ys : List Tree}
    (hxy : ∀ p ∈ xs, p = a ∨ p ∈ ys) (hyx : ∀ p ∈ ys, p = b ∨ p ∈ xs)
    (ha : matchesSubtree a t = false) (hb : matchesSubtree b t = false) :
    cost xs t = cost ys t := by
  apply Nat.le_antisymm
  · apply cost_le_of_transfer
    intro p mp hm
    rcases hyx p mp with rfl | mem
    · rw [hb] at hm; cases hm
    · exact mem
  · apply cost_le_of_transfer
    intro p mp hm
    rcases hxy p mp with rfl | mem
    · rw [ha] at hm; cases hm
    · exact mem

/-- 至多含一个 `r` 时，左右单循环模板必有一侧整体失效，推出 `c_C t + c_D t = c_B t + c_E t`。 -/
theorem single_loop_BCDE {t : Tree} (h : loops t ≤ 1) :
    c_C t + c_D t = c_B t + c_E t := by
  rcases single_loop_sided h with hL | hR
  · have hLu : matchesSubtree (s (r u) x) t = false := matchesSubtree_s_ru_false hL
    have hCB : c_C t = c_B t := cost_eq_of_dead
      (a := s (r u) x) (b := s (r x) x)
      (fun p mp => by
        simp only [libC, libB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mp ⊢
        rcases mp with hs | rfl | rfl | rfl <;> simp [*])
      (fun p mp => by
        simp only [libC, libB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mp ⊢
        rcases mp with hs | rfl | rfl | rfl <;> simp [*])
      hLu hL
    have hDE : c_D t = c_E t := cost_eq_of_dead
      (a := s (r x) x) (b := s (r u) x)
      (fun p mp => by
        simp only [libD, libE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mp ⊢
        rcases mp with hs | rfl | rfl | rfl <;> simp [*])
      (fun p mp => by
        simp only [libD, libE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mp ⊢
        rcases mp with hs | rfl | rfl | rfl <;> simp [*])
      hL hLu
    rw [hCB, hDE]
  · have hRu : matchesSubtree (s x (r u)) t = false := matchesSubtree_s_xru_false hR
    have hCE : c_C t = c_E t := cost_eq_of_dead
      (a := s x (r x)) (b := s x (r u))
      (fun p mp => by
        simp only [libC, libE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mp ⊢
        rcases mp with hs | rfl | rfl | rfl <;> simp [*])
      (fun p mp => by
        simp only [libC, libE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mp ⊢
        rcases mp with hs | rfl | rfl | rfl <;> simp [*])
      hR hRu
    have hDB : c_D t = c_B t := cost_eq_of_dead
      (a := s x (r u)) (b := s x (r x))
      (fun p mp => by
        simp only [libD, libB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mp ⊢
        rcases mp with hs | rfl | rfl | rfl <;> simp [*])
      (fun p mp => by
        simp only [libD, libB, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mp ⊢
        rcases mp with hs | rfl | rfl | rfl <;> simp [*])
      hRu hR
    rw [hCE, hDB, Nat.add_comm]

/-- 至多含一个 `r` 时，双层循环模板 `r (r x)` 与 `r (r u)` 均不可用，故 `c_F t = c_G t`。 -/
theorem single_loop_FG {t : Tree} (h : loops t ≤ 1) :
    c_F t = c_G t := by
  have hF : matchesSubtree (r (r x)) t = false :=
    not_matchesSubtree_of_loops_lt (by simp [loops]; omega)
  have hG : matchesSubtree (r (r u)) t = false :=
    not_matchesSubtree_of_loops_lt (by simp [loops, u]; omega)
  exact cost_eq_of_dead
    (a := r (r x)) (b := r (r u))
    (fun p mp => by
      simp only [libF, libG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mp ⊢
      rcases mp with hs | rfl | rfl | rfl <;> simp [*])
    (fun p mp => by
      simp only [libF, libG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at mp ⊢
      rcases mp with hs | rfl | rfl | rfl <;> simp [*])
    hF hG

#print axioms sevenOptima4_named
#print axioms single_loop_BCDE
#print axioms single_loop_FG

/-! ## 二、容量三扩库的全循环链定理 -/

/-- 长度为 `n` 的全循环树 `r^n(x)`。 -/
def loopChain : Nat → Tree
  | 0 => x
  | n + 1 => r (loopChain n)

/-- 判断树中不含任何串联节点 `s`。 -/
def pureLoop : Tree → Bool
  | x => true
  | r a => pureLoop a
  | s _ _ => false

theorem loopChain_size (n : Nat) : size (loopChain n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [loopChain, size, ih]

private theorem pureLoop_eq_loopChain {p : Tree} (h : pureLoop p = true) :
    p = loopChain (size p) := by
  induction p with
  | x => rfl
  | r a ih =>
    simp only [pureLoop] at h
    simp only [size, loopChain]
    exact congrArg r (ih h)
  | s _ _ => simp [pureLoop] at h

private theorem pureLoop_of_matchesRoot_loopChain {p : Tree} {n : Nat}
    (h : matchesRoot p (loopChain n) = true) : pureLoop p = true := by
  induction p generalizing n with
  | x => rfl
  | r p ih =>
    cases n with
    | zero => simp [loopChain, matchesRoot] at h
    | succ m => exact ih h
  | s p q =>
    cases n <;> simp [loopChain, matchesRoot] at h

private theorem pureLoop_of_matchesSubtree_loopChain {p : Tree} {n : Nat}
    (h : matchesSubtree p (loopChain n) = true) : pureLoop p = true := by
  induction n with
  | zero => exact pureLoop_of_matchesRoot_loopChain (n := 0) h
  | succ m ih =>
    simp only [loopChain, matchesSubtree, Bool.or_eq_true] at h
    rcases h with hr | hs
    · exact pureLoop_of_matchesRoot_loopChain (n := m + 1) hr
    · exact ih hs

private theorem not_matchesSubtree_loopChain {p : Tree} (hp : pureLoop p = false) (n : Nat) :
    matchesSubtree p (loopChain n) = false := by
  cases hm : matchesSubtree p (loopChain n) with
  | false => rfl
  | true =>
    have := pureLoop_of_matchesSubtree_loopChain hm
    rw [hp] at this
    cases this

private theorem eight_not_pureLoop :
    ∀ q ∈ Garden.Eight.eight, pureLoop q = false := by
  decide

private theorem proof_empty_loopChain :
    ∀ n, Proof [] (loopChain n) (n + 1)
  | 0 => .atom
  | n + 1 =>
    .call (p := r x) (by simp [library]) (by simp)
      (.loop (.hole (proof_empty_loopChain n)))

private theorem lower_empty_loopChain :
    ∀ n k, Proof [] (loopChain n) k → n + 1 ≤ k
  | 0, k, pr => by
    cases pr with
    | atom => omega
    | call m _ fl =>
      simp only [library, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl <;> cases fl
  | n + 1, k, pr => by
    cases pr with
    | call m _ fl =>
      simp only [library, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · cases fl with
        | loop fl =>
          cases fl with
          | hole pr' =>
            have := lower_empty_loopChain n _ pr'
            omega
      · cases fl

/-- 空库（仅含基本规则 `r x` 与 `s x x`）在全循环链 `loopChain n` 上代价恰为 `n + 1`。 -/
theorem cost_empty_loopChain (n : Nat) :
    cost [] (loopChain n) = n + 1 :=
  Nat.le_antisymm
    ((least [] (loopChain n)).2 _ (proof_empty_loopChain n))
    (lower_empty_loopChain n _ (least [] (loopChain n)).1)

private theorem proof_rrx_loopChain :
    ∀ n, Proof [r (r x)] (loopChain n) (1 + (n + 1) / 2)
  | 0 => .atom
  | 1 => .call (p := r x) (by simp [library]) (by simp) (.loop (.hole .atom))
  | n + 2 =>
    have eq : 1 + (n + 1) / 2 + 1 = 1 + (n + 2 + 1) / 2 := by omega
    eq ▸ .call (p := r (r x)) (by simp [library]) (by simp)
      (.loop (.loop (.hole (proof_rrx_loopChain n))))

private theorem lower_rrx_loopChain :
    ∀ n k, Proof [r (r x)] (loopChain n) k → 1 + (n + 1) / 2 ≤ k
  | 0, k, pr => by
    cases pr with
    | atom => omega
    | call m _ fl =>
      simp only [library, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> cases fl
  | 1, k, pr => by
    cases pr with
    | call m _ fl =>
      simp only [library, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      · cases fl with
        | loop fl =>
          cases fl with
          | hole pr0 =>
            have := lower_rrx_loopChain 0 _ pr0
            omega
      · cases fl
      · cases fl with
        | loop fl => cases fl
  | n + 2, k, pr => by
    cases pr with
    | call m _ fl =>
      simp only [library, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      · cases fl with
        | loop fl =>
          cases fl with
          | hole pr1 =>
            have := lower_rrx_loopChain (n + 1) _ pr1
            omega
      · cases fl
      · cases fl with
        | loop fl =>
          cases fl with
          | loop fl =>
            cases fl with
            | hole pr2 =>
              have := lower_rrx_loopChain n _ pr2
              omega

/-- 单增 `r (r x)` 在全循环链 `loopChain n` 上代价恰为 `1 + ceil(n / 2) = 1 + (n + 1) / 2`。 -/
theorem cost_rrx_loopChain (n : Nat) :
    cost [r (r x)] (loopChain n) = 1 + (n + 1) / 2 :=
  Nat.le_antisymm
    ((least [r (r x)] (loopChain n)).2 _ (proof_rrx_loopChain n))
    (lower_rrx_loopChain n _ (least [r (r x)] (loopChain n)).1)

private theorem proof_rrrx_loopChain :
    ∀ n, Proof [r (r (r x))] (loopChain n) (1 + n / 3 + n % 3)
  | 0 => .atom
  | 1 => .call (p := r x) (by simp [library]) (by simp) (.loop (.hole .atom))
  | 2 =>
    .call (p := r x) (by simp [library]) (by simp)
      (.loop (.hole (.call (p := r x) (by simp [library]) (by simp) (.loop (.hole .atom)))))
  | n + 3 =>
    have eq : 1 + n / 3 + n % 3 + 1 = 1 + (n + 3) / 3 + (n + 3) % 3 := by omega
    eq ▸ .call (p := r (r (r x))) (by simp [library]) (by simp)
      (.loop (.loop (.loop (.hole (proof_rrrx_loopChain n)))))

private theorem lower_rrrx_loopChain :
    ∀ n k, Proof [r (r (r x))] (loopChain n) k → 1 + n / 3 + n % 3 ≤ k
  | 0, k, pr => by
    cases pr with
    | atom => omega
    | call m _ fl =>
      simp only [library, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl <;> cases fl
  | 1, k, pr => by
    cases pr with
    | call m _ fl =>
      simp only [library, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      · cases fl with
        | loop fl =>
          cases fl with
          | hole pr0 =>
            have := lower_rrrx_loopChain 0 _ pr0
            omega
      · cases fl
      · cases fl with
        | loop fl => cases fl
  | 2, k, pr => by
    cases pr with
    | call m _ fl =>
      simp only [library, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      · cases fl with
        | loop fl =>
          cases fl with
          | hole pr1 =>
            have := lower_rrrx_loopChain 1 _ pr1
            omega
      · cases fl
      · cases fl with
        | loop fl =>
          cases fl with
          | loop fl => cases fl
  | n + 3, k, pr => by
    cases pr with
    | call m _ fl =>
      simp only [library, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl | rfl
      · cases fl with
        | loop fl =>
          cases fl with
          | hole pr2 =>
            have := lower_rrrx_loopChain (n + 2) _ pr2
            omega
      · cases fl
      · cases fl with
        | loop fl =>
          cases fl with
          | loop fl =>
            cases fl with
            | loop fl =>
              cases fl with
              | hole pr3 =>
                have := lower_rrrx_loopChain n _ pr3
                omega

/-- 单增 `r (r (r x))` 在全循环链 `loopChain n` 上代价恰为 `1 + n / 3 + n % 3`
    （不含 `r (r x)` 时余 2 需用两次 `r x` 补齐，因此 `n = 8` 时与 `r (r x)` 恰平局为 5，从 `n ≥ 9` 起严格更优）。 -/
theorem cost_rrrx_loopChain (n : Nat) :
    cost [r (r (r x))] (loopChain n) = 1 + n / 3 + n % 3 :=
  Nat.le_antisymm
    ((least [r (r (r x))] (loopChain n)).2 _ (proof_rrrx_loopChain n))
    (lower_rrrx_loopChain n _ (least [r (r (r x))] (loopChain n)).1)

/-- `Garden.Eight.eight` 中每条规则都含 `s`，在全循环链上均不匹配，故扩库代价退化为单规则库 `[p]`。 -/
theorem cost_cons_eight_loopChain (p : Tree) (n : Nat) :
    cost (p :: Garden.Eight.eight) (loopChain n) = cost [p] (loopChain n) := by
  apply Nat.le_antisymm
  · exact cost_le_of_transfer (fun q mq _ => by
      simp only [List.mem_singleton] at mq
      subst q
      exact .head _)
  · apply cost_le_of_transfer
    intro q mq hm
    rcases List.mem_cons.mp mq with rfl | me
    · exact .head _
    · have hp : pureLoop q = true := pureLoop_of_matchesSubtree_loopChain hm
      rw [eight_not_pureLoop q me] at hp
      cases hp

theorem cost_append_eight_loopChain (p : Tree) (n : Nat) :
    cost (Garden.Eight.eight ++ [p]) (loopChain n) = cost [p] (loopChain n) := by
  apply Nat.le_antisymm
  · exact cost_le_of_transfer (fun q mq _ => by
      simp only [List.mem_singleton] at mq
      subst q
      exact List.mem_append.mpr (.inr (.head _)))
  · apply cost_le_of_transfer
    intro q mq hm
    rcases List.mem_append.mp mq with me | mp
    · have hp : pureLoop q = true := pureLoop_of_matchesSubtree_loopChain hm
      rw [eight_not_pureLoop q me] at hp
      cases hp
    · exact mp

private theorem cost_nonLoop_loopChain {p : Tree} (hp : pureLoop p = false) (n : Nat) :
    cost [p] (loopChain n) = n + 1 := by
  rw [← cost_empty_loopChain n]
  apply Nat.le_antisymm
  · exact cost_le_of_transfer (fun _ m _ => by cases m)
  · apply cost_le_of_transfer
    intro q mq hm
    simp only [List.mem_singleton] at mq
    subst q
    rw [not_matchesSubtree_loopChain hp n] at hm
    cases hm

/-- `r (r (r x))` 确实是来自 `catalog 3` 且不在 `Garden.Eight.eight` 中的候选新规则。 -/
theorem rrrx_candidate :
    r (r (r x)) ∈ catalog 3 ∧ r (r (r x)) ∉ Garden.Eight.eight := by
  decide

/-- 全循环链定理：对任意 `p ∈ catalog 3` 且 `p ≠ r (r (r x))`（特别地包含所有不在 `eight` 中的其他候选），
    只要 `n ≥ 9`，加入 `r (r (r x))` 在 `loopChain n` 上的代价严格低于加入 `p`。 -/
theorem loopChain_rrrx_strict {p : Tree} (hp : p ∈ catalog 3)
    (hne : p ≠ r (r (r x))) {n : Nat} (hn : 9 ≤ n) :
    cost (r (r (r x)) :: Garden.Eight.eight) (loopChain n) <
      cost (p :: Garden.Eight.eight) (loopChain n) := by
  rw [cost_cons_eight_loopChain, cost_cons_eight_loopChain, cost_rrrx_loopChain]
  cases hpl : pureLoop p with
  | false =>
    rw [cost_nonLoop_loopChain hpl]
    omega
  | true =>
    obtain ⟨hlo, hhi⟩ := (catalog_iff 3 p).mp hp
    have heq : p = loopChain (size p) := pureLoop_eq_loopChain hpl
    have hsz : size p = 2 ∨ size p = 3 := by omega
    rcases hsz with h2 | h3
    · rw [h2] at heq
      subst heq
      rw [show loopChain 2 = r (r x) from rfl, cost_rrx_loopChain]
      omega
    · rw [h3] at heq
      exact (hne heq).elim

/-- 等价的尾部追加形式 `Garden.Eight.eight ++ [p]`。 -/
theorem loopChain_rrrx_strict_append {p : Tree} (hp : p ∈ catalog 3)
    (hne : p ≠ r (r (r x))) {n : Nat} (hn : 9 ≤ n) :
    cost (Garden.Eight.eight ++ [r (r (r x))]) (loopChain n) <
      cost (Garden.Eight.eight ++ [p]) (loopChain n) := by
  rw [cost_append_eight_loopChain, cost_append_eight_loopChain,
      ← cost_cons_eight_loopChain, ← cost_cons_eight_loopChain]
  exact loopChain_rrrx_strict hp hne hn

#print axioms loopChain_size
#print axioms cost_cons_eight_loopChain
#print axioms cost_append_eight_loopChain
#print axioms cost_empty_loopChain
#print axioms cost_rrx_loopChain
#print axioms cost_rrrx_loopChain
#print axioms rrrx_candidate
#print axioms loopChain_rrrx_strict
#print axioms loopChain_rrrx_strict_append
end Garden.Capacity
