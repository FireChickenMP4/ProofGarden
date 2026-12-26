import Capacity.Suite

/- 容量四最小逐题测试集的下界与等号完全刻画。
   利用 29 个两两不交的失败集建立 hitting-set 下界 29，再由 2 个附加反例库
   将长度 29 的全部有效测试集唯一收束到 Capacity/Suite.lean 中的九套 29 题方案。
   所有有限核验均通过子模式复用、单步自匹配与显式推导证书 runCert 在内核完成。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

/-! ### 一、抽象 Hitting-Set 下界与等号刻画 -/

/-- 测试集 `ts` 命中失败集 `F`：至少包含 `F` 中的一个元素。 -/
def Hits {α : Type} (ts F : List α) : Prop :=
  ∃ t ∈ ts, t ∈ F

/-- 两个列表作为集合两两不交。 -/
def DisjointSets {α : Type} (A B : List α) : Prop :=
  ∀ z ∈ A, z ∉ B

/-- 列表 `pick` 依次从失败集族 `Fs` 的每一块中各取一个代表元。 -/
inductive Picks {α : Type} : List α → List (List α) → Prop where
  | nil : Picks [] []
  | cons : z ∈ F → Picks zs Fs → Picks (z :: zs) (F :: Fs)

/-- 若测试集命中一族两两不交的集合，则其长度至少为该族的集合个数。 -/
theorem hitting_set_lower {α : Type} [DecidableEq α] {ts : List α} :
    ∀ {Fs : List (List α)},
      Fs.Pairwise DisjointSets →
      (∀ F ∈ Fs, Hits ts F) →
      Fs.length ≤ ts.length
  | [], _, _ => Nat.zero_le _
  | F :: rest, hdisj, hhits => by
    obtain ⟨z, hzts, hzF⟩ := hhits F (.head _)
    obtain ⟨hFrest, hrest⟩ := List.pairwise_cons.mp hdisj
    have hbound : rest.length ≤ (ts.erase z).length := by
      apply hitting_set_lower hrest
      intro G mG
      obtain ⟨y, hyts, hyG⟩ := hhits G (.tail _ mG)
      have hne : y ≠ z := fun e => hFrest G mG z hzF (e ▸ hyG)
      exact ⟨y, (List.mem_erase_of_ne hne).mpr hyts, hyG⟩
    rw [List.length_erase_of_mem hzts] at hbound
    have hpos : 0 < ts.length := by cases ts <;> simp_all
    simp only [List.length_cons]
    omega

/-- 等号刻画：当测试集长度不超过两两不交失败集的个数时，
    测试集必为每块各取一元的列表的排列。 -/
theorem hitting_set_exact {α : Type} [DecidableEq α] {ts : List α} :
    ∀ {Fs : List (List α)},
      Fs.Pairwise DisjointSets →
      (∀ F ∈ Fs, Hits ts F) →
      ts.length ≤ Fs.length →
      ∃ pick : List α, ts.Perm pick ∧ Picks pick Fs
  | [], _, _, hle => by
    have hnil : ts = [] := List.eq_nil_of_length_eq_zero (by simpa using hle)
    exact ⟨[], hnil ▸ .nil, .nil⟩
  | F :: rest, hdisj, hhits, hle => by
    obtain ⟨z, hzts, hzF⟩ := hhits F (.head _)
    obtain ⟨hFrest, hrest⟩ := List.pairwise_cons.mp hdisj
    have hpermErase : ts.Perm (z :: ts.erase z) := List.perm_cons_erase hzts
    have hlenErase : (ts.erase z).length ≤ rest.length := by
      have h1 := hpermErase.length_eq
      simp only [List.length_cons] at h1 hle
      omega
    have hrestHits : ∀ G ∈ rest, Hits (ts.erase z) G := by
      intro G mG
      obtain ⟨y, hyts, hyG⟩ := hhits G (.tail _ mG)
      have hne : y ≠ z := fun e => hFrest G mG z hzF (e ▸ hyG)
      exact ⟨y, (List.mem_erase_of_ne hne).mpr hyts, hyG⟩
    obtain ⟨pick', hperm', hfor'⟩ := hitting_set_exact hrest hrestHits hlenErase
    exact ⟨z :: pick', hpermErase.trans (.cons z hperm'), .cons hzF hfor'⟩

private theorem picks_singleton_append {α : Type} :
    ∀ {pick xs : List α} {tail : List (List α)},
      Picks pick (xs.map (fun t => [t]) ++ tail) →
      ∃ rest, pick = xs ++ rest ∧ Picks rest tail
  | pick, [], _, h => ⟨pick, rfl, h⟩
  | _, a :: as, tail, h => by
    simp only [List.map_cons, List.cons_append] at h
    cases h with
    | cons h1 h2 =>
      have ea := List.mem_singleton.mp h1
      subst ea
      obtain ⟨rest, rfl, htail⟩ := picks_singleton_append h2
      exact ⟨rest, rfl, htail⟩

/-! ### 二、容量四有效测试集的定义与等价表述 -/

/-- 候选库 `ps` 通过测试集 `ts`：每道题的最少调用代价不超过 `worst 4 (size t)`。 -/
def Passes4 (ts ps : List Tree) : Prop :=
  ∀ t ∈ ts, cost ps t ≤ worst 4 (size t)

/-- 容量四的有效测试集：取自 `shapes 4`，且对任意长度不超过 24 的候选库，
    通过全部测试即可推出 `UpTo 4 ps`（进而等价于七套最优库之一及全规模最优）。 -/
def ValidSuite4 (ts : List Tree) : Prop :=
  (∀ t ∈ ts, t ∈ shapes 4) ∧
  ∀ ps, ps.length ≤ 24 → Passes4 ts ps → UpTo 4 ps

theorem validSuite4_iff_size (ts : List Tree) :
    ValidSuite4 ts ↔
    (∀ t ∈ ts, size t ≤ 4) ∧
    ∀ ps, ps.length ≤ 24 → (∀ t ∈ ts, cost ps t ≤ worst 4 (size t)) → UpTo 4 ps := by
  simp only [ValidSuite4, Passes4, shape_iff]

theorem validSuite4_iff_classification (ts : List Tree) :
    ValidSuite4 ts ↔
    (∀ t ∈ ts, t ∈ shapes 4) ∧
    ∀ ps, (Passes4 ts ps ∧ ps.length ≤ 24) ↔ ∃ lib ∈ sevenOptima4, ps.Perm lib := by
  constructor
  · rintro ⟨hsub, hvalid⟩
    refine ⟨hsub, fun ps => ⟨fun ⟨hp, hlen⟩ => (four_classification ps).mp ⟨hvalid ps hlen hp, hlen⟩, ?_⟩⟩
    intro hopt
    obtain ⟨hu, hlen⟩ := (four_classification ps).mpr hopt
    exact ⟨fun t mt => hu t ((shape_iff 4 t).mp (hsub t mt)), hlen⟩
  · rintro ⟨hsub, hcls⟩
    refine ⟨hsub, fun ps hlen hp => ((four_classification ps).mpr ((hcls ps).mp ⟨hp, hlen⟩)).1⟩

theorem validSuite4_iff_minimal (ts : List Tree) :
    ValidSuite4 ts ↔
    (∀ t ∈ ts, t ∈ shapes 4) ∧
    ∀ ps, (Passes4 ts ps ∧ ps.length ≤ 24) ↔
      (Limited 4 ps ∧ (∀ n, Garden.Eight.Worst ps n (worst 4 n)) ∧ ps.length ≤ 24) := by
  rw [validSuite4_iff_classification]
  constructor <;> rintro ⟨hsub, h⟩ <;> refine ⟨hsub, fun ps => ?_⟩
  · rw [h ps, ← four_minimal_classification ps]
  · rw [h ps, four_minimal_classification ps]

theorem nineSuites4_valid : ∀ ts ∈ nineSuites4, ValidSuite4 ts := by
  intro ts mts
  refine ⟨fun t mt => (shape_iff 4 t).mpr ((nineSuites4_spec.2 ts mts).2.2 t mt), ?_⟩
  intro ps hlen hp
  exact (nineSuites4_upTo ts mts ps hlen).mp hp

theorem validSuite4_of_perm {ts ss : List Tree} (hp : ts.Perm ss) (h : ValidSuite4 ss) :
    ValidSuite4 ts := by
  refine ⟨fun t mt => h.1 t (hp.mem_iff.mp mt), fun ps hlen hpass => ?_⟩
  exact h.2 ps hlen (fun t mt => hpass t (hp.mem_iff.mpr mt))

/-- 单个反例库强制命中引理：若 `wit` 长度 ≤ 24、不在七套最优库中、
    且通过 `shapes 4 \ F` 上的全部测试，则任何有效测试集必须命中 `F`。 -/
theorem witness_forces_hit {ts wit F : List Tree}
    (valid : ValidSuite4 ts)
    (hlen : wit.length ≤ 24)
    (notOpt : ∀ opt ∈ sevenOptima4, ¬ wit.Perm opt)
    (passOutside : ∀ t ∈ shapes 4, t ∉ F → cost wit t ≤ worst 4 (size t)) :
    Hits ts F := by
  cases Classical.em (Hits ts F) with
  | inl h => exact h
  | inr h =>
    exfalso
    have hmiss : ∀ t ∈ ts, t ∉ F := fun t mt mf => h ⟨t, mt, mf⟩
    have hpass : Passes4 ts wit := fun t mt =>
      passOutside t (valid.1 t mt) (hmiss t mt)
    have hu : UpTo 4 wit := valid.2 wit hlen hpass
    obtain ⟨opt, hopt, hperm⟩ := (four_classification wit).mp ⟨hu, hlen⟩
    exact notOpt opt hopt hperm

/-! ### 三、低开销内核上界验证机制（子模式复用、单步自匹配、显式推导证书） -/

/-- 判断模式 `p` 是否在根部匹配目标树 `t`。 -/
private def matchesRoot : Tree → Tree → Bool
  | x, _ => true
  | r p, r a => matchesRoot p a
  | s p q, s a b => matchesRoot p a && matchesRoot q b
  | _, _ => false

/-- 判断模式 `p` 是否匹配目标树 `t` 的某个子树。 -/
private def matchesSubtree (p : Tree) : Tree → Bool
  | x => matchesRoot p x
  | r a => matchesRoot p (r a) || matchesSubtree p a
  | s a b => matchesRoot p (s a b) || matchesSubtree p a || matchesSubtree p b

private theorem fill_matchesRoot {ps : List Tree} {p t : Tree} {k : Nat}
    (h : Fill ps p t k) : matchesRoot p t = true :=
  Fill.rec
    (motive_1 := fun _ _ _ => True)
    (motive_2 := fun p t _ _ => matchesRoot p t = true)
    trivial (fun _ _ _ _ => trivial)
    (fun _ _ => rfl)
    (fun _ ih => ih)
    (fun _ _ iha ihb => by simp [matchesRoot, iha, ihb])
    h

private theorem matchesRoot_imp_subtree {p t : Tree} (h : matchesRoot p t = true) :
    matchesSubtree p t = true := by
  cases t <;> simp [matchesSubtree, h]

private theorem matchesSubtree_r {p a : Tree} (h : matchesSubtree p a = true) :
    matchesSubtree p (r a) = true := by
  simp [matchesSubtree, h]

private theorem matchesSubtree_s_left {p a b : Tree} (h : matchesSubtree p a = true) :
    matchesSubtree p (s a b) = true := by
  simp [matchesSubtree, h]

private theorem matchesSubtree_s_right {p a b : Tree} (h : matchesSubtree p b = true) :
    matchesSubtree p (s a b) = true := by
  simp [matchesSubtree, h]

private theorem proof_transfer_aux {lib wit : List Tree} {a : Tree} {k : Nat}
    (pr : Proof lib a k) :
    ∀ big, (∀ p ∈ lib, matchesSubtree p big = true → p ∈ wit) →
      (∀ p, matchesSubtree p a = true → matchesSubtree p big = true) →
      Proof wit a k := by
  refine Proof.rec
    (motive_1 := fun a k _ =>
      ∀ big, (∀ p ∈ lib, matchesSubtree p big = true → p ∈ wit) →
        (∀ p, matchesSubtree p a = true → matchesSubtree p big = true) →
        Proof wit a k)
    (motive_2 := fun p a k _ =>
      ∀ big, (∀ q ∈ lib, matchesSubtree q big = true → q ∈ wit) →
        (∀ q, matchesSubtree q a = true → matchesSubtree q big = true) →
        Fill wit p a k)
    (fun _ _ _ => .atom) ?_ ?_ ?_ ?_ pr
  · intro p a i mem ne fill ih big hsub hmono
    have hm : matchesSubtree p big = true :=
      hmono p (matchesRoot_imp_subtree (fill_matchesRoot fill))
    have mem' : p ∈ library wit := by
      simp only [library, List.mem_cons] at mem ⊢
      rcases mem with rfl | rfl | m
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (hsub p m hm))
    exact .call mem' ne (ih big hsub hmono)
  · exact fun _ ih big hsub hmono => .hole (ih big hsub hmono)
  · exact fun _ ih big hsub hmono =>
      .loop (ih big hsub (fun q hq => hmono q (matchesSubtree_r hq)))
  · exact fun _ _ iha ihb big hsub hmono =>
      .seq (iha big hsub (fun q hq => hmono q (matchesSubtree_s_left hq)))
           (ihb big hsub (fun q hq => hmono q (matchesSubtree_s_right hq)))

/-- 若 `lib` 中所有能匹配 `t` 某子树的规则都在 `wit` 中，则 `wit` 在 `t` 上的代价不劣于 `lib`。 -/
private theorem cost_le_of_transfer {lib wit : List Tree} {t : Tree}
    (h : ∀ p ∈ lib, matchesSubtree p t = true → p ∈ wit) :
    cost wit t ≤ cost lib t :=
  (least wit t).2 _ (proof_transfer_aux (least lib t).1 t h (fun _ hm => hm))

/-- 用预先核验过的缺失规则集合 `ms` 复用最优库 `opt` 的上界，避免在遍历树时重复过滤。 -/
private theorem cost_le_of_opt_cover {opt wit ms : List Tree} {t : Tree}
    (hopt : opt ∈ sevenOptima4)
    (hcov : opt.all (fun p => wit.contains p || ms.contains p) = true)
    (hmiss : ms.all (fun p => !matchesSubtree p t) = true) :
    cost wit t ≤ worst 4 (size t) := by
  have htr : cost wit t ≤ cost opt t := by
    apply cost_le_of_transfer
    intro p mp hm
    have hc := List.all_eq_true.mp hcov p mp
    simp only [Bool.or_eq_true] at hc
    rcases hc with hw | hms
    · simpa using hw
    · have hbad := List.all_eq_true.mp hmiss p (by simpa using hms)
      simp [hm] at hbad
  exact Nat.le_trans htr ((sevenOptima4_worst opt hopt (size t)).1 t rfl)

private theorem matchesRoot_size :
    ∀ (p t : Tree), matchesRoot p t = true → size p ≤ size t ∧ (size p = size t → p = t)
  | x, t, _ => by
    refine ⟨Nat.zero_le _, fun h => ?_⟩
    exact (zero_tree (by simpa [size] using h.symm)).symm
  | r p, r a, h => by
    obtain ⟨hle, heq⟩ := matchesRoot_size p a h
    simp only [size]
    exact ⟨by omega, fun e => congrArg r (heq (by omega))⟩
  | s p q, s a b, h => by
    simp only [matchesRoot, Bool.and_eq_true] at h
    obtain ⟨hl, eql⟩ := matchesRoot_size p a h.1
    obtain ⟨hr, eqr⟩ := matchesRoot_size q b h.2
    simp only [size]
    exact ⟨by omega, fun e => by rw [eql (by omega), eqr (by omega)]⟩
  | r _, x, h | r _, s _ _, h | s _ _, x, h | s _ _, r _, h => by
    simp [matchesRoot] at h

private theorem matchesSubtree_size :
    ∀ (p t : Tree), matchesSubtree p t = true → size p ≤ size t ∧ (size p = size t → p = t)
  | p, x, h => matchesRoot_size p x h
  | p, r a, h => by
    simp only [matchesSubtree, Bool.or_eq_true] at h
    rcases h with hr | hs
    · exact matchesRoot_size p (r a) hr
    · obtain ⟨hle, _⟩ := matchesSubtree_size p a hs
      simp only [size]
      exact ⟨by omega, fun e => by omega⟩
  | p, s a b, h => by
    simp only [matchesSubtree, Bool.or_eq_true] at h
    rcases h with (hr | hl) | hr'
    · exact matchesRoot_size p (s a b) hr
    · obtain ⟨hle, _⟩ := matchesSubtree_size p a hl
      simp only [size]
      exact ⟨by omega, fun e => by omega⟩
    · obtain ⟨hle, _⟩ := matchesSubtree_size p b hr'
      simp only [size]
      exact ⟨by omega, fun e => by omega⟩

private theorem tips_le_size_succ : ∀ t : Tree, tips t ≤ size t + 1
  | x => Nat.le_refl 1
  | r a => by
    have := tips_le_size_succ a
    simp only [tips, size]
    omega
  | s a b => by
    have ha := tips_le_size_succ a
    have hb := tips_le_size_succ b
    simp only [tips, size]
    omega

private theorem fill_self (ps : List Tree) : ∀ t : Tree, Fill ps t t (tips t)
  | x => .hole .atom
  | r a => .loop (fill_self ps a)
  | s a b => .seq (fill_self ps a) (fill_self ps b)

/-- 目标树自身作为附加规则存在时，一步调用即满足容量四上界。 -/
private theorem cost_self_rule {wit : List Tree} {t : Tree}
    (ht : t ∈ shapes 4) (hne : t ≠ x) (hmem : t ∈ wit) :
    cost wit t ≤ worst 4 (size t) := by
  have hle4 : size t ≤ 4 := (shape_iff 4 t).mp ht
  have hpos : 1 ≤ size t := by
    cases t with
    | x => exact (hne rfl).elim
    | r a => simp [size]
    | s a b => simp [size]
  have hpr : Proof wit t (tips t + 1) :=
    .call (by simp [library, hmem]) hne (fill_self wit t)
  have hcost : cost wit t ≤ tips t + 1 := (least wit t).2 _ hpr
  have htips : tips t ≤ size t + 1 := tips_le_size_succ t
  have hw : worst 4 (size t) = size t + 2 := by
    rw [worst, one_block hpos hle4]
  omega

/-- 多棵子目标树的联合推导关系，用于验证先序规则序列证书。 -/
private inductive AllProof (ps : List Tree) : List Tree → Nat → Prop where
  | nil : AllProof ps [] 0
  | cons : Proof ps t i → AllProof ps ts j → AllProof ps (t :: ts) (i + j)

private theorem allProof_split_append {ps : List Tree} :
    ∀ {xs ys : List Tree} {k : Nat},
      AllProof ps (xs ++ ys) k →
      ∃ i j, AllProof ps xs i ∧ AllProof ps ys j ∧ i + j = k
  | [], ys, k, h => ⟨0, k, .nil, h, Nat.zero_add k⟩
  | _ :: xs, ys, _, .cons h1 h2 => by
    obtain ⟨i, j, hxs, hys, eq⟩ := allProof_split_append h2
    exact ⟨_ + i, j, .cons h1 hxs, hys, by omega⟩

private theorem fill_of_split {ps : List Tree} :
    ∀ {p t : Tree} {holes : List Tree} {k : Nat},
      split p t = some holes → AllProof ps holes k → Fill ps p t k
  | x, t, holes, k, hs, hall => by
    simp only [split, Option.some.injEq] at hs
    subst holes
    cases hall with
    | cons h1 h2 =>
      cases h2
      exact Fill.hole h1
  | r p, r a, holes, k, hs, hall =>
    .loop (fill_of_split hs hall)
  | s p q, s a b, holes, k, hs, hall => by
    cases hl : split p a with
    | none => simp [split, hl] at hs
    | some ls =>
      cases hr : split q b with
      | none => simp [split, hl, hr] at hs
      | some rs =>
        simp [split, hl, hr] at hs
        subst holes
        obtain ⟨i, j, hls, hrs, eq⟩ := allProof_split_append hall
        subst eq
        exact .seq (fill_of_split hl hls) (fill_of_split hr hrs)
  | r _, x, _, _, hs, _ | r _, s _ _, _, _, hs, _
  | s _ _, x, _, _, hs, _ | s _ _, r _, _, _, hs, _ => by
    simp [split] at hs

/-- 剥除待证明栈顶连续的叶子 `x`，每片叶子消耗 1 次原子调用。 -/
private def stripX : List Tree → Nat → List Tree × Nat
  | x :: ts, acc => stripX ts (acc + 1)
  | ts, acc => (ts, acc)

/-- 校验先序规则下标序列 `idxs` 是否在 `lib` 下构成栈 `ts` 的合法推导并返回总代价。 -/
private def runCert (lib : List Tree) : List Nat → List Tree → Nat → Option Nat
  | [], ts, acc =>
    let res := stripX ts acc
    if res.1.isEmpty then some res.2 else none
  | i :: idxs, ts, acc =>
    match stripX ts acc with
    | ([], _) => none
    | (t :: rest, acc') =>
      match lib[i]? with
      | none => none
      | some p =>
        if p == x then none
        else match split p t with
             | none => none
             | some holes => runCert lib idxs (holes ++ rest) (acc' + 1)

private theorem stripX_sound {ps : List Tree} :
    ∀ {ts ts' : List Tree} {acc acc' n : Nat},
      stripX ts acc = (ts', acc') →
      AllProof ps ts' n →
      ∃ m, AllProof ps ts m ∧ acc + m = acc' + n
  | [], _, _, _, n, hs, hall => by
    simp only [stripX, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    exact ⟨n, hall, rfl⟩
  | x :: ts, ts', acc, acc', n, hs, hall => by
    simp only [stripX] at hs
    obtain ⟨m, hm, heq⟩ := stripX_sound hs hall
    exact ⟨1 + m, .cons .atom hm, by omega⟩
  | r a :: ts, _, _, _, n, hs, hall => by
    simp only [stripX, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    exact ⟨n, hall, rfl⟩
  | s a b :: ts, _, _, _, n, hs, hall => by
    simp only [stripX, Prod.mk.injEq] at hs
    rcases hs with ⟨rfl, rfl⟩
    exact ⟨n, hall, rfl⟩

private theorem mem_of_getElem?_some {α : Type} :
    ∀ {xs : List α} {i : Nat} {a : α}, xs[i]? = some a → a ∈ xs
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact h ▸ .head _
  | _ :: _, _ + 1, _, h => by
    simp only [List.getElem?_cons_succ] at h
    exact .tail _ (mem_of_getElem?_some h)

private theorem runCert_sound {ps : List Tree} :
    ∀ {idxs : List Nat} {ts : List Tree} {acc k : Nat},
      runCert (library ps) idxs ts acc = some k →
      ∃ n, AllProof ps ts n ∧ acc + n = k
  | [], ts, acc, k, h => by
    unfold runCert at h
    cases hs : stripX ts acc with
    | mk ts' acc' =>
      simp only [hs] at h
      cases ts' with
      | nil =>
        simp only [List.isEmpty_nil, ite_true, Option.some.injEq] at h
        subst h
        obtain ⟨m, hm, heq⟩ := stripX_sound hs (AllProof.nil (ps := ps))
        exact ⟨m, hm, by omega⟩
      | cons _ _ =>
        simp at h
  | i :: idxs, ts, acc, k, h => by
    unfold runCert at h
    cases hs : stripX ts acc with
    | mk ts' acc' =>
      simp only [hs] at h
      cases ts' with
      | nil => simp at h
      | cons t rest =>
        simp only at h
        cases hg : (library ps)[i]? with
        | none => simp [hg] at h
        | some p =>
          simp only [hg] at h
          by_cases hpx : p = x
          · simp [hpx] at h
          · have hbx : (p == x) = false := by simp [hpx]
            simp only [hbx, Bool.false_eq_true, ite_false] at h
            cases hsp : split p t with
            | none => simp [hsp] at h
            | some holes =>
              simp only [hsp] at h
              obtain ⟨n, hn, heq⟩ := runCert_sound h
              obtain ⟨i1, i2, hholes, hrest, hsum⟩ := allProof_split_append hn
              have hfill : Fill ps p t i1 := fill_of_split hsp hholes
              have hpr : Proof ps t (i1 + 1) :=
                .call (mem_of_getElem?_some hg) hpx hfill
              have hall' : AllProof ps (t :: rest) ((i1 + 1) + i2) := .cons hpr hrest
              obtain ⟨m, hm, hmEq⟩ := stripX_sound hs hall'
              exact ⟨m, hm, by omega⟩

private theorem cost_le_of_cert {ps : List Tree} {idxs : List Nat} {t : Tree} {k : Nat}
    (h : runCert (library ps) idxs [t] 0 = some k) : cost ps t ≤ k := by
  obtain ⟨n, hn, heq⟩ := runCert_sound h
  cases hn with
  | cons hp hnil =>
    cases hnil
    have hcost := (least ps t).2 _ hp
    omega

/-! ### 四、31 个明确反例库与核内验证 -/

/-- 25 道必选题中的 19 道规模 3–4 纯串联题。 -/
def pure34 : List Tree := series 3 4

/-- 25 道必选题中的 6 道混合必选题。 -/
def mixed6 : List Tree :=
  [s (r v) x, s x (r w), s x (r v), s (r w) x, s (r (r u)) x, s x (r (r u))]

/-- 任何有效测试集都必选的 25 道题。 -/
def fixed25 : List Tree := pure34 ++ mixed6

/-- 4 个三元不交块及 2 个等号约束失败集（其中 v = s x u, w = s u x）。 -/
def blockA : List Tree := [r (r v), r v, v]
def blockB : List Tree := [r (r w), r w, w]
def blockC : List Tree := suiteLeft4
def blockD : List Tree := suiteRight4
def extraA : List Tree := [s x (s x (r (r x))), s x (s x (r x)), v]
def extraB : List Tree := [s (s (r (r x)) x) x, s (s (r x) x) x, w]

/-- 给出下界 29 的 29 个两两不交非空失败集。 -/
def blocks29 : List (List Tree) :=
  fixed25.map (fun t => [t]) ++ [blockA, blockB, blockC, blockD]

/-- 前 14 个规模 4 纯串联反例库的统一抽象证明，无需逐题证书数据。 -/
private theorem size4_witness_forces_hit {ts : List Tree} (valid : ValidSuite4 ts)
    {p : Tree} (hp : p ∈ series 4 4) : Hits ts [p] := by
  let opt0 : List Tree := series 2 4 ++ [r u, r v, r w]
  have hopt0Mem : opt0 ∈ sevenOptima4 :=
    List.mem_map.mpr ⟨[r u, r v, r w], by simp [mixedFour], rfl⟩
  obtain ⟨hlen0, hnodup0, _⟩ := sevenOptima4_spec.2 opt0 hopt0Mem
  obtain ⟨hbin, hlo4, hhi4⟩ := series_iff.mp hp
  have hsz4 : size p = 4 := by omega
  have hp24 : p ∈ series 2 4 := series_iff.mpr ⟨hbin, by omega, hhi4⟩
  have hpOpt0 : p ∈ opt0 := List.mem_append.mpr (.inl hp24)
  let wit : List Tree := opt0.erase p ++ [r (r x)]
  have hlenW : wit.length ≤ 24 := by
    have he := List.length_erase_of_mem hpOpt0
    simp only [wit, List.length_append, List.length_singleton]
    omega
  have hpNotW : p ∉ wit := by
    intro hm
    rcases List.mem_append.mp hm with he | hr
    · exact (List.Nodup.not_mem_erase hnodup0) he
    · have e := List.mem_singleton.mp hr
      rw [e] at hbin
      simp [binary] at hbin
  have hnotOpt : ∀ opt ∈ sevenOptima4, ¬ wit.Perm opt := by
    intro opt mopt hperm
    obtain ⟨m, _, rfl⟩ := List.mem_map.mp mopt
    have hpin : p ∈ series 2 4 ++ m := List.mem_append.mpr (.inl hp24)
    exact hpNotW (hperm.mem_iff.mpr hpin)
  apply witness_forces_hit valid hlenW hnotOpt
  intro t mt hnotF
  have hne : t ≠ p := fun e => hnotF (e ▸ .head _)
  have hszT : size t ≤ 4 := (shape_iff 4 t).mp mt
  have htr : cost wit t ≤ cost opt0 t := by
    apply cost_le_of_transfer
    intro q mq hm
    have hqp : q ≠ p := by
      intro e
      subst e
      obtain ⟨hle, heq⟩ := matchesSubtree_size q t hm
      exact hne (heq (by omega)).symm
    exact List.mem_append.mpr (.inl ((List.mem_erase_of_ne hqp).mpr mq))
  exact Nat.le_trans htr ((sevenOptima4_worst opt0 hopt0Mem (size t)).1 t rfl)

/-- 显式展开的 `series 2 4` 字面表，避免内核在逐题检查中反复展开 `pureShapes 4`。 -/
private def s24Lit : List Tree := [
  v, s x v, s x (s x v), s x (s x w),
  s x w, s x (s u u), s x (s v x), s x (s w x),
  w, s u u, s u v, s u w,
  s v x, s v u, s (s x v) x, s (s x w) x,
  s w x, s w u, s (s u u) x, s (s v x) x,
  s (s w x) x
]

private theorem s24Lit_eq : s24Lit = series 2 4 := by decide

private def optimaLit : List (List Tree) := mixedFour.map (s24Lit ++ ·)

private theorem optimaLit_eq : optimaLit = sevenOptima4 := by
  simp [optimaLit, sevenOptima4, s24Lit_eq]

/-- 后 17 个反例库的核内验证规格（14–18 强制 5 道规模 3 纯串联，19–24 强制 6 道混合必选，
    25–28 强制 4 个三元块，29–30 约束等号情形）。 -/
private structure WitnessSpec where
  base : Nat
  rem : List Tree
  add : List Tree
  fail : List Tree
  optMisses : List (Nat × List Tree)
  certs : List (Tree × List Nat)

private def WitnessSpec.wit (sp : WitnessSpec) : List Tree :=
  (optimaLit.getD sp.base []).filter (fun p => !sp.rem.contains p) ++ sp.add

/-- 按精确节点数 0–4 构造全部 121 棵树，避免 `shapes 4` 反复生成并过滤超规模候选树。 -/
private def pairsS (as bs : List Tree) : List Tree :=
  as.bind fun a => bs.map (s a)

private def sz0 : List Tree := [x]
private def sz1 : List Tree := sz0.map r ++ pairsS sz0 sz0
private def sz2 : List Tree := sz1.map r ++ pairsS sz0 sz1 ++ pairsS sz1 sz0
private def sz3 : List Tree := sz2.map r ++ pairsS sz0 sz2 ++ pairsS sz1 sz1 ++ pairsS sz2 sz0
private def sz4 : List Tree :=
  sz3.map r ++ pairsS sz0 sz3 ++ pairsS sz1 sz2 ++ pairsS sz2 sz1 ++ pairsS sz3 sz0

private def all4Fast : List Tree := sz0 ++ sz1 ++ sz2 ++ sz3 ++ sz4

private theorem mem_pairsS {a b : Tree} {as bs : List Tree} (ha : a ∈ as) (hb : b ∈ bs) :
    s a b ∈ pairsS as bs :=
  List.mem_bind.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

private theorem mem_sz0 {t : Tree} (h : size t = 0) : t ∈ sz0 := by
  rw [zero_tree h]
  exact .head _

private theorem mem_sz1 {t : Tree} (h : size t = 1) : t ∈ sz1 := by
  cases t with
  | x => simp [size] at h
  | r a =>
    simp only [size] at h
    exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a, mem_sz0 (by omega), rfl⟩))
  | s a b =>
    simp only [size] at h
    exact List.mem_append.mpr (.inr (mem_pairsS (mem_sz0 (by omega)) (mem_sz0 (by omega))))

private theorem mem_sz2 {t : Tree} (h : size t = 2) : t ∈ sz2 := by
  cases t with
  | x => simp [size] at h
  | r a =>
    simp only [size] at h
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (List.mem_map.mpr ⟨a, mem_sz1 (by omega), rfl⟩))))
  | s a b =>
    simp only [size] at h
    by_cases ha : size a = 0
    · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
        (mem_pairsS (mem_sz0 ha) (mem_sz1 (by omega))))))
    · exact List.mem_append.mpr (.inr
        (mem_pairsS (mem_sz1 (by omega)) (mem_sz0 (by omega))))

private theorem mem_sz3 {t : Tree} (h : size t = 3) : t ∈ sz3 := by
  cases t with
  | x => simp [size] at h
  | r a =>
    simp only [size] at h
    simp only [sz3, List.mem_append]
    exact .inl (.inl (.inl (List.mem_map.mpr ⟨a, mem_sz2 (by omega), rfl⟩)))
  | s a b =>
    simp only [size] at h
    simp only [sz3, List.mem_append]
    by_cases ha0 : size a = 0
    · exact .inl (.inl (.inr (mem_pairsS (mem_sz0 ha0) (mem_sz2 (by omega)))))
    · by_cases ha1 : size a = 1
      · exact .inl (.inr (mem_pairsS (mem_sz1 ha1) (mem_sz1 (by omega))))
      · exact .inr (mem_pairsS (mem_sz2 (by omega)) (mem_sz0 (by omega)))

private theorem mem_sz4 {t : Tree} (h : size t = 4) : t ∈ sz4 := by
  cases t with
  | x => simp [size] at h
  | r a =>
    simp only [size] at h
    simp only [sz4, List.mem_append]
    exact .inl (.inl (.inl (.inl (List.mem_map.mpr ⟨a, mem_sz3 (by omega), rfl⟩))))
  | s a b =>
    simp only [size] at h
    simp only [sz4, List.mem_append]
    by_cases ha0 : size a = 0
    · exact .inl (.inl (.inl (.inr (mem_pairsS (mem_sz0 ha0) (mem_sz3 (by omega))))))
    · by_cases ha1 : size a = 1
      · exact .inl (.inl (.inr (mem_pairsS (mem_sz1 ha1) (mem_sz2 (by omega)))))
      · by_cases ha2 : size a = 2
        · exact .inl (.inr (mem_pairsS (mem_sz2 ha2) (mem_sz1 (by omega))))
        · exact .inr (mem_pairsS (mem_sz3 (by omega)) (mem_sz0 (by omega)))

private theorem mem_all4Fast {t : Tree} (h : t ∈ shapes 4) : t ∈ all4Fast := by
  have hle : size t ≤ 4 := (shape_iff 4 t).mp h
  simp only [all4Fast, List.mem_append]
  by_cases h0 : size t = 0
  · exact .inl (.inl (.inl (.inl (mem_sz0 h0))))
  · by_cases h1 : size t = 1
    · exact .inl (.inl (.inl (.inr (mem_sz1 h1))))
    · by_cases h2 : size t = 2
      · exact .inl (.inl (.inr (mem_sz2 h2)))
      · by_cases h3 : size t = 3
        · exact .inl (.inr (mem_sz3 h3))
        · exact .inr (mem_sz4 (by omega))

private def worst4Small (n : Nat) : Nat :=
  if n == 0 then 1 else n + 2

private theorem worst4Small_eq {n : Nat} (h : n ≤ 4) : worst4Small n = worst 4 n := by
  match n with
  | 0 | 1 | 2 | 3 | 4 => decide

/-- 先以 1–2 条缺失规则的子模式检查快速过滤绝大多数树，仅对少数未覆盖树回退到自匹配或 `runCert`。 -/
private def treeOk (wit F : List Tree) (optMisses : List (Nat × List Tree))
    (certs : List (Tree × List Nat)) (t : Tree) : Bool :=
  F.contains t ||
  optMisses.any (fun entry => entry.2.all (fun p => !matchesSubtree p t)) ||
  (t != x && wit.contains t) ||
  match certs.find? (fun e => e.1 == t) with
  | none => false
  | some (_, idxs) =>
    match runCert (library wit) idxs [t] 0 with
    | some k => decide (k ≤ worst4Small (size t))
    | none => false

private def specOk (all4 : List Tree) (sp : WitnessSpec) : Bool :=
  let wit := sp.wit
  (wit.length == 24) &&
  optimaLit.all (fun opt => opt.any (fun p => !wit.contains p)) &&
  sp.optMisses.all (fun entry =>
    decide (entry.1 < optimaLit.length) &&
    (optimaLit.getD entry.1 []).all (fun p => wit.contains p || entry.2.contains p)) &&
  all4.all (treeOk wit sp.fail sp.optMisses sp.certs)

private theorem getD_mem_of_lt {α : Type} {xs : List α} {j : Nat} {d : α}
    (hj : j < xs.length) : xs.getD j d ∈ xs := by
  have hget : xs[j]? = some xs[j] := List.getElem?_eq_getElem hj
  have eq : xs.getD j d = xs[j] := by simp [List.getD, hget]
  rw [eq]
  exact mem_of_getElem?_some hget

private theorem specOk_forces_hit {ts : List Tree} (valid : ValidSuite4 ts)
    (sp : WitnessSpec) (hok : specOk all4Fast sp = true) : Hits ts sp.fail := by
  unfold specOk at hok
  dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨hlen, hnotOptB⟩, hopts⟩, hall⟩ := hok
  apply witness_forces_hit valid (Nat.le_of_eq hlen)
  · intro opt mopt hperm
    rw [← optimaLit_eq] at mopt
    have hany := hnotOptB opt mopt
    rw [List.any_eq_true] at hany
    obtain ⟨p, mp, hnot⟩ := hany
    have hnotin : p ∉ sp.wit := by simpa using hnot
    exact hnotin (hperm.mem_iff.mpr mp)
  · intro t mt hnotF
    have htok := hall t (mem_all4Fast mt)
    unfold treeOk at htok
    have hFc : sp.fail.contains t = false := by
      cases h : sp.fail.contains t with
      | false => rfl
      | true => exact (hnotF (by simpa using h)).elim
    simp only [hFc, Bool.false_or, Bool.or_eq_true] at htok
    rcases htok with (hmiss | hself) | hcert
    · rw [List.any_eq_true] at hmiss
      obtain ⟨entry, mentry, hmsAll⟩ := hmiss
      obtain ⟨hlt, hcov⟩ := hopts entry mentry
      have hoptMem : optimaLit.getD entry.1 [] ∈ sevenOptima4 := by
        rw [← optimaLit_eq]
        exact getD_mem_of_lt hlt
      exact cost_le_of_opt_cover hoptMem (List.all_eq_true.mpr hcov) hmsAll
    · simp only [Bool.and_eq_true, bne_iff_ne] at hself
      exact cost_self_rule mt hself.1 (by simpa using hself.2)
    · cases hf : sp.certs.find? (fun e => e.1 == t) with
      | none => simp [hf] at hcert
      | some pair =>
        rcases pair with ⟨t', idxs⟩
        simp only [hf] at hcert
        have heq : t' = t := by
          have := List.find?_some hf
          simpa using this
        subst t'
        cases hr : runCert (library sp.wit) idxs [t] 0 with
        | none => simp [hr] at hcert
        | some k =>
          simp only [hr, decide_eq_true_eq] at hcert
          rw [worst4Small_eq ((shape_iff 4 t).mp mt)] at hcert
          exact Nat.le_trans (cost_le_of_cert hr) hcert

/-- 17 个非 size-4 反例库的完整规格表（共 223 条先序证书，全部交由内核检验）。 -/
private def specs17 : List WitnessSpec := [
  { base := 1, rem := [s w x], add := [s u (r x)], fail := [s w x],
    optMisses := [(1, [s w x])],
    certs := [(r (s w x), [22, 10]), (s w (r x), [24, 10]), (s (s u (r x)) x, [1, 25]),
      (s (s (s x (r x)) x) x, [10, 24]), (s (s (s (r x) x) x) x, [10, 23])] },
  { base := 1, rem := [s v x], add := [s (r x) u], fail := [s v x],
    optMisses := [(1, [s v x])],
    certs := [(r (s v x), [22, 2]), (s v (r x), [24, 2]), (s (s x (s x (r x))) x, [10, 24]),
      (s (s x (s (r x) x)) x, [10, 23]), (s (s (r x) u) x, [1, 25])] },
  { base := 1, rem := [s u u], add := [r v], fail := [s u u],
    optMisses := [(1, [s u u])],
    certs := [(r (s u u), [25, 1]), (s u (s x (r x)), [10, 24]), (s u (s (r x) x), [10, 23]),
      (s (s x (r x)) u, [2, 24]), (s (s (r x) x) u, [2, 23])] },
  { base := 1, rem := [s x w], add := [s x (s x (r x))], fail := [s x w],
    optMisses := [(1, [s x w])],
    certs := [(r (s x w), [22, 9]), (s x (s u (r x)), [25, 1]), (s x (s (s x (r x)) x), [2, 24]),
      (s x (s (s (r x) x) x), [2, 23]), (s (r x) w, [23, 9])] },
  { base := 1, rem := [s x v], add := [s x (s (r x) x)], fail := [s x v],
    optMisses := [(1, [s x v])],
    certs := [(r (s x v), [22, 2]), (s x (s x (s x (r x))), [2, 24]),
      (s x (s x (s (r x) x)), [1, 25]), (s x (s (r x) u), [25, 1]), (s (r x) v, [23, 2])] },
  { base := 0, rem := [r w], add := [s x (r x)], fail := [s (r w) x],
    optMisses := [(0, [r w]), (2, [s (r u) x])], certs := [] },
  { base := 0, rem := [r w], add := [s (r x) x], fail := [s x (r w)],
    optMisses := [(0, [r w]), (3, [s x (r u)])], certs := [] },
  { base := 0, rem := [r v], add := [s x (r x)], fail := [s (r v) x],
    optMisses := [(0, [r v]), (2, [s (r u) x])], certs := [] },
  { base := 0, rem := [r v], add := [s (r x) x], fail := [s x (r v)],
    optMisses := [(0, [r v]), (3, [s x (r u)])], certs := [] },
  { base := 2, rem := [r u], add := [s x (r u)], fail := [s (r (r u)) x],
    optMisses := [(6, [r (r u)])],
    certs := [(r (r (r u)), [0, 0, 0, 1]), (r (r u), [0, 0, 1]),
      (r (r (s x (r x))), [0, 0, 24]), (r (r v), [0, 0, 2]),
      (r (r (s (r x) x)), [0, 0, 1, 0]), (r (r w), [0, 0, 10]), (s x (r (r u)), [24, 0, 1])] },
  { base := 3, rem := [r u], add := [s (r u) x], fail := [s x (r (r u))],
    optMisses := [(6, [r (r u)])],
    certs := [(r (r (r u)), [0, 0, 0, 1]), (r (r u), [0, 0, 1]),
      (r (r (s x (r x))), [0, 0, 1, 0]), (r (r v), [0, 0, 2]),
      (r (r (s (r x) x)), [0, 0, 23]), (r (r w), [0, 0, 10]), (s (r (r u)) x, [23, 0, 1])] },
  { base := 1, rem := [v, r u], add := [s (r u) x, s x (r u)], fail := blockA,
    optMisses := [(6, [v, r (r u)])],
    certs := [(r (r (r u)), [0, 0, 0, 1]), (r (r u), [0, 0, 1]),
      (r (r (s x (r x))), [0, 0, 23]), (r (r (s (r x) x)), [0, 0, 22]),
      (r (r w), [0, 0, 9]), (r (s x (s x (r x))), [0, 1, 23]), (r (s x v), [0, 2]),
      (r (s x (s (r x) x)), [0, 1, 22]), (r (s x w), [0, 5]), (r (s (r x) u), [0, 22, 1]),
      (r (s u u), [0, 10]), (r (s v x), [0, 13]), (s x (r (r u)), [23, 0, 1]),
      (s x (r v), [25, 1]), (s x (s x (r x)), [1, 23]), (s x (s x (r (r x))), [1, 23, 0]),
      (s x (s x (r u)), [1, 25]), (s x (s x (s x (r x))), [2, 0]),
      (s x (s x (s (r x) x)), [2, 0]), (s x (s (r x) x), [1, 22]),
      (s x (s (r x) (r x)), [1, 22, 0]), (s x (s (r x) u), [2, 0]),
      (s x (s (r (r x)) x), [1, 22, 0]), (s x (s (r u) x), [1, 24]),
      (s x (s u (r x)), [5, 0]), (s x (s (s x (r x)) x), [5, 0]),
      (s x (s (s (r x) x) x), [5, 0]), (s (r x) u, [22, 1]),
      (s (r x) (s x (r x)), [22, 23]), (s (r x) v, [2, 0]),
      (s (r x) (s (r x) x), [22, 22]), (s (r x) w, [5, 0]),
      (s (r (r x)) u, [22, 0, 1]), (s (r (r u)) x, [22, 0, 1]),
      (s (r u) u, [24, 1]), (s (r v) x, [24, 1]), (s u (s x (r x)), [9, 23]),
      (s u (s (r x) x), [9, 22]), (s (s x (r x)) u, [10, 0]), (s v (r x), [13, 0]),
      (s (s x (s x (r x))) x, [9, 23]), (s (s x (s (r x) x)) x, [9, 22]),
      (s (s (r x) x) u, [10, 0]), (s (s (r x) u) x, [13, 0])] },
  { base := 1, rem := [w, r u], add := [s (r u) x, s x (r u)], fail := blockB,
    optMisses := [(6, [w, r (r u)])],
    certs := [(r (r (r u)), [0, 0, 0, 1]), (r (r u), [0, 0, 1]),
      (r (r (s x (r x))), [0, 0, 23]), (r (r v), [0, 0, 2]),
      (r (r (s (r x) x)), [0, 0, 22]), (r (s x w), [0, 6]), (r (s u (r x)), [0, 23, 1]),
      (r (s u u), [0, 10]), (r (s (s x (r x)) x), [0, 1, 23]), (r (s v x), [0, 13]),
      (r (s (s (r x) x) x), [0, 1, 22]), (r (s w x), [0, 17]),
      (s x (r (r u)), [23, 0, 1]), (s x (r w), [25, 1]), (s x (s u (r x)), [6, 0]),
      (s x (s (s x (r x)) x), [2, 23]), (s x (s (s (r x) x) x), [2, 22]),
      (s (r x) w, [6, 0]), (s (r (r u)) x, [22, 0, 1]), (s (r w) x, [24, 1]),
      (s u (r x), [23, 1]), (s u (r (r x)), [23, 1, 0]), (s u (r u), [25, 1]),
      (s u (s x (r x)), [10, 0]), (s u (s (r x) x), [10, 0]),
      (s (s x (r x)) x, [1, 23]), (s (s x (r x)) (r x), [23, 23]),
      (s (s x (r x)) u, [2, 23]), (s (s x (r (r x))) x, [1, 23, 0]),
      (s (s x (r u)) x, [1, 25]), (s v (r x), [13, 0]),
      (s (s x (s x (r x))) x, [13, 0]), (s (s x (s (r x) x)) x, [13, 0]),
      (s (s (r x) x) x, [1, 22]), (s (s (r x) x) (r x), [23, 22]),
      (s (s (r x) x) u, [2, 22]), (s (s (r x) (r x)) x, [1, 22, 0]),
      (s (s (r x) u) x, [13, 0]), (s (s (r (r x)) x) x, [1, 22, 0]),
      (s (s (r u) x) x, [1, 24]), (s w (r x), [17, 0]), (s (s u (r x)) x, [17, 0]),
      (s (s (s x (r x)) x) x, [17, 0]), (s (s (s (r x) x) x) x, [17, 0])] },
  { base := 1, rem := [r u], add := [s x (r u)], fail := blockC,
    optMisses := [(6, [r (r u), s (r u) x])],
    certs := [(r (r (r u)), [0, 0, 0, 1]), (r (r u), [0, 0, 1]),
      (r (r (s x (r x))), [0, 0, 24]), (r (r v), [0, 0, 2]),
      (r (r (s (r x) x)), [0, 0, 23]), (r (r w), [0, 0, 10]),
      (r (s (r u) x), [0, 23, 1]), (s x (r (r u)), [24, 0, 1]),
      (s (r (r u)) x, [23, 0, 1]), (s (r u) x, [23, 1]), (s (r u) (r x), [23, 1, 0]),
      (s (r (s x (r x))) x, [23, 24]), (s (r v) x, [23, 2]),
      (s (r (s (r x) x)) x, [23, 23]), (s (r w) x, [23, 10])] },
  { base := 2, rem := [r u], add := [r (r u)], fail := blockD,
    optMisses := [(6, [s x (r u)])],
    certs := [(r (s x (r u)), [0, 24, 1]), (s x (r u), [24, 1]),
      (s x (r (s x (r x))), [24, 24]), (s x (r v), [24, 2]),
      (s x (r (s (r x) x)), [24, 1, 0]), (s x (r w), [24, 10]),
      (s (r x) (r u), [24, 0, 1])] },
  { base := 3, rem := [v], add := [s (r u) x], fail := extraA,
    optMisses := [(3, [v])],
    certs := [(r (r v), [0, 22, 1]), (r v, [22, 1]), (r (s x (s x (r x))), [22, 1, 0]),
      (r (s x v), [0, 2]), (r (s x (s (r x) x)), [22, 23]), (r (s x w), [0, 5]),
      (r (s (r x) u), [0, 23, 1]), (r (s u u), [0, 10]), (r (s v x), [0, 13]),
      (s x (r v), [24, 1]), (s x (s x (r u)), [1, 24]),
      (s x (s x (s x (r x))), [2, 0]), (s x (s x (s (r x) x)), [2, 0]),
      (s x (s (r x) x), [1, 23]), (s x (s (r x) (r x)), [1, 23, 0]),
      (s x (s (r x) u), [2, 0]), (s x (s (r (r x)) x), [1, 23, 0]),
      (s x (s (r u) x), [1, 25]), (s x (s u (r x)), [5, 0]),
      (s x (s (s x (r x)) x), [5, 0]), (s x (s (s (r x) x) x), [5, 0]),
      (s (r x) u, [23, 1]), (s (r x) (s x (r x)), [23, 1, 0]), (s (r x) v, [2, 0]),
      (s (r x) (s (r x) x), [23, 23]), (s (r x) w, [5, 0]),
      (s (r (r x)) u, [23, 0, 1]), (s (r u) u, [25, 1]), (s (r v) x, [25, 1]),
      (s u (s x (r x)), [10, 0]), (s u (s (r x) x), [9, 23]),
      (s (s x (r x)) u, [10, 0]), (s v (r x), [13, 0]),
      (s (s x (s x (r x))) x, [13, 0]), (s (s x (s (r x) x)) x, [9, 23]),
      (s (s (r x) x) u, [10, 0]), (s (s (r x) u) x, [13, 0])] },
  { base := 2, rem := [w], add := [s x (r u)], fail := extraB,
    optMisses := [(2, [w])],
    certs := [(r (r w), [0, 22, 1]), (r (s x w), [0, 6]), (r w, [22, 1]),
      (r (s u (r x)), [0, 24, 1]), (r (s u u), [0, 10]),
      (r (s (s x (r x)) x), [22, 24]), (r (s v x), [0, 13]),
      (r (s (s (r x) x) x), [22, 1, 0]), (r (s w x), [0, 17]), (s x (r w), [25, 1]),
      (s x (s u (r x)), [6, 0]), (s x (s (s x (r x)) x), [2, 24]),
      (s x (s (s (r x) x) x), [6, 0]), (s (r x) w, [6, 0]), (s (r w) x, [23, 1]),
      (s u (r x), [24, 1]), (s u (r (r x)), [24, 1, 0]), (s u (r u), [25, 1]),
      (s u (s x (r x)), [10, 0]), (s u (s (r x) x), [10, 0]),
      (s (s x (r x)) x, [1, 24]), (s (s x (r x)) (r x), [24, 24]),
      (s (s x (r x)) u, [2, 24]), (s (s x (r (r x))) x, [1, 24, 0]),
      (s (s x (r u)) x, [1, 25]), (s v (r x), [13, 0]),
      (s (s x (s x (r x))) x, [13, 0]), (s (s x (s (r x) x)) x, [13, 0]),
      (s (s (r x) x) (r x), [24, 1, 0]), (s (s (r x) x) u, [10, 0]),
      (s (s (r x) (r x)) x, [1, 24, 0]), (s (s (r x) u) x, [13, 0]),
      (s (s (r u) x) x, [1, 23]), (s w (r x), [17, 0]), (s (s u (r x)) x, [17, 0]),
      (s (s (s x (r x)) x) x, [17, 0]), (s (s (s (r x) x) x) x, [17, 0])] }
]

/-- 导出下界证明使用的反例库和待命中的集合，供逐树独立复核。 -/
def suiteWitnesses4 : List (List Tree × List Tree) :=
  let opt0 := series 2 4 ++ [r u, r v, r w]
  (series 4 4).map (fun t => (opt0.erase t ++ [r (r x)], [t])) ++
    specs17.map (fun sp => (sp.wit, sp.fail))

private theorem specs17_ok :
    ∀ sp ∈ specs17, specOk all4Fast sp = true := by
  intro sp msp
  simp only [specs17, List.mem_cons, List.not_mem_nil, or_false] at msp
  rcases msp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private theorem specs17_forces_hit {ts : List Tree} (valid : ValidSuite4 ts)
    {sp : WitnessSpec} (msp : sp ∈ specs17) : Hits ts sp.fail :=
  specOk_forces_hit valid sp (specs17_ok sp msp)

/-! ### 五、29 块两两不交性、下界 29 与等号完全分类 -/

theorem blocks29_spec :
    blocks29.length = 29 ∧
    blocks29.Pairwise DisjointSets ∧
    ∀ F ∈ blocks29, F ≠ [] ∧ ∀ t ∈ F, t ∈ shapes 4 := by
  have hlen : blocks29.length = 29 := by decide
  have hdisjB : blocks29.Pairwise (fun A B => A.all (fun z => !B.contains z) = true) := by
    decide
  have hdisj : blocks29.Pairwise DisjointSets :=
    hdisjB.imp fun {A B} h z mz mB => by
      have hz := List.all_eq_true.mp h z mz
      have hnot : z ∉ B := by simpa using hz
      exact hnot mB
  have hmemB : blocks29.all (fun F => !F.isEmpty && F.all (fun t => decide (size t ≤ 4))) = true := by
    decide
  refine ⟨hlen, hdisj, fun F mF => ?_⟩
  have h := List.all_eq_true.mp hmemB F mF
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, fun t mt => (shape_iff 4 t).mpr (h.2 t mt)⟩
  cases F with
  | nil => simp at h
  | cons _ _ => simp

theorem validSuite4_hits_blocks29 {ts : List Tree} (valid : ValidSuite4 ts) :
    ∀ F ∈ blocks29, Hits ts F := by
  have hspecFails : ∀ F ∈ blocks29,
      (∃ p ∈ series 4 4, F = [p]) ∨ ∃ sp ∈ specs17, sp.fail = F := by
    have hcheck : blocks29.all (fun F =>
        (series 4 4).any (fun p => F == [p]) ||
        specs17.any (fun sp => sp.fail == F)) = true := by
      decide
    intro F mF
    have h := List.all_eq_true.mp hcheck F mF
    simp only [Bool.or_eq_true, List.any_eq_true, beq_iff_eq] at h
    exact h
  intro F mF
  rcases hspecFails F mF with ⟨p, mp, rfl⟩ | ⟨sp, msp, rfl⟩
  · exact size4_witness_forces_hit valid mp
  · exact specs17_forces_hit valid msp

theorem validSuite4_hits_extras {ts : List Tree} (valid : ValidSuite4 ts) :
    Hits ts extraA ∧ Hits ts extraB := by
  have hA : ∃ sp ∈ specs17, sp.fail = extraA := by
    have : specs17.any (fun sp => sp.fail == extraA) = true := by decide
    simpa [List.any_eq_true, beq_iff_eq] using this
  have hB : ∃ sp ∈ specs17, sp.fail = extraB := by
    have : specs17.any (fun sp => sp.fail == extraB) = true := by decide
    simpa [List.any_eq_true, beq_iff_eq] using this
  obtain ⟨spA, mA, eA⟩ := hA
  obtain ⟨spB, mB, eB⟩ := hB
  exact ⟨eA ▸ specs17_forces_hit valid mA, eB ▸ specs17_forces_hit valid mB⟩

/-- 25 道必选题出现在任意有效测试集中（无论测试集大小）。 -/
theorem validSuite4_mandatory25 {ts : List Tree} (valid : ValidSuite4 ts) :
    ∀ t ∈ fixed25, t ∈ ts := by
  intro t mt
  have hmem : [t] ∈ blocks29 :=
    List.mem_append.mpr (.inl (List.mem_map.mpr ⟨t, mt, rfl⟩))
  obtain ⟨y, hyts, hy⟩ := validSuite4_hits_blocks29 valid [t] hmem
  exact (List.mem_singleton.mp hy) ▸ hyts

/-- 主定理 1：容量四不存在少于 29 题的有效测试集。 -/
theorem suite4_lower {ts : List Tree} (valid : ValidSuite4 ts) : 29 ≤ ts.length := by
  have h := hitting_set_lower blocks29_spec.2.1 (validSuite4_hits_blocks29 valid)
  rw [blocks29_spec.1] at h
  exact h

theorem no_smaller_suite4 {ts : List Tree} (valid : ValidSuite4 ts) : ¬ ts.length < 29 :=
  Nat.not_lt.mpr (suite4_lower valid)

private theorem perm_of_counts_tree :
    ∀ (xs ys : List Tree), xs.length = ys.length →
      (∀ t ∈ xs, xs.count t = ys.count t) → xs.Perm ys
  | [], [], _, _ => .nil
  | [], _ :: _, hlen, _ => by simp at hlen
  | a :: as, ys, hlen, hcnt => by
    have ha : a ∈ ys := by
      have hpos : 0 < (a :: as).count a := by simp
      have eq := hcnt a (.head _)
      exact List.count_pos_iff_mem.mp (by omega)
    have pr : ys.Perm (a :: ys.erase a) := List.perm_cons_erase ha
    have hperm := perm_of_counts_tree as (ys.erase a) (by
      have := pr.length_eq
      simp only [List.length_cons] at hlen this
      omega) (fun t mt => by
      have h1 := hcnt t (.tail _ mt)
      have hpx := pr.count_eq t
      by_cases he : t = a
      · subst t
        simp only [List.count_cons_self] at h1 hpx
        omega
      · have hne : a ≠ t := Ne.symm he
        simp only [List.count_cons, beq_iff_eq, show (a == t) = false by simp [hne]] at h1 hpx
        omega)
    exact (List.Perm.cons a hperm).trans pr.symm

private theorem prefix27_perm :
    (fixed25 ++ [v, w]).Perm (series 2 4 ++ mixed6) := by
  have hlen : (fixed25 ++ [v, w]).length = (series 2 4 ++ mixed6).length := by decide
  have hcnt : (fixed25 ++ [v, w]).all
      (fun t => (fixed25 ++ [v, w]).count t == (series 2 4 ++ mixed6).count t) = true := by
    decide
  exact perm_of_counts_tree _ _ hlen (fun t mt => by
    simpa using List.all_eq_true.mp hcnt t mt)

private theorem picks_four {α : Type} {xs : List α} {A B C D : List α}
    (h : Picks xs [A, B, C, D]) :
    ∃ a b c d, xs = [a, b, c, d] ∧ a ∈ A ∧ b ∈ B ∧ c ∈ C ∧ d ∈ D := by
  cases h with
  | cons ha h =>
    cases h with
    | cons hb h =>
      cases h with
      | cons hc h =>
        cases h with
        | cons hd h =>
          cases h
          exact ⟨_, _, _, _, rfl, ha, hb, hc, hd⟩

/-- 主定理 2（等号情形穷尽）：任何长度不超过 29 的有效测试集必为九套 29 题方案之一的排列。 -/
theorem suite4_exact_classification {ts : List Tree} (valid : ValidSuite4 ts)
    (hle : ts.length ≤ 29) :
    ∃ s ∈ nineSuites4, ts.Perm s := by
  have hle' : ts.length ≤ blocks29.length := by rw [blocks29_spec.1]; exact hle
  obtain ⟨pick, hperm, hfor⟩ :=
    hitting_set_exact blocks29_spec.2.1 (validSuite4_hits_blocks29 valid) hle'
  obtain ⟨rest, rfl, htail⟩ := picks_singleton_append hfor
  obtain ⟨xA, xB, xC, xD, rfl, hxA, hxB, hxC, hxD⟩ := picks_four htail
  obtain ⟨hHitA, hHitB⟩ := validSuite4_hits_extras valid
  have hA_eq : xA = v := by
    obtain ⟨y, hyts, hyE⟩ := hHitA
    have hyP := hperm.mem_iff.mp hyts
    have hnotFixed : ∀ z ∈ fixed25, z ∉ extraA := by decide
    have hnotB : ∀ z ∈ blockB, z ∉ extraA := by decide
    have hnotC : ∀ z ∈ blockC, z ∉ extraA := by decide
    have hnotD : ∀ z ∈ blockD, z ∉ extraA := by decide
    have honlyV : ∀ z ∈ blockA, z ∈ extraA → z = v := by decide
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hyP
    rcases hyP with hf | h1 | h2 | h3 | h4
    · exact (hnotFixed y hf hyE).elim
    · exact honlyV xA hxA (h1 ▸ hyE)
    · exact (hnotB xB hxB (h2 ▸ hyE)).elim
    · exact (hnotC xC hxC (h3 ▸ hyE)).elim
    · exact (hnotD xD hxD (h4 ▸ hyE)).elim
  have hB_eq : xB = w := by
    obtain ⟨y, hyts, hyE⟩ := hHitB
    have hyP := hperm.mem_iff.mp hyts
    have hnotFixed : ∀ z ∈ fixed25, z ∉ extraB := by decide
    have hnotA : ∀ z ∈ blockA, z ∉ extraB := by decide
    have hnotC : ∀ z ∈ blockC, z ∉ extraB := by decide
    have hnotD : ∀ z ∈ blockD, z ∉ extraB := by decide
    have honlyW : ∀ z ∈ blockB, z ∈ extraB → z = w := by decide
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hyP
    rcases hyP with hf | h1 | h2 | h3 | h4
    · exact (hnotFixed y hf hyE).elim
    · exact (hnotA xA hxA (h1 ▸ hyE)).elim
    · exact honlyW xB hxB (h2 ▸ hyE)
    · exact (hnotC xC hxC (h3 ▸ hyE)).elim
    · exact (hnotD xD hxD (h4 ▸ hyE)).elim
  subst hA_eq hB_eq
  refine ⟨suite29 xC xD, ?_, ?_⟩
  · exact List.mem_bind.mpr ⟨xC, hxC, List.mem_map.mpr ⟨xD, hxD, rfl⟩⟩
  · have hsplit : fixed25 ++ [v, w, xC, xD] = (fixed25 ++ [v, w]) ++ [xC, xD] := by
      simp [List.append_assoc]
    have hsuite : suite29 xC xD = (series 2 4 ++ mixed6) ++ [xC, xD] := by
      simp [suite29, mixed6, List.append_assoc]
    rw [hsplit] at hperm
    rw [hsuite]
    exact hperm.trans (List.Perm.append_right [xC, xD] prefix27_perm)

/-- 主定理 3（双向完整刻画）：`ts` 是长度 ≤ 29 的容量四有效测试集，
    当且仅当 `ts` 是 `nineSuites4` 九套 29 题方案之一的排列。 -/
theorem suite4_min_iff (ts : List Tree) :
    (ValidSuite4 ts ∧ ts.length ≤ 29) ↔ ∃ s ∈ nineSuites4, ts.Perm s := by
  constructor
  · rintro ⟨valid, hle⟩
    exact suite4_exact_classification valid hle
  · rintro ⟨s, ms, hperm⟩
    refine ⟨validSuite4_of_perm hperm (nineSuites4_valid s ms), ?_⟩
    rw [hperm.length_eq, (nineSuites4_spec.2 s ms).1]
    exact Nat.le_refl 29

/-- 显式展开目标量词的下界推论，便于直接核对所有量词范围。 -/
theorem suite4_lower_explicit (ts : List Tree)
    (hsub : ∀ t ∈ ts, t ∈ shapes 4)
    (hvalid : ∀ ps, ps.length ≤ 24 → (∀ t ∈ ts, cost ps t ≤ worst 4 (size t)) → UpTo 4 ps) :
    29 ≤ ts.length :=
  suite4_lower ⟨hsub, hvalid⟩

/-- 显式展开目标量词的等号分类推论。 -/
theorem suite4_exact_explicit (ts : List Tree)
    (hsub : ∀ t ∈ ts, t ∈ shapes 4)
    (hvalid : ∀ ps, ps.length ≤ 24 → (∀ t ∈ ts, cost ps t ≤ worst 4 (size t)) → UpTo 4 ps)
    (hle : ts.length ≤ 29) :
    ∃ s ∈ nineSuites4, ts.Perm s :=
  suite4_exact_classification ⟨hsub, hvalid⟩ hle

#print axioms hitting_set_lower
#print axioms hitting_set_exact
#print axioms validSuite4_iff_size
#print axioms validSuite4_iff_classification
#print axioms validSuite4_iff_minimal
#print axioms nineSuites4_valid
#print axioms blocks29_spec
#print axioms validSuite4_hits_blocks29
#print axioms validSuite4_hits_extras
#print axioms validSuite4_mandatory25
#print axioms suite4_lower
#print axioms no_smaller_suite4
#print axioms suite4_exact_classification
#print axioms suite4_min_iff
#print axioms suite4_lower_explicit
#print axioms suite4_exact_explicit
end Garden.Capacity
