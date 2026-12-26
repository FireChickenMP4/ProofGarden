import Capacity.SuiteLower

/- 容量四最小测试集的必选题完全刻画：
   1. 对任意有效测试集（不限大小），全体有效测试集的交集恰是 `fixed25`；
   2. 仅考察全部最短有效测试集（长度 29 的九套方案），其交集恰是 `fixed25 ++ [v, w]`。
   证明的关键在于 `shapes 4` 删去 `v` 或 `w` 后仍构成有效测试集：
   若长度 ≤ 24 的候选库缺失 `v`（或 `w`）却通过其余全部题，则其余 20 道纯串联题先占满 20 槽，
   剩余至多 4 槽与六道单循环题在禁用 `v`（或 `w`）后的强制混合模板集合矛盾；
   由此库必含该模板，再借单步自匹配恢复该题代价。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

/-! ### 一、辅助引理：自匹配恢复、禁项切分与通用六组矛盾 -/

/-- 全部最短有效测试集的 27 道必选题：`fixed25` 加 `v, w`。 -/
def fixed27 : List Tree := fixed25 ++ [v, w]

theorem fixed25_spec :
    fixed25.length = 25 ∧ fixed25.Nodup ∧ ∀ t ∈ fixed25, t ∈ shapes 4 := by
  have hsz : fixed25.all (fun t => decide (size t ≤ 4)) = true := by decide
  exact ⟨by decide, by decide, fun t mt =>
    (shape_iff 4 t).mpr (by simpa using List.all_eq_true.mp hsz t mt)⟩

theorem fixed27_spec :
    fixed27.length = 27 ∧ fixed27.Nodup ∧ ∀ t ∈ fixed27, t ∈ shapes 4 := by
  have hlen : fixed27.length = 27 := by decide
  have hnd : fixed27.Nodup := by decide
  have hsz : fixed27.all (fun t => decide (size t ≤ 4)) = true := by decide
  exact ⟨hlen, hnd, fun t mt => (shape_iff 4 t).mpr (by simpa using List.all_eq_true.mp hsz t mt)⟩

theorem mem_fixed27_iff (t : Tree) :
    t ∈ fixed27 ↔ t ∈ fixed25 ∨ t = v ∨ t = w := by
  simp [fixed27]

private theorem fill_self (ps : List Tree) : ∀ t : Tree, Fill ps t t (tips t)
  | x => .hole .atom
  | r a => .loop (fill_self ps a)
  | s a b => .seq (fill_self ps a) (fill_self ps b)

/-- 目标自身在库中时，单步自匹配给出代价上界 `tips a + 1`。 -/
private theorem cost_self_le {ps : List Tree} {a : Tree}
    (ha : a ∈ ps) (hne : a ≠ x) : cost ps a ≤ tips a + 1 :=
  (least ps a).2 _ (.call (by simp [library, ha]) hne (fill_self ps a))

/-- 过滤掉两侧任一模板等于禁项 `a` 的切分后，取出每对切分中含循环的那一块。 -/
def sideWithout (a t : Tree) : List Tree :=
  ((cuts t).filter (fun pq => decide (pq.1 ≠ a ∧ pq.2 ≠ a))).map
    fun pq => if binary pq.1 then pq.2 else pq.1

/-- 若模板 `a` 不在 `library ps` 中且 `a ≠ x`，则在至多两次内部调用的推导里，
    `library ps` 必然命中 `sideWithout a t`。 -/
theorem hitWithout {ps : List Tree} {a t : Tree} {i : Nat}
    (haLib : a ∉ library ps) (haX : a ≠ x) (nonempty : t ≠ x)
    (pr : Proof ps t i) (cheap : i ≤ tips t + 2) :
    ∃ z ∈ sideWithout a t, z ∈ library ps := by
  cases pr with
  | atom => contradiction
  | @call p t k mem _ fill =>
    obtain ⟨le, eq, choose⟩ := fill_two fill
    by_cases alone : k = tips t
    · have e : t = p := eq alone
      have htMem : t ∈ library ps := e.symm ▸ mem
      have htNeA : t ≠ a := fun h => haLib (h ▸ htMem)
      have hfilt : (x, t) ∈ (cuts t).filter (fun pq => decide (pq.1 ≠ a ∧ pq.2 ≠ a)) :=
        List.mem_filter.mpr ⟨top_cut t, by simp [Ne.symm haX, htNeA]⟩
      exact ⟨t, List.mem_map.mpr ⟨(x, t), hfilt, rfl⟩, htMem⟩
    · obtain ⟨q, qmem, cut⟩ := choose (by omega)
      have hpNeA : p ≠ a := fun h => haLib (h ▸ mem)
      have hqNeA : q ≠ a := fun h => haLib (h ▸ qmem)
      have hfilt : (p, q) ∈ (cuts t).filter (fun pq => decide (pq.1 ≠ a ∧ pq.2 ≠ a)) :=
        List.mem_filter.mpr ⟨cut, by simp [hpNeA, hqNeA]⟩
      refine ⟨if binary p then q else p, List.mem_map.mpr ⟨(p, q), hfilt, rfl⟩, ?_⟩
      split <;> assumption

private theorem hits_sideWithout_in_rest {ps rest : List Tree} {a t : Tree}
    (perm : ps.Perm ((series 2 4).erase a ++ rest))
    (haLib : a ∉ library ps) (haX : a ≠ x)
    (hcost : cost ps t ≤ worst 4 (size t))
    (hlo : 1 ≤ size t) (hhi : size t ≤ 4) (hlv : tips t = size t)
    (hshapes : ∀ z ∈ sideWithout a t, binary z = false ∧ 2 ≤ size z) :
    Hits rest (sideWithout a t) := by
  have hw : worst 4 (size t) = size t + 2 := by
    rw [worst, one_block hlo hhi]
  have hne : t ≠ x := by
    intro e
    rw [e, size] at hlo
    omega
  obtain ⟨z, hzSide, hzLib⟩ := hitWithout haLib haX hne (least ps t).1 (by omega)
  obtain ⟨hbin, hbig⟩ := hshapes z hzSide
  have hzPs : z ∈ ps := by
    simp only [library, List.mem_cons] at hzLib
    rcases hzLib with rfl | rfl | m
    · simp [size] at hbig
    · simp [u, size] at hbig
    · exact m
  have hzNotPure : z ∉ (series 2 4).erase a := fun hm => by
    have hpure := (series_iff.mp (List.mem_of_mem_erase hm)).1
    simp [hbin] at hpure
  have hzRest : z ∈ rest :=
    (List.mem_append.mp (perm.mem_iff.mp hzPs)).resolve_left hzNotPure
  exact ⟨z, hzRest, hzSide⟩

/-- 通用六组引理：若 `rest` 长度 ≤ 4 且同时命中六组 `A1..A6`，
    其中 `A1..A4` 两两不交、`A2..A4` 均与 `A5, A6` 不交，且 `A1 ∩ A5 ∩ A6 = ∅`，
    则 `A1` 必须在 4 槽中同时贡献两个不同元素，推出矛盾。 -/
private theorem six_sets_contradiction {rest : List Tree}
    {A1 A2 A3 A4 A5 A6 : List Tree}
    (hlen : rest.length ≤ 4)
    (hdisj : [A1, A2, A3, A4].Pairwise DisjointSets)
    (h1 : Hits rest A1) (h2 : Hits rest A2)
    (h3 : Hits rest A3) (h4 : Hits rest A4)
    (h5 : Hits rest A5) (h6 : Hits rest A6)
    (h25 : DisjointSets A2 A5) (h35 : DisjointSets A3 A5) (h45 : DisjointSets A4 A5)
    (h26 : DisjointSets A2 A6) (h36 : DisjointSets A3 A6) (h46 : DisjointSets A4 A6)
    (h156 : ∀ z ∈ A1, z ∈ A5 → z ∉ A6) :
    False := by
  have hhits4 : ∀ F ∈ [A1, A2, A3, A4], Hits rest F := by
    intro F mF
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mF
    rcases mF with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨pick, hperm, hpicks⟩ :=
    hitting_set_exact hdisj hhits4 (by simpa using hlen)
  obtain ⟨z1, z2, z3, z4, rfl, hz1, hz2, hz3, hz4⟩ :
      ∃ z1 z2 z3 z4, pick = [z1, z2, z3, z4] ∧ z1 ∈ A1 ∧ z2 ∈ A2 ∧ z3 ∈ A3 ∧ z4 ∈ A4 := by
    cases hpicks with
    | cons hz1 hp =>
      cases hp with
      | cons hz2 hp =>
        cases hp with
        | cons hz3 hp =>
          cases hp with
          | cons hz4 hp =>
            cases hp
            exact ⟨_, _, _, _, rfl, hz1, hz2, hz3, hz4⟩
  obtain ⟨y5, hy5r, hy5⟩ := h5
  obtain ⟨y6, hy6r, hy6⟩ := h6
  have hm5 := hperm.mem_iff.mp hy5r
  have hm6 := hperm.mem_iff.mp hy6r
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm5 hm6
  have hz1_5 : z1 ∈ A5 := by
    rcases hm5 with rfl | rfl | rfl | rfl
    · exact hy5
    · exact (h25 y5 hz2 hy5).elim
    · exact (h35 y5 hz3 hy5).elim
    · exact (h45 y5 hz4 hy5).elim
  have hz1_6 : z1 ∈ A6 := by
    rcases hm6 with rfl | rfl | rfl | rfl
    · exact hy6
    · exact (h26 y6 hz2 hy6).elim
    · exact (h36 y6 hz3 hy6).elim
    · exact (h46 y6 hz4 hy6).elim
  exact h156 z1 hz1 hz1_5 hz1_6

private theorem disjointSets_of_bool {A B : List Tree}
    (h : A.all (fun z => !B.contains z) = true) : DisjointSets A B := by
  intro z mz mB
  have hz := List.all_eq_true.mp h z mz
  have hnot : z ∉ B := by simpa using hz
  exact hnot mB

/-- 通用删单题有效引理：若 `a ∈ series 2 4` 且存在六道单循环题满足通用六组条件，
    则 `shapes 4` 删去 `a` 后仍构成容量四的有效测试集。 -/
private theorem validSuite4_erase_of_six {a t1 t2 t3 t4 t5 t6 : Tree}
    (haMem : a ∈ series 2 4)
    (haCost : tips a + 1 ≤ worst 4 (size a))
    (htSpec : ∀ t ∈ [t1, t2, t3, t4, t5, t6],
      1 ≤ size t ∧ size t ≤ 4 ∧ tips t = size t ∧ t ≠ a ∧
      ∀ z ∈ sideWithout a t, binary z = false ∧ 2 ≤ size z)
    (hdisj : [sideWithout a t1, sideWithout a t2, sideWithout a t3, sideWithout a t4].Pairwise
      DisjointSets)
    (h25 : DisjointSets (sideWithout a t2) (sideWithout a t5))
    (h35 : DisjointSets (sideWithout a t3) (sideWithout a t5))
    (h45 : DisjointSets (sideWithout a t4) (sideWithout a t5))
    (h26 : DisjointSets (sideWithout a t2) (sideWithout a t6))
    (h36 : DisjointSets (sideWithout a t3) (sideWithout a t6))
    (h46 : DisjointSets (sideWithout a t4) (sideWithout a t6))
    (h156 : ∀ z ∈ sideWithout a t1, z ∈ sideWithout a t5 → z ∉ sideWithout a t6) :
    ValidSuite4 ((shapes 4).erase a) := by
  refine ⟨fun t mt => List.mem_of_mem_erase mt, fun ps hlen hpass => ?_⟩
  obtain ⟨_, haLo, _⟩ := series_iff.mp haMem
  have haX : a ≠ x := by
    intro e
    rw [e, size] at haLo
    omega
  have haPs : a ∈ ps := by
    by_cases hmem : a ∈ ps
    · exact hmem
    · exfalso
      have haLib : a ∉ library ps := by
        intro hm
        simp only [library, List.mem_cons] at hm
        rcases hm with rfl | rfl | m
        · simp [size] at haLo
        · simp [u, size] at haLo
        · exact hmem m
      let pure20 := (series 2 4).erase a
      have hpureNd : pure20.Nodup :=
        (List.erase_sublist a (series 2 4)).nodup (series_nodup 2 4)
      have hinc : ∀ p ∈ pure20, p ∈ ps := by
        intro p mp
        have hpMem : p ∈ series 2 4 := List.mem_of_mem_erase mp
        have hpNe : p ≠ a := fun e =>
          (List.Nodup.not_mem_erase (series_nodup 2 4)) (e ▸ mp)
        obtain ⟨hbin, hbig, hfits⟩ := series_iff.mp hpMem
        have hpassP : cost ps p ≤ worst 4 (size p) :=
          hpass p ((List.mem_erase_of_ne hpNe).mpr ((shape_iff 4 p).mpr hfits))
        apply Garden.Eight.required (least ps p).1 hbig
        rw [worst, one_block (by omega) hfits, ← tips_binary hbin] at hpassP
        exact hpassP
      obtain ⟨rest, perm⟩ := Garden.Eight.extract hpureNd hinc
      have hrestLen : rest.length ≤ 4 := by
        have hlenEq := perm.length_eq
        have hpureLen : pure20.length = 20 := by
          rw [List.length_erase_of_mem haMem, show (series 2 4).length = 21 by decide]
        rw [List.length_append, hpureLen] at hlenEq
        omega
      have hhit (t : Tree) (mt : t ∈ [t1, t2, t3, t4, t5, t6]) :
          Hits rest (sideWithout a t) := by
        obtain ⟨hlo, hhi, hlv, hne, hsh⟩ := htSpec t mt
        have hcost : cost ps t ≤ worst 4 (size t) :=
          hpass t ((List.mem_erase_of_ne hne).mpr ((shape_iff 4 t).mpr hhi))
        exact hits_sideWithout_in_rest perm haLib haX hcost hlo hhi hlv hsh
      exact six_sets_contradiction hrestLen hdisj
        (hhit t1 (by simp)) (hhit t2 (by simp)) (hhit t3 (by simp))
        (hhit t4 (by simp)) (hhit t5 (by simp)) (hhit t6 (by simp))
        h25 h35 h45 h26 h36 h46 h156
  intro t hsz
  by_cases hta : t = a
  · subst hta
    exact Nat.le_trans (cost_self_le haPs haX) haCost
  · exact hpass t ((List.mem_erase_of_ne hta).mpr ((shape_iff 4 t).mpr hsz))

/-! ### 二、`shapes 4` 删去 `v` 或 `w` 仍为有效测试集 -/

private theorem pairwise_disjoint_of_bool {Fs : List (List Tree)}
    (h : Fs.Pairwise (fun A B => A.all (fun z => !B.contains z) = true)) :
    Fs.Pairwise DisjointSets :=
  h.imp fun {_ _} hab => disjointSets_of_bool hab

/-- 删去 `v = s x (s x x)` 后，`shapes 4` 的其余 120 题仍构成容量四有效测试集。 -/
theorem validSuite4_shapes4_erase_v : ValidSuite4 ((shapes 4).erase v) :=
  validSuite4_erase_of_six
    (a := v)
    (t1 := r v)
    (t2 := s x (s x (r x)))
    (t3 := s x (s (r x) x))
    (t4 := s (r u) u)
    (t5 := s (s x (r u)) x)
    (t6 := s x (r v))
    (by decide)
    (by decide)
    (by decide)
    (pairwise_disjoint_of_bool (by decide))
    (disjointSets_of_bool (by decide))
    (disjointSets_of_bool (by decide))
    (disjointSets_of_bool (by decide))
    (disjointSets_of_bool (by decide))
    (disjointSets_of_bool (by decide))
    (disjointSets_of_bool (by decide))
    (by decide)

/-- 删去 `w = s (s x x) x` 后，`shapes 4` 的其余 120 题仍构成容量四有效测试集。 -/
theorem validSuite4_shapes4_erase_w : ValidSuite4 ((shapes 4).erase w) :=
  validSuite4_erase_of_six
    (a := w)
    (t1 := r w)
    (t2 := s u (r x))
    (t3 := s (s (r x) x) x)
    (t4 := s (s x (r u)) x)
    (t5 := s (r w) x)
    (t6 := s (r u) u)
    (by decide)
    (by decide)
    (by decide)
    (pairwise_disjoint_of_bool (by decide))
    (disjointSets_of_bool (by decide))
    (disjointSets_of_bool (by decide))
    (disjointSets_of_bool (by decide))
    (disjointSets_of_bool (by decide))
    (disjointSets_of_bool (by decide))
    (disjointSets_of_bool (by decide))
    (by decide)

private theorem validSuite4_of_subset {s ts : List Tree}
    (hs : ValidSuite4 s)
    (hsub : ∀ t ∈ ts, t ∈ shapes 4)
    (hcov : ∀ t ∈ s, t ∈ ts) : ValidSuite4 ts :=
  ⟨hsub, fun ps hlen hpass => hs.2 ps hlen (fun t mt => hpass t (hcov t mt))⟩

/-- 任一不在 `fixed27` 中的测试树，都至少被九套 29 题最小方案之一遗漏。 -/
private theorem exists_nineSuites4_not_mem {t : Tree} (h : t ∉ fixed27) :
    ∃ s ∈ nineSuites4, t ∉ s := by
  have hc : ∃ c ∈ suiteLeft4, c ≠ t := by
    by_cases e : s (r u) u = t
    · exact ⟨s (s (r u) x) x, by decide, fun h' => (by decide : s (s (r u) x) x ≠ s (r u) u) (h'.trans e.symm)⟩
    · exact ⟨s (r u) u, by decide, e⟩
  have hd : ∃ d ∈ suiteRight4, d ≠ t := by
    by_cases e : s (s x (r u)) x = t
    · exact ⟨s u (r u), by decide, fun h' => (by decide : s u (r u) ≠ s (s x (r u)) x) (h'.trans e.symm)⟩
    · exact ⟨s (s x (r u)) x, by decide, e⟩
  obtain ⟨c, hcm, hcn⟩ := hc
  obtain ⟨d, hdm, hdn⟩ := hd
  refine ⟨suite29 c d, List.mem_bind.mpr ⟨c, hcm, List.mem_map.mpr ⟨d, hdm, rfl⟩⟩, ?_⟩
  intro hmem
  have hprefix : ∀ z ∈ series 2 4 ++ mixed6, z ∈ fixed27 := by decide
  have hsuite : suite29 c d = (series 2 4 ++ mixed6) ++ [c, d] := by
    simp [suite29, mixed6, List.append_assoc]
  rw [hsuite] at hmem
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with hp | htc | htd
  · exact h (hprefix t (List.mem_append.mpr hp))
  · exact hcn htc.symm
  · exact hdn htd.symm

/-- 删去任意不在 `fixed25` 中的测试树后，`shapes 4` 仍然有效。 -/
theorem validSuite4_shapes4_erase {t : Tree} (h : t ∉ fixed25) :
    ValidSuite4 ((shapes 4).erase t) := by
  by_cases hv : t = v
  · subst hv
    exact validSuite4_shapes4_erase_v
  · by_cases hw : t = w
    · subst hw
      exact validSuite4_shapes4_erase_w
    · have hnot27 : t ∉ fixed27 := by
        intro hm
        rw [mem_fixed27_iff] at hm
        rcases hm with h1 | h2 | h3
        · exact h h1
        · exact hv h2
        · exact hw h3
      obtain ⟨s, ms, hns⟩ := exists_nineSuites4_not_mem hnot27
      have hvalid := nineSuites4_valid s ms
      exact validSuite4_of_subset hvalid
        (fun y my => List.mem_of_mem_erase my)
        (fun y my => (List.mem_erase_of_ne (fun (e : y = t) => hns (e ▸ my))).mpr (hvalid.1 y my))

/-! ### 三、全体有效测试集与全体最短方案的交集完全刻画 -/

/-- 主定理 1：测试树 `t` 属于所有容量四有效测试集，当且仅当 `t ∈ fixed25`。 -/
theorem mandatory_validSuite4_iff (t : Tree) :
    (∀ ts, ValidSuite4 ts → t ∈ ts) ↔ t ∈ fixed25 := by
  constructor
  · intro hall
    by_cases h25 : t ∈ fixed25
    · exact h25
    · exfalso
      by_cases hv : t = v
      · subst hv
        have hnot : v ∉ (shapes 4).erase v := by decide
        exact hnot (hall _ validSuite4_shapes4_erase_v)
      · by_cases hw : t = w
        · subst hw
          have hnot : w ∉ (shapes 4).erase w := by decide
          exact hnot (hall _ validSuite4_shapes4_erase_w)
        · have hnot27 : t ∉ fixed27 := by
            intro hm
            rw [mem_fixed27_iff] at hm
            rcases hm with h1 | h2 | h3
            · exact h25 h1
            · exact hv h2
            · exact hw h3
          obtain ⟨s, ms, hns⟩ := exists_nineSuites4_not_mem hnot27
          exact hns (hall s (nineSuites4_valid s ms))
  · intro ht ts valid
    exact validSuite4_mandatory25 valid t ht

/-- 九套 29 题最小方案的交集恰是 `fixed25 ++ [v, w]`。 -/
theorem mem_all_nineSuites4_iff (t : Tree) :
    (∀ s ∈ nineSuites4, t ∈ s) ↔ t ∈ fixed25 ++ [v, w] := by
  constructor
  · intro hall
    by_cases h27 : t ∈ fixed27
    · exact h27
    · obtain ⟨s, ms, hns⟩ := exists_nineSuites4_not_mem h27
      exact (hns (hall s ms)).elim
  · intro ht s ms
    have hcheck : ∀ z ∈ fixed25 ++ [v, w], ∀ u ∈ nineSuites4, z ∈ u := by decide
    exact hcheck t ht s ms

/-- 主定理 2（长度 ≤ 29 表述）：测试树 `t` 属于所有长度 ≤ 29 的容量四有效测试集，
    当且仅当 `t ∈ fixed25 ++ [v, w]`。 -/
theorem mandatory_minSuite4_iff (t : Tree) :
    (∀ ts, ValidSuite4 ts → ts.length ≤ 29 → t ∈ ts) ↔ t ∈ fixed25 ++ [v, w] := by
  rw [← mem_all_nineSuites4_iff]
  constructor
  · intro hall s ms
    exact hall s (nineSuites4_valid s ms) (Nat.le_of_eq (nineSuites4_spec.2 s ms).1)
  · intro hall ts valid hle
    obtain ⟨s, ms, hperm⟩ := (suite4_min_iff ts).mp ⟨valid, hle⟩
    exact hperm.mem_iff.mpr (hall s ms)

/-- 主定理 2（长度 = 29 表述）：测试树 `t` 属于所有长度恰为 29 的容量四有效测试集，
    当且仅当 `t ∈ fixed25 ++ [v, w]`。 -/
theorem mandatory_len29Suite4_iff (t : Tree) :
    (∀ ts, ValidSuite4 ts → ts.length = 29 → t ∈ ts) ↔ t ∈ fixed25 ++ [v, w] := by
  rw [← mandatory_minSuite4_iff]
  constructor
  · intro hall ts valid hle
    exact hall ts valid (Nat.le_antisymm hle (suite4_lower valid))
  · intro hall ts valid heq
    exact hall ts valid (Nat.le_of_eq heq)

/-- 主定理 2（最短性表述）：测试树 `t` 属于所有最短容量四有效测试集，
    当且仅当 `t ∈ fixed25 ++ [v, w]`。 -/
theorem mandatory_shortestSuite4_iff (t : Tree) :
    (∀ ts, ValidSuite4 ts → (∀ ss, ValidSuite4 ss → ts.length ≤ ss.length) → t ∈ ts) ↔
    t ∈ fixed25 ++ [v, w] := by
  rw [← mandatory_minSuite4_iff]
  constructor
  · intro hall ts valid hle
    exact hall ts valid (fun ss hss => Nat.le_trans hle (suite4_lower hss))
  · intro hall ts valid hshort
    have hsMem : suite29 (s (r u) u) (s (s x (r u)) x) ∈ nineSuites4 := by decide
    have hsValid := nineSuites4_valid _ hsMem
    have hsLen := (nineSuites4_spec.2 _ hsMem).1
    exact hall ts valid (hsLen ▸ hshort _ hsValid)

#print axioms fixed25_spec
#print axioms fixed27_spec
#print axioms mem_fixed27_iff
#print axioms hitWithout
#print axioms validSuite4_shapes4_erase_v
#print axioms validSuite4_shapes4_erase_w
#print axioms validSuite4_shapes4_erase
#print axioms mandatory_validSuite4_iff
#print axioms mem_all_nineSuites4_iff
#print axioms mandatory_minSuite4_iff
#print axioms mandatory_len29Suite4_iff
#print axioms mandatory_shortestSuite4_iff
end Garden.Capacity
