import Capacity.Catalan
import Capacity.Four
import Capacity.Examples

/- 一般容量下的最小模板数下界（全部 d ≥ 2）与唯一性二分定理（全部 d ≥ 8）。
   将 Capacity/README.md 中的分数计数论证按整数缩放为纯 Nat 双计数：
   设 W_i = max(A_i, C_{d-1-i})，D = ∏_{i=1}^{d-2} W_i，
   每道 (i, d-1-i) 层目标赋权 D / W_i，则每层总权恰好为 min(A_i, C_{d-1-i}) * D，
   而任意含循环模板在所有层的总命中权重 ≤ D（d ≥ 8 时严格双侧模板与整树模板严格 < D）。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

def pureFloor (d : Nat) : Nat := sumBetween 2 d catalan

def mixedFloor (d : Nat) : Nat :=
  sumBetween 1 (d - 2) (fun i => min (ctxCount i) (catalan (d - 1 - i)))

def minTotal (d : Nat) : Nat := pureFloor d + mixedFloor d

/- 一、基础列表与区间积/和辅助引理。 -/
private def prodRangeFrom (s : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 1
  | len + 1, f => f s * prodRangeFrom (s + 1) len f

private theorem prodRangeFrom_pos {s len : Nat} {f : Nat → Nat}
    (hf : ∀ i, s ≤ i → i < s + len → 0 < f i) : 0 < prodRangeFrom s len f := by
  induction len generalizing s with
  | zero => exact Nat.succ_pos 0
  | succ len ih =>
    rw [prodRangeFrom]
    exact Nat.mul_pos (hf s (Nat.le_refl _) (by omega))
      (ih (fun i h1 h2 => hf i (by omega) (by omega)))

private theorem dvd_prodRangeFrom {s len k : Nat} {f : Nat → Nat}
    (h1 : s ≤ k) (h2 : k < s + len) : f k ∣ prodRangeFrom s len f := by
  induction len generalizing s with
  | zero => omega
  | succ len ih =>
    rw [prodRangeFrom]
    by_cases hk : k = s
    · subst k; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega) (by omega)) (Nat.dvd_mul_left _ _)

private theorem le_of_mul_le_mul_right' {a b c : Nat} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  rw [Nat.mul_comm a c, Nat.mul_comm b c] at h
  exact Nat.le_of_mul_le_mul_left h hc

private theorem listSum_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    listSum (xs.map fun a => listSum (ys.map fun b => f a b)) =
    listSum (ys.map fun b => listSum (xs.map fun a => f a b)) := by
  induction xs with
  | nil =>
    simp only [List.map_nil, listSum]
    induction ys with
    | nil => rfl
    | cons _ ys ih =>
      show 0 = 0 + listSum (ys.map fun _ => 0)
      omega
  | cons a as ih =>
    simp only [List.map_cons, listSum, ih]
    clear ih
    induction ys with
    | nil => simp [listSum]
    | cons b bs ihb =>
      simp only [List.map_cons, listSum, ihb]
      omega

private theorem listSum_le_of_forall {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ a ∈ xs, f a ≤ g a) : listSum (xs.map f) ≤ listSum (xs.map g) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    exact Nat.add_le_add (h a (.head _)) (ih (fun b hb => h b (.tail _ hb)))

private theorem listSum_eq_imp_forall_eq {α : Type} (xs : List α) (f g : α → Nat)
    (hle : ∀ a ∈ xs, f a ≤ g a)
    (heq : listSum (xs.map f) = listSum (xs.map g)) :
    ∀ a ∈ xs, f a = g a := by
  induction xs with
  | nil => intro _ h; cases h
  | cons a as ih =>
    simp only [List.map_cons, listSum] at heq
    have ha := hle a (.head _)
    have hsum := listSum_le_of_forall as f g (fun b hb => hle b (.tail _ hb))
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb'
    · omega
    · exact ih (fun c hc => hle c (.tail _ hc)) (by omega) b hb'

private theorem listSum_mul_right {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    listSum (xs.map (fun a => f a * c)) = listSum (xs.map f) * c := by
  induction xs with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, ih, Nat.add_mul]

private theorem listSum_bind {α β : Type} (xs : List α) (f : α → List β) (g : β → Nat) :
    listSum ((xs.bind f).map g) = listSum (xs.map fun a => listSum ((f a).map g)) := by
  induction xs with
  | nil => simp [List.bind, List.join, listSum]
  | cons a as ih =>
    change listSum (((f a) ++ (as.bind f)).map g) =
           listSum ((f a).map g) + listSum (as.map fun b => listSum ((f b).map g))
    rw [List.map_append, listSum_append, ih]

private theorem listSum_filter_eq_sum_ite {α : Type} (xs : List α) (p : α → Bool) :
    (xs.filter p).length = listSum (xs.map fun a => if p a then 1 else 0) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    by_cases hp : p a = true
    · simp [List.filter, hp, listSum, ih]; omega
    · have hf : p a = false := by cases h : p a <;> simp_all
      simp [List.filter, hf, listSum, ih]

private theorem listSum_ite_pos {α : Type} (xs : List α) (p : α → Bool)
    (h : ∃ a ∈ xs, p a = true) : 1 ≤ listSum (xs.map fun a => if p a then 1 else 0) := by
  rw [← listSum_filter_eq_sum_ite]
  obtain ⟨a, ma, pa⟩ := h
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ma, pa⟩)

private theorem filter_length_le_of_nodup {α : Type} [DecidableEq α]
    (xs : List α) (nd : xs.Nodup) (p : α → Bool) (ys : List α)
    (sub : ∀ a ∈ xs, p a = true → a ∈ ys) :
    (xs.filter p).length ≤ ys.length :=
  nodup_length_le_of_subset ((List.filter_sublist _).nodup nd) (fun a ha => by
    obtain ⟨ma, pa⟩ := List.mem_filter.mp ha
    exact sub a ma pa)

private theorem listSum_perm {xs ys : List Nat} (hp : xs.Perm ys) : listSum xs = listSum ys := by
  induction hp with
  | nil => rfl
  | cons a _ ih => simp [listSum, ih]
  | swap a b _ => simp [listSum]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem nodup_map_inj' {α β : Type} {f : α → β} {xs : List α}
    (inj : ∀ a b, f a = f b → a = b) (nd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih ht⟩
    obtain ⟨b, mb, e⟩ := List.mem_map.mp hm
    exact hn (inj b a e ▸ mb)

private theorem nodup_map_inj_on {α β : Type} {f : α → β} {xs : List α}
    (nd : xs.Nodup) (inj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih ht (fun x hx y hy e => inj x (.tail _ hx) y (.tail _ hy) e)⟩
    obtain ⟨b, mb, e⟩ := List.mem_map.mp hm
    exact hn (inj b (.tail _ mb) a (.head _) e ▸ mb)

private theorem series_one_zero_nil : series 1 0 = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun _ h => by
    have := (series_iff.mp h).2
    omega

private theorem series_inserts_nodup (lo : Nat) : ((series 1 lo).bind inserts).Nodup := by
  rw [List.Nodup, List.pairwise_bind]
  refine ⟨fun t ht => ?_, ?_⟩
  · have bt := (series_iff.mp ht).1
    rw [inserts_eq_leafCtxs]
    refine nodup_map_inj_on (leafCtxs_nodup t) (fun c1 hc1 c2 hc2 e => ?_)
    have bc1 := ((leafCtxs_mem bt).mp hc1).1
    have bc2 := ((leafCtxs_mem bt).mp hc2).1
    exact (plug_loop_inj bc1 bc2 e).1
  · have strengthen : ∀ (xs : List Tree), xs.Pairwise (fun a b => a ≠ b) →
        (∀ t ∈ xs, binary t = true) →
        xs.Pairwise (fun a b => binary a = true ∧ binary b = true ∧ a ≠ b) := by
      intro xs hpw hb
      induction hpw with
      | nil => exact .nil
      | cons h _ ih =>
        refine .cons (fun b mb => ⟨hb _ (.head _), hb b (.tail _ mb), h b mb⟩)
          (ih (fun t mt => hb t (.tail _ mt)))
    refine List.Pairwise.imp ?_ (strengthen (series 1 lo) (series_nodup 1 lo)
      (fun t ht => (series_iff.mp ht).1))
    intro t1 t2 ⟨bt1, bt2, ne⟩ z1 hz1 z2 hz2 eq
    subst z2
    rw [inserts_eq_leafCtxs] at hz1 hz2
    obtain ⟨c1, hc1, rfl⟩ := List.mem_map.mp hz1
    obtain ⟨c2, hc2, e⟩ := List.mem_map.mp hz2
    obtain ⟨bc1, hp1⟩ := (leafCtxs_mem bt1).mp hc1
    obtain ⟨bc2, hp2⟩ := (leafCtxs_mem bt2).mp hc2
    have ec : c1 = c2 := (plug_loop_inj bc1 bc2 e.symm).1
    subst ec
    exact ne (hp1.symm.trans hp2)

/- 二、纯串联目录长度与最优阈值匹配。 -/
private theorem exactPure_disjoint_append (lo hi : Nat) (h : lo ≤ hi) :
    (series lo hi).length = sumBetween lo hi catalan := by
  rw [sumBetween_eq_range h, sumRangeFrom_eq_listSum_map]
  have hlen : ((List.range (hi - lo + 1)).bind fun k => exactPure (lo + k)).length =
      listSum ((List.range (hi - lo + 1)).map fun k => catalan (lo + k)) := by
    rw [length_bind_eq]; rfl
  rw [← hlen]
  apply length_eq_of_nodup_iff (series_nodup lo hi)
  · rw [List.Nodup, List.pairwise_bind]
    refine ⟨fun k _ => exactPure_nodup (lo + k), ?_⟩
    refine List.Pairwise.imp (fun {k1 k2} hlt t1 m1 t2 m2 eq => ?_) (List.pairwise_lt_range _)
    subst t2
    have s1 := (exactPure_iff.mp m1).2
    have s2 := (exactPure_iff.mp m2).2
    omega
  · intro t
    simp only [series_iff, List.mem_bind, List.mem_range, exactPure_iff]
    constructor
    · rintro ⟨bt, h1, h2⟩
      exact ⟨size t - lo, by omega, bt, by omega⟩
    · rintro ⟨k, hk, bt, eq⟩
      exact ⟨bt, by omega, by omega⟩

private theorem series_inserts_length (lo : Nat) :
    ((series 1 lo).bind inserts).length = sumBetween 1 lo ctxCount := by
  by_cases h : 1 ≤ lo
  · rw [sumBetween_eq_range h, sumRangeFrom_eq_listSum_map]
    have h1 : ((series 1 lo).bind inserts).length =
        listSum ((series 1 lo).map fun t => (leafCtxs t).length) := by
      rw [length_bind_eq]
      congr 1
      apply List.map_congr_left
      intro t _
      rw [inserts_eq_leafCtxs, List.length_map]
    rw [h1]
    have hperm : ((List.range (lo - 1 + 1)).bind fun k => exactPure (1 + k)).Perm (series 1 lo) := by
      have nd1 : ((List.range (lo - 1 + 1)).bind fun k => exactPure (1 + k)).Nodup := by
        rw [List.Nodup, List.pairwise_bind]
        refine ⟨fun k _ => exactPure_nodup (1 + k), ?_⟩
        refine List.Pairwise.imp (fun {k1 k2} hlt t1 m1 t2 m2 eq => ?_) (List.pairwise_lt_range _)
        subst t2
        have s1 := (exactPure_iff.mp m1).2
        have s2 := (exactPure_iff.mp m2).2
        omega
      have memIff : ∀ t, t ∈ ((List.range (lo - 1 + 1)).bind fun k => exactPure (1 + k)) ↔ t ∈ series 1 lo := by
        intro t
        simp only [List.mem_bind, List.mem_range, exactPure_iff, series_iff]
        constructor
        · rintro ⟨k, hk, bt, eq⟩; exact ⟨bt, by omega, by omega⟩
        · rintro ⟨bt, h1, h2⟩; exact ⟨size t - 1, by omega, bt, by omega⟩
      have sub : ∀ t ∈ ((List.range (lo - 1 + 1)).bind fun k => exactPure (1 + k)), t ∈ series 1 lo :=
        fun t ht => (memIff t).mp ht
      obtain ⟨tail, pr⟩ := Garden.Eight.extract nd1 sub
      have lenEq := length_eq_of_nodup_iff (series_nodup 1 lo) nd1 (fun t => (memIff t).symm)
      have lt := pr.length_eq
      rw [List.length_append] at lt
      have empty : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
      have pr' : (series 1 lo).Perm ((List.range (lo - 1 + 1)).bind fun k => exactPure (1 + k)) := by
        rw [empty, List.append_nil] at pr
        exact pr
      exact pr'.symm
    rw [← listSum_perm (hperm.map (fun t => (leafCtxs t).length)), listSum_bind]
    congr 1
    apply List.map_congr_left
    intro k _
    have hm : (exactPure (1 + k)).map (fun t => (leafCtxs t).length) =
              (exactPure (1 + k)).map (fun _ => 1 + k + 1) := by
      apply List.map_congr_left
      intro t ht
      obtain ⟨bt, sz⟩ := exactPure_iff.mp ht
      rw [leafCtxs_length bt, sz]
    rw [hm, listSum_map_const, Nat.mul_comm]
    rfl
  · have hz : lo = 0 := by omega
    subst hz
    rw [sumBetween_empty (by omega), series_one_zero_nil]
    rfl

theorem compact_length (lo hi : Nat) :
    (compact lo hi).length =
    pureFloor (lo + hi + 2) + sumBetween 1 hi catalan + sumBetween 1 lo ctxCount := by
  rw [compact, List.length_append, List.length_append,
      exactPure_disjoint_append 2 (lo + hi + 2) (by omega), series_inserts_length lo]
  congr 1
  congr 1
  rw [List.length_map]
  by_cases h : 1 ≤ hi
  · exact exactPure_disjoint_append 1 hi h
  · have hz : hi = 0 := by omega
    subst hz
    rw [sumBetween_empty (by omega), series_one_zero_nil]
    rfl

private theorem findThreshold (d : Nat) :
    ∃ lo, lo ≤ d - 2 ∧
      (∀ i, 1 ≤ i → i ≤ lo → ctxCount i ≤ catalan (d - 1 - i)) ∧
      (∀ i, lo < i → i ≤ d - 2 → catalan (d - 1 - i) < ctxCount i) := by
  have aux : ∀ m, m ≤ d - 2 →
      ∃ lo, lo ≤ m ∧
        (∀ i, 1 ≤ i → i ≤ lo → ctxCount i ≤ catalan (d - 1 - i)) ∧
        (∀ i, lo < i → i ≤ m → catalan (d - 1 - i) < ctxCount i) := by
    intro m hm
    induction m with
    | zero => exact ⟨0, by omega, fun i h1 h2 => by omega, fun i h1 h2 => by omega⟩
    | succ m ih =>
      obtain ⟨lo, hlo, hle, hgt⟩ := ih (by omega)
      by_cases cond : ctxCount (m + 1) ≤ catalan (d - 1 - (m + 1))
      · refine ⟨m + 1, Nat.le_refl _, fun i _ h2 => ?_, fun i h1 h2 => by omega⟩
        have hA : ctxCount i ≤ ctxCount (m + 1) := by
          by_cases he : i = m + 1
          · rw [he]; exact Nat.le_refl _
          · exact Nat.le_of_lt (ctxCount_strict_mono (by omega))
        have hC : catalan (d - 1 - (m + 1)) ≤ catalan (d - 1 - i) := catalan_mono (by omega)
        omega
      · refine ⟨lo, by omega, hle, fun i h1 h2 => ?_⟩
        by_cases he : i = m + 1
        · subst he; omega
        · exact hgt i h1 (by omega)
  exact aux (d - 2) (Nat.le_refl _)

private theorem sumRangeFrom_shift_eq (a b m : Nat) (f : Nat → Nat) :
    sumRangeFrom a m (fun i => f (i - a)) = sumRangeFrom b m (fun j => f (j - b)) := by
  induction m generalizing a b f with
  | zero => rfl
  | succ m ihm =>
    rw [sumRangeFrom, sumRangeFrom, Nat.sub_self, Nat.sub_self]
    congr 1
    have hA : sumRangeFrom (a + 1) m (fun i => f (i - a)) =
              sumRangeFrom (a + 1) m (fun i => f (1 + (i - (a + 1)))) := by
      apply sumRangeFrom_congr; intro i hi' _; congr 1; omega
    have hB : sumRangeFrom (b + 1) m (fun j => f (j - b)) =
              sumRangeFrom (b + 1) m (fun j => f (1 + (j - (b + 1)))) := by
      apply sumRangeFrom_congr; intro j hj' _; congr 1; omega
    rw [hA, hB]
    exact ihm (a + 1) (b + 1) (fun k => f (1 + k))

theorem optimal_threshold {d : Nat} (hd : 2 ≤ d) :
    ∃ lo hi, lo ≤ hi ∧ lo + hi + 2 = d ∧ (compact lo hi).length = minTotal d := by
  by_cases hd2 : d = 2
  · subst hd2
    refine ⟨0, 0, Nat.le_refl _, rfl, ?_⟩
    rw [compact_length 0 0, minTotal, mixedFloor,
        sumBetween_empty (by omega), sumBetween_empty (by omega), sumBetween_empty (by omega)]
  obtain ⟨lo, hlo, hle, hgt⟩ := findThreshold d
  let hi := d - 2 - lo
  have hsum : lo + hi + 2 = d := by omega
  have hord : lo ≤ hi := by
    by_cases hz : lo = 0
    · omega
    · have h1 := hle lo (by omega) (Nat.le_refl _)
      have hpos : 0 < catalan lo := catalan_pos lo
      have hlt : catalan lo < catalan (d - 1 - lo) := by
        unfold ctxCount at h1
        have : 2 * catalan lo ≤ (lo + 1) * catalan lo := Nat.mul_le_mul_right _ (by omega)
        omega
      have : lo < d - 1 - lo := by
        by_cases hcmp : d - 1 - lo ≤ lo
        · have := catalan_mono hcmp; omega
        · omega
      omega
  refine ⟨lo, hi, hord, hsum, ?_⟩
  rw [compact_length lo hi, hsum, minTotal, mixedFloor, Nat.add_assoc]
  congr 1
  rw [sumBetween_eq_range (by omega : 1 ≤ d - 2)]
  have hsplit : d - 2 - 1 + 1 = lo + hi := by omega
  rw [hsplit, sumRangeFrom_add 1 lo hi]
  have hleft :
      sumRangeFrom 1 lo (fun i => min (ctxCount i) (catalan (d - 1 - i))) =
      sumBetween 1 lo ctxCount := by
    by_cases hlo0 : lo = 0
    · subst hlo0; simp [sumRangeFrom, sumBetween_empty]
    · rw [sumBetween_eq_range (by omega : 1 ≤ lo), show lo - 1 + 1 = lo by omega]
      apply sumRangeFrom_congr
      intro i h1 h2
      exact Nat.min_eq_left (hle i h1 (by omega))
  have hright :
      sumRangeFrom (1 + lo) hi (fun i => min (ctxCount i) (catalan (d - 1 - i))) =
      sumBetween 1 hi catalan := by
    by_cases hhi0 : hi = 0
    · rw [hhi0]; simp [sumRangeFrom, sumBetween_empty]
    · have hmin :
          sumRangeFrom (1 + lo) hi (fun i => min (ctxCount i) (catalan (d - 1 - i))) =
          sumRangeFrom (1 + lo) hi (fun i => catalan (d - 1 - i)) := by
        apply sumRangeFrom_congr
        intro i h1 h2
        exact Nat.min_eq_right (Nat.le_of_lt (hgt i (by omega) (by omega)))
      rw [hmin]
      have hl : sumRangeFrom (1 + lo) hi (fun i => catalan (d - 1 - i)) =
                sumRangeFrom (1 + lo) hi (fun i => catalan (hi - (i - (1 + lo)))) := by
        apply sumRangeFrom_congr; intro i _ _; congr 1; omega
      have hr : sumBetween 1 hi (fun j => catalan (1 + hi - j)) =
                sumRangeFrom 1 hi (fun j => catalan (hi - (j - 1))) := by
        rw [sumBetween_eq_range (by omega : 1 ≤ hi), show hi - 1 + 1 = hi by omega]
        apply sumRangeFrom_congr; intro j _ _; congr 1; omega
      have heq : sumRangeFrom (1 + lo) hi (fun i => catalan (d - 1 - i)) =
                 sumBetween 1 hi (fun j => catalan (1 + hi - j)) := by
        rw [hl, sumRangeFrom_shift_eq (1 + lo) 1 hi (fun k => catalan (hi - k)), ← hr]
      rw [heq, sumBetween_rev 1 hi catalan]
  rw [hleft, hright, Nat.add_comm]

/- 三、单循环目标层与双块切分引理。 -/
def layer (i j : Nat) : List Tree :=
  (exactCtx i).bind fun c => (exactPure j).map fun b => plug c (r b)

theorem layer_mem_iff {i j : Nat} {t : Tree} :
    t ∈ layer i j ↔
      ∃ c b, ctxBinary c = true ∧ ctxSize c = i ∧
             binary b = true ∧ size b = j ∧ t = plug c (r b) := by
  simp only [layer, List.mem_bind, List.mem_map, exactCtx_iff, exactPure_iff]
  constructor
  · rintro ⟨c, ⟨bc, sc⟩, b, ⟨bb, sb⟩, rfl⟩
    exact ⟨c, b, bc, sc, bb, sb, rfl⟩
  · rintro ⟨c, b, bc, sc, bb, sb, rfl⟩
    exact ⟨c, ⟨bc, sc⟩, b, ⟨bb, sb⟩, rfl⟩

theorem layer_nodup (i j : Nat) : (layer i j).Nodup := by
  unfold layer
  rw [List.Nodup, List.pairwise_bind]
  refine ⟨fun c _ => nodup_map_inj' (fun _ _ e => Tree.r.inj (plug_inj_tree e)) (exactPure_nodup j), ?_⟩
  have strengthen : ∀ (xs : List Ctx), xs.Pairwise (fun a b => a ≠ b) →
      (∀ c ∈ xs, ctxBinary c = true) →
      xs.Pairwise (fun a b => ctxBinary a = true ∧ ctxBinary b = true ∧ a ≠ b) := by
    intro xs hpw hb
    induction hpw with
    | nil => exact .nil
    | cons h _ ih =>
      refine .cons (fun b mb => ⟨hb _ (.head _), hb b (.tail _ mb), h b mb⟩)
        (ih (fun t mt => hb t (.tail _ mt)))
  refine List.Pairwise.imp ?_ (strengthen (exactCtx i) (exactCtx_nodup i)
    (fun c hc => (exactCtx_iff.mp hc).1))
  intro c1 c2 ⟨bc1, bc2, ne⟩ t1 m1 t2 m2 eq
  subst t2
  obtain ⟨b1, _, rfl⟩ := List.mem_map.mp m1
  obtain ⟨b2, _, h⟩ := List.mem_map.mp m2
  exact ne (plug_loop_inj bc2 bc1 h).1.symm

theorem layer_length (i j : Nat) : (layer i j).length = ctxCount i * catalan j := by
  rw [layer, length_bind_eq]
  have hm : (exactCtx i).map (fun c => ((exactPure j).map fun b => plug c (r b)).length) =
            (exactCtx i).map (fun _ => catalan j) := by
    apply List.map_congr_left
    intro _ _
    simp [catalan]
  rw [hm, listSum_map_const, exactCtx_length]

private theorem cuts_pure {t p q : Tree} (bt : binary t = true) (h : (p, q) ∈ cuts t) :
    binary p = true ∧ binary q = true ∧ ∃ k ∈ leafCtxs p, plug k q = t := by
  induction t generalizing p q with
  | x =>
    simp only [cuts, List.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, .hole, by simp [leafCtxs], rfl⟩
  | r => cases bt
  | s a b ha hb =>
    simp only [binary, Bool.and_eq_true] at bt
    simp only [cuts, List.mem_append, List.mem_cons, List.mem_map] at h
    rcases h with (he | ⟨⟨p', q'⟩, hm, he⟩) | ⟨⟨p', q'⟩, hm, he⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj he
      rw [e1, e2]
      exact ⟨rfl, by simp [binary, bt.1, bt.2], .hole, by simp [leafCtxs], rfl⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj he
      rw [← e1, ← e2]
      obtain ⟨bp, bq, k, hk, hp⟩ := ha bt.1 hm
      exact ⟨by simp [binary, bp, bt.2], bq, .left k b,
        List.mem_append.mpr (.inl (List.mem_map.mpr ⟨k, hk, rfl⟩)), by simp [plug, hp]⟩
    · obtain ⟨e1, e2⟩ := Prod.mk.inj he
      rw [← e1, ← e2]
      obtain ⟨bp, bq, k, hk, hp⟩ := hb bt.2 hm
      exact ⟨by simp [binary, bt.1, bp], bq, .right a k,
        List.mem_append.mpr (.inr (List.mem_map.mpr ⟨k, hk, rfl⟩)), by simp [plug, hp]⟩

/- 构造单个含循环模板在下方和上方的全部可能补全。 -/
private def ctxPlugSide : Ctx → Tree → List Ctx
  | .hole, _ => []
  | .left c b, q =>
    (ctxPlugSide c q).map (fun c' => .left c' b) ++
    (leafCtxs b).map (fun k => .left c (plug k q))
  | .right a c, q =>
    (leafCtxs a).map (fun k => .right (plug k q) c) ++
    (ctxPlugSide c q).map (fun c' => .right a c')

private theorem ctxPlugSide_length {c : Ctx} (hc : ctxBinary c = true) (q : Tree) :
    (ctxPlugSide c q).length = ctxSize c := by
  induction c with
  | hole => rfl
  | left c b ih =>
    simp only [ctxBinary, Bool.and_eq_true] at hc
    simp [ctxPlugSide, ih hc.1, leafCtxs_length hc.2, ctxSize]
    omega
  | right a c ih =>
    simp only [ctxBinary, Bool.and_eq_true] at hc
    simp [ctxPlugSide, ih hc.2, leafCtxs_length hc.1, ctxSize]
    omega

private def belowTargets (c : Ctx) (b : Tree) (e : Nat) : List Tree :=
  (exactPure e).bind fun q => (leafCtxs b).map fun k => plug c (r (plug k q))

private theorem belowTargets_length {c : Ctx} {b : Tree} (hb : binary b = true) (e : Nat) :
    (belowTargets c b e).length = (size b + 1) * catalan e := by
  rw [belowTargets, length_bind_eq]
  have hm : (exactPure e).map (fun q => ((leafCtxs b).map fun k => plug c (r (plug k q))).length) =
            (exactPure e).map (fun _ => size b + 1) := by
    apply List.map_congr_left
    intro _ _
    simp [leafCtxs_length hb]
  rw [hm, listSum_map_const, Nat.mul_comm]
  rfl

private def aboveTargets (c : Ctx) (b : Tree) (e : Nat) : List Tree :=
  (exactPure e).bind fun q =>
    ((ctxPlugSide c q).map fun c' => plug c' (r b)) ++
    ((leafCtxs q).map fun k => plug (ctxComp k c) (r b))

private theorem aboveTargets_length {c : Ctx} (hc : ctxBinary c = true) (b : Tree) (e : Nat) :
    (aboveTargets c b e).length = (ctxSize c + e + 1) * catalan e := by
  rw [aboveTargets, length_bind_eq]
  have hm : (exactPure e).map (fun q =>
      (((ctxPlugSide c q).map fun c' => plug c' (r b)) ++
       ((leafCtxs q).map fun k => plug (ctxComp k c) (r b))).length) =
      (exactPure e).map (fun _ => ctxSize c + e + 1) := by
    apply List.map_congr_left
    intro q hq
    obtain ⟨bq, sq⟩ := exactPure_iff.mp hq
    simp [List.length_append, ctxPlugSide_length hc, leafCtxs_length bq, sq]
    omega
  rw [hm, listSum_map_const, Nat.mul_comm]
  rfl

/- 双块切分主引理：任意单循环目标的一次切分留下含循环的一侧，
   必为原树本身、下方删去纯子树、或上方/侧支删去纯子树之一。 -/
private theorem leafCtxs_plug_x {k : Ctx} (hk : ctxBinary k = true) :
    k ∈ leafCtxs (plug k x) :=
  (leafCtxs_mem (by simp [plug_binary, hk, binary])).mpr ⟨hk, rfl⟩

private theorem side_one_loop {c : Ctx} {b : Tree} (hc : ctxBinary c = true) (hb : binary b = true)
    {z : Tree} (hz : z ∈ side (plug c (r b))) :
    ∃ cz bz, ctxBinary cz = true ∧ binary bz = true ∧ z = plug cz (r bz) ∧
      ((cz = c ∧ bz = b) ∨
       (cz = c ∧ size bz < size b ∧ plug c (r b) ∈ belowTargets cz bz (size b - size bz)) ∨
       (bz = b ∧ ctxSize cz < ctxSize c ∧ plug c (r b) ∈ aboveTargets cz bz (ctxSize c - ctxSize cz))) := by
  have aux : ∀ (c' : Ctx), ctxBinary c' = true →
      ∀ (p q : Tree), (p, q) ∈ cuts (plug c' (r b)) →
        (binary p = true ∧ ∃ c2 k, ctxBinary c2 = true ∧ ctxBinary k = true ∧
          q = plug c2 (r b) ∧ c' = ctxComp k c2) ∨
        (binary p = false ∧ ∃ c2 b2, ctxBinary c2 = true ∧ binary b2 = true ∧ p = plug c2 (r b2) ∧
          ((c2 = c' ∧ b2 = b) ∨
           (c2 = c' ∧ size b2 < size b ∧
             ∃ q' k, binary q' = true ∧ size q' = size b - size b2 ∧ k ∈ leafCtxs b2 ∧ plug k q' = b) ∨
           (b2 = b ∧ ctxSize c2 < ctxSize c' ∧
             ∃ q', binary q' = true ∧ size q' = ctxSize c' - ctxSize c2 ∧
               c' ∈ ctxPlugSide c2 q'))) := by
    intro c'
    induction c' with
    | hole =>
      intro _ p q hcut
      simp only [plug, cuts, List.mem_cons, List.mem_map] at hcut
      rcases hcut with he | ⟨⟨p', q'⟩, hm, he⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        exact .inl ⟨rfl, .hole, .hole, rfl, rfl, rfl, rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        obtain ⟨bp, bq, k, hk, hp⟩ := cuts_pure hb hm
        have hsz : size b = size p' + size q' := by
          have hk' := ((leafCtxs_mem bp).mp hk).2
          have e1 := congrArg size hp
          have e2 := congrArg size hk'
          rw [plug_size] at e1 e2
          rw [size] at e2
          omega
        by_cases hqz : size q' = 0
        · have eqq : q' = x := zero_tree hqz
          subst eqq
          have ep : p' = b := ((leafCtxs_mem bp).mp hk).2.symm.trans hp
          exact .inr ⟨by simp [binary], .hole, b, rfl, hb, by simp [plug, ep], .inl ⟨rfl, rfl⟩⟩
        · exact .inr ⟨by simp [binary], .hole, p', rfl, bp, rfl,
            .inr (.inl ⟨rfl, by omega, q', k, bq, by omega, hk, hp⟩)⟩
    | left c1 d ih =>
      intro hc' p q hcut
      simp only [ctxBinary, Bool.and_eq_true] at hc'
      simp only [plug, cuts, List.mem_append, List.mem_cons, List.mem_map] at hcut
      rcases hcut with (he | ⟨⟨p', q'⟩, hm, he⟩) | ⟨⟨p', q'⟩, hm, he⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj he
        rw [e1, e2]
        exact .inl ⟨rfl, .left c1 d, .hole, by simp [ctxBinary, hc'.1, hc'.2], rfl, rfl, rfl⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj he
        rw [← e1, ← e2]
        rcases ih hc'.1 p' q' hm with ⟨bp, c2, k, bc2, bk, hq, ec1⟩ | ⟨bp, c2, b2, bc2, bb2, hp, sub⟩
        · exact .inl ⟨by simp [binary, bp, hc'.2], c2, .left k d, bc2,
            by simp [ctxBinary, bk, hc'.2], hq, by simp [ctxComp, ec1]⟩
        · right
          refine ⟨by simp [binary, bp], .left c2 d, b2, by simp [ctxBinary, bc2, hc'.2], bb2, by simp [plug, hp], ?_⟩
          rcases sub with ⟨rfl, rfl⟩ | ⟨rfl, hlt, q1, k1, bq1, sq1, hk1, hpk⟩ |
            ⟨rfl, hlt, q1, bq1, sq1, hmem⟩
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr (.inl ⟨rfl, hlt, q1, k1, bq1, sq1, hk1, hpk⟩)
          · exact .inr (.inr ⟨rfl, by simp [ctxSize]; omega, q1, bq1, by simp [ctxSize]; omega,
              List.mem_append.mpr (.inl (List.mem_map.mpr ⟨c1, hmem, rfl⟩))⟩)
      · obtain ⟨e1, e2⟩ := Prod.mk.inj he
        rw [← e1, ← e2]
        obtain ⟨bp, bq, k, hk, hp⟩ := cuts_pure hc'.2 hm
        have hsz : size d = size p' + size q' := by
          have hk' := ((leafCtxs_mem bp).mp hk).2
          have e1' := congrArg size hp
          have e2' := congrArg size hk'
          rw [plug_size] at e1' e2'
          rw [size] at e2'
          omega
        by_cases hqz : size q' = 0
        · have eqq : q' = x := zero_tree hqz
          subst eqq
          have ep : p' = d := ((leafCtxs_mem bp).mp hk).2.symm.trans hp
          exact .inr ⟨by simp [binary, plug_binary], .left c1 d, b,
            by simp [ctxBinary, hc'.1, hc'.2], hb, by simp [plug, ep], .inl ⟨rfl, rfl⟩⟩
        · refine .inr ⟨by simp [binary, plug_binary], .left c1 p', b,
            by simp [ctxBinary, hc'.1, bp], hb, rfl, .inr (.inr ⟨rfl, ?_, q', bq, ?_, ?_⟩)⟩
          · simp [ctxSize]; omega
          · simp [ctxSize]; omega
          · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨k, hk, by simp [hp]⟩))
    | right a c1 ih =>
      intro hc' p q hcut
      simp only [ctxBinary, Bool.and_eq_true] at hc'
      simp only [plug, cuts, List.mem_append, List.mem_cons, List.mem_map] at hcut
      rcases hcut with (he | ⟨⟨p', q'⟩, hm, he⟩) | ⟨⟨p', q'⟩, hm, he⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj he
        rw [e1, e2]
        exact .inl ⟨rfl, .right a c1, .hole, by simp [ctxBinary, hc'.1, hc'.2], rfl, rfl, rfl⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj he
        rw [← e1, ← e2]
        obtain ⟨bp, bq, k, hk, hp⟩ := cuts_pure hc'.1 hm
        have hsz : size a = size p' + size q' := by
          have hk' := ((leafCtxs_mem bp).mp hk).2
          have e1' := congrArg size hp
          have e2' := congrArg size hk'
          rw [plug_size] at e1' e2'
          rw [size] at e2'
          omega
        by_cases hqz : size q' = 0
        · have eqq : q' = x := zero_tree hqz
          subst eqq
          have ep : p' = a := ((leafCtxs_mem bp).mp hk).2.symm.trans hp
          exact .inr ⟨by simp [binary, plug_binary], .right a c1, b,
            by simp [ctxBinary, hc'.1, hc'.2], hb, by simp [plug, ep], .inl ⟨rfl, rfl⟩⟩
        · refine .inr ⟨by simp [binary, plug_binary], .right p' c1, b,
            by simp [ctxBinary, bp, hc'.2], hb, rfl, .inr (.inr ⟨rfl, ?_, q', bq, ?_, ?_⟩)⟩
          · simp [ctxSize]; omega
          · simp [ctxSize]; omega
          · exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨k, hk, by simp [hp]⟩))
      · obtain ⟨e1, e2⟩ := Prod.mk.inj he
        rw [← e1, ← e2]
        rcases ih hc'.2 p' q' hm with ⟨bp, c2, k, bc2, bk, hq, ec1⟩ | ⟨bp, c2, b2, bc2, bb2, hp, sub⟩
        · exact .inl ⟨by simp [binary, hc'.1, bp], c2, .right a k, bc2,
            by simp [ctxBinary, hc'.1, bk], hq, by simp [ctxComp, ec1]⟩
        · right
          refine ⟨by simp [binary, bp], .right a c2, b2, by simp [ctxBinary, hc'.1, bc2], bb2, by simp [plug, hp], ?_⟩
          rcases sub with ⟨rfl, rfl⟩ | ⟨rfl, hlt, q1, k1, bq1, sq1, hk1, hpk⟩ |
            ⟨rfl, hlt, q1, bq1, sq1, hmem⟩
          · exact .inl ⟨rfl, rfl⟩
          · exact .inr (.inl ⟨rfl, hlt, q1, k1, bq1, sq1, hk1, hpk⟩)
          · exact .inr (.inr ⟨rfl, by simp [ctxSize]; omega, q1, bq1, by simp [ctxSize]; omega,
              List.mem_append.mpr (.inr (List.mem_map.mpr ⟨c1, hmem, rfl⟩))⟩)
  obtain ⟨⟨p, q⟩, hcut, rfl⟩ := List.mem_map.mp hz
  rcases aux c hc p q hcut with ⟨bp, c2, k, bc2, bk, rfl, ec⟩ | ⟨bp, c2, b2, bc2, bb2, rfl, sub⟩
  · simp only [bp, ↓reduceIte]
    refine ⟨c2, b, bc2, hb, rfl, ?_⟩
    by_cases hkz : ctxSize k = 0
    · have hkHole : k = .hole := by
        cases k with
        | hole => rfl
        | left _ _ => simp [ctxSize] at hkz
        | right _ _ => simp [ctxSize] at hkz
      subst hkHole
      exact .inl ⟨by simpa [ctxComp] using ec.symm, rfl⟩
    · have hsz : ctxSize c = ctxSize k + ctxSize c2 := by rw [ec, ctxComp_size]
      right; right
      refine ⟨rfl, by omega, ?_⟩
      simp only [aboveTargets, List.mem_bind, List.mem_append, List.mem_map]
      refine ⟨plug k x, exactPure_iff.mpr ⟨by simp [plug_binary, bk, binary],
        by rw [plug_size, size]; omega⟩, .inr ⟨k, leafCtxs_plug_x bk, by rw [ec]⟩⟩
  · simp only [bp, Bool.false_eq_true, ↓reduceIte]
    refine ⟨c2, b2, bc2, bb2, rfl, ?_⟩
    rcases sub with ⟨rfl, rfl⟩ | ⟨rfl, hlt, q1, k1, bq1, sq1, hk1, hpk⟩ |
      ⟨rfl, hlt, q1, bq1, sq1, hmem⟩
    · exact .inl ⟨rfl, rfl⟩
    · right; left
      refine ⟨rfl, hlt, ?_⟩
      simp only [belowTargets, List.mem_bind, List.mem_map]
      exact ⟨q1, exactPure_iff.mpr ⟨bq1, sq1⟩, k1, hk1, by rw [hpk]⟩
    · right; right
      refine ⟨rfl, hlt, ?_⟩
      simp only [aboveTargets, List.mem_bind, List.mem_append, List.mem_map]
      exact ⟨q1, exactPure_iff.mpr ⟨bq1, sq1⟩, .inl ⟨c, hmem, rfl⟩⟩

private theorem side_plug_binary {c : Ctx} {b : Tree} (hc : ctxBinary c = true) (hb : binary b = true)
    (hi : 1 ≤ ctxSize c) (hj : 1 ≤ size b) :
    ∀ z ∈ side (plug c (r b)), binary z = false ∧ 2 ≤ size z := by
  intro z hz
  obtain ⟨cz, bz, bcz, _, rfl, hcases⟩ := side_one_loop hc hb hz
  refine ⟨by rw [plug_binary, bcz]; simp [binary], ?_⟩
  rw [plug_size, size]
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

private theorem layer_test {d i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ d - 2) {t : Tree}
    (ht : t ∈ layer i (d - 1 - i)) : Test d t := by
  obtain ⟨c, b, bc, sc, bb, sb, rfl⟩ := layer_mem_iff.mp ht
  refine ⟨?_, ?_, side_plug_binary bc bb (by omega) (by omega)⟩
  · rw [plug_size, size, sc, sb]; omega
  · rw [plug_tips bc, tips, tips_binary bb, sc, sb]; omega

/- 四、整数缩放后的双计数下界。 -/
private def layerMax (d i : Nat) : Nat := max (ctxCount i) (catalan (d - 1 - i))

private def denom (d : Nat) : Nat := prodRangeFrom 1 (d - 2) (layerMax d)

private theorem denom_pos (d : Nat) : 0 < denom d :=
  prodRangeFrom_pos (fun _ _ _ => Nat.lt_of_lt_of_le (catalan_pos _) (Nat.le_max_right _ _))

private theorem layerMax_dvd_denom {d i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ d - 2) :
    layerMax d i ∣ denom d :=
  dvd_prodRangeFrom h1 (by omega)

private def layerWeight (d i : Nat) : Nat := denom d / layerMax d i

private theorem layerMax_mul_layerWeight {d i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ d - 2) :
    layerMax d i * layerWeight d i = denom d :=
  Nat.mul_div_cancel' (layerMax_dvd_denom h1 h2)

private theorem layer_total_weight {d i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ d - 2) :
    (layer i (d - 1 - i)).length * layerWeight d i =
    min (ctxCount i) (catalan (d - 1 - i)) * denom d := by
  rw [layer_length]
  have hminmax : ctxCount i * catalan (d - 1 - i) =
                 min (ctxCount i) (catalan (d - 1 - i)) * layerMax d i := by
    unfold layerMax
    by_cases h : ctxCount i ≤ catalan (d - 1 - i)
    · rw [Nat.min_eq_left h, Nat.max_eq_right h]
    · rw [Nat.min_eq_right (by omega), Nat.max_eq_left (by omega), Nat.mul_comm]
  rw [hminmax, Nat.mul_assoc, layerMax_mul_layerWeight h1 h2]

def hitWeight (d : Nat) (z : Tree) : Nat :=
  listSum ((List.range (d - 2)).map fun k =>
    let i := 1 + k
    ((layer i (d - 1 - i)).filter fun t => (side t).contains z).length * layerWeight d i)

private theorem listSum_single_le {xs : List Nat} {f : Nat → Nat} {k0 : Nat}
    (hzero : ∀ k ∈ xs, k ≠ k0 → f k = 0) (nd : xs.Nodup) :
    listSum (xs.map f) ≤ f k0 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    obtain ⟨hna, ndAs⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, listSum]
    by_cases ha : a = k0
    · subst a
      have hr : listSum (as.map f) = 0 := by
        have hle := listSum_le_of_forall as f (fun _ => 0) (fun b hb =>
          Nat.le_of_eq (hzero b (.tail _ hb) (fun e => hna (e ▸ hb))))
        rw [listSum_map_const, Nat.mul_zero] at hle
        omega
      omega
    · rw [hzero a (.head _) ha, Nat.zero_add]
      exact ih (fun b hb hne => hzero b (.tail _ hb) hne) ndAs

private theorem listSum_pair_le {xs : List Nat} {f : Nat → Nat} {k1 k2 : Nat}
    (hzero : ∀ k ∈ xs, k ≠ k1 → k ≠ k2 → f k = 0) (nd : xs.Nodup) :
    listSum (xs.map f) ≤ f k1 + f k2 := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    obtain ⟨hna, ndAs⟩ := List.nodup_cons.mp nd
    simp only [List.map_cons, listSum]
    by_cases h1 : a = k1
    · subst a
      have hr := listSum_single_le (xs := as) (f := f) (k0 := k2)
        (fun b hb hnb => hzero b (.tail _ hb) (fun e => hna (e ▸ hb)) hnb) ndAs
      omega
    · by_cases h2 : a = k2
      · subst a
        have hr := listSum_single_le (xs := as) (f := f) (k0 := k1)
          (fun b hb hnb => hzero b (.tail _ hb) hnb (fun e => hna (e ▸ hb))) ndAs
        omega
      · rw [hzero a (.head _) h1 h2, Nat.zero_add]
        exact ih (fun b hb hb1 hb2 => hzero b (.tail _ hb) hb1 hb2) ndAs

/- 算术核心：当 a, b, e ≥ 1 且 a + b + e ≥ 6 时，双侧模板的权重上界 ≤ 1；
   当 a + b + e ≥ 7（即 d ≥ 8）时严格 < 1。 -/
private theorem uv_bound {a b e : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) (he : 1 ≤ e)
    (hsum : 6 ≤ a + b + e) :
    (b + 1) * catalan e * max (ctxCount (a + e)) (catalan b) +
    (a + e + 1) * catalan e * max (ctxCount a) (catalan (b + e)) ≤
    max (ctxCount a) (catalan (b + e)) * max (ctxCount (a + e)) (catalan b) ∧
    (7 ≤ a + b + e →
    (b + 1) * catalan e * max (ctxCount (a + e)) (catalan b) +
    (a + e + 1) * catalan e * max (ctxCount a) (catalan (b + e)) <
    max (ctxCount a) (catalan (b + e)) * max (ctxCount (a + e)) (catalan b)) := by
  let WA := max (ctxCount a) (catalan (b + e))
  let WB := max (ctxCount (a + e)) (catalan b)
  have hWA_pos : 0 < WA := Nat.lt_of_lt_of_le (catalan_pos _) (Nat.le_max_right _ _)
  have hWB_pos : 0 < WB := Nat.lt_of_lt_of_le (catalan_pos _) (Nat.le_max_right _ _)
  have hWB_ge : ctxCount (a + e) ≤ WB := Nat.le_max_left _ _
  have hWA_ge : catalan (b + e) ≤ WA := Nat.le_max_right _ _
  have fromRat {p1 q1 p2 q2 : Nat} (hq1 : 0 < q1) (hq2 : 0 < q2)
      (hU : q1 * ((b + 1) * catalan e) ≤ p1 * WA)
      (hV : q2 * ((a + e + 1) * catalan e) ≤ p2 * WB)
      (hsum_le : p1 * q2 + p2 * q1 ≤ q1 * q2) :
      (b + 1) * catalan e * WB + (a + e + 1) * catalan e * WA ≤ WA * WB := by
    have t1 : (q1 * q2) * ((b + 1) * catalan e * WB) ≤ (p1 * q2) * (WA * WB) := by
      calc (q1 * q2) * ((b + 1) * catalan e * WB)
          = q2 * (q1 * ((b + 1) * catalan e)) * WB := by
            simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
        _ ≤ q2 * (p1 * WA) * WB :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU)
        _ = (p1 * q2) * (WA * WB) := by
            simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
    have t2 : (q1 * q2) * ((a + e + 1) * catalan e * WA) ≤ (p2 * q1) * (WA * WB) := by
      calc (q1 * q2) * ((a + e + 1) * catalan e * WA)
          = q1 * (q2 * ((a + e + 1) * catalan e)) * WA := by
            simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
        _ ≤ q1 * (p2 * WB) * WA :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hV)
        _ = (p2 * q1) * (WA * WB) := by
            simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
    have tot := Nat.add_le_add t1 t2
    rw [← Nat.mul_add, ← Nat.add_mul] at tot
    exact Nat.le_of_mul_le_mul_left
      (Nat.le_trans tot (Nat.mul_le_mul_right _ hsum_le)) (Nat.mul_pos hq1 hq2)
  have fromRatLt {p1 q1 p2 q2 : Nat} (_ : 0 < q1) (_ : 0 < q2)
      (hU : q1 * ((b + 1) * catalan e) ≤ p1 * WA)
      (hV : q2 * ((a + e + 1) * catalan e) ≤ p2 * WB)
      (hsum_lt : p1 * q2 + p2 * q1 < q1 * q2) :
      (b + 1) * catalan e * WB + (a + e + 1) * catalan e * WA < WA * WB := by
    have t1 : (q1 * q2) * ((b + 1) * catalan e * WB) ≤ (p1 * q2) * (WA * WB) := by
      calc (q1 * q2) * ((b + 1) * catalan e * WB)
          = q2 * (q1 * ((b + 1) * catalan e)) * WB := by
            simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
        _ ≤ q2 * (p1 * WA) * WB :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hU)
        _ = (p1 * q2) * (WA * WB) := by
            simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
    have t2 : (q1 * q2) * ((a + e + 1) * catalan e * WA) ≤ (p2 * q1) * (WA * WB) := by
      calc (q1 * q2) * ((a + e + 1) * catalan e * WA)
          = q1 * (q2 * ((a + e + 1) * catalan e)) * WA := by
            simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
        _ ≤ q1 * (p2 * WB) * WA :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hV)
        _ = (p2 * q1) * (WA * WB) := by
            simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
    have tot := Nat.add_le_add t1 t2
    rw [← Nat.mul_add, ← Nat.add_mul] at tot
    exact Nat.lt_of_mul_lt_mul_left
      (Nat.lt_of_le_of_lt tot (Nat.mul_lt_mul_of_pos_right hsum_lt (Nat.mul_pos hWA_pos hWB_pos)))
  have hU_mono (b0 : Nat) (h0 : 1 ≤ b0) (hle : b0 ≤ b) :
      catalan (b0 + e) * ((b + 1) * catalan e) ≤ ((b0 + 1) * catalan e) * WA := by
    have bm := below_ratio_mono h0 hle he
    calc catalan (b0 + e) * ((b + 1) * catalan e)
        = catalan e * ((b + 1) * catalan (b0 + e)) := by
          simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
      _ ≤ catalan e * ((b0 + 1) * catalan (b + e)) := Nat.mul_le_mul_left _ bm
      _ = ((b0 + 1) * catalan e) * catalan (b + e) := by
          simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
      _ ≤ ((b0 + 1) * catalan e) * WA := Nat.mul_le_mul_left _ hWA_ge
  have hV_mono (a0 : Nat) (hle : a0 ≤ a) :
      catalan (a0 + e) * ((a + e + 1) * catalan e) ≤ catalan e * WB := by
    have cm := catalan_mono (show a0 + e ≤ a + e by omega)
    calc catalan (a0 + e) * ((a + e + 1) * catalan e)
        = catalan e * ((a + e + 1) * catalan (a0 + e)) := by
          simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
      _ ≤ catalan e * ((a + e + 1) * catalan (a + e)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ cm)
      _ ≤ catalan e * WB := Nat.mul_le_mul_left _ hWB_ge
  by_cases he4 : 4 ≤ e
  · have hU1 := hU_mono 1 (Nat.le_refl 1) hb
    have hV1 := hV_mono 1 ha
    rw [show 1 + e = e + 1 by omega] at hU1 hV1
    have h3 : 3 * catalan e ≤ catalan (e + 1) := catalan_three_le he4
    have hsum_le : (2 * catalan e) * catalan (e + 1) + catalan e * catalan (e + 1) ≤
        catalan (e + 1) * catalan (e + 1) := by
      have hfactor : (2 * catalan e) * catalan (e + 1) + catalan e * catalan (e + 1) =
          (3 * catalan e) * catalan (e + 1) := by
        rw [← Nat.add_mul]
        congr 1
        omega
      rw [hfactor]
      exact Nat.mul_le_mul_right _ h3
    refine ⟨fromRat (catalan_pos _) (catalan_pos _) hU1 hV1 hsum_le, fun h7 => ?_⟩
    by_cases he5 : 5 ≤ e
    · have h3lt := catalan_three_lt he5
      have hsum_lt : (2 * catalan e) * catalan (e + 1) + catalan e * catalan (e + 1) <
          catalan (e + 1) * catalan (e + 1) := by
        have hfactor : (2 * catalan e) * catalan (e + 1) + catalan e * catalan (e + 1) =
            (3 * catalan e) * catalan (e + 1) := by
          rw [← Nat.add_mul]
          congr 1
          omega
        rw [hfactor]
        exact Nat.mul_lt_mul_of_pos_right h3lt (catalan_pos _)
      exact fromRatLt (catalan_pos _) (catalan_pos _) hU1 hV1 hsum_lt
    · have heq4 : e = 4 := by omega
      subst heq4
      by_cases hb2 : 2 ≤ b
      · have hU2 := hU_mono 2 (by omega) hb2
        rw [show 2 + 4 = 6 from rfl, catalan_six, catalan_four] at hU2
        have hV4 := hV1
        rw [show 4 + 1 = 5 from rfl, catalan_five, catalan_four] at hV4
        exact fromRatLt (by omega) (by omega) hU2 hV4 (by decide)
      · have ha2 : 2 ≤ a := by omega
        have hU4 := hU1
        rw [show 4 + 1 = 5 from rfl, catalan_five, catalan_four] at hU4
        have hV2 := hV_mono 2 ha2
        rw [show 2 + 4 = 6 from rfl, catalan_six, catalan_four] at hV2
        exact fromRatLt (by omega) (by omega) hU4 hV2 (by decide)
  · have hcases : e = 3 ∨ e = 2 ∨ e = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · by_cases hb2 : 2 ≤ b
      · have hU := hU_mono 2 (by omega) hb2
        have hV := hV_mono 1 ha
        rw [show 2 + 3 = 5 from rfl, catalan_five, catalan_three] at hU
        rw [show 1 + 3 = 4 from rfl, catalan_four, catalan_three] at hV
        have h := fromRatLt (by omega) (by omega) hU hV (by decide)
        exact ⟨Nat.le_of_lt h, fun _ => h⟩
      · have hU := hU_mono 1 (by omega) hb
        have hV := hV_mono 2 (by omega)
        rw [show 1 + 3 = 4 from rfl, catalan_four, catalan_three] at hU
        rw [show 2 + 3 = 5 from rfl, catalan_five, catalan_three] at hV
        have h := fromRatLt (by omega) (by omega) hU hV (by decide)
        exact ⟨Nat.le_of_lt h, fun _ => h⟩
    · by_cases hb2 : 2 ≤ b
      · have hU := hU_mono 2 (by omega) hb2
        have hV := hV_mono 1 ha
        rw [show 2 + 2 = 4 from rfl, catalan_four, catalan_two] at hU
        rw [show 1 + 2 = 3 from rfl, catalan_three, catalan_two] at hV
        have h := fromRatLt (by omega) (by omega) hU hV (by decide)
        exact ⟨Nat.le_of_lt h, fun _ => h⟩
      · have hU := hU_mono 1 (by omega) hb
        have hV := hV_mono 3 (by omega)
        rw [show 1 + 2 = 3 from rfl, catalan_three, catalan_two] at hU
        rw [show 3 + 2 = 5 from rfl, catalan_five, catalan_two] at hV
        have h := fromRatLt (by omega) (by omega) hU hV (by decide)
        exact ⟨Nat.le_of_lt h, fun _ => h⟩
    · by_cases hb3 : 3 ≤ b
      · have hU := hU_mono 3 (by omega) hb3
        have hV := hV_mono 1 ha
        rw [show 3 + 1 = 4 from rfl, catalan_four, catalan_one] at hU
        rw [show 1 + 1 = 2 from rfl, catalan_two, catalan_one] at hV
        have h := fromRatLt (by omega) (by omega) hU hV (by decide)
        exact ⟨Nat.le_of_lt h, fun _ => h⟩
      · by_cases hb2 : b = 2
        · subst hb2
          have hU := hU_mono 2 (by omega) (Nat.le_refl 2)
          have hV := hV_mono 3 (by omega)
          rw [show 2 + 1 = 3 from rfl, catalan_three, catalan_one] at hU
          rw [show 3 + 1 = 4 from rfl, catalan_four, catalan_one] at hV
          have h := fromRatLt (by omega) (by omega) hU hV (by decide)
          exact ⟨Nat.le_of_lt h, fun _ => h⟩
        · have hb1 : b = 1 := by omega
          subst hb1
          have ha4 : 4 ≤ a := by omega
          have hAa : 70 ≤ WA := by
            have h70 : ctxCount 4 = 70 := by simp [ctxCount, catalan_four]
            have hle : ctxCount 4 ≤ ctxCount a := by
              by_cases he : a = 4
              · rw [he]; exact Nat.le_refl _
              · exact Nat.le_of_lt (ctxCount_strict_mono (by omega))
            have hmax : ctxCount a ≤ WA := Nat.le_max_left _ _
            omega
          have hU : 70 * ((1 + 1) * catalan 1) ≤ 2 * WA := by
            rw [catalan_one]; omega
          have hV := hV_mono 4 ha4
          rw [show 4 + 1 = 5 from rfl, catalan_five, catalan_one] at hV
          have h := fromRatLt (by omega) (by omega) hU hV (by decide)
          exact ⟨Nat.le_of_lt h, fun _ => h⟩

private theorem layer_term_zero {d i : Nat} {z : Tree}
    (h : ∀ t ∈ layer i (d - 1 - i), z ∉ side t) :
    ((layer i (d - 1 - i)).filter fun t => (side t).contains z).length * layerWeight d i = 0 := by
  have he : (layer i (d - 1 - i)).filter (fun t => (side t).contains z) = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [listSum_filter_eq_sum_ite]
    have hle := listSum_le_of_forall (layer i (d - 1 - i))
      (fun t => if (side t).contains z then 1 else 0) (fun _ => 0)
      (fun t mt => by
        have hnot := h t mt
        have hf : (side t).contains z = false := by
          cases hc : (side t).contains z with
          | false => rfl
          | true =>
            exfalso
            exact hnot (by simpa using hc)
        simp only [hf]; exact Nat.le_refl _)
    rw [listSum_map_const, Nat.mul_zero] at hle
    omega
  rw [he]; exact Nat.zero_mul _

private theorem hitWeight_eq_zero {d : Nat} {z : Tree}
    (h : ∀ i, 1 ≤ i → i ≤ d - 2 → ∀ t ∈ layer i (d - 1 - i), z ∉ side t) :
    hitWeight d z = 0 := by
  unfold hitWeight
  have h0 := listSum_le_of_forall (List.range (d - 2))
    (fun k => let i := 1 + k; ((layer i (d - 1 - i)).filter fun t => (side t).contains z).length * layerWeight d i)
    (fun _ => 0)
    (fun k hk => by
      have hk' := List.mem_range.mp hk
      exact Nat.le_of_eq (layer_term_zero (h (1 + k) (by omega) (by omega))))
  have h0z : listSum ((List.range (d - 2)).map (fun _ => 0)) = 0 := by
    rw [listSum_map_const, Nat.mul_zero]
  exact Nat.eq_zero_of_le_zero (h0z ▸ h0)

private theorem hitWeight_bound_core {d : Nat} (hd : 7 ≤ d) (z : Tree) :
    hitWeight d z ≤ denom d ∧
    (8 ≤ d → hitWeight d z = denom d →
      (∃ b, binary b = true ∧ 1 ≤ size b ∧ size b ≤ d - 2 ∧ z = r b ∧
        catalan (size b) ≤ ctxCount (d - 1 - size b)) ∨
      (∃ c, ctxBinary c = true ∧ 1 ≤ ctxSize c ∧ ctxSize c ≤ d - 2 ∧ z = plug c (r x) ∧
        ctxCount (ctxSize c) ≤ catalan (d - 1 - ctxSize c))) ∧
    (8 ≤ d →
      (¬ ∃ b, binary b = true ∧ 1 ≤ size b ∧ size b ≤ d - 2 ∧ z = r b) →
      (¬ ∃ c, ctxBinary c = true ∧ 1 ≤ ctxSize c ∧ ctxSize c ≤ d - 2 ∧ z = plug c (r x)) →
      hitWeight d z < denom d) := by
  have hD := denom_pos d
  by_cases h1loop : ∃ c b, ctxBinary c = true ∧ binary b = true ∧ z = plug c (r b)
  · obtain ⟨cz, bz, bcz, bbz, rfl⟩ := h1loop
    let a := ctxSize cz
    let b := size bz
    -- Helper: any hit in layer (i, d-1-i) decomposes via side_one_loop & plug_loop_inj
    have hitDecomp (i : Nat) (h1 : 1 ≤ i) (h2 : i ≤ d - 2) {t : Tree}
        (ht : t ∈ layer i (d - 1 - i)) (hz : plug cz (r bz) ∈ side t) :
        (a = i ∧ b = d - 1 - i ∧ t = plug cz (r bz)) ∨
        (a = i ∧ b < d - 1 - i ∧ t ∈ belowTargets cz bz (d - 1 - i - b)) ∨
        (b = d - 1 - i ∧ a < i ∧ t ∈ aboveTargets cz bz (i - a)) := by
      obtain ⟨ct, bt, bct, sct, bbt, sbt, rfl⟩ := layer_mem_iff.mp ht
      obtain ⟨c', b', bc', _, eq, hcases⟩ := side_one_loop bct bbt hz
      obtain ⟨ec, eb⟩ := plug_loop_inj bcz bc' eq
      subst ec eb
      rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, hlt, hin⟩ | ⟨rfl, hlt, hin⟩
      · exact .inl ⟨sct, sbt, rfl⟩
      · exact .inr (.inl ⟨sct, by omega, by simpa [sbt] using hin⟩)
      · exact .inr (.inr ⟨sbt, by omega, by simpa [sct] using hin⟩)
    -- Case split on a, b, and e = d - 1 - a - b
    by_cases hbig : d - 1 < a + b
    · have hzero : hitWeight d (plug cz (r bz)) = 0 := by
        unfold hitWeight
        have hle := listSum_le_of_forall (List.range (d - 2))
          (fun k => ((layer (1 + k) (d - 1 - (1 + k))).filter fun t =>
            (side t).contains (plug cz (r bz))).length * layerWeight d (1 + k))
          (fun _ => 0)
          (fun k hk => by
            have _ := List.mem_range.mp hk
            exact Nat.le_of_eq (layer_term_zero (d := d) (i := 1 + k) (z := plug cz (r bz))
              (fun t ht hz => by
                rcases hitDecomp (1 + k) (by omega) (by omega) ht hz with
                  ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega)))
        have h0z : listSum ((List.range (d - 2)).map (fun _ => 0)) = 0 := by
          rw [listSum_map_const, Nat.mul_zero]
        exact Nat.eq_zero_of_le_zero (h0z ▸ hle)
      refine ⟨by omega, fun _ he => by omega, fun _ _ _ => by omega⟩
    · let e := d - 1 - a - b
      have hsum : a + b + e = d - 1 := by omega
      by_cases he0 : e = 0
      · -- Single-target full-size pattern: weight ≤ D / max(A_a, C_b) < D
        have hle : hitWeight d (plug cz (r bz)) ≤
            ((layer a (d - 1 - a)).filter fun t => (side t).contains (plug cz (r bz))).length *
            layerWeight d a := by
          by_cases ha0 : a = 0
          · have hzero : hitWeight d (plug cz (r bz)) = 0 :=
              hitWeight_eq_zero (fun i h1 h2 t ht hz => by
                rcases hitDecomp i h1 h2 ht hz with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega)
            rw [hzero]; exact Nat.zero_le _
          · unfold hitWeight
            have hs := listSum_single_le (xs := List.range (d - 2))
              (f := fun k => ((layer (1 + k) (d - 1 - (1 + k))).filter fun t =>
                (side t).contains (plug cz (r bz))).length * layerWeight d (1 + k))
              (k0 := a - 1)
              (fun k hk hne => by
                have _ := List.mem_range.mp hk
                exact layer_term_zero (fun t ht hz => by
                  rcases hitDecomp (1 + k) (by omega) (by omega) ht hz with
                    ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> omega))
              (List.nodup_range _)
            have : 1 + (a - 1) = a := by omega
            simpa [this] using hs
        have hlt : hitWeight d (plug cz (r bz)) < denom d := by
          by_cases ha0 : a = 0
          · have hzero : hitWeight d (plug cz (r bz)) = 0 :=
              hitWeight_eq_zero (fun i h1 h2 t ht hz => by
                rcases hitDecomp i h1 h2 ht hz with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega)
            omega
          · by_cases hb0 : b = 0
            · have hzero : hitWeight d (plug cz (r bz)) = 0 :=
                hitWeight_eq_zero (fun i h1 h2 t ht hz => by
                  rcases hitDecomp i h1 h2 ht hz with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> omega)
              omega
            · have hcnt : ((layer a (d - 1 - a)).filter fun t => (side t).contains (plug cz (r bz))).length ≤ 1 := by
                have := filter_length_le_of_nodup (layer a (d - 1 - a)) (layer_nodup a (d - 1 - a))
                  (fun t => (side t).contains (plug cz (r bz))) [plug cz (r bz)]
                  (fun t mt pt => by
                    have hz := List.mem_of_elem_eq_true pt
                    rcases hitDecomp a (by omega) (by omega) mt hz with ⟨_, _, rfl⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
                    · exact .head _
                    · omega
                    · omega)
                simpa using this
              have hW2 : 2 ≤ layerMax d a := by
                have hA : 2 ≤ ctxCount a := by
                  unfold ctxCount
                  have : 1 ≤ catalan a := catalan_pos a
                  have : 2 * 1 ≤ (a + 1) * catalan a := Nat.mul_le_mul (by omega) this
                  omega
                exact Nat.le_trans hA (Nat.le_max_left _ _)
              have hmul := layerMax_mul_layerWeight (d := d) (i := a) (by omega) (by omega)
              have hw_pos : 0 < layerWeight d a := by
                by_cases hz : layerWeight d a = 0
                · rw [hz, Nat.mul_zero] at hmul; omega
                · omega
              have hltW : layerWeight d a < denom d := by
                calc layerWeight d a = 1 * layerWeight d a := (Nat.one_mul _).symm
                  _ < 2 * layerWeight d a := Nat.mul_lt_mul_of_pos_right (by omega) hw_pos
                  _ ≤ layerMax d a * layerWeight d a := Nat.mul_le_mul_right _ hW2
                  _ = denom d := hmul
              have hstep : ((layer a (d - 1 - a)).filter fun t => (side t).contains (plug cz (r bz))).length *
                  layerWeight d a ≤ layerWeight d a := by
                simpa using Nat.mul_le_mul_right (layerWeight d a) hcnt
              omega
        exact ⟨Nat.le_of_lt hlt, fun _ he => by omega, fun _ _ _ => hlt⟩
      · -- e ≥ 1
        by_cases ha0 : a = 0
        · by_cases hb0 : b = 0
          · -- z = r x: never hits any layer (i, d-1-i) with i ≥ 1 and d-1-i ≥ 1
            have hzero : hitWeight d (plug cz (r bz)) = 0 :=
              hitWeight_eq_zero (fun i h1 h2 t ht hz => by
                rcases hitDecomp i h1 h2 ht hz with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega)
            exact ⟨by omega, fun _ he => by omega, fun _ _ _ => by omega⟩
          · -- One-sided outer rule: z = r bz, 1 ≤ b ≤ d - 2, hits only layer (e, b)
            have hczHole : cz = .hole := by
              cases cz with
              | hole => rfl
              | left _ _ => simp [a, ctxSize] at ha0
              | right _ _ => simp [a, ctxSize] at ha0
            have hzEq : plug cz (r bz) = r bz := by rw [hczHole]; rfl
            have heRange : 1 ≤ e ∧ e ≤ d - 2 := by omega
            have hle : hitWeight d (plug cz (r bz)) ≤
                ((layer e (d - 1 - e)).filter fun t => (side t).contains (plug cz (r bz))).length *
                layerWeight d e := by
              unfold hitWeight
              have hs := listSum_single_le (xs := List.range (d - 2))
                (f := fun k => ((layer (1 + k) (d - 1 - (1 + k))).filter fun t =>
                  (side t).contains (plug cz (r bz))).length * layerWeight d (1 + k))
                (k0 := e - 1)
                (fun k hk hne => by
                  have _ := List.mem_range.mp hk
                  exact layer_term_zero (fun t ht hz => by
                    rcases hitDecomp (1 + k) (by omega) (by omega) ht hz with
                      ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega))
                (List.nodup_range _)
              have : 1 + (e - 1) = e := by omega
              simpa [this] using hs
            have hcnt : ((layer e (d - 1 - e)).filter fun t => (side t).contains (plug cz (r bz))).length ≤
                ctxCount e := by
              have hsub := filter_length_le_of_nodup (layer e (d - 1 - e)) (layer_nodup e (d - 1 - e))
                (fun t => (side t).contains (plug cz (r bz))) (aboveTargets cz bz e)
                (fun t mt pt => by
                  have hz : plug cz (r bz) ∈ side t := by simpa using pt
                  rcases hitDecomp e heRange.1 heRange.2 mt hz with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hin⟩
                  · omega
                  · omega
                  · have : e - a = e := by omega
                    rw [this] at hin; exact hin)
              rw [aboveTargets_length bcz bz e] at hsub
              have hsimp : (ctxSize cz + e + 1) * catalan e = ctxCount e := by
                have hae : ctxSize cz = 0 := ha0
                simp [hae, ctxCount]
              exact hsimp ▸ hsub
            have hmul : hitWeight d (plug cz (r bz)) ≤ ctxCount e * layerWeight d e :=
              Nat.le_trans hle (Nat.mul_le_mul_right _ hcnt)
            have hmax := layerMax_mul_layerWeight (d := d) (i := e) heRange.1 heRange.2
            have hw_le : hitWeight d (plug cz (r bz)) ≤ denom d :=
              Nat.le_trans hmul (hmax ▸ Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
            refine ⟨hw_le, fun _ heq => ?_, fun _ hnoR _ => ?_⟩
            · left
              refine ⟨bz, bbz, by omega, by omega, hzEq, ?_⟩
              have hw_pos : 0 < layerWeight d e := by
                by_cases hz : layerWeight d e = 0
                · rw [hz, Nat.mul_zero] at hmax; omega
                · omega
              have hmaxEq : layerMax d e = ctxCount e := by
                have h1 : ctxCount e * layerWeight d e = layerMax d e * layerWeight d e :=
                  Nat.le_antisymm
                    (Nat.mul_le_mul_right _ (Nat.le_max_left _ _))
                    (by rw [hmax, ← heq]; exact hmul)
                exact Nat.le_antisymm
                  (le_of_mul_le_mul_right' (Nat.le_of_eq h1.symm) hw_pos)
                  (Nat.le_max_left _ _)
              have hcb : catalan b ≤ ctxCount e := by
                have : catalan (d - 1 - e) ≤ layerMax d e := Nat.le_max_right _ _
                have heqB : d - 1 - e = b := by omega
                rw [heqB, hmaxEq] at this
                exact this
              have heqB : d - 1 - size bz = e := by omega
              rw [heqB]
              exact hcb
            · exact (hnoR ⟨bz, bbz, by omega, by omega, hzEq⟩).elim
        · -- a ≥ 1
          by_cases hb0 : b = 0
          · -- One-sided inner rule: z = plug cz (r x), 1 ≤ a ≤ d - 2, hits only layer (a, e)
            have hbzX : bz = x := zero_tree hb0
            have hzEq : plug cz (r bz) = plug cz (r x) := by rw [hbzX]
            have haRange : 1 ≤ a ∧ a ≤ d - 2 := by omega
            have hle : hitWeight d (plug cz (r bz)) ≤
                ((layer a (d - 1 - a)).filter fun t => (side t).contains (plug cz (r bz))).length *
                layerWeight d a := by
              unfold hitWeight
              have hs := listSum_single_le (xs := List.range (d - 2))
                (f := fun k => ((layer (1 + k) (d - 1 - (1 + k))).filter fun t =>
                  (side t).contains (plug cz (r bz))).length * layerWeight d (1 + k))
                (k0 := a - 1)
                (fun k hk hne => by
                  have _ := List.mem_range.mp hk
                  exact layer_term_zero (fun t ht hz => by
                    rcases hitDecomp (1 + k) (by omega) (by omega) ht hz with
                      ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega))
                (List.nodup_range _)
              have : 1 + (a - 1) = a := by omega
              simpa [this] using hs
            have hcnt : ((layer a (d - 1 - a)).filter fun t => (side t).contains (plug cz (r bz))).length ≤
                catalan e := by
              have hsub := filter_length_le_of_nodup (layer a (d - 1 - a)) (layer_nodup a (d - 1 - a))
                (fun t => (side t).contains (plug cz (r bz))) (belowTargets cz bz e)
                (fun t mt pt => by
                  have hz : plug cz (r bz) ∈ side t := by simpa using pt
                  rcases hitDecomp a haRange.1 haRange.2 mt hz with ⟨_, _, _⟩ | ⟨_, _, hin⟩ | ⟨_, _, _⟩
                  · omega
                  · have : d - 1 - a - b = e := by omega
                    rw [this] at hin; exact hin
                  · omega)
              rw [belowTargets_length bbz e] at hsub
              have hsimp : (size bz + 1) * catalan e = catalan e := by
                have hbe : size bz = 0 := hb0
                simp [hbe]
              exact hsimp ▸ hsub
            have hmul : hitWeight d (plug cz (r bz)) ≤ catalan e * layerWeight d a :=
              Nat.le_trans hle (Nat.mul_le_mul_right _ hcnt)
            have hmax := layerMax_mul_layerWeight (d := d) (i := a) haRange.1 haRange.2
            have hw_le : hitWeight d (plug cz (r bz)) ≤ denom d := by
              have : catalan e * layerWeight d a ≤ layerMax d a * layerWeight d a :=
                Nat.mul_le_mul_right _ (by
                  have heq : d - 1 - a = e := by omega
                  unfold layerMax; rw [heq]; exact Nat.le_max_right _ _)
              omega
            refine ⟨hw_le, fun _ heq => ?_, fun _ _ hnoI => ?_⟩
            · right
              refine ⟨cz, bcz, by omega, by omega, hzEq, ?_⟩
              have hw_pos : 0 < layerWeight d a := by
                by_cases hz : layerWeight d a = 0
                · rw [hz, Nat.mul_zero] at hmax; omega
                · omega
              have hmaxEq : layerMax d a = catalan e := by
                have h1 : catalan e * layerWeight d a = layerMax d a * layerWeight d a :=
                  Nat.le_antisymm
                    (Nat.mul_le_mul_right _ (by
                      have heqA : d - 1 - a = e := by omega
                      unfold layerMax; rw [heqA]; exact Nat.le_max_right _ _))
                    (by rw [hmax, ← heq]; exact hmul)
                exact Nat.le_antisymm
                  (le_of_mul_le_mul_right' (Nat.le_of_eq h1.symm) hw_pos)
                  (by
                    have heqA : d - 1 - a = e := by omega
                    unfold layerMax; rw [heqA]; exact Nat.le_max_right _ _)
              have hca : ctxCount a ≤ catalan e := by
                have : ctxCount a ≤ layerMax d a := Nat.le_max_left _ _
                rw [hmaxEq] at this
                exact this
              simpa [show d - 1 - a = e by omega] using hca
            · exact (hnoI ⟨cz, bcz, by omega, by omega, hzEq⟩).elim
          · -- Genuinely two-sided mixed pattern: a ≥ 1, b ≥ 1, e ≥ 1
            have haRange : 1 ≤ a ∧ a ≤ d - 2 := by omega
            have h2Range : 1 ≤ a + e ∧ a + e ≤ d - 2 := by omega
            have hpair : hitWeight d (plug cz (r bz)) ≤
                ((layer a (d - 1 - a)).filter fun t => (side t).contains (plug cz (r bz))).length *
                  layerWeight d a +
                ((layer (a + e) (d - 1 - (a + e))).filter fun t => (side t).contains (plug cz (r bz))).length *
                  layerWeight d (a + e) := by
              unfold hitWeight
              have hp := listSum_pair_le (xs := List.range (d - 2))
                (f := fun k => ((layer (1 + k) (d - 1 - (1 + k))).filter fun t =>
                  (side t).contains (plug cz (r bz))).length * layerWeight d (1 + k))
                (k1 := a - 1) (k2 := a + e - 1)
                (fun k hk hn1 hn2 => by
                  have _ := List.mem_range.mp hk
                  exact layer_term_zero (fun t ht hz => by
                    rcases hitDecomp (1 + k) (by omega) (by omega) ht hz with
                      ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega))
                (List.nodup_range _)
              have e1 : 1 + (a - 1) = a := by omega
              have e2 : 1 + (a + e - 1) = a + e := by omega
              simpa [e1, e2] using hp
            have hcnt1 : ((layer a (d - 1 - a)).filter fun t => (side t).contains (plug cz (r bz))).length ≤
                (b + 1) * catalan e := by
              have hsub := filter_length_le_of_nodup (layer a (d - 1 - a)) (layer_nodup a (d - 1 - a))
                (fun t => (side t).contains (plug cz (r bz))) (belowTargets cz bz e)
                (fun t mt pt => by
                  have hz := List.mem_of_elem_eq_true pt
                  rcases hitDecomp a haRange.1 haRange.2 mt hz with ⟨_, _, _⟩ | ⟨_, _, hin⟩ | ⟨_, _, _⟩
                  · omega
                  · have : d - 1 - a - b = e := by omega
                    rw [this] at hin; exact hin
                  · omega)
              rw [belowTargets_length bbz e] at hsub
              exact hsub
            have hcnt2 : ((layer (a + e) (d - 1 - (a + e))).filter fun t => (side t).contains (plug cz (r bz))).length ≤
                (a + e + 1) * catalan e := by
              have hsub := filter_length_le_of_nodup (layer (a + e) (d - 1 - (a + e))) (layer_nodup (a + e) (d - 1 - (a + e)))
                (fun t => (side t).contains (plug cz (r bz))) (aboveTargets cz bz e)
                (fun t mt pt => by
                  have hz := List.mem_of_elem_eq_true pt
                  rcases hitDecomp (a + e) h2Range.1 h2Range.2 mt hz with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hin⟩
                  · omega
                  · omega
                  · have : a + e - a = e := by omega
                    rw [this] at hin; exact hin)
              rw [aboveTargets_length bcz bz e] at hsub
              exact hsub
            have hWA_eq : layerMax d a = max (ctxCount a) (catalan (b + e)) := by
              simp [layerMax, show d - 1 - a = b + e by omega]
            have hWB_eq : layerMax d (a + e) = max (ctxCount (a + e)) (catalan b) := by
              simp [layerMax, show d - 1 - (a + e) = b by omega]
            have hm1 := layerMax_mul_layerWeight (d := d) (i := a) haRange.1 haRange.2
            have hm2 := layerMax_mul_layerWeight (d := d) (i := a + e) h2Range.1 h2Range.2
            have hscale : (layerMax d a * layerMax d (a + e)) * hitWeight d (plug cz (r bz)) ≤
                ((b + 1) * catalan e * layerMax d (a + e) +
                 (a + e + 1) * catalan e * layerMax d a) * denom d := by
              have hsum1 := Nat.le_trans hpair (Nat.add_le_add
                (Nat.mul_le_mul_right _ hcnt1) (Nat.mul_le_mul_right _ hcnt2))
              have hmul := Nat.mul_le_mul_left (layerMax d a * layerMax d (a + e)) hsum1
              have hR : (layerMax d a * layerMax d (a + e)) *
                  ((b + 1) * catalan e * layerWeight d a + (a + e + 1) * catalan e * layerWeight d (a + e)) =
                  ((b + 1) * catalan e * layerMax d (a + e) +
                   (a + e + 1) * catalan e * layerMax d a) * denom d := by
                have h1 : (layerMax d a * layerMax d (a + e)) * ((b + 1) * catalan e * layerWeight d a) =
                    (b + 1) * catalan e * layerMax d (a + e) * denom d := by
                  rw [← hm1]; simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
                have h2 : (layerMax d a * layerMax d (a + e)) * ((a + e + 1) * catalan e * layerWeight d (a + e)) =
                    (a + e + 1) * catalan e * layerMax d a * denom d := by
                  rw [← hm2]; simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
                rw [Nat.mul_add, h1, h2, ← Nat.add_mul _ _ (denom d)]
              exact hR ▸ hmul
            have huv := uv_bound (a := a) (b := b) (e := e) (by omega) (by omega) (by omega) (by omega)
            rw [← hWA_eq, ← hWB_eq] at huv
            have hposProd : 0 < layerMax d a * layerMax d (a + e) :=
              Nat.mul_pos (Nat.lt_of_lt_of_le (catalan_pos _) (Nat.le_max_right _ _))
                          (Nat.lt_of_lt_of_le (catalan_pos _) (Nat.le_max_right _ _))
            have hleD : hitWeight d (plug cz (r bz)) ≤ denom d :=
              Nat.le_of_mul_le_mul_left
                (Nat.le_trans hscale (Nat.mul_le_mul_right _ huv.1)) hposProd
            refine ⟨hleD, fun h8 heq => ?_, fun h8 _ _ => ?_⟩
            · have hltD : hitWeight d (plug cz (r bz)) < denom d :=
                Nat.lt_of_mul_lt_mul_left
                  (Nat.lt_of_le_of_lt hscale (Nat.mul_lt_mul_of_pos_right (huv.2 (by omega)) hD))
              omega
            · exact Nat.lt_of_mul_lt_mul_left
                (Nat.lt_of_le_of_lt hscale (Nat.mul_lt_mul_of_pos_right (huv.2 (by omega)) hD))
  · -- Not a 1-loop pattern at all: hitWeight = 0
    have hzero : hitWeight d z = 0 := by
      unfold hitWeight
      have h0 := listSum_le_of_forall (List.range (d - 2))
        (fun k => ((layer (1 + k) (d - 1 - (1 + k))).filter fun t =>
          (side t).contains z).length * layerWeight d (1 + k))
        (fun _ => 0)
        (fun k hk => by
          have _ := List.mem_range.mp hk
          exact Nat.le_of_eq (layer_term_zero (fun t ht hz => by
            obtain ⟨ct, bt, bct, _, bbt, _, rfl⟩ := layer_mem_iff.mp ht
            obtain ⟨c', b', bc', bb', eq, _⟩ := side_one_loop bct bbt hz
            exact h1loop ⟨c', b', bc', bb', eq⟩)))
      have h0z : listSum ((List.range (d - 2)).map (fun _ => 0)) = 0 := by
        rw [listSum_map_const, Nat.mul_zero]
      exact Nat.eq_zero_of_le_zero (h0z ▸ h0)
    exact ⟨by omega, fun _ => by omega, fun _ _ _ => by omega⟩

private theorem double_count {d : Nat} (hd : 7 ≤ d) {rest : List Tree}
    (cover : ∀ i, 1 ≤ i → i ≤ d - 2 → ∀ t ∈ layer i (d - 1 - i), ∃ z ∈ rest, z ∈ side t) :
    mixedFloor d * denom d ≤ listSum (rest.map (hitWeight d)) := by
  have hLHS : mixedFloor d * denom d =
      listSum ((List.range (d - 2)).map fun k =>
        let i := 1 + k
        (layer i (d - 1 - i)).length * layerWeight d i) := by
    rw [mixedFloor, sumBetween_eq_range (by omega : 1 ≤ d - 2),
        show d - 2 - 1 + 1 = d - 2 by omega, sumRangeFrom_eq_listSum_map, ← listSum_mul_right]
    congr 1
    apply List.map_congr_left
    intro k hk
    have hk' := List.mem_range.mp hk
    exact (layer_total_weight (by omega) (by omega)).symm
  have hRHS : listSum (rest.map (hitWeight d)) =
      listSum ((List.range (d - 2)).map fun k =>
        let i := 1 + k
        listSum (rest.map fun z =>
          ((layer i (d - 1 - i)).filter fun t => (side t).contains z).length) * layerWeight d i) := by
    unfold hitWeight
    rw [listSum_swap]
    congr 1
    apply List.map_congr_left
    intro k _
    exact listSum_mul_right rest _ _
  rw [hLHS, hRHS]
  apply listSum_le_of_forall
  intro k hk
  have hk' := List.mem_range.mp hk
  apply Nat.mul_le_mul_right
  have hper : (layer (1 + k) (d - 1 - (1 + k))).length ≤
      listSum ((layer (1 + k) (d - 1 - (1 + k))).map fun t =>
        listSum (rest.map fun z => if (side t).contains z then 1 else 0)) := by
    have hconst := listSum_map_const (layer (1 + k) (d - 1 - (1 + k))) 1
    rw [Nat.mul_one] at hconst
    rw [← hconst]
    apply listSum_le_of_forall
    intro t mt
    obtain ⟨z, mz, hz⟩ := cover (1 + k) (by omega) (by omega) t mt
    exact listSum_ite_pos rest (fun z => (side t).contains z) ⟨z, mz, by simpa using hz⟩
  rw [listSum_swap] at hper
  have heq : listSum (rest.map fun z =>
      listSum ((layer (1 + k) (d - 1 - (1 + k))).map fun t => if (side t).contains z then 1 else 0)) =
      listSum (rest.map fun z =>
        ((layer (1 + k) (d - 1 - (1 + k))).filter fun t => (side t).contains z).length) := by
    congr 1
    apply List.map_congr_left
    intro z _
    exact (listSum_filter_eq_sum_ite _ _).symm
  exact heq ▸ hper

theorem general_lower {d : Nat} (hd : 2 ≤ d) {ps : List Tree} (ok : UpTo d ps) :
    minTotal d ≤ ps.length := by
  obtain ⟨rest, perm, hits⟩ := extract_rest (by omega) ok
  have hlen : ps.length = pureFloor d + rest.length := by
    rw [perm.length_eq, List.length_append, pureFloor, exactPure_disjoint_append 2 d hd]
  rw [hlen, minTotal]
  apply Nat.add_le_add_left
  by_cases h7 : 7 ≤ d
  · have hD := denom_pos d
    have hlow := double_count h7 (fun i h1 h2 t mt => by
      obtain ⟨z, hz, mz⟩ := hits t (layer_test h1 h2 mt)
      exact ⟨z, mz, hz⟩)
    have hhigh : listSum (rest.map (hitWeight d)) ≤ rest.length * denom d := by
      calc listSum (rest.map (hitWeight d))
          ≤ listSum (rest.map (fun _ => denom d)) :=
            listSum_le_of_forall rest (hitWeight d) (fun _ => denom d)
              (fun z _ => (hitWeight_bound_core h7 z).1)
        _ = rest.length * denom d := listSum_map_const rest (denom d)
    exact le_of_mul_le_mul_right' (Nat.le_trans hlow hhigh) hD
  · have hcases : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl
    · have : mixedFloor 2 = 0 := by simp [mixedFloor, sumBetween_empty]
      omega
    · have : mixedFloor 3 = 1 := by
        simp [mixedFloor, sumBetween, sumRangeFrom, ctxCount, catalan_one]; decide
      have ht : Test 3 (s x (r u)) :=
        layer_test (d := 3) (i := 1) (by decide) (by decide)
          (layer_mem_iff.mpr ⟨.right x .hole, u, rfl, rfl, rfl, rfl, rfl⟩)
      obtain ⟨_, _, mz⟩ := hits (s x (r u)) ht
      have : 1 ≤ rest.length := List.length_pos_of_mem mz
      omega
    · have h4 := four_lower ok
      have hp : pureFloor 4 = 21 := by
        simp [pureFloor, sumBetween, sumRangeFrom,
          catalan_two, catalan_three, catalan_four]
      have hm : mixedFloor 4 = 3 := by
        simp [mixedFloor, sumBetween, sumRangeFrom,
          ctxCount, catalan_one, catalan_two]; decide
      omega
    · have h5 := minimal5.2 ps ok
      have hlen5 : (compact 1 2).length = 68 := by
        rw [compact_length 1 2]
        simp [pureFloor, sumBetween, sumRangeFrom,
          ctxCount, catalan_one, catalan_two, catalan_three, catalan_four, catalan_five]
      have hp : pureFloor 5 = 63 := by
        simp [pureFloor, sumBetween, sumRangeFrom,
          catalan_two, catalan_three, catalan_four, catalan_five]
      have hm : mixedFloor 5 = 5 := by
        simp [mixedFloor, sumBetween, sumRangeFrom,
          ctxCount, catalan_one, catalan_two, catalan_three]; decide
      omega
    · have h6 := minimal6.2 ps ok
      have hlen6 : (compact 1 3).length = 205 := by
        rw [compact_length 1 3]
        simp [pureFloor, sumBetween, sumRangeFrom,
          ctxCount, catalan_one, catalan_two, catalan_three, catalan_four, catalan_five, catalan_six]
      have hp : pureFloor 6 = 195 := by
        simp [pureFloor, sumBetween, sumRangeFrom,
          catalan_two, catalan_three, catalan_four, catalan_five, catalan_six]
      have hm : mixedFloor 6 = 10 := by
        simp [mixedFloor, sumBetween, sumRangeFrom,
          ctxCount, catalan_one, catalan_two, catalan_three, catalan_four]; decide
      omega

theorem general_minimal {d : Nat} (hd : 2 ≤ d) :
    ∃ lo hi, lo ≤ hi ∧ lo + hi + 2 = d ∧
      Minimal d (compact lo hi) ∧ (compact lo hi).length = minTotal d := by
  obtain ⟨lo, hi, hord, hsum, hlen⟩ := optimal_threshold hd
  refine ⟨lo, hi, hord, hsum, ⟨?_, ?_⟩, hlen⟩
  · intro n
    rw [← hsum]
    exact compact_worst hord n
  · intro qs ok
    rw [hlen]
    exact general_lower hd ok

/- 五、d ≥ 8 的唯一性与平局二分定理。 -/
private theorem one_sided_hits_layer {d i : Nat} (h1 : 1 ≤ i) (h2 : i ≤ d - 2)
    {c : Ctx} {b : Tree} (hc : ctxBinary c = true) (hb : binary b = true)
    (hsize : ctxSize c = i) (hbsize : size b = d - 1 - i) :
    ∀ {z : Tree},
      ((∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ d - 2 ∧ z = r b') ∨
       (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ d - 2 ∧ z = plug c' (r x))) →
      z ∈ side (plug c (r b)) →
      (z = r b ∨ z = plug c (r x)) := by
  intro z hone hz
  obtain ⟨cz, bz, bcz, _, eq, hcases⟩ := side_one_loop hc hb hz
  rcases hone with ⟨b', _, _, _, rfl⟩ | ⟨c', bc', _, _, rfl⟩
  · obtain ⟨ec, eb⟩ := plug_loop_inj (c1 := .hole) (c2 := cz) rfl bcz eq
    subst ec eb
    rcases hcases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨rfl, _⟩
    · have : ctxSize c = 0 := by rw [← h]; rfl
      omega
    · have : ctxSize c = 0 := by rw [← h]; rfl
      omega
    · exact .inl rfl
  · obtain ⟨ec, eb⟩ := plug_loop_inj (c1 := c') (c2 := cz) bc' bcz eq
    subst ec eb
    rcases hcases with ⟨_, h⟩ | ⟨rfl, _⟩ | ⟨h, _⟩
    · have : size b = 0 := by rw [← h]; rfl
      omega
    · exact .inr rfl
    · have : size b = 0 := by rw [← h]; rfl
      omega

theorem general_unique_or_tie {d : Nat} (hd : 8 ≤ d) {ps : List Tree}
    (ok : UpTo d ps) (tight : ps.length ≤ minTotal d) :
    ∃ lo hi, lo ≤ hi ∧ lo + hi + 2 = d ∧
      (compact lo hi).length = minTotal d ∧ ps.Perm (compact lo hi) := by
  obtain ⟨rest, perm, hits⟩ := extract_rest (by omega) ok
  have hD := denom_pos d
  have hlen : ps.length = pureFloor d + rest.length := by
    rw [perm.length_eq, List.length_append, pureFloor, exactPure_disjoint_append 2 d (by omega)]
  have hlow := double_count (by omega : 7 ≤ d) (fun i h1 h2 t mt => by
    obtain ⟨z, hz, mz⟩ := hits t (layer_test h1 h2 mt)
    exact ⟨z, mz, hz⟩)
  have hhigh : listSum (rest.map (hitWeight d)) ≤ rest.length * denom d := by
    calc listSum (rest.map (hitWeight d))
        ≤ listSum (rest.map (fun _ => denom d)) :=
          listSum_le_of_forall rest (hitWeight d) (fun _ => denom d)
            (fun z _ => (hitWeight_bound_core (by omega) z).1)
      _ = rest.length * denom d := listSum_map_const rest (denom d)
  have hrestLen : rest.length = mixedFloor d := by
    have hge := le_of_mul_le_mul_right' (Nat.le_trans hlow hhigh) hD
    unfold minTotal at tight
    omega
  have hsumEq : listSum (rest.map (hitWeight d)) = listSum (rest.map fun _ => denom d) := by
    rw [listSum_map_const, hrestLen]
    rw [hrestLen] at hhigh
    exact Nat.le_antisymm hhigh hlow
  -- Every z ∈ rest achieves full weight D, hence is one-sided on the smaller side of its layer!
  have hallTight : ∀ z ∈ rest, hitWeight d z = denom d :=
    listSum_eq_imp_forall_eq rest (hitWeight d) (fun _ => denom d)
      (fun z _ => (hitWeight_bound_core (by omega) z).1) hsumEq
  have hallOneSided : ∀ z ∈ rest,
      (∃ b, binary b = true ∧ 1 ≤ size b ∧ size b ≤ d - 2 ∧ z = r b ∧
        catalan (size b) ≤ ctxCount (d - 1 - size b)) ∨
      (∃ c, ctxBinary c = true ∧ 1 ≤ ctxSize c ∧ ctxSize c ≤ d - 2 ∧ z = plug c (r x) ∧
        ctxCount (ctxSize c) ≤ catalan (d - 1 - ctxSize c)) := by
    intro z mz
    exact (hitWeight_bound_core (by omega) z).2.1 hd (hallTight z mz)
  -- For each layer i ∈ [1, d-2], let restI := elements of rest belonging to layer i's outer/inner rules
  -- Strict inequality layers force full side; at most one tie layer forces one of the two full sides!
  obtain ⟨lo₀, hlo₀, hle₀, hgt₀⟩ := findThreshold d
  have hpairCover : ∀ i, 1 ≤ i → i ≤ d - 2 →
      (∀ b ∈ exactPure (d - 1 - i), r b ∈ rest) ∨
      (∀ c ∈ exactCtx i, plug c (r x) ∈ rest) := by
    intro i h1 h2
    cases Classical.em (∀ b ∈ exactPure (d - 1 - i), r b ∈ rest) with
    | inl h => exact .inl h
    | inr hnotR =>
      right
      intro c hc
      obtain ⟨bc, sc⟩ := exactCtx_iff.mp hc
      have ⟨b0, mb0, hmissB⟩ : ∃ b0 ∈ exactPure (d - 1 - i), r b0 ∉ rest := by
        cases Classical.em (∃ b0 ∈ exactPure (d - 1 - i), r b0 ∉ rest) with
        | inl h => exact h
        | inr hn =>
          exact (hnotR (fun b mb => by
            cases Classical.em (r b ∈ rest) with
            | inl hr => exact hr
            | inr hr => exact (hn ⟨b, mb, hr⟩).elim)).elim
      obtain ⟨bb0, sb0⟩ := exactPure_iff.mp mb0
      have ht : plug c (r b0) ∈ layer i (d - 1 - i) :=
        layer_mem_iff.mpr ⟨c, b0, bc, sc, bb0, sb0, rfl⟩
      obtain ⟨z, hz, mz⟩ := hits (plug c (r b0)) (layer_test h1 h2 ht)
      have hone : (∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ d - 2 ∧ z = r b') ∨
                  (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ d - 2 ∧ z = plug c' (r x)) := by
        rcases hallOneSided z mz with ⟨b', bb', s1, s2, eq, _⟩ | ⟨c', bc', s1, s2, eq, _⟩
        · exact .inl ⟨b', bb', s1, s2, eq⟩
        · exact .inr ⟨c', bc', s1, s2, eq⟩
      rcases one_sided_hits_layer h1 h2 bc bb0 sc sb0 hone hz with rfl | rfl
      · exact (hmissB mz).elim
      · exact mz
  -- On every non-tie layer, the larger side cannot appear in rest!
  have hnoLargeR : ∀ i, 1 ≤ i → i ≤ d - 2 → ctxCount i < catalan (d - 1 - i) →
      ∀ b ∈ exactPure (d - 1 - i), r b ∉ rest := by
    intro i h1 _ hlt b mb hmem
    obtain ⟨_, sb⟩ := exactPure_iff.mp mb
    rcases hallOneSided (r b) hmem with ⟨b', _, _, _, eq, hle⟩ | ⟨c', bc', s1, _, eq, _⟩
    · have eb : b = b' := Tree.r.inj eq
      subst eb
      rw [sb] at hle
      have hB : d - 1 - (d - 1 - i) = i := by omega
      rw [hB] at hle
      omega
    · have := plug_loop_inj (c1 := .hole) (c2 := c') rfl bc' eq
      have : ctxSize c' = 0 := by rw [← this.1]; rfl
      omega
  have hnoLargeI : ∀ i, 1 ≤ i → i ≤ d - 2 → catalan (d - 1 - i) < ctxCount i →
      ∀ c ∈ exactCtx i, plug c (r x) ∉ rest := by
    intro i h1 _ hlt c mc hmem
    obtain ⟨bc, sc⟩ := exactCtx_iff.mp mc
    rcases hallOneSided (plug c (r x)) hmem with ⟨b', _, _, _, eq, _⟩ | ⟨c', bc', _, _, eq, hle⟩
    · have := plug_loop_inj (c1 := c) (c2 := .hole) bc rfl eq
      have : ctxSize c = 0 := by rw [this.1]; rfl
      omega
    · have ec : c = c' := (plug_loop_inj bc bc' eq).1
      subst ec
      rw [sc] at hle
      omega
  -- Choose (lo, hi): either lo₀ (if no tie or tie picks inner) or lo₀ - 1 (if tie at lo₀ picks outer)!
  have htieChoice : ∃ lo, lo ≤ d - 2 ∧
      (∀ i, 1 ≤ i → i ≤ lo → ctxCount i ≤ catalan (d - 1 - i) ∧ ∀ c ∈ exactCtx i, plug c (r x) ∈ rest) ∧
      (∀ i, lo < i → i ≤ d - 2 → catalan (d - 1 - i) ≤ ctxCount i ∧ ∀ b ∈ exactPure (d - 1 - i), r b ∈ rest) := by
    by_cases hzero : lo₀ = 0
    · refine ⟨0, by omega, fun i h1 h2 => by omega, fun i h1 h2 => ?_⟩
      have hlt := hgt₀ i (by omega) h2
      refine ⟨Nat.le_of_lt hlt, ?_⟩
      rcases hpairCover i h1 h2 with hR | hI
      · exact hR
      · exfalso
        have hpos : 0 < (exactCtx i).length := by
          rw [exactCtx_length]; exact Nat.mul_pos (by omega) (catalan_pos i)
        match hxs : exactCtx i with
        | [] => simp [hxs] at hpos
        | c :: _ => exact hnoLargeI i h1 h2 hlt c (by simp [hxs]) (hI c (by simp [hxs]))
    · by_cases htie : ctxCount lo₀ = catalan (d - 1 - lo₀)
      · rcases hpairCover lo₀ (by omega) hlo₀ with hR | hI
        · refine ⟨lo₀ - 1, by omega, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
          · have hlt : ctxCount i < catalan (d - 1 - i) := by
              have hA := ctxCount_strict_mono (show i < lo₀ by omega)
              have hC := catalan_mono (show d - 1 - lo₀ ≤ d - 1 - i by omega)
              omega
            refine ⟨Nat.le_of_lt hlt, ?_⟩
            rcases hpairCover i h1 (by omega) with hr | hi
            · exfalso
              have hpos : 0 < (exactPure (d - 1 - i)).length := catalan_pos _
              match hxs : exactPure (d - 1 - i) with
              | [] => simp [hxs] at hpos
              | b :: _ => exact hnoLargeR i h1 (by omega) hlt b (by simp [hxs]) (hr b (by simp [hxs]))
            · exact hi
          · by_cases heq : i = lo₀
            · subst heq; exact ⟨by omega, hR⟩
            · have hlt := hgt₀ i (by omega) h2
              refine ⟨Nat.le_of_lt hlt, ?_⟩
              rcases hpairCover i (by omega) h2 with hr | hi
              · exact hr
              · exfalso
                have hpos : 0 < (exactCtx i).length := by
                  rw [exactCtx_length]; exact Nat.mul_pos (by omega) (catalan_pos i)
                match hxs : exactCtx i with
                | [] => simp [hxs] at hpos
                | c :: _ => exact hnoLargeI i (by omega) h2 hlt c (by simp [hxs]) (hi c (by simp [hxs]))
        · refine ⟨lo₀, hlo₀, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
          · refine ⟨hle₀ i h1 h2, ?_⟩
            by_cases heq : i = lo₀
            · subst heq; exact hI
            · have hlt : ctxCount i < catalan (d - 1 - i) := by
                have hA := ctxCount_strict_mono (show i < lo₀ by omega)
                have hC := catalan_mono (show d - 1 - lo₀ ≤ d - 1 - i by omega)
                omega
              rcases hpairCover i h1 (by omega) with hr | hi
              · exfalso
                have hpos : 0 < (exactPure (d - 1 - i)).length := catalan_pos _
                match hxs : exactPure (d - 1 - i) with
                | [] => simp [hxs] at hpos
                | b :: _ => exact hnoLargeR i h1 (by omega) hlt b (by simp [hxs]) (hr b (by simp [hxs]))
              · exact hi
          · have hlt := hgt₀ i h1 h2
            refine ⟨Nat.le_of_lt hlt, ?_⟩
            rcases hpairCover i (by omega) h2 with hr | hi
            · exact hr
            · exfalso
              have hpos : 0 < (exactCtx i).length := by
                rw [exactCtx_length]; exact Nat.mul_pos (by omega) (catalan_pos i)
              match hxs : exactCtx i with
              | [] => simp [hxs] at hpos
              | c :: _ => exact hnoLargeI i (by omega) h2 hlt c (by simp [hxs]) (hi c (by simp [hxs]))
      · -- No tie anywhere!
        refine ⟨lo₀, hlo₀, fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
        · have hlt : ctxCount i < catalan (d - 1 - i) := by
            have := hle₀ i h1 h2
            by_cases heq : i = lo₀
            · subst heq; omega
            · have hA := ctxCount_strict_mono (show i < lo₀ by omega)
              have hC := catalan_mono (show d - 1 - lo₀ ≤ d - 1 - i by omega)
              have hloLe := hle₀ lo₀ (by omega) (Nat.le_refl _)
              omega
          refine ⟨Nat.le_of_lt hlt, ?_⟩
          rcases hpairCover i h1 (by omega) with hr | hi
          · exfalso
            have hpos : 0 < (exactPure (d - 1 - i)).length := catalan_pos _
            match hxs : exactPure (d - 1 - i) with
            | [] => simp [hxs] at hpos
            | b :: _ => exact hnoLargeR i h1 (by omega) hlt b (by simp [hxs]) (hr b (by simp [hxs]))
          · exact hi
        · have hlt := hgt₀ i h1 h2
          refine ⟨Nat.le_of_lt hlt, ?_⟩
          rcases hpairCover i (by omega) h2 with hr | hi
          · exact hr
          · exfalso
            have hpos : 0 < (exactCtx i).length := by
              rw [exactCtx_length]; exact Nat.mul_pos (by omega) (catalan_pos i)
            match hxs : exactCtx i with
            | [] => simp [hxs] at hpos
            | c :: _ => exact hnoLargeI i (by omega) h2 hlt c (by simp [hxs]) (hi c (by simp [hxs]))
  obtain ⟨lo, hlo, hL, hR⟩ := htieChoice
  let hi := d - 2 - lo
  have hsum : lo + hi + 2 = d := by omega
  have hord : lo ≤ hi := by
    by_cases hz : lo = 0
    · omega
    · have h1 := (hL lo (by omega) (Nat.le_refl _)).1
      have hpos : 0 < catalan lo := catalan_pos lo
      have hlt : catalan lo < catalan (d - 1 - lo) := by
        unfold ctxCount at h1
        have : 2 * catalan lo ≤ (lo + 1) * catalan lo := Nat.mul_le_mul_right _ (by omega)
        omega
      have : lo < d - 1 - lo := by
        by_cases hcmp : d - 1 - lo ≤ lo
        · have := catalan_mono hcmp; omega
        · omega
      omega
  -- Prove (compact lo hi).length = minTotal d and rest.Perm (series 1 hi |>.map r ++ series 1 lo |>.bind inserts)
  have hcompLen : (compact lo hi).length = minTotal d := by
    rw [compact_length lo hi, hsum, minTotal, mixedFloor, Nat.add_assoc]
    congr 1
    rw [sumBetween_eq_range (by omega : 1 ≤ d - 2), show d - 2 - 1 + 1 = lo + hi by omega,
        sumRangeFrom_add 1 lo hi]
    have hleft :
        sumRangeFrom 1 lo (fun i => min (ctxCount i) (catalan (d - 1 - i))) =
        sumBetween 1 lo ctxCount := by
      by_cases hz : lo = 0
      · subst hz; simp [sumRangeFrom, sumBetween_empty]
      · rw [sumBetween_eq_range (by omega : 1 ≤ lo), show lo - 1 + 1 = lo by omega]
        apply sumRangeFrom_congr
        intro i h1 h2
        exact Nat.min_eq_left (hL i h1 (by omega)).1
    have hright :
        sumRangeFrom (1 + lo) hi (fun i => min (ctxCount i) (catalan (d - 1 - i))) =
        sumBetween 1 hi catalan := by
      by_cases hz : hi = 0
      · rw [hz]; simp [sumRangeFrom, sumBetween_empty]
      · have hm : sumRangeFrom (1 + lo) hi (fun i => min (ctxCount i) (catalan (d - 1 - i))) =
                  sumRangeFrom (1 + lo) hi (fun i => catalan (d - 1 - i)) := by
          apply sumRangeFrom_congr
          intro i h1 h2
          exact Nat.min_eq_right (hR i (by omega) (by omega)).1
        rw [hm]
        have hl : sumRangeFrom (1 + lo) hi (fun i => catalan (d - 1 - i)) =
                  sumRangeFrom (1 + lo) hi (fun i => catalan (hi - (i - (1 + lo)))) := by
          apply sumRangeFrom_congr; intro i _ _; congr 1; omega
        have hr : sumBetween 1 hi (fun j => catalan (1 + hi - j)) =
                  sumRangeFrom 1 hi (fun j => catalan (hi - (j - 1))) := by
          rw [sumBetween_eq_range (by omega : 1 ≤ hi), show hi - 1 + 1 = hi by omega]
          apply sumRangeFrom_congr; intro j _ _; congr 1; omega
        rw [hl, sumRangeFrom_shift_eq (1 + lo) 1 hi (fun k => catalan (hi - k)), ← hr,
            sumBetween_rev 1 hi catalan]
    rw [hleft, hright, Nat.add_comm]
  -- Now prove the mixed suffix `tail := (series 1 hi).map r ++ (series 1 lo).bind inserts` is Nodup and ⊆ rest!
  let tail := (series 1 hi).map r ++ (series 1 lo).bind inserts
  have htailLen : tail.length = mixedFloor d := by
    have eq := hcompLen
    rw [compact, List.append_assoc, List.length_append, hsum,
        exactPure_disjoint_append 2 d (by omega), minTotal] at eq
    have heq' : pureFloor d + tail.length = pureFloor d + mixedFloor d := by
      simpa only [pureFloor, tail] using eq
    omega
  have htailSub : ∀ z ∈ tail, z ∈ rest := by
    intro z mz
    rcases List.mem_append.mp mz with mr | mi
    · obtain ⟨b, mb, rfl⟩ := List.mem_map.mp mr
      obtain ⟨bb, s1, s2⟩ := series_iff.mp mb
      let i := d - 1 - size b
      have hbmem : b ∈ exactPure (d - 1 - i) := exactPure_iff.mpr ⟨bb, by omega⟩
      exact (hR i (by omega) (by omega)).2 b hbmem
    · obtain ⟨t, mt, hz⟩ := List.mem_bind.mp mi
      obtain ⟨bt, s1, s2⟩ := series_iff.mp mt
      rw [inserts_eq_leafCtxs] at hz
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bc, hp⟩ := (leafCtxs_mem bt).mp hc
      have sc : ctxSize c = size t := by
        have := congrArg size hp; rw [plug_size, size] at this; omega
      exact (hL (size t) s1 (by omega)).2 c (exactCtx_iff.mpr ⟨bc, sc⟩)
  have htailNodup : tail.Nodup := by
    rw [nodup_append_iff]
    refine ⟨nodup_map_inj' (fun _ _ e => Tree.r.inj e) (series_nodup 1 hi),
      series_inserts_nodup lo, ?_⟩
    intro z m1 m2
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp m1
    obtain ⟨t, mt, hz⟩ := List.mem_bind.mp m2
    have bt : binary t = true := (series_iff.mp mt).1
    rw [inserts_eq_leafCtxs] at hz
    obtain ⟨c, hc, eq⟩ := List.mem_map.mp hz
    have bc := ((leafCtxs_mem bt).mp hc).1
    have hsc : ctxSize c = size t := by
      have := congrArg size ((leafCtxs_mem bt).mp hc).2; rw [plug_size, size] at this; omega
    have hsp := (series_iff.mp mt).2.1
    have ec := (plug_loop_inj bc (c2 := .hole) (by rfl) eq).1
    rw [ec] at hsc
    simp [ctxSize] at hsc
    omega
  obtain ⟨extra, hrestPerm⟩ := Garden.Eight.extract htailNodup htailSub
  have hempty : extra = [] := List.eq_nil_of_length_eq_zero (by
    have := hrestPerm.length_eq
    rw [List.length_append, hrestLen, htailLen] at this
    omega)
  have hfinal : rest.Perm tail := by simpa [hempty] using hrestPerm
  refine ⟨lo, hi, hord, hsum, hcompLen, ?_⟩
  rw [compact, List.append_assoc, hsum]
  exact perm.trans (List.Perm.append_left _ hfinal)

theorem general_unique_no_tie {d : Nat} (hd : 8 ≤ d)
    (noTie : ∀ i, 1 ≤ i → i ≤ d - 2 → ctxCount i ≠ catalan (d - 1 - i))
    {ps : List Tree} (ok : UpTo d ps) (tight : ps.length ≤ minTotal d) :
    ∀ lo hi, lo ≤ hi → lo + hi + 2 = d → (compact lo hi).length = minTotal d →
      ps.Perm (compact lo hi) := by
  obtain ⟨lo1, hi1, hord1, hsum1, hlen1, hperm1⟩ := general_unique_or_tie hd ok tight
  intro lo2 hi2 hord2 hsum2 hlen2
  have hloEq : lo1 = lo2 := by
    have sumEq : ∀ lo hi, lo ≤ hi → lo + hi + 2 = d → (compact lo hi).length = minTotal d →
        ∀ i, 1 ≤ i → i ≤ d - 2 →
          (i ≤ lo → ctxCount i ≤ catalan (d - 1 - i)) ∧
          (lo < i → catalan (d - 1 - i) ≤ ctxCount i) := by
      intro lo hi _ hsum hlen
      rw [compact_length lo hi, hsum, minTotal, mixedFloor] at hlen
      have hdiff : sumBetween 1 hi catalan + sumBetween 1 lo ctxCount =
          sumBetween 1 (d - 2) (fun i => min (ctxCount i) (catalan (d - 1 - i))) := by omega
      -- Split RHS at lo
      rw [sumBetween_eq_range (by omega : 1 ≤ d - 2), show d - 2 - 1 + 1 = lo + hi by omega,
          sumRangeFrom_add 1 lo hi] at hdiff
      have hL_eq : sumBetween 1 lo ctxCount = sumRangeFrom 1 lo ctxCount := by
        by_cases hz : lo = 0
        · subst hz; simp [sumBetween_empty, sumRangeFrom]
        · rw [sumBetween_eq_range (by omega : 1 ≤ lo), show lo - 1 + 1 = lo by omega]
      have hR_eq : sumBetween 1 hi catalan =
          sumRangeFrom (1 + lo) hi (fun i => catalan (d - 1 - i)) := by
        by_cases hz : hi = 0
        · subst hz; simp [sumBetween_empty, sumRangeFrom]
        · rw [← sumBetween_rev 1 hi catalan, sumBetween_eq_range (by omega : 1 ≤ hi),
              show hi - 1 + 1 = hi by omega]
          have hr : sumRangeFrom 1 hi (fun j => catalan (1 + hi - j)) =
                    sumRangeFrom 1 hi (fun j => catalan (hi - (j - 1))) := by
            apply sumRangeFrom_congr; intro j _ _; congr 1; omega
          have hl : sumRangeFrom (1 + lo) hi (fun i => catalan (d - 1 - i)) =
                    sumRangeFrom (1 + lo) hi (fun i => catalan (hi - (i - (1 + lo)))) := by
            apply sumRangeFrom_congr; intro i _ _; congr 1; omega
          rw [hr, hl, sumRangeFrom_shift_eq 1 (1 + lo) hi (fun k => catalan (hi - k))]
      rw [hL_eq, hR_eq, Nat.add_comm] at hdiff
      have hL_le : sumRangeFrom 1 lo (fun i => min (ctxCount i) (catalan (d - 1 - i))) ≤
                   sumRangeFrom 1 lo ctxCount :=
        sumRangeFrom_le (fun _ _ _ => Nat.min_le_left _ _)
      have hR_le : sumRangeFrom (1 + lo) hi (fun i => min (ctxCount i) (catalan (d - 1 - i))) ≤
                   sumRangeFrom (1 + lo) hi (fun i => catalan (d - 1 - i)) :=
        sumRangeFrom_le (fun _ _ _ => Nat.min_le_right _ _)
      have hL_id : sumRangeFrom 1 lo (fun i => min (ctxCount i) (catalan (d - 1 - i))) =
                   sumRangeFrom 1 lo ctxCount := by omega
      have hR_id : sumRangeFrom (1 + lo) hi (fun i => min (ctxCount i) (catalan (d - 1 - i))) =
                   sumRangeFrom (1 + lo) hi (fun i => catalan (d - 1 - i)) := by omega
      intro i h1 h2
      constructor
      · intro hle
        rw [sumRangeFrom_eq_listSum_map, sumRangeFrom_eq_listSum_map] at hL_id
        have eq := listSum_eq_imp_forall_eq (List.range lo)
          (fun k => min (ctxCount (1 + k)) (catalan (d - 1 - (1 + k))))
          (fun k => ctxCount (1 + k))
          (fun _ _ => Nat.min_le_left _ _) hL_id (i - 1) (List.mem_range.mpr (by omega))
        simp only [show 1 + (i - 1) = i by omega] at eq
        exact eq ▸ Nat.min_le_right _ _
      · intro hgt
        rw [sumRangeFrom_eq_listSum_map, sumRangeFrom_eq_listSum_map] at hR_id
        have eq := listSum_eq_imp_forall_eq (List.range hi)
          (fun k => min (ctxCount (1 + lo + k)) (catalan (d - 1 - (1 + lo + k))))
          (fun k => catalan (d - 1 - (1 + lo + k)))
          (fun _ _ => Nat.min_le_right _ _) hR_id (i - (1 + lo)) (List.mem_range.mpr (by omega))
        simp only [show 1 + lo + (i - (1 + lo)) = i by omega] at eq
        exact eq ▸ Nat.min_le_left _ _
    have p1 := sumEq lo1 hi1 hord1 hsum1 hlen1
    have p2 := sumEq lo2 hi2 hord2 hsum2 hlen2
    by_cases hlt : lo1 < lo2
    · have hA := (p2 lo2 (by omega) (by omega)).1 (Nat.le_refl _)
      have hB := (p1 lo2 (by omega) (by omega)).2 hlt
      exact (noTie lo2 (by omega) (by omega) (Nat.le_antisymm hA hB)).elim
    · by_cases hgt : lo2 < lo1
      · have hA := (p1 lo1 (by omega) (by omega)).1 (Nat.le_refl _)
        have hB := (p2 lo1 (by omega) (by omega)).2 hgt
        exact (noTie lo1 (by omega) (by omega) (Nat.le_antisymm hA hB)).elim
      · omega
  have hhiEq : hi1 = hi2 := by omega
  subst hloEq hhiEq
  exact hperm1

private theorem sumRangeFrom_2 (f : Nat → Nat) {a1 a2 : Nat}
    (h1 : f 1 = a1) (h2 : f 2 = a2) :
    sumRangeFrom 1 2 f = a1 + a2 := by
  simp only [sumRangeFrom]
  rw [show 1 + 1 = 2 from rfl, h1, h2]
  omega

private theorem sumRangeFrom_4 (f : Nat → Nat) {a1 a2 a3 a4 : Nat}
    (h1 : f 1 = a1) (h2 : f 2 = a2) (h3 : f 3 = a3) (h4 : f 4 = a4) :
    sumRangeFrom 1 4 f = a1 + a2 + a3 + a4 := by
  simp only [sumRangeFrom]
  rw [show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, show 3 + 1 = 4 from rfl,
    h1, h2, h3, h4]
  omega

private theorem sumRangeFrom_6 (f : Nat → Nat) {a1 a2 a3 a4 a5 a6 : Nat}
    (h1 : f 1 = a1) (h2 : f 2 = a2) (h3 : f 3 = a3)
    (h4 : f 4 = a4) (h5 : f 5 = a5) (h6 : f 6 = a6) :
    sumRangeFrom 1 6 f = a1 + a2 + a3 + a4 + a5 + a6 := by
  simp only [sumRangeFrom]
  rw [show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, show 3 + 1 = 4 from rfl,
    show 4 + 1 = 5 from rfl, show 5 + 1 = 6 from rfl, h1, h2, h3, h4, h5, h6]
  omega

private theorem sumRangeFrom_7 (f : Nat → Nat) {a2 a3 a4 a5 a6 a7 a8 : Nat}
    (h2 : f 2 = a2) (h3 : f 3 = a3) (h4 : f 4 = a4) (h5 : f 5 = a5)
    (h6 : f 6 = a6) (h7 : f 7 = a7) (h8 : f 8 = a8) :
    sumRangeFrom 2 7 f = a2 + a3 + a4 + a5 + a6 + a7 + a8 := by
  simp only [sumRangeFrom]
  rw [show 2 + 1 = 3 from rfl, show 3 + 1 = 4 from rfl, show 4 + 1 = 5 from rfl,
    show 5 + 1 = 6 from rfl, show 6 + 1 = 7 from rfl, show 7 + 1 = 8 from rfl,
    h2, h3, h4, h5, h6, h7, h8]
  omega

private theorem min_eq {a b c d : Nat} (ha : a = c) (hb : b = d) : min a b = min c d := by
  rw [ha, hb]

private theorem ne_of_eq {a b c d : Nat} (ha : a = c) (hb : b = d) (h : c ≠ d) : a ≠ b := by
  rw [ha, hb]; exact h

theorem unique_eight {ps : List Tree} (ok : UpTo 8 ps) (tight : ps.length ≤ 2084) :
    ps.Perm (compact 2 4) := by
  have c7 : catalan 7 = 429 := by
    have := catalan_step 6; simp only [catalan_six, show 6 + 1 = 7 from rfl] at this; omega
  have c8 : catalan 8 = 1430 := by
    have := catalan_step 7; simp only [c7, show 7 + 1 = 8 from rfl] at this; omega
  have hp8 : pureFloor 8 = 2054 := by
    unfold pureFloor
    rw [sumBetween_eq_range (by decide), show 8 - 2 + 1 = 7 from rfl,
      sumRangeFrom_7 catalan catalan_two catalan_three catalan_four catalan_five catalan_six c7 c8]
  have hm8 : mixedFloor 8 = 30 := by
    unfold mixedFloor
    rw [show 8 - 2 = 6 from rfl, sumBetween_eq_range (by decide), show 6 - 1 + 1 = 6 from rfl,
      sumRangeFrom_6 (fun i => min (ctxCount i) (catalan (8 - 1 - i)))
        (a1 := 2) (a2 := 6) (a3 := 14) (a4 := 5) (a5 := 2) (a6 := 1)
        (by dsimp only; rw [min_eq (c := 2) (d := 132) (by rw [ctxCount, catalan_one]) (by rw [show 8 - 1 - 1 = 6 from rfl, catalan_six])]; decide)
        (by dsimp only; rw [min_eq (c := 6) (d := 42) (by rw [ctxCount, catalan_two]) (by rw [show 8 - 1 - 2 = 5 from rfl, catalan_five])]; decide)
        (by dsimp only; rw [min_eq (c := 20) (d := 14) (by rw [ctxCount, catalan_three]) (by rw [show 8 - 1 - 3 = 4 from rfl, catalan_four])]; decide)
        (by dsimp only; rw [min_eq (c := 70) (d := 5) (by rw [ctxCount, catalan_four]) (by rw [show 8 - 1 - 4 = 3 from rfl, catalan_three])]; decide)
        (by dsimp only; rw [min_eq (c := 252) (d := 2) (by rw [ctxCount, catalan_five]) (by rw [show 8 - 1 - 5 = 2 from rfl, catalan_two])]; decide)
        (by dsimp only; rw [min_eq (c := 924) (d := 1) (by rw [ctxCount, catalan_six]) (by rw [show 8 - 1 - 6 = 1 from rfl, catalan_one])]; decide)]
  have hmin : minTotal 8 = 2084 := by rw [minTotal, hp8, hm8]
  have noTie : ∀ i, 1 ≤ i → i ≤ 6 → ctxCount i ≠ catalan (7 - i) := by
    intro i h1 h2
    have hcases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ne_of_eq (c := 2) (d := 132) (by rw [ctxCount, catalan_one]) (by rw [show 7 - 1 = 6 from rfl, catalan_six]) (by decide)
    · exact ne_of_eq (c := 6) (d := 42) (by rw [ctxCount, catalan_two]) (by rw [show 7 - 2 = 5 from rfl, catalan_five]) (by decide)
    · exact ne_of_eq (c := 20) (d := 14) (by rw [ctxCount, catalan_three]) (by rw [show 7 - 3 = 4 from rfl, catalan_four]) (by decide)
    · exact ne_of_eq (c := 70) (d := 5) (by rw [ctxCount, catalan_four]) (by rw [show 7 - 4 = 3 from rfl, catalan_three]) (by decide)
    · exact ne_of_eq (c := 252) (d := 2) (by rw [ctxCount, catalan_five]) (by rw [show 7 - 5 = 2 from rfl, catalan_two]) (by decide)
    · exact ne_of_eq (c := 924) (d := 1) (by rw [ctxCount, catalan_six]) (by rw [show 7 - 6 = 1 from rfl, catalan_one]) (by decide)
  have hlen : (compact 2 4).length = minTotal 8 := by
    rw [compact_length 2 4, hmin, show 2 + 4 + 2 = 8 from rfl, hp8]
    have hcat : sumBetween 1 4 catalan = 22 := by
      rw [sumBetween_eq_range (by decide), show 4 - 1 + 1 = 4 from rfl,
        sumRangeFrom_4 catalan catalan_one catalan_two catalan_three catalan_four]
    have hctx : sumBetween 1 2 ctxCount = 8 := by
      rw [sumBetween_eq_range (by decide), show 2 - 1 + 1 = 2 from rfl,
        sumRangeFrom_2 ctxCount (by rw [ctxCount, catalan_one]) (by rw [ctxCount, catalan_two])]
    rw [hcat, hctx]
  exact general_unique_no_tie (by decide) noTie ok (by omega) 2 4 (by decide) (by decide) hlen

#print axioms optimal_threshold
#print axioms general_lower
#print axioms general_minimal
#print axioms general_unique_or_tie
#print axioms general_unique_no_tie
#print axioms unique_eight
end Garden.Capacity
