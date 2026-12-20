import Capacity.General

/- 容量 2、5、6、7 的严格唯一性证明。
   结合 Capacity.General 的整数缩放双计数与小规模证书：
   - d = 2: 唯一最小库为 compact 0 0（2 条）。
   - d = 5: 唯一最小库为 compact 1 2（68 条），用 5+7 组测试与 7 位位图排除唯一非 compact 候选。
   - d = 6: 唯一最小库为 compact 1 3（205 条），双侧超额至多 2*(3/42)，任何其他偏离至少亏欠 7/42。
   - d = 7: 唯一最小库为 compact 2 3（640 条），仅 (1,1,4) 处权重取紧为 1，其余非单侧项严格 < 1。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

/- 一、通用辅助引理。 -/
private theorem binary_size_one {b : Tree} (hb : binary b = true) (hs : size b = 1) : b = u := by
  cases b with
  | x => simp [size] at hs
  | r _ => simp [binary] at hb
  | s l r =>
    simp only [binary, Bool.and_eq_true] at hb
    simp only [size] at hs
    have hl : l = x := by
      cases l with
      | x => rfl
      | r _ => simp [binary] at hb
      | s _ _ => simp [size] at hs; omega
    have hr : r = x := by
      cases r with
      | x => rfl
      | r _ => simp [binary] at hb
      | s _ _ => simp [size] at hs; omega
    rw [hl, hr]

private theorem ctxBinary_size_one {c : Ctx} (hc : ctxBinary c = true) (hs : ctxSize c = 1) :
    c = .left .hole x ∨ c = .right x .hole := by
  cases c with
  | hole => simp [ctxSize] at hs
  | left c' b =>
    simp only [ctxBinary, Bool.and_eq_true] at hc
    simp only [ctxSize] at hs
    have hc' : c' = .hole := by
      cases c' with
      | hole => rfl
      | left _ _ => simp [ctxSize] at hs; omega
      | right _ _ => simp [ctxSize] at hs; omega
    have hb : b = x := by
      cases b with
      | x => rfl
      | r _ => simp [binary] at hc
      | s _ _ => simp [size] at hs; omega
    exact .inl (by rw [hc', hb])
  | right a c' =>
    simp only [ctxBinary, Bool.and_eq_true] at hc
    simp only [ctxSize] at hs
    have ha : a = x := by
      cases a with
      | x => rfl
      | r _ => simp [binary] at hc
      | s _ _ => simp [size] at hs; omega
    have hc' : c' = .hole := by
      cases c' with
      | hole => rfl
      | left _ _ => simp [ctxSize] at hs; omega
      | right _ _ => simp [ctxSize] at hs; omega
    exact .inr (by rw [ha, hc'])

private theorem zero_tree' {t : Tree} (h : size t = 0) : t = x := by
  cases t with
  | x => rfl
  | r _ => simp [size] at h
  | s _ _ => simp [size] at h

private theorem max_eq {a b c d : Nat} (ha : a = c) (hb : b = d) : max a b = max c d := by
  rw [ha, hb]

private theorem sumRangeFrom_2_1 (f : Nat → Nat) {a1 a2 : Nat}
    (h1 : f 1 = a1) (h2 : f 2 = a2) :
    sumRangeFrom 1 2 f = a1 + a2 := by
  simp only [sumRangeFrom]
  rw [show 1 + 1 = 2 from rfl, h1, h2]
  omega

private theorem sumRangeFrom_3_1 (f : Nat → Nat) {a1 a2 a3 : Nat}
    (h1 : f 1 = a1) (h2 : f 2 = a2) (h3 : f 3 = a3) :
    sumRangeFrom 1 3 f = a1 + a2 + a3 := by
  simp only [sumRangeFrom]
  rw [show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, h1, h2, h3]
  omega

private theorem sumRangeFrom_4_1 (f : Nat → Nat) {a1 a2 a3 a4 : Nat}
    (h1 : f 1 = a1) (h2 : f 2 = a2) (h3 : f 3 = a3) (h4 : f 4 = a4) :
    sumRangeFrom 1 4 f = a1 + a2 + a3 + a4 := by
  simp only [sumRangeFrom]
  rw [show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, show 3 + 1 = 4 from rfl,
    h1, h2, h3, h4]
  omega

private theorem sumRangeFrom_5_1 (f : Nat → Nat) {a1 a2 a3 a4 a5 : Nat}
    (h1 : f 1 = a1) (h2 : f 2 = a2) (h3 : f 3 = a3) (h4 : f 4 = a4) (h5 : f 5 = a5) :
    sumRangeFrom 1 5 f = a1 + a2 + a3 + a4 + a5 := by
  simp only [sumRangeFrom]
  rw [show 1 + 1 = 2 from rfl, show 2 + 1 = 3 from rfl, show 3 + 1 = 4 from rfl,
    show 4 + 1 = 5 from rfl, h1, h2, h3, h4, h5]
  omega

private theorem sumRangeFrom_6_2 (f : Nat → Nat) {a2 a3 a4 a5 a6 a7 : Nat}
    (h2 : f 2 = a2) (h3 : f 3 = a3) (h4 : f 4 = a4)
    (h5 : f 5 = a5) (h6 : f 6 = a6) (h7 : f 7 = a7) :
    sumRangeFrom 2 6 f = a2 + a3 + a4 + a5 + a6 + a7 := by
  simp only [sumRangeFrom]
  rw [show 2 + 1 = 3 from rfl, show 3 + 1 = 4 from rfl, show 4 + 1 = 5 from rfl,
    show 5 + 1 = 6 from rfl, show 6 + 1 = 7 from rfl, h2, h3, h4, h5, h6, h7]
  omega

private theorem listSum_ite_const_le_of_nodup {xs ys : List Tree} (nd : xs.Nodup) (c : Nat)
    (p : Tree → Bool) (sub : ∀ z ∈ xs, p z = true → z ∈ ys) :
    listSum (xs.map fun z => if p z then c else 0) ≤ ys.length * c := by
  have heq : listSum (xs.map fun z => if p z then c else 0) = (xs.filter p).length * c := by
    induction xs with
    | nil => simp [listSum]
    | cons a as ih =>
      simp only [List.map_cons, listSum, List.filter_cons]
      have ndAs := (List.nodup_cons.mp nd).2
      cases p a with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact ih ndAs (fun z hz pz => sub z (.tail _ hz) pz)
      | true =>
        simp only [↓reduceIte, List.length_cons, Nat.succ_mul]
        have := ih ndAs (fun z hz pz => sub z (.tail _ hz) pz)
        omega
  rw [heq]
  exact Nat.mul_le_mul_right c (filter_length_le_of_nodup xs nd p ys sub)

private theorem listSum_add_eq {α : Type} (xs : List α) (f g : α → Nat) :
    listSum (xs.map fun a => f a + g a) = listSum (xs.map f) + listSum (xs.map g) := by
  induction xs with
  | nil => simp [listSum]
  | cons a as ih => simp only [List.map_cons, listSum, ih]; omega

private theorem listSum_mul_left_eq {α : Type} (xs : List α) (c : Nat) (f : α → Nat) :
    listSum (xs.map fun a => c * f a) = c * listSum (xs.map f) := by
  induction xs with
  | nil => simp [listSum]
  | cons a as ih => simp only [List.map_cons, listSum, ih, Nat.mul_add]

private theorem listSum_single_ge {xs : List Tree} {f : Tree → Nat} {z0 : Tree} (mz : z0 ∈ xs) :
    f z0 ≤ listSum (xs.map f) := by
  induction xs with
  | nil => cases mz
  | cons a as ih =>
    simp only [List.map_cons, listSum]
    rcases List.mem_cons.mp mz with rfl | h
    · omega
    · have := ih h; omega

private theorem tail_nodup_and_len {lo hi : Nat} (hlo : 1 ≤ lo) (hhi : 1 ≤ hi) :
    ((series 1 hi).map r ++ (series 1 lo).bind inserts).Nodup ∧
    ((series 1 hi).map r ++ (series 1 lo).bind inserts).length =
      sumBetween 1 hi catalan + sumBetween 1 lo ctxCount := by
  have nd : ((series 1 hi).map r ++ (series 1 lo).bind inserts).Nodup := by
    rw [nodup_append_iff]
    refine ⟨nodup_map_inj' (fun _ _ e => Tree.r.inj e) (series_nodup 1 hi),
      series_inserts_nodup lo, ?_⟩
    intro z m1 m2
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp m1
    obtain ⟨t, mt, hz⟩ := List.mem_bind.mp m2
    have bt : binary t = true := (series_iff.mp mt).1
    rw [inserts_eq_leafCtxs] at hz
    obtain ⟨c, hc, eq⟩ := List.mem_map.mp hz
    obtain ⟨bc, hp⟩ := (leafCtxs_mem bt).mp hc
    have hsc : ctxSize c = size t := by
      have := congrArg size hp; rw [plug_size, size] at this; omega
    have hsp := (series_iff.mp mt).2.1
    have ec := (plug_loop_inj bc (c2 := .hole) rfl eq).1
    rw [ec] at hsc; simp [ctxSize] at hsc; omega
  have hlen : ((series 1 hi).map r ++ (series 1 lo).bind inserts).length =
      sumBetween 1 hi catalan + sumBetween 1 lo ctxCount := by
    have eq := compact_length lo hi
    rw [compact, List.append_assoc, List.length_append,
        exactPure_disjoint_append 2 (lo + hi + 2) (by omega), Nat.add_assoc] at eq
    change sumBetween 2 (lo + hi + 2) catalan +
        ((series 1 hi).map r ++ (series 1 lo).bind inserts).length =
        sumBetween 2 (lo + hi + 2) catalan + sumBetween 1 hi catalan + sumBetween 1 lo ctxCount at eq
    omega
  exact ⟨nd, hlen⟩

/- 单循环模板权重的一般分案上界（适用于所有 d ≥ 3）。 -/
private theorem hitWeight_cases {d : Nat} (hd : 3 ≤ d) (z : Tree) :
    hitWeight d z = 0 ∨
    (∃ a, 1 ≤ a ∧ a ≤ d - 2 ∧ hitWeight d z ≤ layerWeight d a) ∨
    (∃ b, binary b = true ∧ 1 ≤ size b ∧ size b ≤ d - 2 ∧ z = r b ∧
      hitWeight d z ≤ ctxCount (d - 1 - size b) * layerWeight d (d - 1 - size b)) ∨
    (∃ c, ctxBinary c = true ∧ 1 ≤ ctxSize c ∧ ctxSize c ≤ d - 2 ∧ z = plug c (r x) ∧
      hitWeight d z ≤ catalan (d - 1 - ctxSize c) * layerWeight d (ctxSize c)) ∨
    (∃ cz bz, ctxBinary cz = true ∧ binary bz = true ∧ z = plug cz (r bz) ∧
      1 ≤ ctxSize cz ∧ 1 ≤ size bz ∧ ctxSize cz + size bz < d - 1 ∧
      (layerMax d (ctxSize cz) * layerMax d (d - 1 - size bz)) * hitWeight d z ≤
        ((size bz + 1) * catalan (d - 1 - ctxSize cz - size bz) * layerMax d (d - 1 - size bz) +
         (d - size bz) * catalan (d - 1 - ctxSize cz - size bz) * layerMax d (ctxSize cz)) * denom d) := by
  by_cases h1loop : ∃ c b, ctxBinary c = true ∧ binary b = true ∧ z = plug c (r b)
  · obtain ⟨cz, bz, bcz, bbz, rfl⟩ := h1loop
    let a := ctxSize cz
    let b := size bz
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
    by_cases hbig : d - 1 < a + b
    · left
      exact hitWeight_eq_zero (fun i h1 h2 t ht hz => by
        rcases hitDecomp i h1 h2 ht hz with ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩ | ⟨h1', h2', _⟩ <;> omega)
    · let e := d - 1 - a - b
      have hsum : a + b + e = d - 1 := by omega
      by_cases he0 : e = 0
      · by_cases ha0 : a = 0
        · left
          exact hitWeight_eq_zero (fun i h1 h2 t ht hz => by
            rcases hitDecomp i h1 h2 ht hz with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega)
        · by_cases hb0 : b = 0
          · left
            exact hitWeight_eq_zero (fun i h1 h2 t ht hz => by
              rcases hitDecomp i h1 h2 ht hz with ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> omega)
          · right; left
            refine ⟨a, by omega, by omega, ?_⟩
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
                      ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ <;> omega))
                (List.nodup_range _)
              have : 1 + (a - 1) = a := by omega
              simpa [this] using hs
            have hcnt : ((layer a (d - 1 - a)).filter fun t => (side t).contains (plug cz (r bz))).length ≤ 1 := by
              have := filter_length_le_of_nodup (layer a (d - 1 - a)) (layer_nodup a (d - 1 - a))
                (fun t => (side t).contains (plug cz (r bz))) [plug cz (r bz)]
                (fun t mt pt => by
                  have hz : plug cz (r bz) ∈ side t := by simpa using pt
                  rcases hitDecomp a (by omega) (by omega) mt hz with ⟨_, _, rfl⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩
                  · exact .head _
                  · omega
                  · omega)
              simpa using this
            exact Nat.le_trans hle (by simpa using Nat.mul_le_mul_right (layerWeight d a) hcnt)
      · by_cases ha0 : a = 0
        · by_cases hb0 : b = 0
          · left
            exact hitWeight_eq_zero (fun i h1 h2 t ht hz => by
              rcases hitDecomp i h1 h2 ht hz with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> omega)
          · right; right; left
            have hczHole : cz = .hole := by
              cases cz with
              | hole => rfl
              | left _ _ => simp [a, ctxSize] at ha0
              | right _ _ => simp [a, ctxSize] at ha0
            have hzEq : plug cz (r bz) = r bz := by rw [hczHole]; rfl
            have heEq : e = d - 1 - size bz := by omega
            refine ⟨bz, bbz, by omega, by omega, hzEq, ?_⟩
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
                      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega))
                (List.nodup_range _)
              have : 1 + (e - 1) = e := by omega
              simpa [this] using hs
            have hcnt : ((layer e (d - 1 - e)).filter fun t => (side t).contains (plug cz (r bz))).length ≤
                ctxCount e := by
              have hsub := filter_length_le_of_nodup (layer e (d - 1 - e)) (layer_nodup e (d - 1 - e))
                (fun t => (side t).contains (plug cz (r bz))) (aboveTargets cz bz e)
                (fun t mt pt => by
                  have hz : plug cz (r bz) ∈ side t := by simpa using pt
                  rcases hitDecomp e (by omega) (by omega) mt hz with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hin⟩
                  · omega
                  · omega
                  · have : e - a = e := by omega
                    rw [this] at hin; exact hin)
              rw [aboveTargets_length bcz bz e] at hsub
              have hsimp : (ctxSize cz + e + 1) * catalan e = ctxCount e := by
                have hae : ctxSize cz = 0 := ha0
                simp [hae, ctxCount]
              exact hsimp ▸ hsub
            rw [← heEq]
            exact Nat.le_trans hle (Nat.mul_le_mul_right _ hcnt)
        · by_cases hb0 : b = 0
          · right; right; right; left
            have hbzX : bz = x := zero_tree' hb0
            have hzEq : plug cz (r bz) = plug cz (r x) := by rw [hbzX]
            have heEq : e = d - 1 - ctxSize cz := by omega
            refine ⟨cz, bcz, by omega, by omega, hzEq, ?_⟩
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
                      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega))
                (List.nodup_range _)
              have : 1 + (a - 1) = a := by omega
              simpa [this] using hs
            have hcnt : ((layer a (d - 1 - a)).filter fun t => (side t).contains (plug cz (r bz))).length ≤
                catalan e := by
              have hsub := filter_length_le_of_nodup (layer a (d - 1 - a)) (layer_nodup a (d - 1 - a))
                (fun t => (side t).contains (plug cz (r bz))) (belowTargets cz bz e)
                (fun t mt pt => by
                  have hz : plug cz (r bz) ∈ side t := by simpa using pt
                  rcases hitDecomp a (by omega) (by omega) mt hz with ⟨_, _, _⟩ | ⟨_, _, hin⟩ | ⟨_, _, _⟩
                  · omega
                  · have : d - 1 - a - b = e := by omega
                    rw [this] at hin; exact hin
                  · omega)
              rw [belowTargets_length bbz e] at hsub
              have hsimp : (size bz + 1) * catalan e = catalan e := by
                have hbe : size bz = 0 := hb0
                simp [hbe]
              exact hsimp ▸ hsub
            rw [← heEq]
            exact Nat.le_trans hle (Nat.mul_le_mul_right _ hcnt)
          · right; right; right; right
            have haRange : 1 ≤ a ∧ a ≤ d - 2 := by omega
            have h2Eq : a + e = d - 1 - b := by omega
            have h2Range : 1 ≤ a + e ∧ a + e ≤ d - 2 := by omega
            refine ⟨cz, bz, bcz, bbz, rfl, by omega, by omega, by omega, ?_⟩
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
                      ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> omega))
                (List.nodup_range _)
              have e1 : 1 + (a - 1) = a := by omega
              have e2 : 1 + (a + e - 1) = a + e := by omega
              simpa [e1, e2] using hp
            have hcnt1 : ((layer a (d - 1 - a)).filter fun t => (side t).contains (plug cz (r bz))).length ≤
                (b + 1) * catalan e := by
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
              exact hsub
            have hcnt2 : ((layer (a + e) (d - 1 - (a + e))).filter fun t => (side t).contains (plug cz (r bz))).length ≤
                (a + e + 1) * catalan e := by
              have hsub := filter_length_le_of_nodup (layer (a + e) (d - 1 - (a + e))) (layer_nodup (a + e) (d - 1 - (a + e)))
                (fun t => (side t).contains (plug cz (r bz))) (aboveTargets cz bz e)
                (fun t mt pt => by
                  have hz : plug cz (r bz) ∈ side t := by simpa using pt
                  rcases hitDecomp (a + e) h2Range.1 h2Range.2 mt hz with ⟨_, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, hin⟩
                  · omega
                  · omega
                  · have : a + e - a = e := by omega
                    rw [this] at hin; exact hin)
              rw [aboveTargets_length bcz bz e] at hsub
              have hsimp : (ctxSize cz + e + 1) * catalan e = (a + e + 1) * catalan e := rfl
              exact hsimp ▸ hsub
            have hm1 := layerMax_mul_layerWeight (d := d) (i := a) haRange.1 haRange.2
            have hm2 := layerMax_mul_layerWeight (d := d) (i := a + e) h2Range.1 h2Range.2
            have hsum1 := Nat.le_trans hpair (Nat.add_le_add
              (Nat.mul_le_mul_right _ hcnt1) (Nat.mul_le_mul_right _ hcnt2))
            have hmul := Nat.mul_le_mul_left (layerMax d a * layerMax d (a + e)) hsum1
            have h1 : (layerMax d a * layerMax d (a + e)) * ((b + 1) * catalan e * layerWeight d a) =
                (b + 1) * catalan e * layerMax d (a + e) * denom d := by
              rw [← hm1]; simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
            have h2 : (layerMax d a * layerMax d (a + e)) * ((a + e + 1) * catalan e * layerWeight d (a + e)) =
                (a + e + 1) * catalan e * layerMax d a * denom d := by
              rw [← hm2]; simp [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]
            have hR : (layerMax d a * layerMax d (a + e)) *
                ((b + 1) * catalan e * layerWeight d a + (a + e + 1) * catalan e * layerWeight d (a + e)) =
                ((b + 1) * catalan e * layerMax d (a + e) +
                 (a + e + 1) * catalan e * layerMax d a) * denom d := by
              rw [Nat.mul_add, h1, h2, ← Nat.add_mul _ _ (denom d)]
            have hres := hR ▸ hmul
            have heEq : d - 1 - ctxSize cz - size bz = e := rfl
            have haeEq : d - size bz = a + e + 1 := by omega
            simpa only [heEq, haeEq, h2Eq] using hres
  · left
    exact hitWeight_eq_zero (fun _ _ _ t ht hz => by
      obtain ⟨ct, bt, bct, _, bbt, _, rfl⟩ := layer_mem_iff.mp ht
      obtain ⟨c', b', bc', bb', eq, _⟩ := side_one_loop bct bbt hz
      exact h1loop ⟨c', b', bc', bb', eq⟩)

/- 二、容量 2 的唯一性。 -/
theorem unique_two {ps : List Tree} (ok : UpTo 2 ps) (tight : ps.length ≤ 2) :
    ps.Perm (compact 0 0) := by
  obtain ⟨rest, perm, _⟩ := extract_rest (by decide : 1 ≤ 2) ok
  have hlen : (series 2 2).length = 2 := by decide
  have hr : rest = [] := List.eq_nil_of_length_eq_zero (by
    have := perm.length_eq
    rw [List.length_append, hlen] at this
    omega)
  have hc : compact 0 0 = series 2 2 := by decide
  rw [hr, List.append_nil, ← hc] at perm
  exact perm

/- 三、容量 5 的唯一性（compact 1 2，68 条）。 -/
private def t5_0 := s x (r (s v x))
private def t5_1 := s (s u (r u)) x
private def t5_2 := s (s (r w) x) x
private def t5_3 := s x (s x (r v))
private def t5_4 := s (r (s x w)) x

private def s5_0 : List Tree := [s x (r x), s x (r w), s x (r u), r (s v x), s x (r (s v x))]
private def s5_1 : List Tree := [r u, s (s x (r u)) x, s (s u (r x)) x, s u (r u), s (s u (r u)) x]
private def s5_2 : List Tree := [r w, s (r w) x, s (s (r x) x) x, s (s (r u) x) x, s (s (r w) x) x]
private def s5_3 : List Tree := [r v, s x (r v), s x (s x (r x)), s x (s x (r u)), s x (s x (r v))]
private def s5_4 : List Tree := [s (r x) x, s (r v) x, s (r u) x, r (s x w), s (r (s x w)) x]

private theorem mem_s5_0 : ∀ z ∈ side t5_0, z ∈ s5_0 := by decide
private theorem mem_s5_1 : ∀ z ∈ side t5_1, z ∈ s5_1 := by decide
private theorem mem_s5_2 : ∀ z ∈ side t5_2, z ∈ s5_2 := by decide
private theorem mem_s5_3 : ∀ z ∈ side t5_3, z ∈ s5_3 := by decide
private theorem mem_s5_4 : ∀ z ∈ side t5_4, z ∈ s5_4 := by decide

private def extra5 : List Tree := [
  s x (s (r u) u),
  s (r v) u,
  s (s x (r w)) x,
  s (r (s w x)) x,
  s x (r (s x v)),
  s (r (s u u)) x,
  s x (r (s u u))
]

private def bitsOf : List (List Tree) → Nat → Tree → Nat
  | [], _, _ => 0
  | sd :: rest, bit, z => (if sd.contains z then bit else 0) ||| bitsOf rest (bit * 2) z

private def mask5 (z : Tree) : Nat := bitsOf (extra5.map side) 1 z

private def covers7 (m : Nat) : Bool :=
  m.testBit 0 && m.testBit 1 && m.testBit 2 && m.testBit 3 &&
  m.testBit 4 && m.testBit 5 && m.testBit 6

private theorem bitsOf_testBit :
    ∀ (sds : List (List Tree)) (k j : Nat) (z : Tree),
      (bitsOf sds (2 ^ k) z).testBit (k + j) =
        match sds[j]? with
        | some sd => sd.contains z
        | none => false
  | [], k, j, _ => by simp [bitsOf, Nat.zero_testBit]
  | sd :: rest, k, 0, z => by
    simp only [bitsOf, Nat.testBit_or, Nat.add_zero, List.getElem?_cons_zero]
    have hrest : (bitsOf rest (2 ^ k * 2) z).testBit k = false := by
      have : ∀ (rs : List (List Tree)) (m : Nat),
          k < m → (bitsOf rs (2 ^ m) z).testBit k = false := by
        intro rs
        induction rs with
        | nil => intro m _; simp [bitsOf, Nat.zero_testBit]
        | cons r rs ih =>
          intro m hkm
          simp only [bitsOf, Nat.testBit_or]
          have hpow : (2 ^ m).testBit k = false := by
            rw [Nat.testBit_two_pow]; simp [show m ≠ k by omega]
          have hbit : (if r.contains z then 2 ^ m else 0).testBit k = false := by
            cases r.contains z with
            | false => simp [Nat.zero_testBit]
            | true => simp [hpow]
          have hr : (bitsOf rs (2 ^ m * 2) z).testBit k = false := by
            rw [show 2 ^ m * 2 = 2 ^ (m + 1) by rw [Nat.pow_succ]]
            exact ih (m + 1) (by omega)
          rw [hbit, hr]; rfl
      rw [show 2 ^ k * 2 = 2 ^ (k + 1) by rw [Nat.pow_succ]]
      exact this rest (k + 1) (by omega)
    rw [hrest, Bool.or_false]
    cases sd.contains z with
    | false => simp [Nat.zero_testBit]
    | true => simp [Nat.testBit_two_pow]
  | sd :: rest, k, j + 1, z => by
    simp only [bitsOf, Nat.testBit_or, List.getElem?_cons_succ]
    have hhead : (if sd.contains z then 2 ^ k else 0).testBit (k + (j + 1)) = false := by
      split
      · rw [Nat.testBit_two_pow]; simp [show k ≠ k + (j + 1) by omega]
      · simp [Nat.zero_testBit]
    rw [hhead, Bool.false_or, show 2 ^ k * 2 = 2 ^ (k + 1) by rw [Nat.pow_succ],
        show k + (j + 1) = (k + 1) + j by omega]
    exact bitsOf_testBit rest (k + 1) j z

private theorem mask5_testBit_of_mem {j : Nat} {t z : Tree}
    (ht : extra5[j]? = some t) (hz : z ∈ side t) : (mask5 z).testBit j = true := by
  have h := bitsOf_testBit (extra5.map side) 0 j z
  simp only [Nat.pow_zero, Nat.zero_add, List.getElem?_map, ht, Option.map_some] at h
  change (bitsOf (extra5.map side) 1 z).testBit j = true
  simpa [hz] using h

private theorem mask5_s5_0 : s5_0.map mask5 = [80, 68, 16, 0, 0] := by decide
private theorem mask5_s5_1 : s5_1.map mask5 = [1, 4, 0, 0, 0] := by decide
private theorem mask5_s5_2 : s5_2.map mask5 = [4, 40, 0, 0, 0] := by decide
private theorem mask5_s5_3 : s5_3.map mask5 = [2, 80, 0, 0, 0] := by decide
private theorem mask5_s5_4 : s5_4.map mask5 = [40, 34, 8, 0, 0] := by decide

private def checkMasks5 (m0 m1 m2 m3 m4 : List (Nat × Nat)) : Bool :=
  m0.all fun (i0, b0) =>
  m1.all fun (i1, b1) =>
  m2.all fun (i2, b2) =>
  m3.all fun (i3, b3) =>
  m4.all fun (i4, b4) =>
    !covers7 (b0 ||| b1 ||| b2 ||| b3 ||| b4) ||
    (i0 == 0 && i1 == 0 && i2 == 0 && i3 == 0 && i4 == 0) ||
    (i0 == 1 && i1 == 0 && i2 == 1 && i3 == 1 && i4 == 1)

private theorem checkMasks5_ok :
    checkMasks5 [(0,80),(1,68),(2,16),(3,0),(4,0)]
                [(0,1),(1,4),(2,0),(3,0),(4,0)]
                [(0,4),(1,40),(2,0),(3,0),(4,0)]
                [(0,2),(1,80),(2,0),(3,0),(4,0)]
                [(0,40),(1,34),(2,8),(3,0),(4,0)] = true := by decide

private theorem mask_pair_of_mem {xs : List Tree} {ms : List Nat} {z : Tree}
    (hlen : xs.length = 5) (hmap : xs.map mask5 = ms) (hz : z ∈ xs) :
    ∃ i b, i < 5 ∧ xs[i]? = some z ∧ (i, b) ∈ (List.range 5).zip ms ∧ b = mask5 z := by
  have aux : ∀ (k : Nat) (ys : List Tree), ys.length = 5 - k → z ∈ ys →
      ∃ i, i < ys.length ∧ ys[i]? = some z ∧
        (k + i, mask5 z) ∈ ((List.range ys.length).map (k + ·)).zip (ys.map mask5) := by
    intro k ys hyl hzy
    induction ys generalizing k with
    | nil => cases hzy
    | cons a as ih =>
      rcases List.mem_cons.mp hzy with rfl | h'
      · refine ⟨0, Nat.zero_lt_succ _, by simp, ?_⟩
        simp [List.range_succ_eq_map, List.zip_cons_cons]
      · obtain ⟨i, hi, eq, hm⟩ := ih (k + 1) (by simp only [List.length_cons] at hyl; omega) h'
        refine ⟨i + 1, Nat.succ_lt_succ hi, by simpa using eq, ?_⟩
        simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
          List.zip_cons_cons, List.mem_cons]
        right
        have heq : (k + ·) ∘ Nat.succ = (k + 1 + ·) := by funext n; simp; omega
        rw [heq]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hm
  obtain ⟨i, hi, eq, hm⟩ := aux 0 xs (by omega) hz
  refine ⟨i, mask5 z, hlen ▸ hi, eq, ?_, rfl⟩
  rw [← hmap]
  simpa [hlen] using hm

private def bad5Mixed : List Tree := [s x (r w), r u, s (r w) x, s x (r v), s (r v) x]
private theorem bad5_cost : cost (series 2 5 ++ bad5Mixed) (s x (r (r v))) = 8 := by decide

theorem unique_five {ps : List Tree} (ok : UpTo 5 ps) (tight : ps.length ≤ 68) :
    ps.Perm (compact 1 2) := by
  obtain ⟨rest, perm, hits⟩ := extract_rest (by decide : 1 ≤ 5) ok
  have hmin := minimal5.2 ps ok
  have hlenC : (compact 1 2).length = 68 := by decide
  have hlenS : (series 2 5).length = 63 := by decide
  have rlen : rest.length = 5 := by
    have eq := perm.length_eq
    rw [List.length_append, hlenS] at eq
    omega
  obtain ⟨z0, h0, m0⟩ := hits t5_0 (by unfold Test; decide)
  obtain ⟨z1, h1, m1⟩ := hits t5_1 (by unfold Test; decide)
  obtain ⟨z2, h2, m2⟩ := hits t5_2 (by unfold Test; decide)
  obtain ⟨z3, h3, m3⟩ := hits t5_3 (by unfold Test; decide)
  obtain ⟨z4, h4, m4⟩ := hits t5_4 (by unfold Test; decide)
  have hnd : [z0, z1, z2, z3, z4].Nodup := by
    have d01 : z0 ≠ z1 := fun e => by subst e; exact (by unfold Separate; decide : Separate t5_0 t5_1) z0 h0 h1
    have d02 : z0 ≠ z2 := fun e => by subst e; exact (by unfold Separate; decide : Separate t5_0 t5_2) z0 h0 h2
    have d03 : z0 ≠ z3 := fun e => by subst e; exact (by unfold Separate; decide : Separate t5_0 t5_3) z0 h0 h3
    have d04 : z0 ≠ z4 := fun e => by subst e; exact (by unfold Separate; decide : Separate t5_0 t5_4) z0 h0 h4
    have d12 : z1 ≠ z2 := fun e => by subst e; exact (by unfold Separate; decide : Separate t5_1 t5_2) z1 h1 h2
    have d13 : z1 ≠ z3 := fun e => by subst e; exact (by unfold Separate; decide : Separate t5_1 t5_3) z1 h1 h3
    have d14 : z1 ≠ z4 := fun e => by subst e; exact (by unfold Separate; decide : Separate t5_1 t5_4) z1 h1 h4
    have d23 : z2 ≠ z3 := fun e => by subst e; exact (by unfold Separate; decide : Separate t5_2 t5_3) z2 h2 h3
    have d24 : z2 ≠ z4 := fun e => by subst e; exact (by unfold Separate; decide : Separate t5_2 t5_4) z2 h2 h4
    have d34 : z3 ≠ z4 := fun e => by subst e; exact (by unfold Separate; decide : Separate t5_3 t5_4) z3 h3 h4
    simp [d01, d02, d03, d04, d12, d13, d14, d23, d24, d34]
  have hsub : ∀ z ∈ [z0, z1, z2, z3, z4], z ∈ rest := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨tail, hrestP⟩ := Garden.Eight.extract hnd hsub
  have hempty : tail = [] := List.eq_nil_of_length_eq_zero (by
    have := hrestP.length_eq
    rw [List.length_append, rlen] at this
    simp only [List.length_cons, List.length_nil] at this
    omega)
  have hrest : rest.Perm [z0, z1, z2, z3, z4] := by simpa [hempty] using hrestP
  have hcov : covers7 (mask5 z0 ||| mask5 z1 ||| mask5 z2 ||| mask5 z3 ||| mask5 z4) = true := by
    have bitOk (j : Nat) (t : Tree) (ht : extra5[j]? = some t) (htest : Test 5 t) :
        (mask5 z0 ||| mask5 z1 ||| mask5 z2 ||| mask5 z3 ||| mask5 z4).testBit j = true := by
      obtain ⟨z, hz, mz⟩ := hits t htest
      have hb := mask5_testBit_of_mem ht hz
      have hmem := hrest.mem_iff.mp mz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      simp only [Nat.testBit_or]
      rcases hmem with rfl | rfl | rfl | rfl | rfl <;> simp [hb]
    have htests : ∀ t ∈ extra5, Test 5 t := by unfold Test; decide
    have b0 := bitOk 0 _ rfl (htests _ (by simp [extra5]))
    have b1 := bitOk 1 _ rfl (htests _ (by simp [extra5]))
    have b2 := bitOk 2 _ rfl (htests _ (by simp [extra5]))
    have b3 := bitOk 3 _ rfl (htests _ (by simp [extra5]))
    have b4 := bitOk 4 _ rfl (htests _ (by simp [extra5]))
    have b5 := bitOk 5 _ rfl (htests _ (by simp [extra5]))
    have b6 := bitOk 6 _ rfl (htests _ (by simp [extra5]))
    unfold covers7; rw [b0, b1, b2, b3, b4, b5, b6]; rfl
  have ⟨i0, b0, _, e0, mp0, hb0⟩ := mask_pair_of_mem (by decide) mask5_s5_0 (mem_s5_0 z0 h0)
  have ⟨i1, b1, _, e1, mp1, hb1⟩ := mask_pair_of_mem (by decide) mask5_s5_1 (mem_s5_1 z1 h1)
  have ⟨i2, b2, _, e2, mp2, hb2⟩ := mask_pair_of_mem (by decide) mask5_s5_2 (mem_s5_2 z2 h2)
  have ⟨i3, b3, _, e3, mp3, hb3⟩ := mask_pair_of_mem (by decide) mask5_s5_3 (mem_s5_3 z3 h3)
  have ⟨i4, b4, _, e4, mp4, hb4⟩ := mask_pair_of_mem (by decide) mask5_s5_4 (mem_s5_4 z4 h4)
  have hok := checkMasks5_ok
  unfold checkMasks5 at hok
  simp only [List.all_eq_true] at hok
  have hres := hok (i0, b0) mp0 (i1, b1) mp1 (i2, b2) mp2 (i3, b3) mp3 (i4, b4) mp4
  rw [hb0, hb1, hb2, hb3, hb4, hcov] at hres
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hres
  rcases hres with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩ | ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  · have ez0 : z0 = s x (r x) := Option.some.inj e0.symm
    have ez1 : z1 = r u := Option.some.inj e1.symm
    have ez2 : z2 = r w := Option.some.inj e2.symm
    have ez3 : z3 = r v := Option.some.inj e3.symm
    have ez4 : z4 = s (r x) x := Option.some.inj e4.symm
    subst ez0 ez1 ez2 ez3 ez4
    have hcomp : compact 1 2 = series 2 5 ++ [r u, r v, r w, s (r x) x, s x (r x)] := by decide
    have htailP : [s x (r x), r u, r w, r v, s (r x) x].Perm
        [r u, r v, r w, s (r x) x, s x (r x)] := by
      have : ∀ a b : List Tree, a.length = b.length → (∀ t ∈ a, a.count t = b.count t) → a.Perm b := by
        intro a b hl hc
        induction a generalizing b with
        | nil => cases b <;> simp_all
        | cons y xs ih =>
          have hx : y ∈ b := List.count_pos_iff_mem.mp (by rw [← hc y (.head _)]; simp)
          have pr : b.Perm (y :: b.erase y) := List.perm_cons_erase hx
          exact (List.Perm.cons y (ih (b.erase y)
            (by have := pr.length_eq; simp only [List.length_cons] at hl this; omega)
            (fun t mt => by
              have h1 := hc t (.tail _ mt)
              have h2 := pr.count_eq t
              by_cases he : t = y
              · subst t; simp only [List.count_cons_self] at h1 h2; omega
              · have hne : y ≠ t := Ne.symm he
                simp only [List.count_cons, beq_iff_eq, show (y == t) = false by simp [hne]] at h1 h2
                omega))).trans pr.symm
      exact this _ _ rfl (by decide)
    rw [hcomp]
    exact perm.trans (List.Perm.append_left _ (hrest.trans htailP))
  · exfalso
    have ez0 : z0 = s x (r w) := Option.some.inj e0.symm
    have ez1 : z1 = r u := Option.some.inj e1.symm
    have ez2 : z2 = s (r w) x := Option.some.inj e2.symm
    have ez3 : z3 = s x (r v) := Option.some.inj e3.symm
    have ez4 : z4 = s (r v) x := Option.some.inj e4.symm
    subst ez0 ez1 ez2 ez3 ez4
    have hpermBad : ps.Perm (series 2 5 ++ bad5Mixed) :=
      perm.trans (List.Perm.append_left _ hrest)
    have hcostLe : cost (series 2 5 ++ bad5Mixed) (s x (r (r v))) ≤ 7 := by
      have h1 := larger_library (fun p mp => hpermBad.mem_iff.mp mp) (s x (r (r v)))
      have h2 := ok (s x (r (r v))) (by decide)
      have hw : worst 5 (size (s x (r (r v)))) = 7 := by decide
      omega
    rw [bad5_cost] at hcostLe
    omega

/- 四、容量 6 的唯一性（compact 1 3，205 条）。 -/
private def isBadPair (z : Tree) : Bool := z == s (r u) x || z == s x (r u)

private def isTail6 (z : Tree) : Bool :=
  (binary z == false) &&
  (match z with
   | .r b => binary b && decide (1 ≤ size b) && decide (size b ≤ 3)
   | .s .x (.r .x) => true
   | .s (.r .x) .x => true
   | _ => false)

private theorem isTail6_iff {z : Tree} :
    isTail6 z = true ↔
      (∃ b, binary b = true ∧ 1 ≤ size b ∧ size b ≤ 3 ∧ z = r b) ∨
      (∃ c, ctxBinary c = true ∧ ctxSize c = 1 ∧ z = plug c (r x)) := by
  constructor
  · intro h
    unfold isTail6 at h
    cases z with
    | x => simp at h
    | r b =>
      simp only [binary, Bool.and_eq_true, beq_self_eq_true, Bool.true_and, decide_eq_true_eq] at h
      exact .inl ⟨b, h.1.1, h.1.2, h.2, rfl⟩
    | s l rr =>
      cases l with
      | x =>
        cases rr with
        | r a =>
          cases a with
          | x => exact .inr ⟨.right x .hole, rfl, rfl, rfl⟩
          | _ => simp [binary] at h
        | _ => simp [binary] at h
      | r a =>
        cases a with
        | x =>
          cases rr with
          | x => exact .inr ⟨.left .hole x, rfl, rfl, rfl⟩
          | _ => simp [binary] at h
        | _ => simp [binary] at h
      | s _ _ => simp [binary] at h
  · rintro (⟨b, bb, s1, s2, rfl⟩ | ⟨c, bc, sc, rfl⟩)
    · simp [isTail6, binary, bb, s1, s2]
    · rcases ctxBinary_size_one bc sc with rfl | rfl <;> decide

private theorem weight6_bound (z : Tree) :
    42 * hitWeight 6 z + (if isBadPair z || isTail6 z then 0 else 7 * denom 6) ≤
    42 * denom 6 + (if isBadPair z then 3 * denom 6 else 0) := by
  have m1 : layerMax 6 1 = 14 := by
    rw [layerMax, max_eq (c := 2) (d := 14) (by rw [ctxCount, catalan_one]) (by rw [show 6 - 1 - 1 = 4 from rfl, catalan_four])]; decide
  have m2 : layerMax 6 2 = 6 := by
    rw [layerMax, max_eq (c := 6) (d := 5) (by rw [ctxCount, catalan_two]) (by rw [show 6 - 1 - 2 = 3 from rfl, catalan_three])]; decide
  have m3 : layerMax 6 3 = 20 := by
    rw [layerMax, max_eq (c := 20) (d := 2) (by rw [ctxCount, catalan_three]) (by rw [show 6 - 1 - 3 = 2 from rfl, catalan_two])]; decide
  have m4 : layerMax 6 4 = 70 := by
    rw [layerMax, max_eq (c := 70) (d := 1) (by rw [ctxCount, catalan_four]) (by rw [show 6 - 1 - 4 = 1 from rfl, catalan_one])]; decide
  have hbound :
      (isBadPair z = true → 42 * hitWeight 6 z ≤ 45 * denom 6) ∧
      (isTail6 z = true → 42 * hitWeight 6 z ≤ 42 * denom 6) ∧
      (isBadPair z = false → isTail6 z = false → 42 * hitWeight 6 z ≤ 35 * denom 6) := by
    rcases hitWeight_cases (d := 6) (by decide) z with h0 | ⟨a, ha1, ha2, hle⟩ |
      ⟨b, bb, sb1, sb2, rfl, hle⟩ | ⟨c, bc, sc1, sc2, rfl, hle⟩ |
      ⟨cz, bz, bcz, bbz, rfl, ha1, hb1, hlt, hmul⟩
    · simp [h0]
    · have hw6 : 6 * layerWeight 6 a ≤ denom 6 := by
        have hm := layerMax_mul_layerWeight (d := 6) (i := a) ha1 ha2
        have h6 : 6 ≤ layerMax 6 a := by
          have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
          rcases this with rfl | rfl | rfl | rfl <;> omega
        exact hm ▸ Nat.mul_le_mul_right _ h6
      have h35 : 42 * hitWeight 6 z ≤ 35 * denom 6 := by omega
      exact ⟨fun _ => by omega, fun _ => by omega, fun _ _ => h35⟩
    · have hb : size b = 1 ∨ size b = 2 ∨ size b = 3 ∨ size b = 4 := by omega
      rcases hb with hb | hb | hb | hb
      · have hle' : hitWeight 6 (r b) ≤ denom 6 := by
          rw [hb] at hle
          have hm := layerMax_mul_layerWeight (d := 6) (i := 4) (by decide) (by decide)
          have hA : ctxCount 4 = 70 := by rw [ctxCount, catalan_four]
          rw [show 6 - 1 - 1 = 4 from rfl, hA] at hle; rw [m4] at hm; omega
        have ht : isTail6 (r b) = true := isTail6_iff.mpr (.inl ⟨b, bb, by omega, by omega, rfl⟩)
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ hf => by simp [ht] at hf⟩
      · have hle' : hitWeight 6 (r b) ≤ denom 6 := by
          rw [hb] at hle
          have hm := layerMax_mul_layerWeight (d := 6) (i := 3) (by decide) (by decide)
          have hA : ctxCount 3 = 20 := by rw [ctxCount, catalan_three]
          rw [show 6 - 1 - 2 = 3 from rfl, hA] at hle; rw [m3] at hm; omega
        have ht : isTail6 (r b) = true := isTail6_iff.mpr (.inl ⟨b, bb, by omega, by omega, rfl⟩)
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ hf => by simp [ht] at hf⟩
      · have hle' : hitWeight 6 (r b) ≤ denom 6 := by
          rw [hb] at hle
          have hm := layerMax_mul_layerWeight (d := 6) (i := 2) (by decide) (by decide)
          have hA : ctxCount 2 = 6 := by rw [ctxCount, catalan_two]
          rw [show 6 - 1 - 3 = 2 from rfl, hA] at hle; rw [m2] at hm; omega
        have ht : isTail6 (r b) = true := isTail6_iff.mpr (.inl ⟨b, bb, by omega, by omega, rfl⟩)
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ hf => by simp [ht] at hf⟩
      · have h35 : 42 * hitWeight 6 (r b) ≤ 35 * denom 6 := by
          rw [hb] at hle
          have hm := layerMax_mul_layerWeight (d := 6) (i := 1) (by decide) (by decide)
          have hA : ctxCount 1 = 2 := by rw [ctxCount, catalan_one]
          rw [show 6 - 1 - 4 = 1 from rfl, hA] at hle; rw [m1] at hm; omega
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ _ => h35⟩
    · have ha : ctxSize c = 1 ∨ ctxSize c = 2 ∨ ctxSize c = 3 ∨ ctxSize c = 4 := by omega
      rcases ha with ha | ha | ha | ha
      · have hle' : hitWeight 6 (plug c (r x)) ≤ denom 6 := by
          rw [ha] at hle
          have hm := layerMax_mul_layerWeight (d := 6) (i := 1) (by decide) (by decide)
          rw [show 6 - 1 - 1 = 4 from rfl, catalan_four] at hle; rw [m1] at hm; omega
        have ht : isTail6 (plug c (r x)) = true := isTail6_iff.mpr (.inr ⟨c, bc, ha, rfl⟩)
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ hf => by simp [ht] at hf⟩
      · have h35 : 42 * hitWeight 6 (plug c (r x)) ≤ 35 * denom 6 := by
          rw [ha] at hle
          have hm := layerMax_mul_layerWeight (d := 6) (i := 2) (by decide) (by decide)
          rw [show 6 - 1 - 2 = 3 from rfl, catalan_three] at hle; rw [m2] at hm; omega
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ _ => h35⟩
      · have h35 : 42 * hitWeight 6 (plug c (r x)) ≤ 35 * denom 6 := by
          rw [ha] at hle
          have hm := layerMax_mul_layerWeight (d := 6) (i := 3) (by decide) (by decide)
          rw [show 6 - 1 - 3 = 2 from rfl, catalan_two] at hle; rw [m3] at hm; omega
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ _ => h35⟩
      · have h35 : 42 * hitWeight 6 (plug c (r x)) ≤ 35 * denom 6 := by
          rw [ha] at hle
          have hm := layerMax_mul_layerWeight (d := 6) (i := 4) (by decide) (by decide)
          rw [show 6 - 1 - 4 = 1 from rfl, catalan_one] at hle; rw [m4] at hm; omega
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ _ => h35⟩
    · have hpairs :
          (ctxSize cz = 1 ∧ size bz = 1) ∨ (ctxSize cz = 1 ∧ size bz = 2) ∨
          (ctxSize cz = 1 ∧ size bz = 3) ∨ (ctxSize cz = 2 ∧ size bz = 1) ∨
          (ctxSize cz = 2 ∧ size bz = 2) ∨ (ctxSize cz = 3 ∧ size bz = 1) := by omega
      rcases hpairs with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
      · have hbad : isBadPair (plug cz (r bz)) = true := by
          have eb := binary_size_one bbz hb
          rcases ctxBinary_size_one bcz ha with ec | ec <;> simp [isBadPair, ec, eb, plug]
        have hnotTail : isTail6 (plug cz (r bz)) = false := by
          have eb := binary_size_one bbz hb
          rcases ctxBinary_size_one bcz ha with ec | ec <;> (rw [ec, eb]; decide)
        have h45 : 42 * hitWeight 6 (plug cz (r bz)) ≤ 45 * denom 6 := by
          rw [ha, hb] at hmul
          rw [show 6 - 1 - 1 = 4 from rfl, show 6 - 1 - 1 - 1 = 3 from rfl, m1, m4, catalan_three] at hmul
          have h1 : 42 * (980 * hitWeight 6 (plug cz (r bz))) ≤ 42 * (1050 * denom 6) :=
            Nat.mul_le_mul_left 42 hmul
          have h2 : 980 * (42 * hitWeight 6 (plug cz (r bz))) ≤ 980 * (45 * denom 6) := by
            calc 980 * (42 * hitWeight 6 (plug cz (r bz)))
                = 42 * (980 * hitWeight 6 (plug cz (r bz))) := by simp [Nat.mul_left_comm, Nat.mul_comm]
              _ ≤ 42 * (1050 * denom 6) := h1
              _ = 980 * (45 * denom 6) := by
                rw [← Nat.mul_assoc, ← Nat.mul_assoc]
          exact Nat.le_of_mul_le_mul_left h2 (by decide)
        exact ⟨fun _ => h45, fun ht => by simp [hnotTail] at ht, fun hf _ => by simp [hbad] at hf⟩
      · have h35 : 42 * hitWeight 6 (plug cz (r bz)) ≤ 35 * denom 6 := by
          rw [ha, hb] at hmul
          rw [show 6 - 1 - 2 = 3 from rfl, show 6 - 1 - 1 - 2 = 2 from rfl, m1, m3, catalan_two] at hmul
          omega
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ _ => h35⟩
      · have h35 : 42 * hitWeight 6 (plug cz (r bz)) ≤ 35 * denom 6 := by
          rw [ha, hb] at hmul
          rw [show 6 - 1 - 3 = 2 from rfl, show 6 - 1 - 1 - 3 = 1 from rfl, m1, m2, catalan_one] at hmul
          omega
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ _ => h35⟩
      · have h35 : 42 * hitWeight 6 (plug cz (r bz)) ≤ 35 * denom 6 := by
          rw [ha, hb] at hmul
          rw [show 6 - 1 - 1 = 4 from rfl, show 6 - 1 - 2 - 1 = 2 from rfl, m2, m4, catalan_two] at hmul
          omega
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ _ => h35⟩
      · have h35 : 42 * hitWeight 6 (plug cz (r bz)) ≤ 35 * denom 6 := by
          rw [ha, hb] at hmul
          rw [show 6 - 1 - 2 = 3 from rfl, show 6 - 1 - 2 - 2 = 1 from rfl, m2, m3, catalan_one] at hmul
          omega
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ _ => h35⟩
      · have h35 : 42 * hitWeight 6 (plug cz (r bz)) ≤ 35 * denom 6 := by
          rw [ha, hb] at hmul
          rw [show 6 - 1 - 1 = 4 from rfl, show 6 - 1 - 3 - 1 = 1 from rfl, m3, m4, catalan_one] at hmul
          omega
        exact ⟨fun _ => by omega, fun _ => by omega, fun _ _ => h35⟩
  cases hbp : isBadPair z with
  | true => simp only [Bool.true_or, ↓reduceIte, Nat.add_zero]; exact hbound.1 hbp
  | false =>
    cases htp : isTail6 z with
    | true => simp only [Bool.false_or, ↓reduceIte, Nat.add_zero]; exact hbound.2.1 htp
    | false =>
      simp only [Bool.false_or, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      have := hbound.2.2 hbp htp; omega

private theorem badPair_not_in_layer_mid {d i : Nat} (h1 : 2 ≤ i) (h2 : i ≤ d - 3)
    {t : Tree} (ht : t ∈ layer i (d - 1 - i)) {z : Tree} (hz : z ∈ side t) :
    isBadPair z = false := by
  obtain ⟨ct, bt, bct, sct, bbt, sbt, rfl⟩ := layer_mem_iff.mp ht
  obtain ⟨cz, bz, bcz, _, eq, hcases⟩ := side_one_loop bct bbt hz
  cases hbp : isBadPair z with
  | false => rfl
  | true =>
    exfalso
    simp only [isBadPair, Bool.or_eq_true, beq_iff_eq] at hbp
    rcases hbp with rfl | rfl
    · have hp := plug_loop_inj bcz (c2 := .left .hole x) (b2 := u) rfl eq.symm
      have hsc : ctxSize cz = 1 := by rw [hp.1]; rfl
      have hsb : size bz = 1 := by rw [hp.2]; rfl
      rcases hcases with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hb, _⟩
      · rw [← hc] at sct; omega
      · rw [← hc] at sct; omega
      · rw [← hb] at sbt; omega
    · have hp := plug_loop_inj bcz (c2 := .right x .hole) (b2 := u) rfl eq.symm
      have hsc : ctxSize cz = 1 := by rw [hp.1]; rfl
      have hsb : size bz = 1 := by rw [hp.2]; rfl
      rcases hcases with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hb, _⟩
      · rw [← hc] at sct; omega
      · rw [← hc] at sct; omega
      · rw [← hb] at sbt; omega

theorem unique_six {ps : List Tree} (ok : UpTo 6 ps) (tight : ps.length ≤ 205) :
    ps.Perm (compact 1 3) := by
  obtain ⟨rest, perm, hits⟩ := extract_rest (by decide : 1 ≤ 6) ok
  have hmin := minimal6.2 ps ok
  have hlenS : (series 2 6).length = 195 := by
    rw [exactPure_disjoint_append 2 6 (by decide), sumBetween_eq_range (by decide),
        show 6 - 2 + 1 = 5 from rfl]
    simp only [sumRangeFrom]
    rw [show 2 + 1 = 3 from rfl, show 3 + 1 = 4 from rfl, show 4 + 1 = 5 from rfl,
        show 5 + 1 = 6 from rfl, catalan_two, catalan_three, catalan_four, catalan_five, catalan_six]
  have hlenC : (compact 1 3).length = 205 := by
    rw [compact_length 1 3, show 1 + 3 + 2 = 6 from rfl]
    have hp : pureFloor 6 = 195 := by
      rw [pureFloor, ← exactPure_disjoint_append 2 6 (by decide), hlenS]
    have hcat : sumBetween 1 3 catalan = 8 := by
      rw [sumBetween_eq_range (by decide), show 3 - 1 + 1 = 3 from rfl,
          sumRangeFrom_3_1 catalan catalan_one catalan_two catalan_three]
    have hctx : sumBetween 1 1 ctxCount = 2 := by
      rw [sumBetween_eq_range (by decide)]; simp [sumRangeFrom, ctxCount, catalan_one]
    rw [hp, hcat, hctx]
  have rlen : rest.length = 10 := by
    have eq := perm.length_eq
    rw [List.length_append, hlenS] at eq
    omega
  have hnd : rest.Nodup := by
    by_cases h : rest.Nodup
    · exact h
    · exfalso
      have shrink : ∀ (xs : List Tree), ¬ xs.Nodup →
          ∃ ys : List Tree, ys.length < xs.length ∧ ∀ t ∈ xs, t ∈ ys := by
        intro xs hxs
        induction xs with
        | nil => exact (hxs .nil).elim
        | cons a as ih =>
          by_cases ha : a ∈ as
          · exact ⟨as, Nat.lt_succ_self _, fun t mt => by
              rcases List.mem_cons.mp mt with rfl | h'
              · exact ha
              · exact h'⟩
          · have hna : ¬ as.Nodup := fun hn => hxs (List.nodup_cons.mpr ⟨ha, hn⟩)
            obtain ⟨ys, hlt, hsub⟩ := ih hna
            exact ⟨a :: ys, Nat.succ_lt_succ hlt, fun t mt => by
              rcases List.mem_cons.mp mt with rfl | h'
              · exact .head _
              · exact .tail _ (hsub t h')⟩
      obtain ⟨ys, hlt, hsub⟩ := shrink rest h
      have hok' : UpTo 6 (series 2 6 ++ ys) := fun t ht =>
        Nat.le_trans (larger_library (fun p mp => by
          rcases List.mem_append.mp (perm.mem_iff.mp mp) with h1 | h2
          · exact List.mem_append.mpr (.inl h1)
          · exact List.mem_append.mpr (.inr (hsub p h2))) t) (ok t ht)
      have hge := minimal6.2 _ hok'
      rw [hlenC, List.length_append, hlenS] at hge
      omega
  have hlow := double_count (d := 6) (by decide) (rest := rest) (fun i h1 h2 t mt => by
    obtain ⟨z, hz, mz⟩ := hits t (layer_test h1 h2 mt)
    exact ⟨z, mz, hz⟩)
  have hm6 : mixedFloor 6 = 10 := by
    rw [mixedFloor, show 6 - 2 = 4 from rfl, sumBetween_eq_range (by decide), show 4 - 1 + 1 = 4 from rfl,
        sumRangeFrom_4_1 (fun i => min (ctxCount i) (catalan (6 - 1 - i)))
          (a1 := 2) (a2 := 5) (a3 := 2) (a4 := 1)
          (by dsimp only; rw [min_eq (c := 2) (d := 14) (by rw [ctxCount, catalan_one]) (by rw [show 6 - 1 - 1 = 4 from rfl, catalan_four])]; decide)
          (by dsimp only; rw [min_eq (c := 6) (d := 5) (by rw [ctxCount, catalan_two]) (by rw [show 6 - 1 - 2 = 3 from rfl, catalan_three])]; decide)
          (by dsimp only; rw [min_eq (c := 20) (d := 2) (by rw [ctxCount, catalan_three]) (by rw [show 6 - 1 - 3 = 2 from rfl, catalan_two])]; decide)
          (by dsimp only; rw [min_eq (c := 70) (d := 1) (by rw [ctxCount, catalan_four]) (by rw [show 6 - 1 - 4 = 1 from rfl, catalan_one])]; decide)]
  rw [hm6] at hlow
  have hsum := listSum_le_of_forall rest
    (fun z => 42 * hitWeight 6 z + (if isBadPair z || isTail6 z then 0 else 7 * denom 6))
    (fun z => 42 * denom 6 + (if isBadPair z then 3 * denom 6 else 0))
    (fun z _ => weight6_bound z)
  rw [listSum_add_eq, listSum_mul_left_eq, listSum_add_eq, listSum_map_const, rlen] at hsum
  have hexcess : listSum (rest.map fun z => if isBadPair z then 3 * denom 6 else 0) ≤ 6 * denom 6 := by
    have h := listSum_ite_const_le_of_nodup hnd (3 * denom 6) isBadPair
      (ys := [s (r u) x, s x (r u)]) (fun z _ hb => by
        simp only [isBadPair, Bool.or_eq_true, beq_iff_eq] at hb
        rcases hb with rfl | rfl <;> simp)
    simp only [List.length_cons, List.length_nil] at h
    omega
  have hD := denom_pos 6
  have hdef : listSum (rest.map fun z => if isBadPair z || isTail6 z then 0 else 7 * denom 6) ≤
      6 * denom 6 := by omega
  have hall : ∀ z ∈ rest, isBadPair z = true ∨ isTail6 z = true := by
    intro z mz
    cases hb : isBadPair z with
    | true => exact .inl rfl
    | false =>
      cases ht : isTail6 z with
      | true => exact .inr rfl
      | false =>
        exfalso
        have hsingle := listSum_single_ge
          (f := fun y => if isBadPair y || isTail6 y then 0 else 7 * denom 6) mz
        simp only [hb, ht, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hsingle
        omega
  have hall' : ∀ z ∈ rest,
      (∃ b, binary b = true ∧ 1 ≤ size b ∧ size b ≤ 3 ∧ z = r b) ∨
      (∃ c, ctxBinary c = true ∧ ctxSize c = 1 ∧ z = plug c (r x)) ∨
      isBadPair z = true := by
    intro z mz
    rcases hall z mz with hb | ht
    · exact .inr (.inr hb)
    · rcases isTail6_iff.mp ht with hr | hi
      · exact .inl hr
      · exact .inr (.inl hi)
  have hforce : ∀ z ∈ (series 1 3).map r ++ (series 1 1).bind inserts, z ∈ rest := by
    intro z mz
    rcases List.mem_append.mp mz with mr | mi
    · obtain ⟨b, mb, rfl⟩ := List.mem_map.mp mr
      obtain ⟨bb, sb1, sb2⟩ := series_iff.mp mb
      have hsb : size b = 1 ∨ size b = 2 ∨ size b = 3 := by omega
      rcases hsb with h1 | h2 | h3
      · have eb : b = u := binary_size_one bb h1
        subst eb
        let t := s (s u (r u)) u
        obtain ⟨y, hy, my⟩ := hits t (by unfold Test; decide)
        have hnoBad : isBadPair y = false := by
          have : ∀ w ∈ side t, isBadPair w = false := by decide
          exact this y hy
        have hone : (∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ 4 ∧ y = r b') ∨
            (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ 4 ∧ y = plug c' (r x)) := by
          rcases hall' y my with ⟨b', bb', s1, s2, eq⟩ | ⟨c', bc', s1, eq⟩ | hbad
          · exact .inl ⟨b', bb', s1, by omega, eq⟩
          · exact .inr ⟨c', bc', by omega, by omega, eq⟩
          · rw [hnoBad] at hbad; cases hbad
        rcases one_sided_hits_layer (d := 6) (i := 4) (by decide) (by decide)
            (c := .left (.right u .hole) u) (b := u) rfl rfl rfl rfl hone hy with rfl | rfl
        · exact my
        · exfalso
          rcases hall' _ my with ⟨b', _, _, _, eq⟩ | ⟨c', bc', sc', eq⟩ | hbad
          · have := plug_loop_inj (c1 := .left (.right u .hole) u) (c2 := .hole) rfl rfl eq
            have : ctxSize (.left (.right u .hole) u) = 0 := by rw [this.1]; rfl
            simp [ctxSize] at this
          · have ec := (plug_loop_inj (c1 := .left (.right u .hole) u) (c2 := c') rfl bc' eq).1
            rw [← ec] at sc'; simp [ctxSize, u, size] at sc'
          · rw [hnoBad] at hbad; cases hbad
      · let c0 : Ctx := .right v .hole
        have ht : plug c0 (r b) ∈ layer 3 (6 - 1 - 3) :=
          layer_mem_iff.mpr ⟨c0, b, rfl, rfl, bb, h2, rfl⟩
        obtain ⟨y, hy, my⟩ := hits _ (layer_test (d := 6) (i := 3) (by decide) (by decide) ht)
        have hnoBad := badPair_not_in_layer_mid (d := 6) (i := 3) (by decide) (by decide) ht hy
        have hone : (∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ 4 ∧ y = r b') ∨
            (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ 4 ∧ y = plug c' (r x)) := by
          rcases hall' y my with ⟨b', bb', s1, s2, eq⟩ | ⟨c', bc', s1, eq⟩ | hbad
          · exact .inl ⟨b', bb', s1, by omega, eq⟩
          · exact .inr ⟨c', bc', by omega, by omega, eq⟩
          · rw [hnoBad] at hbad; cases hbad
        rcases one_sided_hits_layer (d := 6) (i := 3) (by decide) (by decide)
            (c := c0) (b := b) rfl bb rfl h2 hone hy with rfl | rfl
        · exact my
        · exfalso
          rcases hall' _ my with ⟨_, _, _, _, eq⟩ | ⟨c', bc', sc', eq⟩ | hbad
          · have := plug_loop_inj (c1 := c0) (c2 := .hole) rfl rfl eq
            have : ctxSize c0 = 0 := by rw [this.1]; rfl
            simp [c0, ctxSize, v, u, size] at this
          · have ec := (plug_loop_inj (c1 := c0) (c2 := c') rfl bc' eq).1
            rw [← ec] at sc'; simp [c0, ctxSize, v, u, size] at sc'
          · rw [hnoBad] at hbad; cases hbad
      · let c0 : Ctx := .right u .hole
        have ht : plug c0 (r b) ∈ layer 2 (6 - 1 - 2) :=
          layer_mem_iff.mpr ⟨c0, b, rfl, rfl, bb, h3, rfl⟩
        obtain ⟨y, hy, my⟩ := hits _ (layer_test (d := 6) (i := 2) (by decide) (by decide) ht)
        have hnoBad := badPair_not_in_layer_mid (d := 6) (i := 2) (by decide) (by decide) ht hy
        have hone : (∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ 4 ∧ y = r b') ∨
            (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ 4 ∧ y = plug c' (r x)) := by
          rcases hall' y my with ⟨b', bb', s1, s2, eq⟩ | ⟨c', bc', s1, eq⟩ | hbad
          · exact .inl ⟨b', bb', s1, by omega, eq⟩
          · exact .inr ⟨c', bc', by omega, by omega, eq⟩
          · rw [hnoBad] at hbad; cases hbad
        rcases one_sided_hits_layer (d := 6) (i := 2) (by decide) (by decide)
            (c := c0) (b := b) rfl bb rfl h3 hone hy with rfl | rfl
        · exact my
        · exfalso
          rcases hall' _ my with ⟨_, _, _, _, eq⟩ | ⟨c', bc', sc', eq⟩ | hbad
          · have := plug_loop_inj (c1 := c0) (c2 := .hole) rfl rfl eq
            have : ctxSize c0 = 0 := by rw [this.1]; rfl
            simp [c0, ctxSize, u, size] at this
          · have ec := (plug_loop_inj (c1 := c0) (c2 := c') rfl bc' eq).1
            rw [← ec] at sc'; simp [c0, ctxSize, u, size] at sc'
          · rw [hnoBad] at hbad; cases hbad
    · obtain ⟨t, mt, hz⟩ := List.mem_bind.mp mi
      obtain ⟨bt, s1, s2⟩ := series_iff.mp mt
      have et : t = u := binary_size_one bt (by omega)
      subst et
      have hopts : z = s (r x) x ∨ z = s x (r x) := by
        simp only [inserts, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
        · exact .inl rfl
        · exact .inr rfl
      rcases hopts with rfl | rfl
      · let w6 := s (r (s u v)) x
        obtain ⟨y, hy, my⟩ := hits w6 (by unfold Test; decide)
        have hnoBad : isBadPair y = false := by
          have : ∀ q ∈ side w6, isBadPair q = false := by decide
          exact this y hy
        have hone : (∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ 4 ∧ y = r b') ∨
            (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ 4 ∧ y = plug c' (r x)) := by
          rcases hall' y my with ⟨b', bb', sa, sb, eq⟩ | ⟨c', bc', sa, eq⟩ | hbad
          · exact .inl ⟨b', bb', sa, by omega, eq⟩
          · exact .inr ⟨c', bc', by omega, by omega, eq⟩
          · rw [hnoBad] at hbad; cases hbad
        rcases one_sided_hits_layer (d := 6) (i := 1) (by decide) (by decide)
            (c := .left .hole x) (b := s u v) rfl rfl rfl rfl hone hy with rfl | rfl
        · exfalso
          rcases hall' _ my with ⟨_, _, _, sb, eq⟩ | ⟨c', bc', sc', eq⟩ | hbad
          · have eb := Tree.r.inj eq; subst eb; simp [u, v, size] at sb
          · have ec := (plug_loop_inj (c1 := .hole) (c2 := c') rfl bc' eq).1
            rw [← ec] at sc'; simp [ctxSize] at sc'
          · rw [hnoBad] at hbad; cases hbad
        · exact my
      · let w6 := s x (r (s u v))
        obtain ⟨y, hy, my⟩ := hits w6 (by unfold Test; decide)
        have hnoBad : isBadPair y = false := by
          have : ∀ q ∈ side w6, isBadPair q = false := by decide
          exact this y hy
        have hone : (∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ 4 ∧ y = r b') ∨
            (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ 4 ∧ y = plug c' (r x)) := by
          rcases hall' y my with ⟨b', bb', sa, sb, eq⟩ | ⟨c', bc', sa, eq⟩ | hbad
          · exact .inl ⟨b', bb', sa, by omega, eq⟩
          · exact .inr ⟨c', bc', by omega, by omega, eq⟩
          · rw [hnoBad] at hbad; cases hbad
        rcases one_sided_hits_layer (d := 6) (i := 1) (by decide) (by decide)
            (c := .right x .hole) (b := s u v) rfl rfl rfl rfl hone hy with rfl | rfl
        · exfalso
          rcases hall' _ my with ⟨b', _, _, sb, eq⟩ | ⟨c', bc', sc', eq⟩ | hbad
          · have eb := Tree.r.inj eq; subst eb; simp [u, v, size] at sb
          · have ec := (plug_loop_inj (c1 := .hole) (c2 := c') rfl bc' eq).1
            rw [← ec] at sc'; simp [ctxSize] at sc'
          · rw [hnoBad] at hbad; cases hbad
        · exact my
  obtain ⟨tnd, tlen⟩ := tail_nodup_and_len (lo := 1) (hi := 3) (by decide) (by decide)
  have htlen : ((series 1 3).map r ++ (series 1 1).bind inserts).length = 10 := by
    rw [tlen]
    have hcat : sumBetween 1 3 catalan = 8 := by
      rw [sumBetween_eq_range (by decide), show 3 - 1 + 1 = 3 from rfl,
          sumRangeFrom_3_1 catalan catalan_one catalan_two catalan_three]
    have hctx : sumBetween 1 1 ctxCount = 2 := by
      rw [sumBetween_eq_range (by decide)]; simp [sumRangeFrom, ctxCount, catalan_one]
    rw [hcat, hctx]
  obtain ⟨extra, hrestP⟩ := Garden.Eight.extract tnd hforce
  have hempty : extra = [] := List.eq_nil_of_length_eq_zero (by
    have := hrestP.length_eq
    rw [List.length_append, rlen, htlen] at this; omega)
  have hfinal : rest.Perm ((series 1 3).map r ++ (series 1 1).bind inserts) := by
    simpa [hempty] using hrestP
  rw [compact, List.append_assoc]
  exact perm.trans (List.Perm.append_left _ hfinal)

/- 五、容量 7 的唯一性（compact 2 3，640 条）。 -/
private theorem tight7_classify {z : Tree} (heq : hitWeight 7 z = denom 7) :
    (∃ b, binary b = true ∧ 1 ≤ size b ∧ size b ≤ 3 ∧ z = r b) ∨
    (∃ c, ctxBinary c = true ∧ 1 ≤ ctxSize c ∧ ctxSize c ≤ 2 ∧ z = plug c (r x)) ∨
    isBadPair z = true := by
  have hD := denom_pos 7
  have m1 : layerMax 7 1 = 42 := by
    rw [layerMax, max_eq (c := 2) (d := 42) (by rw [ctxCount, catalan_one]) (by rw [show 7 - 1 - 1 = 5 from rfl, catalan_five])]; decide
  have m2 : layerMax 7 2 = 14 := by
    rw [layerMax, max_eq (c := 6) (d := 14) (by rw [ctxCount, catalan_two]) (by rw [show 7 - 1 - 2 = 4 from rfl, catalan_four])]; decide
  have m3 : layerMax 7 3 = 20 := by
    rw [layerMax, max_eq (c := 20) (d := 5) (by rw [ctxCount, catalan_three]) (by rw [show 7 - 1 - 3 = 3 from rfl, catalan_three])]; decide
  have m4 : layerMax 7 4 = 70 := by
    rw [layerMax, max_eq (c := 70) (d := 2) (by rw [ctxCount, catalan_four]) (by rw [show 7 - 1 - 4 = 2 from rfl, catalan_two])]; decide
  have m5 : layerMax 7 5 = 252 := by
    rw [layerMax, max_eq (c := 252) (d := 1) (by rw [ctxCount, catalan_five]) (by rw [show 7 - 1 - 5 = 1 from rfl, catalan_one])]; decide
  rcases hitWeight_cases (d := 7) (by decide) z with h0 | ⟨a, ha1, ha2, hle⟩ |
    ⟨b, bb, sb1, sb2, rfl, hle⟩ | ⟨c, bc, sc1, sc2, rfl, hle⟩ |
    ⟨cz, bz, bcz, bbz, rfl, ha1, hb1, hlt, hmul⟩
  · omega
  · exfalso
    have hm := layerMax_mul_layerWeight (d := 7) (i := a) ha1 ha2
    have h2 : 2 ≤ layerMax 7 a := by
      have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
    have : 2 * hitWeight 7 z ≤ denom 7 := by
      calc 2 * hitWeight 7 z ≤ 2 * layerWeight 7 a := Nat.mul_le_mul_left 2 hle
        _ ≤ layerMax 7 a * layerWeight 7 a := Nat.mul_le_mul_right _ h2
        _ = denom 7 := hm
    omega
  · by_cases h3 : size b ≤ 3
    · exact .inl ⟨b, bb, sb1, h3, rfl⟩
    · exfalso
      have : size b = 4 ∨ size b = 5 := by omega
      rcases this with hb | hb
      · rw [hb] at hle
        have hm := layerMax_mul_layerWeight (d := 7) (i := 2) (by decide) (by decide)
        have hA : ctxCount 2 = 6 := by rw [ctxCount, catalan_two]
        rw [show 7 - 1 - 4 = 2 from rfl, hA] at hle; rw [m2] at hm; omega
      · rw [hb] at hle
        have hm := layerMax_mul_layerWeight (d := 7) (i := 1) (by decide) (by decide)
        have hA : ctxCount 1 = 2 := by rw [ctxCount, catalan_one]
        rw [show 7 - 1 - 5 = 1 from rfl, hA] at hle; rw [m1] at hm; omega
  · by_cases h2 : ctxSize c ≤ 2
    · exact .inr (.inl ⟨c, bc, sc1, h2, rfl⟩)
    · exfalso
      have : ctxSize c = 3 ∨ ctxSize c = 4 ∨ ctxSize c = 5 := by omega
      rcases this with ha | ha | ha
      · rw [ha] at hle
        have hm := layerMax_mul_layerWeight (d := 7) (i := 3) (by decide) (by decide)
        rw [show 7 - 1 - 3 = 3 from rfl, catalan_three] at hle; rw [m3] at hm; omega
      · rw [ha] at hle
        have hm := layerMax_mul_layerWeight (d := 7) (i := 4) (by decide) (by decide)
        rw [show 7 - 1 - 4 = 2 from rfl, catalan_two] at hle; rw [m4] at hm; omega
      · rw [ha] at hle
        have hm := layerMax_mul_layerWeight (d := 7) (i := 5) (by decide) (by decide)
        rw [show 7 - 1 - 5 = 1 from rfl, catalan_one] at hle; rw [m5] at hm; omega
  · have hcases :
        (ctxSize cz = 1 ∧ size bz = 1) ∨ (ctxSize cz = 1 ∧ size bz = 2) ∨
        (ctxSize cz = 1 ∧ size bz = 3) ∨ (ctxSize cz = 1 ∧ size bz = 4) ∨
        (ctxSize cz = 2 ∧ size bz = 1) ∨ (ctxSize cz = 2 ∧ size bz = 2) ∨
        (ctxSize cz = 2 ∧ size bz = 3) ∨ (ctxSize cz = 3 ∧ size bz = 1) ∨
        (ctxSize cz = 3 ∧ size bz = 2) ∨ (ctxSize cz = 4 ∧ size bz = 1) := by omega
    rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ |
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · right; right
      have eb := binary_size_one bbz hb
      rcases ctxBinary_size_one bcz ha with ec | ec <;> simp [isBadPair, ec, eb, plug]
    · exfalso; rw [ha, hb, show 7 - 1 - 2 = 4 from rfl, show 7 - 1 - 1 - 2 = 3 from rfl, m1, m4, catalan_three, heq] at hmul; omega
    · exfalso; rw [ha, hb, show 7 - 1 - 3 = 3 from rfl, show 7 - 1 - 1 - 3 = 2 from rfl, m1, m3, catalan_two, heq] at hmul; omega
    · exfalso; rw [ha, hb, show 7 - 1 - 4 = 2 from rfl, show 7 - 1 - 1 - 4 = 1 from rfl, m1, m2, catalan_one, heq] at hmul; omega
    · exfalso; rw [ha, hb, show 7 - 1 - 1 = 5 from rfl, show 7 - 1 - 2 - 1 = 3 from rfl, m2, m5, catalan_three, heq] at hmul; omega
    · exfalso; rw [ha, hb, show 7 - 1 - 2 = 4 from rfl, show 7 - 1 - 2 - 2 = 2 from rfl, m2, m4, catalan_two, heq] at hmul; omega
    · exfalso; rw [ha, hb, show 7 - 1 - 3 = 3 from rfl, show 7 - 1 - 2 - 3 = 1 from rfl, m2, m3, catalan_one, heq] at hmul; omega
    · exfalso; rw [ha, hb, show 7 - 1 - 1 = 5 from rfl, show 7 - 1 - 3 - 1 = 2 from rfl, m3, m5, catalan_two, heq] at hmul; omega
    · exfalso; rw [ha, hb, show 7 - 1 - 2 = 4 from rfl, show 7 - 1 - 3 - 2 = 1 from rfl, m3, m4, catalan_one, heq] at hmul; omega
    · exfalso; rw [ha, hb, show 7 - 1 - 1 = 5 from rfl, show 7 - 1 - 4 - 1 = 1 from rfl, m4, m5, catalan_one, heq] at hmul; omega

theorem unique_seven {ps : List Tree} (ok : UpTo 7 ps) (tight : ps.length ≤ 640) :
    ps.Perm (compact 2 3) := by
  have c7 : catalan 7 = 429 := by
    have := catalan_step 6; simp only [catalan_six, show 6 + 1 = 7 from rfl] at this; omega
  have hlenS : (series 2 7).length = 624 := by
    rw [exactPure_disjoint_append 2 7 (by decide), sumBetween_eq_range (by decide),
        show 7 - 2 + 1 = 6 from rfl,
        sumRangeFrom_6_2 catalan catalan_two catalan_three catalan_four catalan_five catalan_six c7]
  have hm7 : mixedFloor 7 = 16 := by
    rw [mixedFloor, show 7 - 2 = 5 from rfl, sumBetween_eq_range (by decide), show 5 - 1 + 1 = 5 from rfl,
        sumRangeFrom_5_1 (fun i => min (ctxCount i) (catalan (7 - 1 - i)))
          (a1 := 2) (a2 := 6) (a3 := 5) (a4 := 2) (a5 := 1)
          (by dsimp only; rw [min_eq (c := 2) (d := 42) (by rw [ctxCount, catalan_one]) (by rw [show 7 - 1 - 1 = 5 from rfl, catalan_five])]; decide)
          (by dsimp only; rw [min_eq (c := 6) (d := 14) (by rw [ctxCount, catalan_two]) (by rw [show 7 - 1 - 2 = 4 from rfl, catalan_four])]; decide)
          (by dsimp only; rw [min_eq (c := 20) (d := 5) (by rw [ctxCount, catalan_three]) (by rw [show 7 - 1 - 3 = 3 from rfl, catalan_three])]; decide)
          (by dsimp only; rw [min_eq (c := 70) (d := 2) (by rw [ctxCount, catalan_four]) (by rw [show 7 - 1 - 4 = 2 from rfl, catalan_two])]; decide)
          (by dsimp only; rw [min_eq (c := 252) (d := 1) (by rw [ctxCount, catalan_five]) (by rw [show 7 - 1 - 5 = 1 from rfl, catalan_one])]; decide)]
  obtain ⟨tnd, tlen⟩ := tail_nodup_and_len (lo := 2) (hi := 3) (by decide) (by decide)
  have htlen : ((series 1 3).map r ++ (series 1 2).bind inserts).length = 16 := by
    rw [tlen]
    have hcat : sumBetween 1 3 catalan = 8 := by
      rw [sumBetween_eq_range (by decide), show 3 - 1 + 1 = 3 from rfl,
          sumRangeFrom_3_1 catalan catalan_one catalan_two catalan_three]
    have hctx : sumBetween 1 2 ctxCount = 8 := by
      rw [sumBetween_eq_range (by decide), show 2 - 1 + 1 = 2 from rfl,
          sumRangeFrom_2_1 ctxCount (by rw [ctxCount, catalan_one]) (by rw [ctxCount, catalan_two])]
    rw [hcat, hctx]
  have hlenC : (compact 2 3).length = 640 := by
    rw [compact, List.append_assoc, List.length_append, hlenS, htlen]
  obtain ⟨rest, perm, hits⟩ := extract_rest (by decide : 1 ≤ 7) ok
  have hmin := minimal7.2 ps ok
  have rlen : rest.length = 16 := by
    have eq := perm.length_eq
    rw [List.length_append, hlenS] at eq
    omega
  have hlow := double_count (d := 7) (by decide) (rest := rest) (fun i h1 h2 t mt => by
    obtain ⟨z, hz, mz⟩ := hits t (layer_test h1 h2 mt)
    exact ⟨z, mz, hz⟩)
  have hhigh : listSum (rest.map (hitWeight 7)) ≤ rest.length * denom 7 := by
    calc listSum (rest.map (hitWeight 7))
        ≤ listSum (rest.map fun _ => denom 7) :=
          listSum_le_of_forall rest (hitWeight 7) (fun _ => denom 7)
            (fun z _ => (hitWeight_bound_core (by decide) z).1)
      _ = rest.length * denom 7 := listSum_map_const rest (denom 7)
  rw [hm7] at hlow
  have hsumEq : listSum (rest.map (hitWeight 7)) = listSum (rest.map fun _ => denom 7) := by
    rw [listSum_map_const, rlen]
    rw [rlen] at hhigh
    exact Nat.le_antisymm hhigh hlow
  have hallTight : ∀ z ∈ rest, hitWeight 7 z = denom 7 :=
    listSum_eq_imp_forall_eq rest (hitWeight 7) (fun _ => denom 7)
      (fun z _ => (hitWeight_bound_core (by decide) z).1) hsumEq
  have hall' := fun z mz => tight7_classify (hallTight z mz)
  have hforce : ∀ z ∈ (series 1 3).map r ++ (series 1 2).bind inserts, z ∈ rest := by
    intro z mz
    rcases List.mem_append.mp mz with mr | mi
    · obtain ⟨b, mb, rfl⟩ := List.mem_map.mp mr
      obtain ⟨bb, sb1, sb2⟩ := series_iff.mp mb
      have hsb : size b = 1 ∨ size b = 2 ∨ size b = 3 := by omega
      rcases hsb with h1 | h2 | h3
      · have eb : b = u := binary_size_one bb h1
        subst eb
        let t := s (s v (r u)) u
        obtain ⟨y, hy, my⟩ := hits t (by unfold Test; decide)
        have hnoBad : isBadPair y = false := by
          have : ∀ q ∈ side t, isBadPair q = false := by decide
          exact this y hy
        have hone : (∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ 5 ∧ y = r b') ∨
            (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ 5 ∧ y = plug c' (r x)) := by
          rcases hall' y my with ⟨b', bb', sa, sb, eq⟩ | ⟨c', bc', sa, sb, eq⟩ | hbad
          · exact .inl ⟨b', bb', sa, by omega, eq⟩
          · exact .inr ⟨c', bc', sa, by omega, eq⟩
          · rw [hnoBad] at hbad; cases hbad
        rcases one_sided_hits_layer (d := 7) (i := 5) (by decide) (by decide)
            (c := .left (.right v .hole) u) (b := u) rfl rfl rfl rfl hone hy with rfl | rfl
        · exact my
        · exfalso
          rcases hall' _ my with ⟨_, _, _, _, eq⟩ | ⟨c', bc', _, sc', eq⟩ | hbad
          · have := plug_loop_inj (c1 := .left (.right v .hole) u) (c2 := .hole) rfl rfl eq
            have : ctxSize (.left (.right v .hole) u) = 0 := by rw [this.1]; rfl
            simp [ctxSize, v, u, size] at this
          · have ec := (plug_loop_inj (c1 := .left (.right v .hole) u) (c2 := c') rfl bc' eq).1
            rw [← ec] at sc'; simp [ctxSize, v, u, size] at sc'
          · rw [hnoBad] at hbad; cases hbad
      · let c0 : Ctx := .right (s u u) .hole
        have ht : plug c0 (r b) ∈ layer 4 (7 - 1 - 4) :=
          layer_mem_iff.mpr ⟨c0, b, rfl, rfl, bb, h2, rfl⟩
        obtain ⟨y, hy, my⟩ := hits _ (layer_test (d := 7) (i := 4) (by decide) (by decide) ht)
        have hnoBad := badPair_not_in_layer_mid (d := 7) (i := 4) (by decide) (by decide) ht hy
        have hone : (∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ 5 ∧ y = r b') ∨
            (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ 5 ∧ y = plug c' (r x)) := by
          rcases hall' y my with ⟨b', bb', sa, sb, eq⟩ | ⟨c', bc', sa, sb, eq⟩ | hbad
          · exact .inl ⟨b', bb', sa, by omega, eq⟩
          · exact .inr ⟨c', bc', sa, by omega, eq⟩
          · rw [hnoBad] at hbad; cases hbad
        rcases one_sided_hits_layer (d := 7) (i := 4) (by decide) (by decide)
            (c := c0) (b := b) rfl bb rfl h2 hone hy with rfl | rfl
        · exact my
        · exfalso
          rcases hall' _ my with ⟨_, _, _, _, eq⟩ | ⟨c', bc', _, sc', eq⟩ | hbad
          · have := plug_loop_inj (c1 := c0) (c2 := .hole) rfl rfl eq
            have : ctxSize c0 = 0 := by rw [this.1]; rfl
            simp [c0, ctxSize, u, size] at this
          · have ec := (plug_loop_inj (c1 := c0) (c2 := c') rfl bc' eq).1
            rw [← ec] at sc'; simp [c0, ctxSize, u, size] at sc'
          · rw [hnoBad] at hbad; cases hbad
      · let c0 : Ctx := .right v .hole
        have ht : plug c0 (r b) ∈ layer 3 (7 - 1 - 3) :=
          layer_mem_iff.mpr ⟨c0, b, rfl, rfl, bb, h3, rfl⟩
        obtain ⟨y, hy, my⟩ := hits _ (layer_test (d := 7) (i := 3) (by decide) (by decide) ht)
        have hnoBad := badPair_not_in_layer_mid (d := 7) (i := 3) (by decide) (by decide) ht hy
        have hone : (∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ 5 ∧ y = r b') ∨
            (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ 5 ∧ y = plug c' (r x)) := by
          rcases hall' y my with ⟨b', bb', sa, sb, eq⟩ | ⟨c', bc', sa, sb, eq⟩ | hbad
          · exact .inl ⟨b', bb', sa, by omega, eq⟩
          · exact .inr ⟨c', bc', sa, by omega, eq⟩
          · rw [hnoBad] at hbad; cases hbad
        rcases one_sided_hits_layer (d := 7) (i := 3) (by decide) (by decide)
            (c := c0) (b := b) rfl bb rfl h3 hone hy with rfl | rfl
        · exact my
        · exfalso
          rcases hall' _ my with ⟨_, _, _, _, eq⟩ | ⟨c', bc', _, sc', eq⟩ | hbad
          · have := plug_loop_inj (c1 := c0) (c2 := .hole) rfl rfl eq
            have : ctxSize c0 = 0 := by rw [this.1]; rfl
            simp [c0, ctxSize, v, u, size] at this
          · have ec := (plug_loop_inj (c1 := c0) (c2 := c') rfl bc' eq).1
            rw [← ec] at sc'; simp [c0, ctxSize, v, u, size] at sc'
          · rw [hnoBad] at hbad; cases hbad
    · obtain ⟨t, mt, hz⟩ := List.mem_bind.mp mi
      obtain ⟨bt, s1, s2⟩ := series_iff.mp mt
      rw [inserts_eq_leafCtxs] at hz
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bc, hp⟩ := (leafCtxs_mem bt).mp hc
      have hsc : ctxSize c = size t := by
        have := congrArg size hp; rw [plug_size, size] at this; omega
      have hsc' : ctxSize c = 1 ∨ ctxSize c = 2 := by omega
      rcases hsc' with h1 | h2
      · rcases ctxBinary_size_one bc h1 with rfl | rfl
        · let w7 := s (r (s v v)) x
          obtain ⟨y, hy, my⟩ := hits w7 (by unfold Test; decide)
          have hnoBad : isBadPair y = false := by
            have : ∀ q ∈ side w7, isBadPair q = false := by decide
            exact this y hy
          have hone : (∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ 5 ∧ y = r b') ∨
              (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ 5 ∧ y = plug c' (r x)) := by
            rcases hall' y my with ⟨b', bb', sa, sb, eq⟩ | ⟨c', bc', sa, sb, eq⟩ | hbad
            · exact .inl ⟨b', bb', sa, by omega, eq⟩
            · exact .inr ⟨c', bc', sa, by omega, eq⟩
            · rw [hnoBad] at hbad; cases hbad
          rcases one_sided_hits_layer (d := 7) (i := 1) (by decide) (by decide)
              (c := .left .hole x) (b := s v v) rfl rfl rfl rfl hone hy with rfl | rfl
          · exfalso
            rcases hall' _ my with ⟨b', _, _, sb, eq⟩ | ⟨c', bc', sa, _, eq⟩ | hbad
            · have eb := Tree.r.inj eq; subst eb; simp [v, u, size] at sb
            · have ec := (plug_loop_inj (c1 := .hole) (c2 := c') rfl bc' eq).1
              rw [← ec] at sa; simp [ctxSize] at sa
            · rw [hnoBad] at hbad; cases hbad
          · exact my
        · let w7 := s x (r (s v v))
          obtain ⟨y, hy, my⟩ := hits w7 (by unfold Test; decide)
          have hnoBad : isBadPair y = false := by
            have : ∀ q ∈ side w7, isBadPair q = false := by decide
            exact this y hy
          have hone : (∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ 5 ∧ y = r b') ∨
              (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ 5 ∧ y = plug c' (r x)) := by
            rcases hall' y my with ⟨b', bb', sa, sb, eq⟩ | ⟨c', bc', sa, sb, eq⟩ | hbad
            · exact .inl ⟨b', bb', sa, by omega, eq⟩
            · exact .inr ⟨c', bc', sa, by omega, eq⟩
            · rw [hnoBad] at hbad; cases hbad
          rcases one_sided_hits_layer (d := 7) (i := 1) (by decide) (by decide)
              (c := .right x .hole) (b := s v v) rfl rfl rfl rfl hone hy with rfl | rfl
          · exfalso
            rcases hall' _ my with ⟨b', _, _, sb, eq⟩ | ⟨c', bc', sa, _, eq⟩ | hbad
            · have eb := Tree.r.inj eq; subst eb; simp [v, u, size] at sb
            · have ec := (plug_loop_inj (c1 := .hole) (c2 := c') rfl bc' eq).1
              rw [← ec] at sa; simp [ctxSize] at sa
            · rw [hnoBad] at hbad; cases hbad
          · exact my
      · let b0 : Tree := s u v
        have ht : plug c (r b0) ∈ layer 2 (7 - 1 - 2) :=
          layer_mem_iff.mpr ⟨c, b0, bc, h2, rfl, rfl, rfl⟩
        obtain ⟨y, hy, my⟩ := hits _ (layer_test (d := 7) (i := 2) (by decide) (by decide) ht)
        have hnoBad := badPair_not_in_layer_mid (d := 7) (i := 2) (by decide) (by decide) ht hy
        have hone : (∃ b', binary b' = true ∧ 1 ≤ size b' ∧ size b' ≤ 5 ∧ y = r b') ∨
            (∃ c', ctxBinary c' = true ∧ 1 ≤ ctxSize c' ∧ ctxSize c' ≤ 5 ∧ y = plug c' (r x)) := by
          rcases hall' y my with ⟨b', bb', sa, sb, eq⟩ | ⟨c', bc', sa, sb, eq⟩ | hbad
          · exact .inl ⟨b', bb', sa, by omega, eq⟩
          · exact .inr ⟨c', bc', sa, by omega, eq⟩
          · rw [hnoBad] at hbad; cases hbad
        rcases one_sided_hits_layer (d := 7) (i := 2) (by decide) (by decide)
            (c := c) (b := b0) bc rfl h2 rfl hone hy with rfl | rfl
        · exfalso
          rcases hall' _ my with ⟨b', _, _, sb, eq⟩ | ⟨c', bc', sa, _, eq⟩ | hbad
          · have eb := Tree.r.inj eq; subst eb; simp [b0, u, v, size] at sb
          · have ec := (plug_loop_inj (c1 := .hole) (c2 := c') rfl bc' eq).1
            rw [← ec] at sa; simp [ctxSize] at sa
          · rw [hnoBad] at hbad; cases hbad
        · exact my
  obtain ⟨extra, hrestP⟩ := Garden.Eight.extract tnd hforce
  have hempty : extra = [] := List.eq_nil_of_length_eq_zero (by
    have := hrestP.length_eq
    rw [List.length_append, rlen, htlen] at this; omega)
  have hfinal : rest.Perm ((series 1 3).map r ++ (series 1 2).bind inserts) := by
    simpa [hempty] using hrestP
  rw [compact, List.append_assoc]
  exact perm.trans (List.Perm.append_left _ hfinal)

#print axioms unique_two
#print axioms unique_five
#print axioms unique_six
#print axioms unique_seven
end Garden.Capacity
