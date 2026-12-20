import Capacity.Library

/- 纯串联二叉树、顶向下上下文与 Rémy 双射。
   用显式列表与双射建立 Catalan 递推 (n+2) * C_{n+1} = (4n+2) * C_n，
   以及后续计数下界所需的全部单调性与比值不等式。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree

/- 精确规模的纯串联二叉树。通过 `series 0 n` 复用已有的无重复引理 `series_nodup`。 -/
def exactPure (n : Nat) : List Tree :=
  (series 0 n).filter (fun t => decide (size t = n))

def catalan (n : Nat) : Nat := (exactPure n).length

def ctxCount (i : Nat) : Nat := (i + 1) * catalan i

def sumRangeFrom (start : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | len + 1, f => f start + sumRangeFrom (start + 1) len f

def sumBetween (lo hi : Nat) (f : Nat → Nat) : Nat :=
  if lo ≤ hi then sumRangeFrom lo (hi - lo + 1) f else 0

theorem sumRangeFrom_zero (s : Nat) (f : Nat → Nat) : sumRangeFrom s 0 f = 0 := rfl

theorem sumRangeFrom_add (s a b : Nat) (f : Nat → Nat) :
    sumRangeFrom s (a + b) f = sumRangeFrom s a f + sumRangeFrom (s + a) b f := by
  induction a generalizing s with
  | zero => simp [sumRangeFrom]
  | succ a ih =>
    rw [Nat.succ_add, sumRangeFrom, sumRangeFrom, ih (s + 1)]
    have : s + 1 + a = s + (a + 1) := by omega
    rw [this]
    omega

theorem sumRangeFrom_succ_end (s a : Nat) (f : Nat → Nat) :
    sumRangeFrom s (a + 1) f = sumRangeFrom s a f + f (s + a) := by
  rw [sumRangeFrom_add s a 1 f, sumRangeFrom, sumRangeFrom]
  omega

theorem sumRangeFrom_congr {s len : Nat} {f g : Nat → Nat}
    (h : ∀ i, s ≤ i → i < s + len → f i = g i) :
    sumRangeFrom s len f = sumRangeFrom s len g := by
  induction len generalizing s with
  | zero => rfl
  | succ len ih =>
    rw [sumRangeFrom, sumRangeFrom, h s (Nat.le_refl _) (by omega)]
    have := ih (s := s + 1) (fun i h1 h2 => h i (by omega) (by omega))
    omega

theorem sumRangeFrom_le {s len : Nat} {f g : Nat → Nat}
    (h : ∀ i, s ≤ i → i < s + len → f i ≤ g i) :
    sumRangeFrom s len f ≤ sumRangeFrom s len g := by
  induction len generalizing s with
  | zero => exact Nat.le_refl _
  | succ len ih =>
    rw [sumRangeFrom, sumRangeFrom]
    exact Nat.add_le_add (h s (Nat.le_refl _) (by omega))
      (ih (fun i h1 h2 => h i (by omega) (by omega)))

theorem sumRangeFrom_add_fn (s len : Nat) (f g : Nat → Nat) :
    sumRangeFrom s len (fun i => f i + g i) =
    sumRangeFrom s len f + sumRangeFrom s len g := by
  induction len generalizing s with
  | zero => simp [sumRangeFrom]
  | succ len ih =>
    rw [sumRangeFrom, sumRangeFrom, sumRangeFrom, ih (s + 1)]
    omega

theorem sumRangeFrom_mul_right (s len c : Nat) (f : Nat → Nat) :
    sumRangeFrom s len (fun i => f i * c) = sumRangeFrom s len f * c := by
  induction len generalizing s with
  | zero => simp [sumRangeFrom]
  | succ len ih =>
    rw [sumRangeFrom, sumRangeFrom, ih (s + 1), Nat.add_mul]

def listSum : List Nat → Nat
  | [] => 0
  | n :: ns => n + listSum ns

theorem listSum_append (xs ys : List Nat) :
    listSum (xs ++ ys) = listSum xs + listSum ys := by
  induction xs with
  | nil => simp [listSum]
  | cons a as ih => simp [listSum, ih]; omega

theorem listSum_map_const {α : Type} (xs : List α) (c : Nat) :
    listSum (xs.map (fun _ => c)) = xs.length * c := by
  induction xs with
  | nil => simp [listSum]
  | cons _ as ih => simp [listSum, ih, Nat.succ_mul]; omega

theorem length_bind_eq {α β : Type} (xs : List α) (f : α → List β) :
    (xs.bind f).length = listSum (xs.map (fun a => (f a).length)) := by
  induction xs with
  | nil => simp [List.bind, List.join, listSum]
  | cons a as ih =>
    change ((f a) ++ (as.bind f)).length = (f a).length + listSum (as.map (fun b => (f b).length))
    rw [List.length_append, ih]

theorem nodup_append_iff {α : Type} {xs ys : List α} :
    (xs ++ ys).Nodup ↔ xs.Nodup ∧ ys.Nodup ∧ ∀ a ∈ xs, a ∉ ys := by
  induction xs with
  | nil => simp [List.Nodup]
  | cons a as ih =>
    simp only [List.cons_append, List.nodup_cons, List.mem_append, not_or, ih, List.mem_cons]
    constructor
    · rintro ⟨⟨hna, hny⟩, ⟨ha, hb, hdis⟩⟩
      exact ⟨⟨hna, ha⟩, hb, fun b hb' => by
        rcases hb' with rfl | hb''
        · exact hny
        · exact hdis b hb''⟩
    · rintro ⟨⟨hna, ha⟩, hb, hdis⟩
      exact ⟨⟨hna, hdis a (.inl rfl)⟩, ⟨ha, hb, fun b hb' => hdis b (.inr hb')⟩⟩

theorem sumRangeFrom_eq_listSum_map (s len : Nat) (f : Nat → Nat) :
    sumRangeFrom s len f = listSum ((List.range len).map (fun k => f (s + k))) := by
  induction len generalizing s with
  | zero => simp [sumRangeFrom, listSum]
  | succ len ih =>
    rw [sumRangeFrom, List.range_succ_eq_map, List.map_cons, listSum, ih (s + 1)]
    simp only [Nat.add_zero]
    congr 1
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    simp only [Function.comp]
    congr 1
    omega

theorem sumRangeFrom_rev_eq (a len : Nat) (f : Nat → Nat) :
    sumRangeFrom 0 len (fun k => f (a + len - 1 - k)) = sumRangeFrom a len f := by
  induction len generalizing a with
  | zero => simp [sumRangeFrom]
  | succ len ih =>
    rw [sumRangeFrom, sumRangeFrom_succ_end]
    have h0 : a + (len + 1) - 1 - 0 = a + len := by omega
    rw [h0]
    have htail :
        sumRangeFrom 1 len (fun k => f (a + (len + 1) - 1 - k)) =
        sumRangeFrom 0 len (fun k => f (a + len - 1 - k)) := by
      have shift : ∀ (s m : Nat) (g : Nat → Nat),
          sumRangeFrom (s + 1) m g = sumRangeFrom s m (fun k => g (k + 1)) := by
        intro s m g
        induction m generalizing s with
        | zero => rfl
        | succ m ihm =>
          rw [sumRangeFrom, sumRangeFrom, ihm (s + 1)]
      rw [shift 0 len]
      apply sumRangeFrom_congr
      intro k _ _
      congr 1
      omega
    rw [htail, ih a]
    omega

theorem sumBetween_eq_range {lo hi : Nat} (h : lo ≤ hi) (f : Nat → Nat) :
    sumBetween lo hi f = sumRangeFrom lo (hi - lo + 1) f := by
  simp [sumBetween, h]

theorem sumBetween_empty {lo hi : Nat} (h : hi < lo) (f : Nat → Nat) :
    sumBetween lo hi f = 0 := by
  simp [sumBetween, Nat.not_le_of_gt h]

theorem sumBetween_rev (lo hi : Nat) (f : Nat → Nat) :
    sumBetween lo hi (fun i => f (lo + hi - i)) = sumBetween lo hi f := by
  by_cases h : lo ≤ hi
  · rw [sumBetween_eq_range h, sumBetween_eq_range h]
    have shift : ∀ (s m : Nat) (g : Nat → Nat),
        sumRangeFrom s m g = sumRangeFrom 0 m (fun k => g (s + k)) := by
      intro s m g
      induction m generalizing s with
      | zero => rfl
      | succ m ihm =>
        rw [sumRangeFrom, sumRangeFrom, ihm (s + 1)]
        have : sumRangeFrom 1 m (fun k => g (s + k)) = sumRangeFrom 0 m (fun k => g (s + 1 + k)) := by
          have sh2 : ∀ (t m : Nat) (q : Nat → Nat),
              sumRangeFrom (t + 1) m q = sumRangeFrom t m (fun k => q (k + 1)) := by
            intro t m q
            induction m generalizing t with
            | zero => rfl
            | succ m ih2 => rw [sumRangeFrom, sumRangeFrom, ih2 (t + 1)]
          rw [sh2 0 m]
          apply sumRangeFrom_congr
          intro k _ _
          congr 1
          omega
        simp only [Nat.add_zero]
        rw [this]
    rw [shift lo (hi - lo + 1)]
    have heq : sumRangeFrom 0 (hi - lo + 1) (fun k => f (lo + hi - (lo + k))) =
               sumRangeFrom 0 (hi - lo + 1) (fun k => f (lo + (hi - lo + 1) - 1 - k)) := by
      apply sumRangeFrom_congr
      intro k _ hk
      congr 1
      omega
    rw [heq, sumRangeFrom_rev_eq lo (hi - lo + 1) f]
  · simp [sumBetween, h]

theorem exactPure_iff {n : Nat} {t : Tree} :
    t ∈ exactPure n ↔ binary t = true ∧ size t = n := by
  simp only [exactPure, List.mem_filter, series_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨b, _, _⟩, eq⟩; exact ⟨b, eq⟩
  · rintro ⟨b, eq⟩; exact ⟨⟨b, Nat.zero_le _, by omega⟩, eq⟩

theorem exactPure_nodup (n : Nat) : (exactPure n).Nodup :=
  (List.filter_sublist _).nodup (series_nodup 0 n)

private def leftComb : Nat → Tree
  | 0 => x
  | n + 1 => s (leftComb n) x

private theorem leftComb_spec (n : Nat) : binary (leftComb n) = true ∧ size (leftComb n) = n := by
  induction n with
  | zero => simp [leftComb, binary, size]
  | succ n ih => simp [leftComb, binary, size, ih.1, ih.2]

theorem catalan_pos (n : Nat) : 0 < catalan n := by
  have hmem : leftComb n ∈ exactPure n := exactPure_iff.mpr (leftComb_spec n)
  exact List.length_pos_of_mem hmem

theorem catalan_zero : catalan 0 = 1 := by
  have h : exactPure 0 = [x] := by decide
  rw [catalan, h]; rfl
theorem catalan_one : catalan 1 = 1 := by
  have h : exactPure 1 = [s x x] := by decide
  rw [catalan, h]; rfl

theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l1 l2 : List α}
    (nd : l1.Nodup) (sub : ∀ a ∈ l1, a ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
    obtain ⟨haNot, ndAs⟩ := List.nodup_cons.mp nd
    have ha : a ∈ l2 := sub a (.head _)
    have hsub : ∀ b ∈ as, b ∈ l2.erase a := fun b hb =>
      (List.mem_erase_of_ne (fun e => haNot (by rw [← e]; exact hb))).mpr (sub b (.tail _ hb))
    have le := ih ndAs hsub
    rw [List.length_erase_of_mem ha] at le
    have pos : 0 < l2.length := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

theorem length_eq_of_nodup_iff {α : Type} [DecidableEq α] {l1 l2 : List α}
    (nd1 : l1.Nodup) (nd2 : l2.Nodup) (iff : ∀ a, a ∈ l1 ↔ a ∈ l2) : l1.length = l2.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset nd1 (fun a h => (iff a).mp h))
    (nodup_length_le_of_subset nd2 (fun a h => (iff a).mpr h))

/- 顶向下纯二元上下文。 -/
inductive Ctx where
  | hole
  | left (c : Ctx) (b : Tree)
  | right (a : Tree) (c : Ctx)
  deriving DecidableEq, Repr

def plug : Ctx → Tree → Tree
  | .hole, u => u
  | .left c b, u => s (plug c u) b
  | .right a c, u => s a (plug c u)

def ctxBinary : Ctx → Bool
  | .hole => true
  | .left c b => ctxBinary c && binary b
  | .right a c => binary a && ctxBinary c

def ctxSize : Ctx → Nat
  | .hole => 0
  | .left c b => ctxSize c + size b + 1
  | .right a c => size a + ctxSize c + 1

def ctxComp : Ctx → Ctx → Ctx
  | .hole, c2 => c2
  | .left c1 b, c2 => .left (ctxComp c1 c2) b
  | .right a c1, c2 => .right a (ctxComp c1 c2)

theorem plug_size (c : Ctx) (u : Tree) : size (plug c u) = ctxSize c + size u := by
  induction c with
  | hole => simp [plug, ctxSize]
  | left c b ih => simp [plug, ctxSize, size, ih]; omega
  | right a c ih => simp [plug, ctxSize, size, ih]; omega

theorem plug_binary (c : Ctx) (u : Tree) : binary (plug c u) = (ctxBinary c && binary u) := by
  induction c with
  | hole => simp [plug, ctxBinary]
  | left c b ih => simp [plug, ctxBinary, binary, ih, Bool.and_right_comm]
  | right a c ih => simp [plug, ctxBinary, binary, ih, Bool.and_assoc]

theorem plug_tips {c : Ctx} (hc : ctxBinary c = true) (u : Tree) :
    tips (plug c u) = ctxSize c + tips u := by
  induction c with
  | hole => simp [plug, ctxSize]
  | left c b ih =>
    simp only [ctxBinary, Bool.and_eq_true] at hc
    rw [plug, tips, ih hc.1, tips_binary hc.2, ctxSize]
    omega
  | right a c ih =>
    simp only [ctxBinary, Bool.and_eq_true] at hc
    rw [plug, tips, ih hc.2, tips_binary hc.1, ctxSize]
    omega

theorem plug_comp (c1 c2 : Ctx) (u : Tree) :
    plug (ctxComp c1 c2) u = plug c1 (plug c2 u) := by
  induction c1 with
  | hole => rfl
  | left c1 b ih => simp [ctxComp, plug, ih]
  | right a c1 ih => simp [ctxComp, plug, ih]

theorem ctxComp_binary (c1 c2 : Ctx) :
    ctxBinary (ctxComp c1 c2) = (ctxBinary c1 && ctxBinary c2) := by
  induction c1 with
  | hole => simp [ctxComp, ctxBinary]
  | left c1 b ih => simp [ctxComp, ctxBinary, ih, Bool.and_right_comm]
  | right a c1 ih => simp [ctxComp, ctxBinary, ih, Bool.and_assoc]

theorem ctxComp_size (c1 c2 : Ctx) :
    ctxSize (ctxComp c1 c2) = ctxSize c1 + ctxSize c2 := by
  induction c1 with
  | hole => simp [ctxComp, ctxSize]
  | left c1 b ih => simp [ctxComp, ctxSize, ih]; omega
  | right a c1 ih => simp [ctxComp, ctxSize, ih]; omega

theorem plug_inj_tree {c : Ctx} {u1 u2 : Tree} (h : plug c u1 = plug c u2) : u1 = u2 := by
  induction c with
  | hole => exact h
  | left c b ih => exact ih (Tree.s.inj h).1
  | right a c ih => exact ih (Tree.s.inj h).2

theorem plug_loop_inj {c1 c2 : Ctx} {b1 b2 : Tree}
    (hc1 : ctxBinary c1 = true) (hc2 : ctxBinary c2 = true)
    (h : plug c1 (r b1) = plug c2 (r b2)) : c1 = c2 ∧ b1 = b2 := by
  have noLoopPlug : ∀ (c : Ctx) (t : Tree), ctxBinary c = true → binary t = true → t ≠ plug c (r b2) := by
    intro c t hc bt heq
    have := congrArg binary heq
    rw [bt, plug_binary, hc] at this
    simp [binary] at this
  have noLoopPlug' : ∀ (c : Ctx) (t : Tree), ctxBinary c = true → binary t = true → plug c (r b1) ≠ t := by
    intro c t hc bt heq
    have := congrArg binary heq
    rw [bt, plug_binary, hc] at this
    simp [binary] at this
  induction c1 generalizing c2 with
  | hole =>
    cases c2 with
    | hole => exact ⟨rfl, Tree.r.inj h⟩
    | left c2 b => simp [plug] at h
    | right a c2 => simp [plug] at h
  | left c1 b ih =>
    simp only [ctxBinary, Bool.and_eq_true] at hc1
    cases c2 with
    | hole => simp [plug] at h
    | left c2 d =>
      simp only [ctxBinary, Bool.and_eq_true] at hc2
      obtain ⟨h1, h2⟩ := Tree.s.inj h
      obtain ⟨ec, eb⟩ := ih hc1.1 hc2.1 h1
      subst ec eb h2
      exact ⟨rfl, rfl⟩
    | right a c2 =>
      simp only [ctxBinary, Bool.and_eq_true] at hc2
      obtain ⟨h1, _⟩ := Tree.s.inj h
      exact (noLoopPlug' c1 a hc1.1 hc2.1 h1).elim
  | right a c1 ih =>
    simp only [ctxBinary, Bool.and_eq_true] at hc1
    cases c2 with
    | hole => simp [plug] at h
    | left c2 d =>
      simp only [ctxBinary, Bool.and_eq_true] at hc2
      obtain ⟨h1, _⟩ := Tree.s.inj h
      exact (noLoopPlug c2 a hc2.1 hc1.1 h1).elim
    | right d c2 =>
      simp only [ctxBinary, Bool.and_eq_true] at hc2
      obtain ⟨h1, h2⟩ := Tree.s.inj h
      obtain ⟨ec, eb⟩ := ih hc1.2 hc2.2 h2
      subst ec eb h1
      exact ⟨rfl, rfl⟩

/- 叶子上下文列表。 -/
def leafCtxs : Tree → List Ctx
  | x => [.hole]
  | r _ => []
  | s a b => (leafCtxs a).map (fun c => .left c b) ++ (leafCtxs b).map (fun c => .right a c)

theorem leafCtxs_length {t : Tree} (bt : binary t = true) :
    (leafCtxs t).length = size t + 1 := by
  induction t with
  | x => rfl
  | r => cases bt
  | s a b ha hb =>
    simp only [binary, Bool.and_eq_true] at bt
    simp [leafCtxs, size, ha bt.1, hb bt.2]
    omega

theorem leafCtxs_mem {t : Tree} (bt : binary t = true) {c : Ctx} :
    c ∈ leafCtxs t ↔ ctxBinary c = true ∧ plug c x = t := by
  induction t generalizing c with
  | x =>
    cases c <;> simp [leafCtxs, ctxBinary, plug]
  | r => cases bt
  | s a b ha hb =>
    simp only [binary, Bool.and_eq_true] at bt
    cases c with
    | hole => simp [leafCtxs, plug]
    | left c d =>
      simp only [leafCtxs, List.mem_append, List.mem_map, Ctx.left.injEq, ctxBinary,
        Bool.and_eq_true, plug, Tree.s.injEq, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · rintro ⟨c', hc', rfl, rfl⟩
        obtain ⟨hb1, hp1⟩ := (ha bt.1).mp hc'
        exact ⟨⟨hb1, bt.2⟩, hp1, rfl⟩
      · rintro ⟨⟨hb1, _⟩, hp1, rfl⟩
        exact ⟨c, (ha bt.1).mpr ⟨hb1, hp1⟩, rfl, rfl⟩
    | right d c =>
      simp only [leafCtxs, List.mem_append, List.mem_map, Ctx.right.injEq, ctxBinary,
        Bool.and_eq_true, plug, Tree.s.injEq, reduceCtorEq, and_false, exists_false, false_or]
      constructor
      · rintro ⟨c', hc', rfl, rfl⟩
        obtain ⟨hb2, hp2⟩ := (hb bt.2).mp hc'
        exact ⟨⟨bt.1, hb2⟩, rfl, hp2⟩
      · rintro ⟨⟨_, hb2⟩, rfl, hp2⟩
        exact ⟨c, (hb bt.2).mpr ⟨hb2, hp2⟩, rfl, rfl⟩

private theorem nodup_map_inj {α β : Type} {f : α → β} {xs : List α}
    (inj : ∀ a b, f a = f b → a = b) (nd : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨hn, ht⟩ := List.nodup_cons.mp nd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih ht⟩
    obtain ⟨b, mb, e⟩ := List.mem_map.mp hm
    exact hn (inj b a e ▸ mb)

theorem leafCtxs_nodup (t : Tree) : (leafCtxs t).Nodup := by
  induction t with
  | x => decide
  | r => simp [leafCtxs]
  | s a b ha hb =>
    rw [leafCtxs, nodup_append_iff]
    refine ⟨?_, ?_, ?_⟩
    · exact nodup_map_inj (fun _ _ e => (Ctx.left.inj e).1) ha
    · exact nodup_map_inj (fun _ _ e => (Ctx.right.inj e).2) hb
    · intro c m1 m2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp m1
      obtain ⟨_, _, h⟩ := List.mem_map.mp m2
      cases h

theorem inserts_eq_leafCtxs (t : Tree) :
    inserts t = (leafCtxs t).map (fun c => plug c (r x)) := by
  induction t with
  | x => rfl
  | r => rfl
  | s a b ha hb =>
    simp [inserts, leafCtxs, ha, hb, List.map_append, List.map_map]
    rfl

def exactCtx (n : Nat) : List Ctx := (exactPure n).bind leafCtxs

theorem exactCtx_iff {n : Nat} {c : Ctx} :
    c ∈ exactCtx n ↔ ctxBinary c = true ∧ ctxSize c = n := by
  simp only [exactCtx, List.mem_bind]
  constructor
  · rintro ⟨t, ht, hc⟩
    obtain ⟨bt, sz⟩ := exactPure_iff.mp ht
    obtain ⟨bc, hp⟩ := (leafCtxs_mem bt).mp hc
    refine ⟨bc, ?_⟩
    have := congrArg size hp
    rw [plug_size, size] at this
    omega
  · rintro ⟨bc, sz⟩
    refine ⟨plug c x, exactPure_iff.mpr ?_, (leafCtxs_mem ?_).mpr ⟨bc, rfl⟩⟩
    · exact ⟨by simp [plug_binary, bc, binary], by rw [plug_size, size]; omega⟩
    · simp [plug_binary, bc, binary]

theorem exactCtx_nodup (n : Nat) : (exactCtx n).Nodup := by
  unfold exactCtx
  rw [List.Nodup, List.pairwise_bind]
  refine ⟨fun t _ => leafCtxs_nodup t, ?_⟩
  have pw : (exactPure n).Pairwise (fun t1 t2 => t1 ≠ t2) := exactPure_nodup n
  have strengthen : ∀ (xs : List Tree), xs.Pairwise (fun a b => a ≠ b) →
      (∀ t ∈ xs, binary t = true) →
      xs.Pairwise (fun a b => binary a = true ∧ binary b = true ∧ a ≠ b) := by
    intro xs hpw hb
    induction hpw with
    | nil => exact .nil
    | cons h _ ih =>
      refine .cons (fun b mb => ⟨hb _ (.head _), hb b (.tail _ mb), h b mb⟩)
        (ih (fun t mt => hb t (.tail _ mt)))
  refine List.Pairwise.imp ?_ (strengthen (exactPure n) pw
    (fun t ht => (exactPure_iff.mp ht).1))
  intro t1 t2 ⟨bt1, bt2, ne⟩ c1 m1 c2 m2 eq
  subst c2
  have p1 := ((leafCtxs_mem bt1).mp m1).2
  have p2 := ((leafCtxs_mem bt2).mp m2).2
  exact ne (p1.symm.trans p2)

theorem exactCtx_length (n : Nat) : (exactCtx n).length = ctxCount n := by
  rw [exactCtx, length_bind_eq]
  have hmap : (exactPure n).map (fun t => (leafCtxs t).length) =
              (exactPure n).map (fun _ => n + 1) := by
    apply List.map_congr_left
    intro t ht
    obtain ⟨bt, sz⟩ := exactPure_iff.mp ht
    rw [leafCtxs_length bt, sz]
  rw [hmap, listSum_map_const, Nat.mul_comm]
  rfl

/- 节点分解与 Rémy 双射：每个大小 n+1 的纯上下文恰好对应一个大小 n 的树中的
   一个节点（内节点或叶）加一个左右标记。 -/
def nodeDecomps : Tree → List (Ctx × Tree)
  | x => [(.hole, x)]
  | r _ => []
  | s a b =>
    (.hole, s a b) ::
      ((nodeDecomps a).map (fun p => (.left p.1 b, p.2)) ++
       (nodeDecomps b).map (fun p => (.right a p.1, p.2)))

theorem nodeDecomps_length {t : Tree} (bt : binary t = true) :
    (nodeDecomps t).length = 2 * size t + 1 := by
  induction t with
  | x => rfl
  | r => cases bt
  | s a b ha hb =>
    simp only [binary, Bool.and_eq_true] at bt
    simp [nodeDecomps, size, ha bt.1, hb bt.2]
    omega

theorem nodeDecomps_mem {t : Tree} (bt : binary t = true) {c : Ctx} {u : Tree} :
    (c, u) ∈ nodeDecomps t ↔ ctxBinary c = true ∧ binary u = true ∧ plug c u = t := by
  induction t generalizing c u with
  | x =>
    cases c with
    | hole =>
      simp only [nodeDecomps, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false,
        ctxBinary, plug, true_and]
      constructor
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
      · intro h; exact h.2
    | left | right => simp [nodeDecomps, plug]
  | r => cases bt
  | s a b ha hb =>
    simp only [binary, Bool.and_eq_true] at bt
    cases c with
    | hole =>
      simp only [nodeDecomps, List.mem_cons, Prod.mk.injEq, List.mem_append, List.mem_map,
        reduceCtorEq, false_and, exists_false, or_self, or_false, ctxBinary, plug, true_and]
      constructor
      · intro h
        rcases h with h | ⟨_, _, h⟩ | ⟨_, _, h⟩
        · exact ⟨by rw [h]; simp [binary, bt.1, bt.2], h⟩
        · cases h
        · cases h
      · rintro ⟨_, rfl⟩; exact .inl rfl
    | left c d =>
      simp only [nodeDecomps, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or,
        List.mem_append, List.mem_map, Ctx.left.injEq, and_false, exists_false, or_false,
        ctxBinary, Bool.and_eq_true, plug, Tree.s.injEq]
      constructor
      · rintro ⟨⟨c', u'⟩, hmem, ⟨rfl, rfl⟩, rfl⟩
        obtain ⟨bc, bu, hp⟩ := (ha bt.1).mp hmem
        exact ⟨⟨bc, bt.2⟩, bu, hp, rfl⟩
      · rintro ⟨⟨bc, _⟩, bu, hp, rfl⟩
        exact ⟨(c, u), (ha bt.1).mpr ⟨bc, bu, hp⟩, ⟨rfl, rfl⟩, rfl⟩
    | right d c =>
      simp only [nodeDecomps, List.mem_cons, Prod.mk.injEq, reduceCtorEq, false_and, false_or,
        List.mem_append, List.mem_map, Ctx.right.injEq, and_false, exists_false, false_or,
        ctxBinary, Bool.and_eq_true, plug, Tree.s.injEq]
      constructor
      · rintro ⟨⟨c', u'⟩, hmem, ⟨rfl, rfl⟩, rfl⟩
        obtain ⟨bc, bu, hp⟩ := (hb bt.2).mp hmem
        exact ⟨⟨bt.1, bc⟩, bu, rfl, hp⟩
      · rintro ⟨⟨_, bc⟩, bu, rfl, hp⟩
        exact ⟨(c, u), (hb bt.2).mpr ⟨bc, bu, hp⟩, ⟨rfl, rfl⟩, rfl⟩

def snoc : Ctx → Bool → Tree → Ctx
  | .hole, false, u => .left .hole u
  | .hole, true, u => .right u .hole
  | .left c b, side, u => .left (snoc c side u) b
  | .right a c, side, u => .right a (snoc c side u)

def unsnoc : Ctx → Option (Ctx × Bool × Tree)
  | .hole => none
  | .left .hole u => some (.hole, false, u)
  | .right u .hole => some (.hole, true, u)
  | .left c b => (unsnoc c).map (fun (c', side, u) => (.left c' b, side, u))
  | .right a c => (unsnoc c).map (fun (c', side, u) => (.right a c', side, u))

theorem unsnoc_snoc (c : Ctx) (side : Bool) (u : Tree) :
    unsnoc (snoc c side u) = some (c, side, u) := by
  induction c with
  | hole => cases side <;> rfl
  | left c b ih =>
    cases c with
    | hole => cases side <;> rfl
    | left c1 b1 =>
      rw [show snoc (.left (.left c1 b1) b) side u = .left (snoc (.left c1 b1) side u) b from rfl]
      rw [show unsnoc (.left (snoc (.left c1 b1) side u) b) =
        (unsnoc (snoc (.left c1 b1) side u)).map (fun (c', s', v) => (Ctx.left c' b, s', v)) from by
        cases h : snoc (.left c1 b1) side u <;> simp [unsnoc, snoc] at h ⊢]
      rw [ih]; rfl
    | right a1 c1 =>
      rw [show snoc (.left (.right a1 c1) b) side u = .left (snoc (.right a1 c1) side u) b from rfl]
      rw [show unsnoc (.left (snoc (.right a1 c1) side u) b) =
        (unsnoc (snoc (.right a1 c1) side u)).map (fun (c', s', v) => (Ctx.left c' b, s', v)) from by
        cases h : snoc (.right a1 c1) side u <;> simp [unsnoc, snoc] at h ⊢]
      rw [ih]; rfl
  | right a c ih =>
    cases c with
    | hole => cases side <;> rfl
    | left c1 b1 =>
      rw [show snoc (.right a (.left c1 b1)) side u = .right a (snoc (.left c1 b1) side u) from rfl]
      rw [show unsnoc (.right a (snoc (.left c1 b1) side u)) =
        (unsnoc (snoc (.left c1 b1) side u)).map (fun (c', s', v) => (Ctx.right a c', s', v)) from by
        cases h : snoc (.left c1 b1) side u <;> simp [unsnoc, snoc] at h ⊢]
      rw [ih]; rfl
    | right a1 c1 =>
      rw [show snoc (.right a (.right a1 c1)) side u = .right a (snoc (.right a1 c1) side u) from rfl]
      rw [show unsnoc (.right a (snoc (.right a1 c1) side u)) =
        (unsnoc (snoc (.right a1 c1) side u)).map (fun (c', s', v) => (Ctx.right a c', s', v)) from by
        cases h : snoc (.right a1 c1) side u <;> simp [unsnoc, snoc] at h ⊢]
      rw [ih]; rfl

theorem snoc_binary (c : Ctx) (side : Bool) (u : Tree) :
    ctxBinary (snoc c side u) = (ctxBinary c && binary u) := by
  induction c with
  | hole => cases side <;> simp [snoc, ctxBinary]
  | left c b ih => simp [snoc, ctxBinary, ih, Bool.and_right_comm]
  | right a c ih => simp [snoc, ctxBinary, ih, Bool.and_assoc]

theorem snoc_size (c : Ctx) (side : Bool) (u : Tree) :
    ctxSize (snoc c side u) = ctxSize c + size u + 1 := by
  induction c with
  | hole => cases side <;> simp [snoc, ctxSize] <;> omega
  | left c b ih => simp [snoc, ctxSize, ih]; omega
  | right a c ih => simp [snoc, ctxSize, ih]; omega

theorem unsnoc_of_ne_hole {c : Ctx} (hne : c ≠ .hole) :
    ∃ c' side u, unsnoc c = some (c', side, u) ∧ snoc c' side u = c ∧
      ctxSize c = ctxSize c' + size u + 1 ∧
      ctxBinary c = (ctxBinary c' && binary u) := by
  induction c with
  | hole => exact (hne rfl).elim
  | left c b ih =>
    cases c with
    | hole => exact ⟨.hole, false, b, rfl, rfl, by simp [ctxSize], by simp [ctxBinary]⟩
    | left c1 b1 =>
      obtain ⟨c', side, u, hu, hs, hsz, hbi⟩ := ih (by simp)
      exact ⟨.left c' b, side, u, by simp [unsnoc, hu], by simp [snoc, hs],
        by simp only [ctxSize] at hsz ⊢; omega,
        by simp only [ctxBinary] at hbi ⊢; rw [hbi]; simp [Bool.and_right_comm]⟩
    | right a1 c1 =>
      obtain ⟨c', side, u, hu, hs, hsz, hbi⟩ := ih (by simp)
      exact ⟨.left c' b, side, u, by simp [unsnoc, hu], by simp [snoc, hs],
        by simp only [ctxSize] at hsz ⊢; omega,
        by simp only [ctxBinary] at hbi ⊢; rw [hbi]; simp [Bool.and_right_comm]⟩
  | right a c ih =>
    cases c with
    | hole => exact ⟨.hole, true, a, rfl, rfl, by simp [ctxSize], by simp [ctxBinary]⟩
    | left c1 b1 =>
      obtain ⟨c', side, u, hu, hs, hsz, hbi⟩ := ih (by simp)
      exact ⟨.right a c', side, u, by simp [unsnoc, hu], by simp [snoc, hs],
        by simp only [ctxSize] at hsz ⊢; omega,
        by simp only [ctxBinary] at hbi ⊢; rw [hbi]; simp [Bool.and_assoc]⟩
    | right a1 c1 =>
      obtain ⟨c', side, u, hu, hs, hsz, hbi⟩ := ih (by simp)
      exact ⟨.right a c', side, u, by simp [unsnoc, hu], by simp [snoc, hs],
        by simp only [ctxSize] at hsz ⊢; omega,
        by simp only [ctxBinary] at hbi ⊢; rw [hbi]; simp [Bool.and_assoc]⟩

private def remyImage (n : Nat) : List Ctx :=
  ((exactPure n).bind nodeDecomps).bind fun (c, u) => [snoc c false u, snoc c true u]

theorem remyImage_iff {n : Nat} {d : Ctx} : d ∈ remyImage n ↔ d ∈ exactCtx (n + 1) := by
  simp only [remyImage, List.mem_bind, List.mem_cons, List.not_mem_nil, or_false, exactCtx_iff]
  constructor
  · rintro ⟨⟨c, u⟩, ⟨t, ht, hnd⟩, rfl | rfl⟩
    · obtain ⟨bt, sz⟩ := exactPure_iff.mp ht
      obtain ⟨bc, bu, hp⟩ := (nodeDecomps_mem bt).mp hnd
      have hps := congrArg size hp
      rw [plug_size] at hps
      exact ⟨by simp [snoc_binary, bc, bu], by rw [snoc_size]; dsimp; omega⟩
    · obtain ⟨bt, sz⟩ := exactPure_iff.mp ht
      obtain ⟨bc, bu, hp⟩ := (nodeDecomps_mem bt).mp hnd
      have hps := congrArg size hp
      rw [plug_size] at hps
      exact ⟨by simp [snoc_binary, bc, bu], by rw [snoc_size]; dsimp; omega⟩
  · rintro ⟨bd, sz⟩
    have hne : d ≠ .hole := by intro e; subst e; simp [ctxSize] at sz
    obtain ⟨c, side, u, _, hs, hsz, hbi⟩ := unsnoc_of_ne_hole hne
    rw [hbi, Bool.and_eq_true] at bd
    have hplugSz : size (plug c u) = n := by rw [plug_size]; omega
    have hplugBi : binary (plug c u) = true := by simp [plug_binary, bd.1, bd.2]
    refine ⟨(c, u), ⟨plug c u, exactPure_iff.mpr ⟨hplugBi, hplugSz⟩,
      (nodeDecomps_mem hplugBi).mpr ⟨bd.1, bd.2, rfl⟩⟩, ?_⟩
    cases side <;> simp [hs]

theorem remyImage_length (n : Nat) : (remyImage n).length = (4 * n + 2) * catalan n := by
  rw [remyImage, length_bind_eq]
  have htwo : ∀ p : Ctx × Tree, [snoc p.1 false p.2, snoc p.1 true p.2].length = 2 := fun _ => rfl
  have h1 : listSum (((exactPure n).bind nodeDecomps).map
      (fun p : Ctx × Tree => [snoc p.1 false p.2, snoc p.1 true p.2].length)) =
      ((exactPure n).bind nodeDecomps).length * 2 := by
    rw [show (fun p : Ctx × Tree => [snoc p.1 false p.2, snoc p.1 true p.2].length) =
      (fun _ => 2) from funext htwo]
    exact listSum_map_const _ 2
  rw [h1, length_bind_eq]
  have h2 : listSum ((exactPure n).map (fun t => (nodeDecomps t).length)) =
      (2 * n + 1) * catalan n := by
    have hm : (exactPure n).map (fun t => (nodeDecomps t).length) =
              (exactPure n).map (fun _ => 2 * n + 1) := by
      apply List.map_congr_left
      intro t ht
      obtain ⟨bt, sz⟩ := exactPure_iff.mp ht
      rw [nodeDecomps_length bt, sz]
    rw [hm, listSum_map_const, Nat.mul_comm]
    rfl
  rw [h2]
  rw [Nat.mul_comm ((2 * n + 1) * catalan n) 2, ← Nat.mul_assoc]
  congr 1
  omega

private theorem nodeDecomps_nodup (t : Tree) : (nodeDecomps t).Nodup := by
  induction t with
  | x => decide
  | r => simp [nodeDecomps]
  | s a b ha hb =>
    rw [nodeDecomps, List.Nodup, List.pairwise_cons]
    constructor
    · intro p hp
      simp only [List.mem_append, List.mem_map] at hp
      rcases hp with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp
    · change ((nodeDecomps a).map (fun p : Ctx × Tree => (Ctx.left p.1 b, p.2)) ++
              (nodeDecomps b).map (fun p : Ctx × Tree => (Ctx.right a p.1, p.2))).Nodup
      rw [nodup_append_iff]
      refine ⟨nodup_map_inj (fun p q e => by
        cases p; cases q; simp only [Prod.mk.injEq, Ctx.left.injEq] at e
        exact Prod.ext e.1.1 e.2) ha,
        nodup_map_inj (fun p q e => by
        cases p; cases q; simp only [Prod.mk.injEq, Ctx.right.injEq] at e
        exact Prod.ext e.1.2 e.2) hb,
        ?_⟩
      intro p m1 m2
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp m1
      obtain ⟨_, _, h⟩ := List.mem_map.mp m2
      cases h

theorem remyImage_nodup (n : Nat) : (remyImage n).Nodup := by
  unfold remyImage
  rw [List.Nodup, List.pairwise_bind]
  constructor
  · rintro ⟨c, u⟩ _
    have hne : snoc c false u ≠ snoc c true u := by
      intro e
      have := congrArg unsnoc e
      rw [unsnoc_snoc, unsnoc_snoc] at this
      cases this
    simp [hne]
  · have ndFlat : ((exactPure n).bind nodeDecomps).Nodup := by
      rw [List.Nodup, List.pairwise_bind]
      refine ⟨fun t _ => nodeDecomps_nodup t, ?_⟩
      have strengthen : ∀ (xs : List Tree), xs.Pairwise (fun a b => a ≠ b) →
          (∀ t ∈ xs, binary t = true) →
          xs.Pairwise (fun a b => binary a = true ∧ binary b = true ∧ a ≠ b) := by
        intro xs hpw hb
        induction hpw with
        | nil => exact .nil
        | cons h _ ih =>
          refine .cons (fun b mb => ⟨hb _ (.head _), hb b (.tail _ mb), h b mb⟩)
            (ih (fun t mt => hb t (.tail _ mt)))
      refine List.Pairwise.imp ?_ (strengthen (exactPure n) (exactPure_nodup n)
        (fun t ht => (exactPure_iff.mp ht).1))
      intro t1 t2 ⟨bt1, bt2, ne⟩ p1 m1 p2 m2 eq
      subst p2
      rcases p1 with ⟨c, u⟩
      have p1 := ((nodeDecomps_mem bt1).mp m1).2.2
      have p2 := ((nodeDecomps_mem bt2).mp m2).2.2
      exact ne (p1.symm.trans p2)
    refine List.Pairwise.imp (fun {p1 p2} ne d1 m1 d2 m2 eq => ?_) ndFlat
    subst d2
    rcases p1 with ⟨c1, u1⟩
    rcases p2 with ⟨c2, u2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m1 m2
    rcases m1 with rfl | rfl <;> rcases m2 with h | h <;>
    · have := congrArg unsnoc h
      rw [unsnoc_snoc, unsnoc_snoc] at this
      simp only [Option.some.injEq, Prod.mk.injEq] at this
      exact ne (Prod.ext this.1 this.2.2)

/- Rémy 双射给出的 Catalan 递推。 -/
theorem catalan_step (n : Nat) : (n + 2) * catalan (n + 1) = (4 * n + 2) * catalan n := by
  have heq := length_eq_of_nodup_iff (exactCtx_nodup (n + 1)) (remyImage_nodup n)
    (fun d => remyImage_iff.symm)
  rw [exactCtx_length, ctxCount, remyImage_length] at heq
  exact heq

theorem catalan_two : catalan 2 = 2 := by
  have := catalan_step 1; simp only [catalan_one, show 1 + 1 = 2 from rfl] at this; omega
theorem catalan_three : catalan 3 = 5 := by
  have := catalan_step 2; simp only [catalan_two, show 2 + 1 = 3 from rfl] at this; omega
theorem catalan_four : catalan 4 = 14 := by
  have := catalan_step 3; simp only [catalan_three, show 3 + 1 = 4 from rfl] at this; omega
theorem catalan_five : catalan 5 = 42 := by
  have := catalan_step 4; simp only [catalan_four, show 4 + 1 = 5 from rfl] at this; omega
theorem catalan_six : catalan 6 = 132 := by
  have := catalan_step 5; simp only [catalan_five, show 5 + 1 = 6 from rfl] at this; omega

/- 后续分数计数下界所需的 Catalan 与上下文单调性引理。 -/
theorem catalan_le_succ (m : Nat) : catalan m ≤ catalan (m + 1) := by
  have step := catalan_step m
  have h1 : (m + 2) * catalan m ≤ (4 * m + 2) * catalan m :=
    Nat.mul_le_mul_right _ (by omega)
  rw [← step] at h1
  exact Nat.le_of_mul_le_mul_left h1 (by omega)

theorem catalan_lt_succ {m : Nat} (hm : 1 ≤ m) : catalan m < catalan (m + 1) := by
  have step := catalan_step m
  have pos := catalan_pos m
  have lt : m + 2 < 4 * m + 2 := by omega
  have : (m + 2) * catalan m < (m + 2) * catalan (m + 1) := by
    rw [step]
    exact Nat.mul_lt_mul_of_pos_right lt pos
  exact Nat.lt_of_mul_lt_mul_left this

theorem catalan_mono {m n : Nat} (h : m ≤ n) : catalan m ≤ catalan n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (catalan_le_succ _)

theorem catalan_strict_mono {m n : Nat} (hm : 1 ≤ m) (h : m < n) : catalan m < catalan n := by
  induction h with
  | refl => exact catalan_lt_succ hm
  | step _ ih => exact Nat.lt_of_lt_of_le ih (catalan_le_succ _)

theorem ctxCount_strict_mono {i j : Nat} (h : i < j) : ctxCount i < ctxCount j := by
  unfold ctxCount
  exact Nat.mul_lt_mul_of_lt_of_le (by omega) (catalan_mono (by omega)) (catalan_pos j)

theorem catalan_three_le {e : Nat} (he : 4 ≤ e) : 3 * catalan e ≤ catalan (e + 1) := by
  have step := catalan_step e
  have : (e + 2) * (3 * catalan e) ≤ (e + 2) * catalan (e + 1) := by
    rw [step, ← Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    omega
  exact Nat.le_of_mul_le_mul_left this (by omega)

theorem catalan_three_lt {e : Nat} (he : 5 ≤ e) : 3 * catalan e < catalan (e + 1) := by
  have step := catalan_step e
  have pos := catalan_pos e
  have : (e + 2) * (3 * catalan e) < (e + 2) * catalan (e + 1) := by
    rw [step, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) pos
  exact Nat.lt_of_mul_lt_mul_left this

theorem below_ratio_step {b e : Nat} (hb : 1 ≤ b) (he : 1 ≤ e) :
    (b + 2) * catalan (b + e) < (b + 1) * catalan (b + e + 1) := by
  have step := catalan_step (b + e)
  have pos := catalan_pos (b + e)
  have mul : (b + e + 2) * ((b + 2) * catalan (b + e)) <
             (b + e + 2) * ((b + 1) * catalan (b + e + 1)) := by
    have hL : (b + e + 2) * ((b + 2) * catalan (b + e)) =
              ((b + e + 2) * (b + 2)) * catalan (b + e) := (Nat.mul_assoc _ _ _).symm
    have hR : (b + e + 2) * ((b + 1) * catalan (b + e + 1)) =
              ((b + 1) * (4 * (b + e) + 2)) * catalan (b + e) := by
      calc (b + e + 2) * ((b + 1) * catalan (b + e + 1))
          = (b + 1) * ((b + e + 2) * catalan (b + e + 1)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (b + e + 2) (b + 1), Nat.mul_assoc]
        _ = (b + 1) * ((4 * (b + e) + 2) * catalan (b + e)) := by rw [step]
        _ = ((b + 1) * (4 * (b + e) + 2)) * catalan (b + e) := (Nat.mul_assoc _ _ _).symm
    rw [hL, hR]
    apply Nat.mul_lt_mul_of_pos_right _ pos
    have h1 : (b + e + 2) * (b + 2) = b * b + b * e + 4 * b + 2 * e + 4 := by
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_comm e b]; omega
    have h2 : (b + 1) * (4 * (b + e) + 2) = 4 * (b * b) + 4 * (b * e) + 6 * b + 4 * e + 2 := by
      simp [Nat.mul_add, Nat.add_mul, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm]; omega
    have hbe : 1 ≤ b * e := Nat.mul_le_mul hb he
    have hbb : 1 ≤ b * b := Nat.mul_le_mul hb hb
    omega
  exact Nat.lt_of_mul_lt_mul_left mul

theorem below_ratio_mono {b0 b e : Nat} (h0 : 1 ≤ b0) (hle : b0 ≤ b) (he : 1 ≤ e) :
    (b + 1) * catalan (b0 + e) ≤ (b0 + 1) * catalan (b + e) := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m hbm ih =>
    have hm1 : 1 ≤ m := Nat.le_trans h0 hbm
    have st := Nat.le_of_lt (below_ratio_step (b := m) (e := e) hm1 he)
    have h1 : (b0 + 1) * ((m + 2) * catalan (m + e)) ≤ (b0 + 1) * ((m + 1) * catalan (m + e + 1)) :=
      Nat.mul_le_mul_left _ st
    have h2 : (m + 2) * ((m + 1) * catalan (b0 + e)) ≤ (m + 2) * ((b0 + 1) * catalan (m + e)) :=
      Nat.mul_le_mul_left _ ih
    have h3 : (m + 1) * ((m + 2) * catalan (b0 + e)) ≤ (m + 1) * ((b0 + 1) * catalan (m + 1 + e)) := by
      calc (m + 1) * ((m + 2) * catalan (b0 + e))
          = (m + 2) * ((m + 1) * catalan (b0 + e)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (m + 1) (m + 2), Nat.mul_assoc]
        _ ≤ (m + 2) * ((b0 + 1) * catalan (m + e)) := h2
        _ = (b0 + 1) * ((m + 2) * catalan (m + e)) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (m + 2) (b0 + 1), Nat.mul_assoc]
        _ ≤ (b0 + 1) * ((m + 1) * catalan (m + e + 1)) := h1
        _ = (m + 1) * ((b0 + 1) * catalan (m + 1 + e)) := by
            rw [show m + 1 + e = m + e + 1 by omega]
            calc (b0 + 1) * ((m + 1) * catalan (m + e + 1))
                = ((b0 + 1) * (m + 1)) * catalan (m + e + 1) := (Nat.mul_assoc _ _ _).symm
              _ = ((m + 1) * (b0 + 1)) * catalan (m + e + 1) := by rw [Nat.mul_comm (b0 + 1) (m + 1)]
              _ = (m + 1) * ((b0 + 1) * catalan (m + e + 1)) := Nat.mul_assoc _ _ _
    exact Nat.le_of_mul_le_mul_left h3 (by omega)

theorem below_ratio_strict {b0 b e : Nat} (h0 : 1 ≤ b0) (hlt : b0 < b) (he : 1 ≤ e) :
    (b + 1) * catalan (b0 + e) < (b0 + 1) * catalan (b + e) := by
  have st := below_ratio_step (b := b0) (e := e) h0 he
  have mono := below_ratio_mono (b0 := b0 + 1) (b := b) (e := e) (by omega) (by omega) he
  have h1 : (b + 1) * ((b0 + 2) * catalan (b0 + e)) < (b + 1) * ((b0 + 1) * catalan (b0 + 1 + e)) := by
    rw [show b0 + 1 + e = b0 + e + 1 by omega]
    exact Nat.mul_lt_mul_of_pos_left st (by omega)
  have h2 : (b0 + 1) * ((b + 1) * catalan (b0 + 1 + e)) ≤ (b0 + 1) * ((b0 + 2) * catalan (b + e)) :=
    Nat.mul_le_mul_left _ mono
  have h3 : (b0 + 2) * ((b + 1) * catalan (b0 + e)) < (b0 + 2) * ((b0 + 1) * catalan (b + e)) := by
    have e1 : (b0 + 2) * ((b + 1) * catalan (b0 + e)) = (b + 1) * ((b0 + 2) * catalan (b0 + e)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (b0 + 2) (b + 1), Nat.mul_assoc]
    have e2 : (b0 + 2) * ((b0 + 1) * catalan (b + e)) = (b0 + 1) * ((b0 + 2) * catalan (b + e)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (b0 + 2) (b0 + 1), Nat.mul_assoc]
    have e3 : (b + 1) * ((b0 + 1) * catalan (b0 + 1 + e)) = (b0 + 1) * ((b + 1) * catalan (b0 + 1 + e)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (b + 1) (b0 + 1), Nat.mul_assoc]
    omega
  exact Nat.lt_of_mul_lt_mul_left h3

#print axioms exactCtx_length
#print axioms catalan_step
#print axioms below_ratio_mono
end Garden.Capacity
