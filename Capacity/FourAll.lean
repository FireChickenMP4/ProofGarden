import Capacity.Four

/- 容量四的 24 条最小模板库完整分类。
   除了 compact 0 2 和 compact 1 1 之外，还有五组最优库（含 open-problems #2 提出的候选）。
   这里用移位自然数的热带（min-plus）有限状态证书证明全部七组在任意规模上达到 worst 4，
   再结合单循环切分与碎片下界证明不存在第八组。 -/
namespace Garden.Capacity
open Garden.Boundary Garden.Boundary.Tree Garden.Minimum

def mixedFour : List (List Tree) := [
  [r u, r v, r w],
  [r u, s (r x) x, s x (r x)],
  [r u, s (r u) x, s x (r x)],
  [r u, s (r x) x, s x (r u)],
  [r u, s (r u) x, s x (r u)],
  [r (r x), s (r u) x, s x (r u)],
  [r (r u), s (r u) x, s x (r u)]
]

def sevenOptima4 : List (List Tree) := mixedFour.map (series 2 4 ++ ·)

theorem sevenOptima4_spec :
    sevenOptima4.length = 7 ∧
    ∀ lib ∈ sevenOptima4, lib.length = 24 ∧ lib.Nodup ∧ Limited 4 lib := by
  have hlen : sevenOptima4.length = 7 := by decide
  have hall : sevenOptima4.all (fun lib =>
      lib.length == 24 && decide lib.Nodup &&
      (library lib).all (fun p => decide (size p ≤ 4))) = true := by
    decide
  refine ⟨hlen, fun lib m => ?_⟩
  have h := List.all_eq_true.mp hall lib m
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private def permBool (a b : List Tree) : Bool :=
  a.length == b.length && a.all (fun t => a.count t == b.count t)

theorem sevenOptima4_distinct :
    sevenOptima4.Pairwise (fun a b => ¬ a.Perm b) := by
  have check : sevenOptima4.Pairwise (fun a b => permBool a b = false) := by decide
  exact check.imp (fun {a b} h hp => by
    have eq : permBool a b = true := by
      simp only [permBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      exact ⟨hp.length_eq, fun t _ => hp.count_eq t⟩
    rw [eq] at h
    contradiction)

/- 移位热带证书：用自然数表示 φ_p(t) + 16，避免 Int 和核内大树比较。
   状态分量 v[i] = some val 表示 ∃ k, Fill ps prefs[i] t k ∧ 5 * k + 16 ≤ 7 * size t + val。
   对于 size t ≥ 2，val ≤ 22 即 5 * k ≤ 7 * size t + 6，等价于 k ≤ worst 4 (size t)。 -/
private abbrev TState := List (Option Nat)

private structure Cert where
  prefs : List Tree
  rRules : List Nat
  sRules : List (Nat × Nat)
  rPref : List (Nat × Nat)
  sPref : List (Nat × Nat × Nat)
  pool : List TState

private def leOpt : Option Nat → Option Nat → Bool
  | _, none => true
  | none, some _ => false
  | some a, some b => decide (a ≤ b)

private def minOpt : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

private def subOpt (d : Nat) : Option Nat → Option Nat
  | some a => if d ≤ a then some (a - d) else none
  | none => none

private def addSubOpt (d : Nat) : Option Nat → Option Nat → Option Nat
  | some a, some b => if d ≤ a + b then some (a + b - d) else none
  | _, _ => none

private def getOpt (v : TState) (i : Nat) : Option Nat :=
  (v[i]?).join

private def dom (target candidate : TState) : Bool :=
  candidate.length == target.length &&
  (List.zip candidate target).all (fun p => leOpt p.1 p.2)

private def Cert.vx (c : Cert) : TState :=
  some 21 :: List.replicate (c.prefs.length - 1) none

private def Cert.rHead (c : Cert) (va : TState) : Option Nat :=
  c.rRules.foldl (fun acc ci => minOpt acc (subOpt 2 (getOpt va ci))) none

private def Cert.sHead (c : Cert) (va vb : TState) : Option Nat :=
  c.sRules.foldl (fun acc p => minOpt acc (addSubOpt 18 (getOpt va p.1) (getOpt vb p.2))) none

private def Cert.rAt (c : Cert) (va : TState) (i : Nat) : Option Nat :=
  match c.rPref.find? (fun p => p.1 == i) with
  | some (_, ci) => subOpt 7 (getOpt va ci)
  | none => none

private def Cert.sAt (c : Cert) (va vb : TState) (i : Nat) : Option Nat :=
  match c.sPref.find? (fun p => p.1 == i) with
  | some (_, li, ri) => addSubOpt 23 (getOpt va li) (getOpt vb ri)
  | none => none

private def Cert.stepR (c : Cert) (va : TState) : TState :=
  c.rHead va :: (List.range (c.prefs.length - 1)).map (fun k => c.rAt va (k + 1))

private def Cert.stepS (c : Cert) (va vb : TState) : TState :=
  c.sHead va vb :: (List.range (c.prefs.length - 1)).map (fun k => c.sAt va vb (k + 1))

private def Cert.vsxx (c : Cert) : TState := c.stepS c.vx c.vx

private def Cert.rulesOk (c : Cert) (ps : List Tree) : Bool :=
  (match c.prefs[0]? with | some x => true | _ => false) &&
  c.rRules.all (fun ci =>
    match c.prefs[ci]? with
    | some p => (library ps).contains (r p)
    | none => false) &&
  c.sRules.all (fun (li, ri) =>
    match c.prefs[li]?, c.prefs[ri]? with
    | some p, some q => (library ps).contains (s p q)
    | _, _ => false) &&
  c.rPref.all (fun (oi, ci) =>
    0 < oi &&
    match c.prefs[oi]?, c.prefs[ci]? with
    | some p, some q => p == r q
    | _, _ => false) &&
  c.sPref.all (fun (oi, li, ri) =>
    0 < oi &&
    match c.prefs[oi]?, c.prefs[li]?, c.prefs[ri]? with
    | some p, some q, some t => p == s q t
    | _, _, _ => false)

private def Cert.covered (c : Cert) (v : TState) : Bool :=
  c.pool.any (fun w => dom w v)

private def Cert.ok (c : Cert) (ps : List Tree) : Bool :=
  let nonX := c.vsxx :: c.pool
  let all := c.vx :: nonX
  c.rulesOk ps &&
  c.pool.all (fun w =>
    w.length == c.prefs.length &&
    match getOpt w 0 with
    | some a => decide (a ≤ 22)
    | none => false) &&
  all.all (fun va => c.covered (c.stepR va)) &&
  nonX.all (fun va => c.covered (c.stepS va c.vx) && c.covered (c.stepS c.vx va)) &&
  nonX.all (fun va => nonX.all (fun vb => c.covered (c.stepS va vb)))

private def Realizes (ps : List Tree) (prefs : List Tree) (t : Tree) (v : TState) : Prop :=
  v.length = prefs.length ∧
  ∀ i a, getOpt v i = some a →
    ∃ p, prefs[i]? = some p ∧ ∃ k, Fill ps p t k ∧ 5 * k + 16 ≤ 7 * size t + a

private theorem zip_le_getOpt :
    ∀ {v w : TState} {i a : Nat},
      v.length = w.length →
      (List.zip v w).all (fun p => leOpt p.1 p.2) = true →
      getOpt w i = some a →
      ∃ b, getOpt v i = some b ∧ b ≤ a
  | [], [], _, _, _, _, hw => by
    simp [getOpt] at hw
  | [], _ :: _, _, _, hlen, _, _ => by
    simp at hlen
  | _ :: _, [], _, _, hlen, _, _ => by
    simp at hlen
  | v0 :: vs, w0 :: ws, 0, a, _, hall, hw => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    simp only [getOpt, List.getElem?_cons_zero, Option.join] at hw ⊢
    cases hw0 : w0 with
    | none => simp [hw0] at hw
    | some a0 =>
      rw [hw0] at hw hall
      have ea : a0 = a := Option.some.inj hw
      subst ea
      cases v0 with
      | none => simp [leOpt] at hall
      | some b => exact ⟨b, rfl, by simpa [leOpt] using hall.1⟩
  | v0 :: vs, w0 :: ws, i + 1, a, hlen, hall, hw => by
    simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hall
    simp only [getOpt, List.getElem?_cons_succ] at hw ⊢
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    exact zip_le_getOpt hlen hall.2 hw

private theorem getOpt_of_dom {w v : TState} (hd : dom w v = true) {i a : Nat}
    (hw : getOpt w i = some a) : ∃ b, getOpt v i = some b ∧ b ≤ a := by
  simp only [dom, Bool.and_eq_true, beq_iff_eq] at hd
  exact zip_le_getOpt hd.1 hd.2 hw

private theorem realizes_of_dom {ps prefs t w v} (hd : dom w v = true) (len : w.length = prefs.length)
    (hv : Realizes ps prefs t v) : Realizes ps prefs t w := by
  refine ⟨len, fun i a ha => ?_⟩
  obtain ⟨b, hb, hba⟩ := getOpt_of_dom hd ha
  obtain ⟨p, hp, k, fill, le⟩ := hv.2 i b hb
  exact ⟨p, hp, k, fill, by omega⟩

private theorem getOpt_cons_zero (h : Option Nat) (tl : TState) :
    getOpt (h :: tl) 0 = h := by
  simp [getOpt]

private theorem getOpt_cons_succ (h : Option Nat) (tl : TState) (k : Nat) :
    getOpt (h :: tl) (k + 1) = getOpt tl k := by
  simp [getOpt]

private theorem getOpt_map_range (f : Nat → Option Nat) (n k : Nat) (hk : k < n) :
    getOpt ((List.range n).map f) k = f k := by
  unfold getOpt
  rw [List.getElem?_map, List.getElem?_range hk]
  rfl

private theorem foldl_minOpt_sound {α : Type} (xs : List α) (f : α → Option Nat)
    (acc : Option Nat) (a : Nat)
    (h : xs.foldl (fun cur x => minOpt cur (f x)) acc = some a) :
    (acc = some a) ∨ ∃ x ∈ xs, f x = some a := by
  induction xs generalizing acc with
  | nil => exact .inl h
  | cons y ys ih =>
    rcases ih (minOpt acc (f y)) h with h1 | ⟨x, mx, fx⟩
    · cases acc with
      | none =>
        cases fy : f y with
        | none => simp [minOpt, fy] at h1
        | some b =>
          simp [minOpt, fy] at h1
          exact .inr ⟨y, .head _, by rw [fy, h1]⟩
      | some c =>
        cases fy : f y with
        | none =>
          simp [minOpt, fy] at h1
          exact .inl (by rw [h1])
        | some b =>
          simp [minOpt, fy] at h1
          by_cases hcb : c ≤ b
          · rw [Nat.min_eq_left hcb] at h1
            exact .inl (by rw [h1])
          · rw [Nat.min_eq_right (by omega : b ≤ c)] at h1
            exact .inr ⟨y, .head _, by rw [fy, h1]⟩
    · exact .inr ⟨x, .tail _ mx, fx⟩

private theorem subOpt_some {d : Nat} {o : Option Nat} {a : Nat} (h : subOpt d o = some a) :
    ∃ x, o = some x ∧ d ≤ x ∧ a = x - d := by
  cases o with
  | none => simp [subOpt] at h
  | some x =>
    simp only [subOpt] at h
    split at h
    · exact ⟨x, rfl, ‹_›, (Option.some.inj h).symm⟩
    · cases h

private theorem addSubOpt_some {d : Nat} {o1 o2 : Option Nat} {a : Nat}
    (h : addSubOpt d o1 o2 = some a) :
    ∃ x y, o1 = some x ∧ o2 = some y ∧ d ≤ x + y ∧ a = x + y - d := by
  cases o1 with
  | none => simp [addSubOpt] at h
  | some x =>
    cases o2 with
    | none => simp [addSubOpt] at h
    | some y =>
      simp only [addSubOpt] at h
      split at h
      · exact ⟨x, y, rfl, rfl, ‹_›, (Option.some.inj h).symm⟩
      · cases h

private theorem getElem?_some_lt {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : i < xs.length := by
  induction xs generalizing i with
  | nil => simp at h
  | cons b bs ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      exact Nat.succ_lt_succ (ih h)

private theorem mem_of_getElem?_eq_some {α : Type} {xs : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : a ∈ xs := by
  induction xs generalizing i with
  | nil => simp at h
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      exact h ▸ .head _
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      exact .tail _ (ih h)

private theorem mem_of_find?_eq_some {α : Type} {p : α → Bool} {xs : List α} {a : α}
    (h : xs.find? p = some a) : a ∈ xs := by
  induction xs with
  | nil => simp at h
  | cons b bs ih =>
    simp only [List.find?] at h
    cases hb : p b with
    | true =>
      simp only [hb, Option.some.injEq] at h
      exact h ▸ .head _
    | false =>
      simp only [hb] at h
      exact .tail _ (ih h)

private theorem realizes_x (c : Cert) (ps : List Tree) (h0 : c.prefs[0]? = some x) :
    Realizes ps c.prefs x c.vx := by
  have hpos : 0 < c.prefs.length := getElem?_some_lt h0
  refine ⟨by simp [Cert.vx]; omega, fun i a ha => ?_⟩
  cases i with
  | zero =>
    rw [Cert.vx, getOpt_cons_zero] at ha
    have ea : a = 21 := (Option.some.inj ha).symm
    exact ⟨x, h0, 1, .hole .atom, by simp [size]; omega⟩
  | succ k =>
    rw [Cert.vx, getOpt_cons_succ] at ha
    unfold getOpt at ha
    cases hr : (List.replicate (c.prefs.length - 1) (none : Option Nat))[k]? with
    | none => simp [hr] at ha
    | some o =>
      have := mem_of_getElem?_eq_some hr
      simp only [List.mem_replicate] at this
      simp [hr, this.2] at ha

private theorem rulesOk_head {c : Cert} {ps : List Tree} (rok : c.rulesOk ps = true) :
    c.prefs[0]? = some x := by
  simp only [Cert.rulesOk, Bool.and_eq_true] at rok
  have h0opt := rok.1.1.1.1
  cases hg : c.prefs[0]? with
  | none => simp [hg] at h0opt
  | some p => cases p <;> simp_all

private theorem stepR_realizes {c : Cert} {ps : List Tree} {t : Tree} {va : TState}
    (rok : c.rulesOk ps = true) (hva : Realizes ps c.prefs t va) :
    Realizes ps c.prefs (r t) (c.stepR va) := by
  have h0 : c.prefs[0]? = some x := rulesOk_head rok
  simp only [Cert.rulesOk, Bool.and_eq_true, List.all_eq_true] at rok
  obtain ⟨⟨⟨⟨_, hrR⟩, _⟩, hrP⟩, _⟩ := rok
  have hpos : 0 < c.prefs.length := getElem?_some_lt h0
  refine ⟨by simp [Cert.stepR]; omega, fun i a ha => ?_⟩
  cases i with
  | zero =>
    rw [Cert.stepR, getOpt_cons_zero] at ha
    rcases foldl_minOpt_sound c.rRules (fun ci => subOpt 2 (getOpt va ci)) none a ha with hnone | ⟨ci, mci, hsub⟩
    · cases hnone
    obtain ⟨val, hval, dge, ea⟩ := subOpt_some hsub
    obtain ⟨p, hp, k, fill, hle⟩ := hva.2 ci val hval
    have hmem : r p ∈ library ps := by
      have ok := hrR ci mci
      simp [hp] at ok
      exact ok
    refine ⟨x, h0, k + 1, .hole (.call hmem (by simp) (.loop fill)), ?_⟩
    rw [size]
    omega
  | succ k =>
    rw [Cert.stepR, getOpt_cons_succ] at ha
    by_cases hk : k < c.prefs.length - 1
    · rw [getOpt_map_range _ _ _ hk] at ha
      unfold Cert.rAt at ha
      cases hf : c.rPref.find? (fun p => p.1 == k + 1) with
      | none => simp [hf] at ha
      | some pair =>
        rcases pair with ⟨oi, ci⟩
        simp only [hf] at ha
        have hmemP := mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        have hoi : oi = k + 1 := by simpa using hpred
        subst oi
        obtain ⟨val, hval, dge, ea⟩ := subOpt_some ha
        obtain ⟨q, hq, j, fill, hle⟩ := hva.2 ci val hval
        have hok := hrP (k + 1, ci) hmemP
        simp only [Bool.and_eq_true, hq] at hok
        cases ho : c.prefs[k + 1]? with
        | none => simp [ho] at hok
        | some p =>
          have ep : p = r q := by simpa [ho] using hok.2
          subst p
          refine ⟨r q, rfl, j, .loop fill, ?_⟩
          rw [size]
          omega
    · have hlen : ((List.range (c.prefs.length - 1)).map (fun k => c.rAt va (k + 1))).length ≤ k := by
        simp; omega
      unfold getOpt at ha
      rw [List.getElem?_eq_none hlen] at ha
      cases ha

private theorem stepS_realizes {c : Cert} {ps : List Tree} {l f : Tree} {va vb : TState}
    (rok : c.rulesOk ps = true)
    (hva : Realizes ps c.prefs l va) (hvb : Realizes ps c.prefs f vb) :
    Realizes ps c.prefs (s l f) (c.stepS va vb) := by
  have h0 : c.prefs[0]? = some x := rulesOk_head rok
  simp only [Cert.rulesOk, Bool.and_eq_true, List.all_eq_true] at rok
  obtain ⟨⟨⟨⟨_, _⟩, hsR⟩, _⟩, hsP⟩ := rok
  have hpos : 0 < c.prefs.length := getElem?_some_lt h0
  refine ⟨by simp [Cert.stepS]; omega, fun i a ha => ?_⟩
  cases i with
  | zero =>
    rw [Cert.stepS, getOpt_cons_zero] at ha
    rcases foldl_minOpt_sound c.sRules
      (fun p => addSubOpt 18 (getOpt va p.1) (getOpt vb p.2)) none a ha with hnone | ⟨pair, mp, hadd⟩
    · cases hnone
    rcases pair with ⟨li, ri⟩
    obtain ⟨v1, v2, hv1, hv2, dge, ea⟩ := addSubOpt_some hadd
    obtain ⟨p, hp, k1, fl1, hle1⟩ := hva.2 li v1 hv1
    obtain ⟨q, hq, k2, fl2, hle2⟩ := hvb.2 ri v2 hv2
    have hmem : s p q ∈ library ps := by
      have ok := hsR (li, ri) mp
      simp [hp, hq] at ok
      exact ok
    refine ⟨x, h0, k1 + k2 + 1, .hole (.call hmem (by simp) (.seq fl1 fl2)), ?_⟩
    rw [size]
    omega
  | succ k =>
    rw [Cert.stepS, getOpt_cons_succ] at ha
    by_cases hk : k < c.prefs.length - 1
    · rw [getOpt_map_range _ _ _ hk] at ha
      unfold Cert.sAt at ha
      cases hf : c.sPref.find? (fun p => p.1 == k + 1) with
      | none => simp [hf] at ha
      | some triple =>
        rcases triple with ⟨oi, li, ri⟩
        simp only [hf] at ha
        have hmemP := mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        have hoi : oi = k + 1 := by simpa using hpred
        subst oi
        obtain ⟨v1, v2, hv1, hv2, dge, ea⟩ := addSubOpt_some ha
        obtain ⟨q1, hq1, k1, fl1, hle1⟩ := hva.2 li v1 hv1
        obtain ⟨q2, hq2, k2, fl2, hle2⟩ := hvb.2 ri v2 hv2
        have hok := hsP (k + 1, li, ri) hmemP
        simp only [Bool.and_eq_true, hq1, hq2] at hok
        cases ho : c.prefs[k + 1]? with
        | none => simp [ho] at hok
        | some p =>
          have ep : p = s q1 q2 := by simpa [ho] using hok.2
          subst p
          refine ⟨s q1 q2, rfl, k1 + k2, .seq fl1 fl2, ?_⟩
          rw [size]
          omega
    · have hlen : ((List.range (c.prefs.length - 1)).map (fun k => c.sAt va vb (k + 1))).length ≤ k := by
        simp; omega
      unfold getOpt at ha
      rw [List.getElem?_eq_none hlen] at ha
      cases ha

private theorem tropical_sound {c : Cert} {ps : List Tree} (hok : c.ok ps = true) :
    ∀ t, cost ps t ≤ worst 4 (size t) := by
  simp only [Cert.ok, Bool.and_eq_true, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨rok, hpool⟩, hrStep⟩, hsMix⟩, hsBoth⟩ := hok
  have h0 : c.prefs[0]? = some x := rulesOk_head rok
  have hcov : ∀ v, c.covered v = true → ∃ w ∈ c.pool, dom w v = true := fun v hv =>
    List.any_eq_true.mp hv
  have hlenW : ∀ w ∈ c.pool, w.length = c.prefs.length := fun w mw =>
    (beq_iff_eq _ _).mp (hpool w mw).1
  have hcapW : ∀ w ∈ c.pool, ∃ a, getOpt w 0 = some a ∧ a ≤ 22 := by
    intro w mw
    have h2 := (hpool w mw).2
    cases hg : getOpt w 0 with
    | none => simp [hg] at h2
    | some a => exact ⟨a, rfl, by simpa [hg] using h2⟩
  have inv : ∀ t,
      (t = x ∧ Realizes ps c.prefs x c.vx) ∨
      (t = u ∧ Realizes ps c.prefs u c.vsxx) ∨
      (∃ w ∈ c.pool, Realizes ps c.prefs t w) := by
    intro t
    induction t with
    | x => exact .inl ⟨rfl, realizes_x c ps h0⟩
    | r a ha =>
      right; right
      have ⟨va, hmem, hva⟩ : ∃ va ∈ c.vx :: c.vsxx :: c.pool, Realizes ps c.prefs a va := by
        rcases ha with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨w, mw, hv⟩
        · exact ⟨c.vx, .head _, hv⟩
        · exact ⟨c.vsxx, .tail _ (.head _), hv⟩
        · exact ⟨w, .tail _ (.tail _ mw), hv⟩
      obtain ⟨w, mw, hd⟩ := hcov _ (hrStep va hmem)
      exact ⟨w, mw, realizes_of_dom hd (hlenW w mw) (stepR_realizes rok hva)⟩
    | s a b ha hb =>
      rcases ha with ⟨rfl, hva⟩ | ⟨rfl, hva⟩ | ⟨va, mva, hva⟩
      · rcases hb with ⟨rfl, hvb⟩ | ⟨rfl, hvb⟩ | ⟨vb, mvb, hvb⟩
        · exact .inr (.inl ⟨rfl, stepS_realizes rok hva hvb⟩)
        · right; right
          obtain ⟨w, mw, hd⟩ := hcov _ (hsMix c.vsxx (.head _)).2
          exact ⟨w, mw, realizes_of_dom hd (hlenW w mw) (stepS_realizes rok hva hvb)⟩
        · right; right
          obtain ⟨w, mw, hd⟩ := hcov _ (hsMix vb (.tail _ mvb)).2
          exact ⟨w, mw, realizes_of_dom hd (hlenW w mw) (stepS_realizes rok hva hvb)⟩
      · rcases hb with ⟨rfl, hvb⟩ | ⟨rfl, hvb⟩ | ⟨vb, mvb, hvb⟩
        · right; right
          obtain ⟨w, mw, hd⟩ := hcov _ (hsMix c.vsxx (.head _)).1
          exact ⟨w, mw, realizes_of_dom hd (hlenW w mw) (stepS_realizes rok hva hvb)⟩
        · right; right
          obtain ⟨w, mw, hd⟩ := hcov _ (hsBoth c.vsxx (.head _) c.vsxx (.head _))
          exact ⟨w, mw, realizes_of_dom hd (hlenW w mw) (stepS_realizes rok hva hvb)⟩
        · right; right
          obtain ⟨w, mw, hd⟩ := hcov _ (hsBoth c.vsxx (.head _) vb (.tail _ mvb))
          exact ⟨w, mw, realizes_of_dom hd (hlenW w mw) (stepS_realizes rok hva hvb)⟩
      · rcases hb with ⟨rfl, hvb⟩ | ⟨rfl, hvb⟩ | ⟨vb, mvb, hvb⟩
        · right; right
          obtain ⟨w, mw, hd⟩ := hcov _ (hsMix va (.tail _ mva)).1
          exact ⟨w, mw, realizes_of_dom hd (hlenW w mw) (stepS_realizes rok hva hvb)⟩
        · right; right
          obtain ⟨w, mw, hd⟩ := hcov _ (hsBoth va (.tail _ mva) c.vsxx (.head _))
          exact ⟨w, mw, realizes_of_dom hd (hlenW w mw) (stepS_realizes rok hva hvb)⟩
        · right; right
          obtain ⟨w, mw, hd⟩ := hcov _ (hsBoth va (.tail _ mva) vb (.tail _ mvb))
          exact ⟨w, mw, realizes_of_dom hd (hlenW w mw) (stepS_realizes rok hva hvb)⟩
  intro t
  rcases inv t with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨w, mw, hreal⟩
  · exact Nat.le_trans ((least ps x).2 _ .atom) (by decide)
  · exact Nat.le_trans ((least ps u).2 _ (plain ps u)) (by decide)
  · obtain ⟨a, ha, hale⟩ := hcapW w mw
    obtain ⟨p, hp, k, fill, hle⟩ := hreal.2 0 a ha
    have ep : p = x := Option.some.inj (hp.symm.trans h0)
    subst p
    cases fill with
    | hole pr =>
      have hk : cost ps t ≤ k := (least ps t).2 k pr
      by_cases hzero : size t = 0
      · rw [hzero] at hle ⊢
        have : worst 4 0 = 1 := by decide
        omega
      · by_cases h1 : size t = 1
        · rw [h1] at hle ⊢
          have : worst 4 1 = 3 := by decide
          omega
        · have hw : worst 4 (size t) = size t + 1 + (2 * size t + 1) / 5 := by
            unfold worst blocks
            rw [if_neg hzero]
            have : 1 ≤ (2 * size t + 1) / 5 := by omega
            omega
          omega

-- 下列五个证书由离线枚举压缩生成，在 Lean 内核中通过 `decide` 逐项复核。
private def cert_hybridL : Cert where
  prefs := [x, (r x), (s x x), (r (s x x)), (s (s x x) x), (s x (s x x)), (s (s (s x x) x) x), (s (s x (s x x)) x), (s (s x x) (s x x)), (s x (s (s x x) x)), (s x (s x (s x x)))]
  rRules := [0, 2]
  sRules := [(0, 0), (0, 1), (0, 2), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (2, 0), (2, 2), (2, 4), (2, 5), (3, 0), (4, 0), (4, 2), (5, 0), (5, 2), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0)]
  rPref := [(1, 0), (3, 2)]
  sPref := [(2, 0, 0), (4, 2, 0), (5, 0, 2), (6, 4, 0), (7, 5, 0), (8, 2, 2), (9, 0, 4), (10, 0, 5)]
  pool := [
    [some 22, none, some 22, none, none, some 17, none, none, none, none, none],
    [some 22, none, some 22, none, some 17, none, none, none, none, none, none],
    [some 20, some 15, none, some 15, none, none, none, none, none, none, none],
    [some 22, none, some 18, none, none, none, none, none, none, none, none],
    [some 20, none, some 25, none, some 20, some 23, none, none, some 18, none, none],
    [some 20, none, some 20, none, none, some 20, none, none, none, none, some 19],
    [some 20, none, some 23, none, none, some 23, none, none, none, some 18, none],
    [some 20, none, some 23, none, some 23, none, none, some 18, none, none, none],
    [some 21, none, some 21, none, some 21, some 21, none, some 16, some 21, none, none],
    [some 20, none, some 23, none, some 23, none, some 18, none, none, none, none],
    [some 21, none, some 21, none, some 21, some 21, some 16, none, some 21, none, none],
    [some 19, none, none, none, none, none, none, none, none, none, none]
  ]

private def cert_hybridR : Cert where
  prefs := [x, (r x), (s x x), (r (s x x)), (s (s x x) x), (s x (s x x)), (s (s (s x x) x) x), (s (s x (s x x)) x), (s (s x x) (s x x)), (s x (s (s x x) x)), (s x (s x (s x x)))]
  rRules := [0, 2]
  sRules := [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (1, 0), (2, 0), (2, 2), (2, 4), (2, 5), (4, 0), (4, 2), (5, 0), (5, 2), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0)]
  rPref := [(1, 0), (3, 2)]
  sPref := [(2, 0, 0), (4, 2, 0), (5, 0, 2), (6, 4, 0), (7, 5, 0), (8, 2, 2), (9, 0, 4), (10, 0, 5)]
  pool := [
    [some 22, none, some 22, none, none, some 17, none, none, none, none, none],
    [some 22, none, some 22, none, some 17, none, none, none, none, none, none],
    [some 20, some 15, none, some 15, none, none, none, none, none, none, none],
    [some 22, none, some 18, none, none, none, none, none, none, none, none],
    [some 20, none, some 25, none, some 20, some 23, none, none, some 18, none, none],
    [some 20, none, some 20, none, none, some 20, none, none, none, none, some 19],
    [some 20, none, some 23, none, none, some 23, none, none, none, some 18, none],
    [some 20, none, some 23, none, some 23, none, none, some 18, none, none, none],
    [some 21, none, some 21, none, some 21, some 21, none, some 16, some 21, none, none],
    [some 20, none, some 23, none, some 23, none, some 18, none, none, none, none],
    [some 21, none, some 21, none, some 21, some 21, some 16, none, some 21, none, none],
    [some 19, none, none, none, none, none, none, none, none, none, none]
  ]

private def cert_symTwo : Cert where
  prefs := [x, (s x x), (r (s x x)), (s (s x x) x), (s x (s x x)), (s (s (s x x) x) x), (s (s x (s x x)) x), (s (s x x) (s x x)), (s x (s (s x x) x)), (s x (s x (s x x)))]
  rRules := [0, 1]
  sRules := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 0), (1, 1), (1, 3), (1, 4), (2, 0), (3, 0), (3, 1), (4, 0), (4, 1), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0)]
  rPref := [(2, 1)]
  sPref := [(1, 0, 0), (3, 1, 0), (4, 0, 1), (5, 3, 0), (6, 4, 0), (7, 1, 1), (8, 0, 3), (9, 0, 4)]
  pool := [
    [some 19, none, none, none, none, none, none, none, none, none],
    [some 22, some 22, none, none, some 17, none, none, none, none, none],
    [some 22, some 17, none, none, none, none, none, none, none, none],
    [some 22, some 22, none, some 17, none, none, none, none, none, none],
    [some 20, some 25, none, some 20, some 20, none, none, some 15, none, none],
    [some 20, none, some 15, none, none, none, none, none, none, none],
    [some 20, some 20, none, some 20, none, none, some 15, none, none, none],
    [some 21, some 21, none, none, some 21, none, none, none, none, some 16],
    [some 21, some 21, none, some 21, none, some 16, none, none, none, none],
    [some 21, some 21, none, none, some 21, none, none, none, some 16, none]
  ]

private def cert_doubleLoopSmall : Cert where
  prefs := [x, (r x), (s x x), (r (s x x)), (s (s x x) x), (s x (s x x)), (s (s (s x x) x) x), (s (s x (s x x)) x), (s (s x x) (s x x)), (s x (s (s x x) x)), (s x (s x (s x x)))]
  rRules := [0, 1]
  sRules := [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (0, 10), (2, 0), (2, 2), (2, 4), (2, 5), (3, 0), (4, 0), (4, 2), (5, 0), (5, 2), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0)]
  rPref := [(1, 0), (3, 2)]
  sPref := [(2, 0, 0), (4, 2, 0), (5, 0, 2), (6, 4, 0), (7, 5, 0), (8, 2, 2), (9, 0, 4), (10, 0, 5)]
  pool := [
    [some 22, some 17, none, some 12, none, none, none, none, none, none, none],
    [some 22, none, some 22, none, none, some 17, none, none, none, none, none],
    [some 22, none, some 22, none, some 17, none, none, none, none, none, none],
    [some 20, none, some 25, none, some 20, some 20, none, none, some 15, none, none],
    [some 20, some 15, none, some 15, none, none, none, none, none, none, none],
    [some 22, none, some 18, none, none, none, none, none, none, none, none],
    [some 20, none, some 20, none, none, some 20, none, none, none, none, some 19],
    [some 21, none, some 21, none, some 21, none, none, some 16, none, none, none],
    [some 21, none, some 21, none, some 21, none, some 16, none, none, none, none],
    [some 21, none, some 21, none, none, some 21, none, none, none, some 16, none],
    [some 19, none, none, none, none, none, none, none, none, none, none]
  ]

private def cert_doubleLoopBig : Cert where
  prefs := [x, (s x x), (r (s x x)), (s (s x x) x), (s x (s x x)), (s (s (s x x) x) x), (s (s x (s x x)) x), (s (s x x) (s x x)), (s x (s (s x x) x)), (s x (s x (s x x)))]
  rRules := [0, 2]
  sRules := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (0, 9), (1, 0), (1, 1), (1, 3), (1, 4), (2, 0), (3, 0), (3, 1), (4, 0), (4, 1), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0)]
  rPref := [(2, 1)]
  sPref := [(1, 0, 0), (3, 1, 0), (4, 0, 1), (5, 3, 0), (6, 4, 0), (7, 1, 1), (8, 0, 3), (9, 0, 4)]
  pool := [
    [some 19, none, none, none, none, none, none, none, none, none],
    [some 22, none, some 12, none, none, none, none, none, none, none],
    [some 22, some 22, none, none, some 17, none, none, none, none, none],
    [some 22, some 17, none, none, none, none, none, none, none, none],
    [some 22, some 22, none, some 17, none, none, none, none, none, none],
    [some 20, some 25, none, some 20, some 20, none, none, some 15, none, none],
    [some 20, none, some 15, none, none, none, none, none, none, none],
    [some 20, some 20, none, some 20, none, none, some 15, none, none, none],
    [some 21, some 21, none, none, some 21, none, none, none, none, some 16],
    [some 21, some 21, none, some 21, none, some 16, none, none, none, none],
    [some 21, some 21, none, none, some 21, none, none, none, some 16, none]
  ]

theorem sevenOptima4_worst :
    ∀ lib ∈ sevenOptima4, ∀ n, Garden.Eight.Worst lib n (worst 4 n) := by
  have upperAll : ∀ lib ∈ sevenOptima4, ∀ t, cost lib t ≤ worst 4 (size t) := by
    intro lib m
    simp only [sevenOptima4, mixedFour, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with ⟨trip, htrip, rfl⟩
    rcases htrip with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact fun t => by
        have h : (series 2 4 ++ [r u, r v, r w]).Perm (compact 0 2) := by
          have : compact 0 2 = series 2 4 ++ [r u, r v, r w] := by decide
          rw [this]
        have le := (compact_worst (lo := 0) (hi := 2) (by decide) (size t)).1 t rfl
        exact Nat.le_trans (larger_library (fun p mp => h.mem_iff.mp mp) t) le
    · exact fun t => by
        have h : (series 2 4 ++ [r u, s (r x) x, s x (r x)]).Perm (compact 1 1) := by
          have : compact 1 1 = series 2 4 ++ [r u, s (r x) x, s x (r x)] := by decide
          rw [this]
        have le := (compact_worst (lo := 1) (hi := 1) (by decide) (size t)).1 t rfl
        exact Nat.le_trans (larger_library (fun p mp => h.mem_iff.mp mp) t) le
    · exact tropical_sound (c := cert_hybridL) (by decide)
    · exact tropical_sound (c := cert_hybridR) (by decide)
    · exact tropical_sound (c := cert_symTwo) (by decide)
    · exact tropical_sound (c := cert_doubleLoopSmall) (by decide)
    · exact tropical_sound (c := cert_doubleLoopBig) (by decide)
  intro lib m n
  have lim : Limited 4 lib := (sevenOptima4_spec.2 lib m).2.2
  obtain ⟨t, sz, hard⟩ := hard_tree (d := 4) (by decide) n
  have hi (a : Tree) (e : size a = n) : cost lib a ≤ worst 4 n := e ▸ upperAll lib m a
  exact ⟨hi, t, sz, Nat.le_antisymm (hi _ sz) (hard lib lim)⟩

/- 证明只能使用目标子树中实际存在的碎片模式，用来排除双循环子情形。 -/
private def rootFrags : Tree → List Tree
  | x => [x]
  | r a => x :: (rootFrags a).map r
  | s a b => x :: (rootFrags a).bind fun p => (rootFrags b).map (s p)

private def frags : Tree → List Tree
  | x => [x]
  | r a => rootFrags (r a) ++ frags a
  | s a b => rootFrags (s a b) ++ frags a ++ frags b

private theorem fill_in_rootFrags {ps : List Tree} {p t : Tree} {k : Nat}
    (h : Fill ps p t k) : p ∈ rootFrags t := by
  refine Fill.rec
    (motive_1 := fun _ _ _ => True)
    (motive_2 := fun p t _ _ => p ∈ rootFrags t)
    trivial (fun _ _ _ _ => trivial)
    (fun _ => by cases ‹Tree› <;> simp [rootFrags])
    (fun _ ih => List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_, ih, rfl⟩)))
    (fun _ _ ha hb => List.mem_cons.mpr (.inr (List.mem_bind.mpr ⟨_, ha, List.mem_map.mpr ⟨_, hb, rfl⟩⟩)))
    h

private theorem rootFrags_sub_frags (t : Tree) : ∀ p ∈ rootFrags t, p ∈ frags t := by
  intro p hp
  cases t <;> simp only [frags, List.mem_append] <;> first | exact hp | exact .inl hp | exact .inl (.inl hp)

private theorem frags_r_sub (a : Tree) : ∀ p ∈ frags a, p ∈ frags (r a) := by
  intro p hp; simp [frags, hp]

private theorem frags_s_left (a b : Tree) : ∀ p ∈ frags a, p ∈ frags (s a b) := by
  intro p hp; simp [frags, hp]

private theorem frags_s_right (a b : Tree) : ∀ p ∈ frags b, p ∈ frags (s a b) := by
  intro p hp; simp [frags, hp]

private theorem proof_only_frags {ps : List Tree} {t : Tree} {k : Nat}
    (h : Proof ps t k) : Proof (ps.filter (fun p => (frags t).contains p)) t k := by
  have gen : ∀ (a : Tree) (i : Nat), Proof ps a i →
      ∀ (big : Tree), (∀ p ∈ frags a, p ∈ frags big) →
        Proof (ps.filter (fun p => (frags big).contains p)) a i := by
    intro a i hp
    refine Proof.rec
      (motive_1 := fun a i _ => ∀ big, (∀ p ∈ frags a, p ∈ frags big) →
        Proof (ps.filter (fun p => (frags big).contains p)) a i)
      (motive_2 := fun p a i _ => ∀ big, (∀ q ∈ frags a, q ∈ frags big) →
        Fill (ps.filter (fun q => (frags big).contains q)) p a i)
      (fun _ _ => .atom) ?_ ?_ ?_ ?_ hp
    · intro p a i mem ne _ ih big sub
      have pin : p ∈ frags big := sub p (rootFrags_sub_frags a p (fill_in_rootFrags ‹_›))
      have mem' : p ∈ library (ps.filter (fun q => (frags big).contains q)) := by
        simp only [library, List.mem_cons, List.mem_filter] at mem ⊢
        rcases mem with rfl | rfl | m
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr ⟨m, by simpa using pin⟩)
      exact .call mem' ne (ih big sub)
    · exact fun _ ih big sub => .hole (ih big sub)
    · exact fun _ ih big sub => .loop (ih big (fun q hq => sub q (frags_r_sub _ q hq)))
    · exact fun _ _ ha hb big sub =>
        .seq (ha big (fun q hq => sub q (frags_s_left _ _ q hq)))
             (hb big (fun q hq => sub q (frags_s_right _ _ q hq)))
  exact gen t k h t (fun _ h => h)

private theorem hits_in_rest {ps rest : List Tree}
    (perm : ps.Perm (series 2 4 ++ rest)) (t : Tree)
    (costBound : cost ps t ≤ worst 4 (size t))
    (sz : size t ≤ 4) (lv : tips t = size t)
    (shapes : ∀ z ∈ side t, binary z = false ∧ 2 ≤ size z) :
    ∃ z ∈ side t, z ∈ rest := by
  have budget : worst 4 (size t) ≤ tips t + 2 := by
    rw [lv]
    by_cases h1 : size t = 1
    · rw [h1]; decide
    by_cases h2 : size t = 2
    · rw [h2]; decide
    by_cases h3 : size t = 3
    · rw [h3]; decide
    by_cases h4 : size t = 4
    · rw [h4]; decide
    have hz : size t = 0 := by omega
    rw [hz]; decide
  have ne : t ≠ x := by
    intro e
    have h0 := congrArg size e
    rw [size] at h0
    have hmem : t ∈ side t := by
      rw [e]
      exact List.mem_map.mpr ⟨(x, x), top_cut x, rfl⟩
    have := (shapes t hmem).2
    omega
  obtain ⟨z, inT, mem⟩ := hit ne (least ps t).1 (by omega)
  obtain ⟨unary, big⟩ := shapes z inT
  have present : z ∈ ps := by
    simp only [library, List.mem_cons] at mem
    rcases mem with rfl | rfl | mem <;> simp_all only [size] <;> omega
  have absent : z ∉ series 2 4 := fun h => by
    have := (series_iff.mp h).1
    simp_all only [Bool.false_eq_true]
  exact ⟨z, inT, (List.mem_append.mp (perm.mem_iff.mp present)).resolve_left absent⟩

/- 只通过 21 道纯串联测试即可强制包含全部 series 2 4。 -/
private theorem series_sub_of_passes {ps : List Tree}
    (ok : ∀ p ∈ series 2 4, cost ps p ≤ worst 4 (size p)) :
    ∃ rest, ps.Perm (series 2 4 ++ rest) := by
  have inc : ∀ p ∈ series 2 4, p ∈ ps := by
    intro p m
    obtain ⟨pure, big, fits⟩ := series_iff.mp m
    apply Garden.Eight.required (least ps p).1 big
    have h := ok p m
    rw [worst, one_block (by omega) fits, ← tips_binary pure] at h
    exact h
  exact Garden.Eight.extract (series_nodup 2 4) inc

/- 从 rest 中抽出三条互异规则，同时给出长度下界 3 与恰好为 3 时的排列刻画。 -/
private theorem extract_three {rest : List Tree} {a b c : Tree}
    (ma : a ∈ rest) (mb : b ∈ rest) (mc : c ∈ rest)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    3 ≤ rest.length ∧ (rest.length ≤ 3 → rest.Perm [a, b, c]) := by
  have nd : [a, b, c].Nodup := by simp [ab, ac, bc]
  have sub : ∀ t ∈ [a, b, c], t ∈ rest := by
    intro t mt
    rcases List.mem_cons.mp mt with rfl | mt'
    · exact ma
    · rcases List.mem_cons.mp mt' with rfl | mt''
      · exact mb
      · rw [List.mem_singleton.mp mt'']; exact mc
  obtain ⟨tail, pr⟩ := Garden.Eight.extract nd sub
  have lt := pr.length_eq
  rw [List.length_append] at lt
  simp only [List.length_cons, List.length_nil] at lt
  refine ⟨by omega, fun hle => ?_⟩
  have empty : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [empty] using pr

/- 若目标不含任何纯串联碎片且空库代价为 7，则通过代价 ≤ 6 必然在 rest 中命中非平凡碎片。 -/
private theorem hits_frags_in_rest {ps rest : List Tree}
    (perm : ps.Perm (series 2 4 ++ rest)) {t : Tree}
    (costBound : cost ps t ≤ 6) (plain7 : cost [] t = 7)
    (noPure : ∀ p ∈ series 2 4, p ∉ frags t) :
    ∃ z ∈ rest, z ∈ frags t ∧ z ≠ x ∧ z ≠ r x ∧ z ≠ u := by
  by_cases h : ∃ z ∈ rest, z ∈ frags t ∧ z ≠ x ∧ z ≠ r x ∧ z ≠ u
  · exact h
  · exfalso
    have pr := proof_only_frags (least ps t).1
    have toEmpty : ∀ {a i}, Proof (ps.filter (fun q => (frags t).contains q)) a i → Proof [] a i := by
      intro a i hp
      refine Proof.rec
        (motive_1 := fun a i _ => Proof [] a i)
        (motive_2 := fun p a i _ => Fill [] p a i)
        .atom ?_ (fun _ e => .hole e) (fun _ e => .loop e) (fun _ _ h1 h2 => .seq h1 h2) hp
      intro q a i m nq _ fl
      have m' : q ∈ library [] := by
        simp only [library, List.mem_cons, List.mem_filter] at m ⊢
        rcases m with rfl | rfl | ⟨mps, hft⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · have hft' : q ∈ frags t := by simpa using hft
          rcases List.mem_append.mp (perm.mem_iff.mp mps) with mp | mr
          · exact (noPure q mp hft').elim
          · by_cases hrx : q = r x
            · exact .inl hrx
            · by_cases hu : q = u
              · exact .inr (.inl hu)
              · exact (h ⟨q, mr, hft', nq, hrx, hu⟩).elim
      exact .call m' nq fl
    have le := (least [] t).2 _ (toEmpty pr)
    omega

private theorem perm_mixed_mem {a b c : Tree} (h : [a, b, c] ∈ mixedFour) :
    (series 2 4 ++ [a, b, c]) ∈ sevenOptima4 :=
  List.mem_map.mpr ⟨[a, b, c], h, rfl⟩

private def case1Check (p q : Tree) : Bool :=
  let t3 := s x (r v)
  let t4 := s (r w) x
  !((side t3).contains p || (side t3).contains q) ||
  !((side t4).contains p || (side t4).contains q) ||
  mixedFour.any (fun m => permBool [r u, p, q] m)

private theorem case1_decide :
    ∀ p ∈ side (s (r v) x), ∀ q ∈ side (s x (r w)), case1Check p q = true := by
  decide

private theorem perm_of_counts :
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
    have hperm := perm_of_counts as (ys.erase a) (by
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

private theorem case1_sound {p q : Tree}
    (hp : p ∈ side (s (r v) x)) (hq : q ∈ side (s x (r w)))
    (h3 : p ∈ side (s x (r v)) ∨ q ∈ side (s x (r v)))
    (h4 : p ∈ side (s (r w) x) ∨ q ∈ side (s (r w) x)) :
    ∃ m ∈ mixedFour, [r u, p, q].Perm m := by
  have ok := case1_decide p hp q hq
  unfold case1Check at ok
  have hc3 : ((side (s x (r v))).contains p || (side (s x (r v))).contains q) = true := by
    rcases h3 with h | h <;> simp [h]
  have hc4 : ((side (s (r w) x)).contains p || (side (s (r w) x)).contains q) = true := by
    rcases h4 with h | h <;> simp [h]
  simp only [hc3, hc4, Bool.not_true, Bool.false_or, List.any_eq_true] at ok
  obtain ⟨m, mm, pb⟩ := ok
  simp only [permBool, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at pb
  exact ⟨m, mm, perm_of_counts [r u, p, q] m pb.1 (fun t ht => by simpa using pb.2 t ht)⟩

/- 容量四 29 题最小测试套的 9 组候选：21 道纯串联 + 4 道单循环 + 2 道双循环 + 左右各选 1 道。 -/
def suiteLeft4 : List Tree :=
  [s (r u) u, s (s (r u) x) x, s x (s (r u) x)]

def suiteRight4 : List Tree :=
  [s (s x (r u)) x, s u (r u), s x (s x (r u))]

def suite29 (c d : Tree) : List Tree :=
  series 2 4 ++
    [s (r v) x, s x (r w), s x (r v), s (r w) x,
     s (r (r u)) x, s x (r (r u)), c, d]

/- 8-set 命中集论证：任选 9 套 29 题之一，均推出长度下界 24，且 ≤ 24 时必为七套最优库之一。 -/
private theorem suite29_core {c d : Tree} (hc : c ∈ suiteLeft4) (hd : d ∈ suiteRight4)
    {ps : List Tree} (ok : ∀ t ∈ suite29 c d, cost ps t ≤ worst 4 (size t)) :
    24 ≤ ps.length ∧ (ps.length ≤ 24 → ∃ lib ∈ sevenOptima4, ps.Perm lib) := by
  have okPure : ∀ p ∈ series 2 4, cost ps p ≤ worst 4 (size p) :=
    fun p mp => ok p (List.mem_append.mpr (.inl mp))
  obtain ⟨rest, perm⟩ := series_sub_of_passes okPure
  have lenEq : ps.length = 21 + rest.length := by
    have eq := perm.length_eq
    rw [List.length_append, show (series 2 4).length = 21 by decide] at eq
    exact eq
  let t1 := s (r v) x
  let t2 := s x (r w)
  let t3 := s x (r v)
  let t4 := s (r w) x
  let d1 := s (r (r u)) x
  let d2 := s x (r (r u))
  have okTail : ∀ t ∈ [t1, t2, t3, t4, d1, d2, c, d], cost ps t ≤ worst 4 (size t) :=
    fun t mt => ok t (List.mem_append.mpr (.inr mt))
  have ht1 := hits_in_rest perm t1 (okTail t1 (by simp)) (by decide) (by decide) (by decide)
  have ht2 := hits_in_rest perm t2 (okTail t2 (by simp)) (by decide) (by decide) (by decide)
  by_cases hasRu : r u ∈ rest
  · -- 情形一， r u ∈ rest，四道 layer(1, 2) 单循环题唯一收束到五套含 r u 的最优库。
    obtain ⟨p, hp, mp⟩ := ht1
    obtain ⟨q, hq, mq⟩ := ht2
    have pne : r u ≠ p := fun e => (by decide : r u ∉ side t1) (e ▸ hp)
    have qne : r u ≠ q := fun e => (by decide : r u ∉ side t2) (e ▸ hq)
    have pqne : p ≠ q := fun e => (by unfold Separate; decide : Separate t1 t2) p hp (e ▸ hq)
    obtain ⟨hge3, hperm3⟩ := extract_three hasRu mp mq pne qne pqne
    refine ⟨by omega, fun short => ?_⟩
    have hrest : rest.Perm [r u, p, q] := hperm3 (by omega)
    have hitPQ (t : Tree) (ht : ∃ z ∈ side t, z ∈ rest) (noRu : r u ∉ side t) :
        p ∈ side t ∨ q ∈ side t := by
      obtain ⟨z, hz, mz⟩ := ht
      rcases (by simpa using hrest.mem_iff.mp mz) with rfl | rfl | rfl
      · exact (noRu hz).elim
      · exact .inl hz
      · exact .inr hz
    have ht3 := hits_in_rest perm t3 (okTail t3 (by simp)) (by decide) (by decide) (by decide)
    have ht4 := hits_in_rest perm t4 (okTail t4 (by simp)) (by decide) (by decide) (by decide)
    obtain ⟨m, mm, mpq⟩ := case1_sound hp hq
      (hitPQ t3 ht3 (by decide)) (hitPQ t4 ht4 (by decide))
    exact ⟨series 2 4 ++ m, List.mem_map.mpr ⟨m, mm, rfl⟩,
      perm.trans (List.Perm.append_left _ (hrest.trans mpq))⟩
  · -- 情形二， r u ∉ rest，c、d 与两道双循环题确定第三条规则，再由 t1、t2 锁定前后两条。
    have cSpec : size c ≤ 4 ∧ tips c = size c ∧ ∀ z ∈ side c, binary z = false ∧ 2 ≤ size z :=
      (by decide : ∀ t ∈ suiteLeft4,
        size t ≤ 4 ∧ tips t = size t ∧ ∀ z ∈ side t, binary z = false ∧ 2 ≤ size z) c hc
    have dSpec : size d ≤ 4 ∧ tips d = size d ∧ ∀ z ∈ side d, binary z = false ∧ 2 ≤ size z :=
      (by decide : ∀ t ∈ suiteRight4,
        size t ≤ 4 ∧ tips t = size t ∧ ∀ z ∈ side t, binary z = false ∧ 2 ≤ size z) d hd
    obtain ⟨p, hp, mp⟩ := hits_in_rest perm c (okTail c (by simp)) cSpec.1 cSpec.2.1 cSpec.2.2
    obtain ⟨q, hq, mq⟩ := hits_in_rest perm d (okTail d (by simp)) dSpec.1 dSpec.2.1 dSpec.2.2
    have pNeRu : p ≠ r u := fun e => hasRu (e ▸ mp)
    have qNeRu : q ≠ r u := fun e => hasRu (e ▸ mq)
    have hd1 : cost ps d1 ≤ 6 := by
      have h := okTail d1 (by simp)
      have hw : worst 4 (size d1) = 6 := by decide
      omega
    have hd2 : cost ps d2 ≤ 6 := by
      have h := okTail d2 (by simp)
      have hw : worst 4 (size d2) = 6 := by decide
      omega
    obtain ⟨z1, mz1, hz1f1, hz1x, hz1rx, hz1u⟩ :=
      hits_frags_in_rest perm hd1 (by decide) (by decide)
    have pqne : p ≠ q :=
      (by decide : ∀ c ∈ suiteLeft4, ∀ d ∈ suiteRight4,
        ∀ p ∈ side c, p ≠ r u → ∀ q ∈ side d, q ≠ r u → p ≠ q) c hc d hd p hp pNeRu q hq qNeRu
    have pNotF : p ∉ frags d1 ∧ p ∉ frags d2 :=
      (by decide : ∀ c ∈ suiteLeft4, ∀ p ∈ side c, p ≠ r u → p ∉ frags d1 ∧ p ∉ frags d2)
        c hc p hp pNeRu
    have qNotF : q ∉ frags d1 ∧ q ∉ frags d2 :=
      (by decide : ∀ d ∈ suiteRight4, ∀ q ∈ side d, q ≠ r u → q ∉ frags d1 ∧ q ∉ frags d2)
        d hd q hq qNeRu
    have pz1ne : p ≠ z1 := fun e => pNotF.1 (e ▸ hz1f1)
    have qz1ne : q ≠ z1 := fun e => qNotF.1 (e ▸ hz1f1)
    obtain ⟨hge3, hperm3⟩ := extract_three mp mq mz1 pqne pz1ne qz1ne
    refine ⟨by omega, fun short => ?_⟩
    have hrest : rest.Perm [p, q, z1] := hperm3 (by omega)
    obtain ⟨z2, mz2, hz2f2, _, _, _⟩ :=
      hits_frags_in_rest perm hd2 (by decide) (by decide)
    have hz1f2 : z1 ∈ frags d2 := by
      rcases (by simpa using hrest.mem_iff.mp mz2) with rfl | rfl | rfl
      · exact (pNotF.2 hz2f2).elim
      · exact (qNotF.2 hz2f2).elim
      · exact hz2f2
    have z1NeRu : z1 ≠ r u := fun e => hasRu (e ▸ mz1)
    have z1Opt : z1 = r (r x) ∨ z1 = r (r u) :=
      (by decide : ∀ z ∈ frags d1, z ∈ frags d2 →
        z ≠ x → z ≠ r x → z ≠ u → z ≠ r u → z = r (r x) ∨ z = r (r u))
        z1 hz1f1 hz1f2 hz1x hz1rx hz1u z1NeRu
    have z1NotT1 : z1 ∉ side t1 := by rcases z1Opt with rfl | rfl <;> decide
    have z1NotT2 : z1 ∉ side t2 := by rcases z1Opt with rfl | rfl <;> decide
    have hit1 : p ∈ side t1 ∨ q ∈ side t1 := by
      obtain ⟨y, hy, my⟩ := ht1
      rcases (by simpa using hrest.mem_iff.mp my) with rfl | rfl | rfl
      · exact .inl hy
      · exact .inr hy
      · exact (z1NotT1 hy).elim
    have hit2 : p ∈ side t2 ∨ q ∈ side t2 := by
      obtain ⟨y, hy, my⟩ := ht2
      rcases (by simpa using hrest.mem_iff.mp my) with rfl | rfl | rfl
      · exact .inl hy
      · exact .inr hy
      · exact (z1NotT2 hy).elim
    have qNotT1 : q ∉ side t1 :=
      (by decide : ∀ d ∈ suiteRight4, ∀ q ∈ side d, q ≠ r u → q ∉ side t1) d hd q hq qNeRu
    have pNotT2 : p ∉ side t2 :=
      (by decide : ∀ c ∈ suiteLeft4, ∀ p ∈ side c, p ≠ r u → p ∉ side t2) c hc p hp pNeRu
    have ep : p = s (r u) x :=
      (by decide : ∀ c ∈ suiteLeft4, ∀ p ∈ side c, p ≠ r u → p ∈ side t1 → p = s (r u) x)
        c hc p hp pNeRu (hit1.resolve_right qNotT1)
    have eq : q = s x (r u) :=
      (by decide : ∀ d ∈ suiteRight4, ∀ q ∈ side d, q ≠ r u → q ∈ side t2 → q = s x (r u))
        d hd q hq qNeRu (hit2.resolve_left pNotT2)
    subst ep eq
    rcases z1Opt with rfl | rfl
    · refine ⟨series 2 4 ++ [r (r x), s (r u) x, s x (r u)],
        perm_mixed_mem (by simp [mixedFour]), ?_⟩
      exact perm.trans (List.Perm.append_left _ (hrest.trans
        (.trans (.cons _ (.swap _ _ _)) (.swap _ _ _))))
    · refine ⟨series 2 4 ++ [r (r u), s (r u) x, s x (r u)],
        perm_mixed_mem (by simp [mixedFour]), ?_⟩
      exact perm.trans (List.Perm.append_left _ (hrest.trans
        (.trans (.cons _ (.swap _ _ _)) (.swap _ _ _))))

theorem suite29_lower {c d : Tree} (hc : c ∈ suiteLeft4) (hd : d ∈ suiteRight4)
    {ps : List Tree} (ok : ∀ t ∈ suite29 c d, cost ps t ≤ worst 4 (size t)) :
    24 ≤ ps.length :=
  (suite29_core hc hd ok).1

theorem suite29_classification {c d : Tree} (hc : c ∈ suiteLeft4) (hd : d ∈ suiteRight4)
    (ps : List Tree) :
    ((∀ t ∈ suite29 c d, cost ps t ≤ worst 4 (size t)) ∧ ps.length ≤ 24) ↔
    ∃ lib ∈ sevenOptima4, ps.Perm lib := by
  constructor
  · rintro ⟨ok, short⟩
    exact (suite29_core hc hd ok).2 short
  · rintro ⟨lib, hlib, perm⟩
    have len := perm.length_eq.trans (sevenOptima4_spec.2 lib hlib).1
    refine ⟨fun t _ => ?_, Nat.le_of_eq len⟩
    have le := (sevenOptima4_worst lib hlib (size t)).1 t rfl
    exact Nat.le_trans (larger_library (fun w mw => perm.mem_iff.mpr mw) t) le

theorem four_classification (ps : List Tree) :
    (UpTo 4 ps ∧ ps.length ≤ 24) ↔ ∃ lib ∈ sevenOptima4, ps.Perm lib := by
  constructor
  · rintro ⟨ok, short⟩
    have small : ∀ t ∈ suite29 (s (s (r u) x) x) (s x (s x (r u))), size t ≤ 4 := by decide
    exact (suite29_classification (c := s (s (r u) x) x) (d := s x (s x (r u)))
      (by decide) (by decide) ps).mp ⟨fun t mt => ok t (small t mt), short⟩
  · rintro ⟨lib, hlib, perm⟩
    have len := perm.length_eq.trans (sevenOptima4_spec.2 lib hlib).1
    refine ⟨fun t _ => ?_, Nat.le_of_eq len⟩
    have le := (sevenOptima4_worst lib hlib (size t)).1 t rfl
    exact Nat.le_trans (larger_library (fun w mw => perm.mem_iff.mpr mw) t) le

theorem four_minimal_classification (ps : List Tree) :
    (Limited 4 ps ∧ (∀ n, Garden.Eight.Worst ps n (worst 4 n)) ∧ ps.length ≤ 24) ↔
    ∃ lib ∈ sevenOptima4, ps.Perm lib := by
  constructor
  · rintro ⟨_, w, short⟩
    exact (four_classification ps).mp ⟨fun t _ => (w (size t)).1 t rfl, short⟩
  · rintro ⟨lib, hlib, perm⟩
    have ⟨len, _, lim⟩ := sevenOptima4_spec.2 lib hlib
    have libPerm : (library ps).Perm (library lib) := .cons _ (.cons _ perm)
    refine ⟨fun p mp => lim p (libPerm.mem_iff.mp mp), fun n => ?_, Nat.le_of_eq (perm.length_eq.trans len)⟩
    have w := sevenOptima4_worst lib hlib n
    refine ⟨fun t e => Nat.le_trans (larger_library (fun p mp => perm.mem_iff.mpr mp) t) (w.1 t e), ?_⟩
    obtain ⟨t, sz, eq⟩ := w.2
    exact ⟨t, sz, Nat.le_antisymm
      (Nat.le_trans (larger_library (fun p mp => perm.mem_iff.mpr mp) t) (w.1 t sz))
      (eq ▸ larger_library (fun p mp => perm.mem_iff.mp mp) t)⟩

#print axioms sevenOptima4_spec
#print axioms sevenOptima4_distinct
#print axioms sevenOptima4_worst
#print axioms suite29_lower
#print axioms suite29_classification
#print axioms four_classification
#print axioms four_minimal_classification
end Garden.Capacity
