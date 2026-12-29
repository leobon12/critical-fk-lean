import CriticalFK.P1997Lists

/-! P1997: renumbered lists of labels, remaining labels, names of a normalized tree. Deterministic. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1997
open I01 P701 P598 P1996

/-! ### Lists of labels, renumbered -/

theorem relabel_ordered (σ : ℕ → Option ℕ) (y : ℕ → ℝ) (k : ℕ) : relabel σ (ordered y).1 k = ((σ k).map y).elim (.inl ()) .inr := by
  unfold relabel ordered
  cases σ k <;> rfl

/-- Two renumbered lists are the same if the positions are. -/
theorem pull_eq {σ σ' : ℕ → Option ℕ} {y y' : ℕ → ℝ} (h : ∀ k, (σ k).map y = (σ' k).map y') :
    relabel σ (ordered y).1 = relabel σ' (ordered y').1 ∧ relabelPairs σ (ordered y).2 = relabelPairs σ' (ordered y').2 := by
  refine ⟨funext fun k => by rw [relabel_ordered, relabel_ordered, h], funext fun k => ?_⟩
  have h1 := h k.unpair.1
  have h2 := h k.unpair.2
  unfold relabelPairs
  cases e1 : σ k.unpair.1 <;> cases e2 : σ' k.unpair.1 <;> cases e3 : σ k.unpair.2 <;> cases e4 : σ' k.unpair.2 <;> rw [e1, e2] at h1 <;> rw [e3, e4] at h2 <;>
    first | rfl | (simp at h1; done) | (simp at h2; done) | skip
  simp only [Option.map_some, Option.some.injEq] at h1 h2
  simp only [ordered, Nat.unpair_pair, h1, h2]

theorem pull_back {σ σ' : ℕ → Option ℕ} {y y' : ℕ → ℝ} (h : relabel σ (ordered y).1 = relabel σ' (ordered y').1) (k : ℕ) : (σ k).map y = (σ' k).map y' := by
  have h := congrFun h k
  rw [relabel_ordered, relabel_ordered] at h
  cases e1 : (σ k).map y <;> cases e2 : (σ' k).map y' <;> rw [e1, e2] at h <;> simp at h ⊢
  exact h

theorem rim_iff (p : S12.PrimaryNode) (j : ℕ) : onRim (p.2.2.2.2.2.2.2.1 j) = true ↔ labelOf p j < 1 := by
  unfold onRim labelOf
  cases p.2.2.2.2.2.2.2.1 j <;> simp

/-! ### Remaining labels -/

theorem remains_iff {p : S12.PrimaryNode} {s : ℝ≥0} {j : ℕ} {z : ℝ} : remains p s j = some z ↔ offset p j = some z ∧ ∀ u ≤ s, -sideOf p 0 u < z ∧ z < sideOf p 1 u := by
  unfold remains
  rw [Option.filter_eq_some_iff]
  simp

theorem offset_label {p : S12.PrimaryNode} {j : ℕ} {z : ℝ} (h : offset p j = some z) : labelOf p j < 1 := by
  unfold offset at h
  unfold labelOf
  cases e : p.2.2.2.2.2.2.2.1 j with
  | inl _ => rw [e] at h; cases h
  | inr y =>
    rw [e] at h
    dsimp only at h
    split_ifs at h with h1
    exact h1

theorem remains_label {p : S12.PrimaryNode} {s : ℝ≥0} {j : ℕ} (h : (remains p s j).isSome) : labelOf p j < 1 := by
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
  exact offset_label (remains_iff.1 hz).1

theorem remains_mono {p : S12.PrimaryNode} {s r : ℝ≥0} (hr : r ≤ s) {j : ℕ} {z : ℝ} (h : remains p s j = some z) : remains p r j = some z :=
  remains_iff.2 ⟨(remains_iff.1 h).1, fun u hu => (remains_iff.1 h).2 u (hu.trans hr)⟩

theorem remains_later {p : S12.PrimaryNode} {s r : ℝ≥0} {j : ℕ} {z : ℝ} (h : remains p s j = some z) :
    (remains p (s + r) j).isSome ↔ ∀ w ≤ r, -sideOf p 0 (s + w) < z ∧ z < sideOf p 1 (s + w) := by
  constructor
  · intro h1 w hw
    obtain ⟨z', h1⟩ := Option.isSome_iff_exists.1 h1
    have h2 := remains_mono (le_self_add : s ≤ s + r) h1
    rw [h] at h2; cases h2
    exact (remains_iff.1 h1).2 _ (add_le_add_right hw s)
  · intro h1
    refine Option.isSome_iff_exists.2 ⟨z, remains_iff.2 ⟨(remains_iff.1 h).1, fun u hu => ?_⟩⟩
    rcases le_total u s with h2 | h2
    · exact (remains_iff.1 h).2 u h2
    · obtain ⟨w, rfl⟩ := exists_add_of_le h2
      exact h1 w (le_of_add_le_add_left hu)

/-- The labels which remain at time s, in their order. -/
def left (p : S12.PrimaryNode) (s : ℝ≥0) : ℕ → Option ℕ := nth fun j => (remains p s j).isSome

/-! ### Names of a normalized tree -/

/-- All callers from the root of T to e continue the list of the root. -/
def Zero (T : S12.PrimaryInput) (e : S12.Address) : Prop := ∀ i ≤ e.length, nodeSource (T (e.take i)) = 0

theorem source_named (n : Unit ⊕ S12.PrimaryNode) : nodeSource (named n) = nodeSource n := by cases n <;> rfl

theorem Zero.congr {T T' : S12.PrimaryInput} (h : ∀ e, nodeSource (T e) = nodeSource (T' e)) (e : S12.Address) : Zero T e ↔ Zero T' e := by
  unfold Zero; simp only [h]

theorem normal_named (m : EntryMode) (T : S12.PrimaryInput) (e : S12.Address) :
    named (normalTree m T e) = if m.1 = false ∧ Zero T e then (named (T e)).map id (relabelNode (transmitted m.2.2.1)) else named (T e) := by
  unfold normalTree Zero
  cases T e with
  | inl _ => simp [named]
  | inr w => dsimp only; split_ifs <;> rfl

theorem normal_source (m : EntryMode) (T : S12.PrimaryInput) (e : S12.Address) : nodeSource (normalTree m T e) = nodeSource (T e) := by
  unfold normalTree
  cases T e with
  | inl _ => rfl
  | inr w => dsimp only; split_ifs <;> rfl

/-! ### Below a child -/

theorem kid_ne (a : S12.Address) (i : ℕ) : kid a i ≠ [] := by
  unfold kid below'
  split_ifs with h
  · exact List.cons_ne_nil _ _
  · exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)

theorem below_kid {d : S12.Address} (h : d ≠ []) (e : S12.Address) (n : ℕ) : below' d (e ++ [n]) = kid (below' d e) n := by
  have h1 : d ++ e ≠ [] := List.append_ne_nil_of_left_ne_nil h _
  unfold kid below'
  rw [ite_eq_right h, ite_eq_right h, ite_eq_right h1, List.append_assoc]

theorem below_cons (a : S12.Address) (i : ℕ) (e : S12.Address) : below' (kid a i) e = below' a (i :: e) := by
  unfold kid below'
  by_cases h : a = [] <;> simp [h]

theorem tree_some {v : SurfaceInput} {d e : S12.Address} {w : S12.PrimaryNode} (h : nodeAt v (below' d e) = some w) : treeBelow d v.1 e = .inr (Encodable.encode e,w.2) := by
  unfold nodeAt at h
  unfold treeBelow
  cases h' : v.1 (below' d e) with
  | inl u => rw [h'] at h; cases h
  | inr p₀ => rw [h'] at h; cases h; rfl

theorem tree_none {v : SurfaceInput} {d e : S12.Address} (h : nodeAt v (below' d e) = none) : treeBelow d v.1 e = .inl () := by
  unfold nodeAt at h
  unfold treeBelow
  cases h' : v.1 (below' d e) with
  | inl u => rfl
  | inr p₀ => rw [h'] at h; cases h

/-- Labels come from above, as long as the list is continued. -/
theorem label_up {v : SurfaceInput} (hv : Tidy v) {d : S12.Address} (hd : d ≠ []) {c} (hc : nodeAt v d = some c) {j : ℕ} (e : S12.Address) :
    ∀ w, nodeAt v (below' d e) = some w → Zero (treeBelow d v.1) e → labelOf w j < 1 → labelOf c j < 1 := by
  induction e using List.reverseRecOn with
  | nil =>
    intro w hw _ hj
    rw [below_nil, hc] at hw; cases hw; exact hj
  | append_singleton e n ih =>
    intro w hw hz hj
    rw [below_kid hd] at hw
    obtain ⟨k, τ, hb⟩ := hv.born _ _ _ hw
    obtain ⟨p, c', h1, h2, -, h4, -⟩ := id hb
    have h0 : sourceOf w = 0 := by
      have h := hz (e ++ [n]).length le_rfl
      rw [List.take_length, tree_some (w := w) (by rw [below_kid hd]; exact hw)] at h
      exact h
    have h5 := ((hv.passes _ _ _ _ _ _ h1 hw hb h0 j).1 hj).1 0 h4
    refine ih p h1 (fun i hi => ?_) (remains_label h5)
    have h := hz i (hi.trans (by simp))
    rwa [List.take_append_of_le_length hi] at h

theorem label_one {v : SurfaceInput} (hv : Tidy v) {a w} (h : nodeAt v a = some w) {j : ℕ} (hj : ¬ labelOf w j < 1) : labelOf w j = 1 :=
  le_antisymm ((hv.form a w h).2 j).2 (not_lt.1 hj)

/-- Two nodes with renumbered labels have the same names if signs, sources and labels agree. -/
theorem pulled_iff {n : ℕ} {σ σ' : ℕ → Option ℕ} (w w' : S12.PrimaryNode) :
    (named (.inr (n,w.2))).map id (relabelNode σ) = (named (.inr (n,w'.2))).map id (relabelNode σ') ↔
      w.2.1 = w'.2.1 ∧ w.2.2.1 = w'.2.2.1 ∧ w.2.2.2.1 = w'.2.2.2.1 ∧ relabel σ w.2.2.2.2.2.2.2.1 = relabel σ' w'.2.2.2.2.2.2.2.1 ∧
        relabelPairs σ w.2.2.2.2.2.2.2.2 = relabelPairs σ' w'.2.2.2.2.2.2.2.2 := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := w
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8, y9⟩ := w'
  unfold named
  rw [Sum.map_inr, Sum.map_inr, Sum.map_inr, Sum.map_inr, Sum.inr.injEq]
  unfold nodeNames relabelNode
  generalize stepWordPath 0 [] = q
  simp only [Prod.mk.injEq, true_and]

end CriticalFK.P1997
