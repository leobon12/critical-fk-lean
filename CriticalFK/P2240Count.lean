import CriticalFK.P2133Mesh
import CriticalFK.P2129Slice
import CriticalFK.P1681Count

/-! P2240: two entries of one interface of a ring, at positions p and p': strictly between their base numbers lie at most |p - p'| bases of the same side. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2240
open I01 S03

/-- Letters strictly between two entries of a filtered list lie at positions strictly between. -/
theorem between_le {N : ℕ} {Q : Fin N → Prop} [DecidablePred Q] {p p' : ℕ} {i i' : Fin N} (h : ((List.finRange N).filter fun i => Q i)[p]? = some i)
    (h' : ((List.finRange N).filter fun i => Q i)[p']? = some i') {W : List (Fin N)} (hW : W.Nodup) (hQ : ∀ w ∈ W, Q w ∧ i < w ∧ w < i') :
    W.length ≤ p' - p := by
  set L := (List.finRange N).filter fun i => Q i with hL
  have hs : L.Pairwise (· < ·) := (List.pairwise_lt_finRange N).filter _
  have hm : ∀ {a b : ℕ} {x y : Fin N}, L[a]? = some x → L[b]? = some y → x < y → a < b := by
    intro a b x y ha hb hxy
    obtain ⟨ha, rfl⟩ := List.getElem?_eq_some_iff.1 ha
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 hb
    rcases lt_trichotomy a b with h1 | rfl | h1
    · exact h1
    · exact absurd hxy (lt_irrefl _)
    · exact absurd (List.pairwise_iff_getElem.1 hs b a _ _ h1) (not_lt.2 hxy.le)
  have hg : ∀ w ∈ W, L[L.idxOf w]? = some w := fun w hw => by
    have : w ∈ L := List.mem_filter.2 ⟨List.mem_finRange w, by simpa using (hQ w hw).1⟩
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.2 this), List.getElem_idxOf]
  have h1 : (W.map fun w => L.idxOf w).Nodup := hW.map_on fun x hx y hy hxy =>
    Option.some.inj ((hg x hx).symm.trans ((congrArg (fun a => L[a]?) hxy).trans (hg y hy)))
  have h2 : (W.map fun w => L.idxOf w).toFinset ⊆ Finset.Ico (p + 1) p' := by
    intro a ha
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
    exact Finset.mem_Ico.2 ⟨hm h (hg w hw) (hQ w hw).2.1, hm (hg w hw) h' (hQ w hw).2.2⟩
  have h3 := Finset.card_le_card h2
  rw [List.toFinset_card_of_nodup h1, List.length_map, Nat.card_Ico] at h3
  omega

theorem filter_two {α : Type*} (L : List α) {P Q R : α → Prop} [DecidablePred P] [DecidablePred Q] [DecidablePred R] (h : ∀ a, P a → Q a ∨ R a) :
    (L.filter fun a => P a).length ≤ (L.filter fun a => Q a).length + (L.filter fun a => R a).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have := h a
    by_cases h1 : P a <;> by_cases h2 : Q a <;> by_cases h3 : R a <;> simp_all <;> omega

variable {n : ℕ+} {M : ST1.Decorated n} {r : RingPanel M}

/-- An entry of an interface, read as a base. -/
theorem entry (H : P1343.Tidy r) {lo hi : ℕ} {o : Bool} {v p : ℕ} (h : (v,p) ∈ r.interface lo hi o) : ∃ i,
    ((List.finRange r.length).filter fun i => lo ≤ r.baseIndex i ∧ r.baseIndex i < hi ∧ r.outerBase i = o)[p]? = some i ∧ r.label i = some v := by
  have h1 := List.mem_zipIdx_iff_getElem?.1 h
  have h2 : ∀ L : List (Fin r.length), L.filterMap r.label = L.map fun i => (r.label i).getD 0 := fun L =>
    List.filterMap_eq_map_iff_forall_eq_some.mpr fun i _ => by obtain ⟨v, hv⟩ := H.all i; simp [hv]
  simp only [h2, List.getElem?_map] at h1
  obtain ⟨i, h3, h4⟩ := Option.map_eq_some_iff.1 h1
  obtain ⟨w, hw⟩ := H.all i
  refine ⟨i, h3, ?_⟩
  rw [hw] at h4 ⊢
  exact congrArg some h4

/-- **Two entries of one interface.** Between their base numbers b ≤ b' are few bases of their side. -/
theorem gap {rev : Bool} {k l : ℕ} {f g : ℕ → ℕ} (H : P1646.Ring r rev k l f g) (T : P1343.Tidy r) (hk : 0 < k) {lo hi : ℕ} {o : Bool} {v v' p p' : ℕ}
    (h : (v,p) ∈ r.interface lo hi o) (h' : (v',p') ∈ r.interface lo hi o) : ∃ i i', r.label i = some v ∧ r.label i' = some v' ∧
      (if o then max (r.baseIndex i) (r.baseIndex i') - min (r.baseIndex i) (r.baseIndex i') - 1 ≤ (p' - p) + (p - p')
        else P965.innerBefore r (max (r.baseIndex i) (r.baseIndex i')) ≤ P965.innerBefore r (min (r.baseIndex i) (r.baseIndex i') + 1) + ((p' - p) + (p - p'))) := by
  obtain ⟨i, h1, h2⟩ := entry T h
  obtain ⟨i', h1', h2'⟩ := entry T h'
  refine ⟨i, i', h2, h2', ?_⟩
  obtain ⟨R, S, hR, -, hb, hm, hlt, -⟩ := H.ex
  have q1 := of_decide_eq_true (List.mem_filter.1 (List.mem_of_getElem? h1)).2
  have q1' := of_decide_eq_true (List.mem_filter.1 (List.mem_of_getElem? h1')).2
  set b := r.baseIndex i
  set b' := r.baseIndex i'
  set W := (List.finRange r.length).filter fun w => min b b' < r.baseIndex w ∧ r.baseIndex w < max b b' ∧ r.outerBase w = o with hWd
  have hW : W.length ≤ (p' - p) + (p - p') := by
    have hn : W.Nodup := (List.nodup_finRange _).filter _
    have hmem : ∀ w ∈ W, min b b' < r.baseIndex w ∧ r.baseIndex w < max b b' ∧ r.outerBase w = o := fun w hw => of_decide_eq_true (List.mem_filter.1 hw).2
    have hQ : ∀ w ∈ W, lo ≤ r.baseIndex w ∧ r.baseIndex w < hi ∧ r.outerBase w = o := fun w hw => by
      have := hmem w hw
      exact ⟨by omega, by omega, this.2.2⟩
    -- the base numbers are monotone in the word
    have ho : ∀ {x y}, r.baseIndex x < r.baseIndex y → if rev then y < x else x < y := fun {x y} hxy => by
      cases hrev : rev
      · simp only [Bool.false_eq_true, ite_false]
        by_contra h3
        have := hm y x (not_lt.1 h3)
        simp only [hrev, Bool.false_eq_true, ite_false] at this
        omega
      · simp only [ite_true]
        by_contra h3
        have := hm x y (not_lt.1 h3)
        simp only [hrev, ite_true] at this
        omega
    by_cases hc : (b ≤ b') ↔ (rev = false)
    · refine (between_le h1 h1' hn fun w hw => ⟨hQ w hw, ?_⟩).trans (Nat.le_add_right _ _)
      obtain ⟨a1, a2, -⟩ := hmem w hw
      cases hrev : rev
      · have hle := hc.2 hrev
        have x1 := ho (show r.baseIndex i < r.baseIndex w by omega)
        have x2 := ho (show r.baseIndex w < r.baseIndex i' by omega)
        simp only [hrev, Bool.false_eq_true, ite_false] at x1 x2
        exact ⟨x1, x2⟩
      · have hle : ¬ b ≤ b' := fun h => by have := hc.1 h; simp [hrev] at this
        have x1 := ho (show r.baseIndex w < r.baseIndex i by omega)
        have x2 := ho (show r.baseIndex i' < r.baseIndex w by omega)
        simp only [hrev, ite_true] at x1 x2
        exact ⟨x1, x2⟩
    · refine (between_le h1' h1 hn fun w hw => ⟨hQ w hw, ?_⟩).trans (Nat.le_add_left _ _)
      obtain ⟨a1, a2, -⟩ := hmem w hw
      cases hrev : rev
      · have hle : ¬ b ≤ b' := fun h => hc ⟨fun _ => hrev, fun _ => h⟩
        have x1 := ho (show r.baseIndex i' < r.baseIndex w by omega)
        have x2 := ho (show r.baseIndex w < r.baseIndex i by omega)
        simp only [hrev, Bool.false_eq_true, ite_false] at x1 x2
        exact ⟨x1, x2⟩
      · have hle : b ≤ b' := by
          by_contra h
          exact hc ⟨fun h' => absurd h' h, fun h' => by simp [hrev] at h'⟩
        have x1 := ho (show r.baseIndex w < r.baseIndex i' by omega)
        have x2 := ho (show r.baseIndex i < r.baseIndex w by omega)
        simp only [hrev, ite_true] at x1 x2
        exact ⟨x1, x2⟩
  cases o with
  | true =>
    simp only [ite_true]
    refine le_trans ?_ hW
    have h3 : Finset.Ico (min b b' + 1) (max b b') ⊆ (W.map r.baseIndex).toFinset := by
      intro c hc
      obtain ⟨c1, c2⟩ := Finset.mem_Ico.1 hc
      have hck : c < k := c2.trans (max_lt (hlt i hk) (hlt i' hk))
      obtain ⟨w, w1, w2⟩ := hR.surj (if rev then k - 1 - c else c) (by split_ifs <;> omega)
      have h4 : r.baseIndex w = c := by
        rw [hb w w1, w2]; split_ifs <;> omega
      exact List.mem_toFinset.2 (List.mem_map.2 ⟨w, List.mem_filter.2 ⟨List.mem_finRange w, by simp only [h4, w1, decide_eq_true_eq]; exact ⟨by omega, c2, trivial⟩⟩, h4⟩)
    have h4 := (Finset.card_le_card h3).trans (List.toFinset_card_le _)
    rw [Nat.card_Ico, List.length_map] at h4
    omega
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    refine le_trans ?_ (Nat.add_le_add_left hW _)
    unfold P965.innerBefore
    refine filter_two _ fun w hw => ?_
    by_cases h3 : r.baseIndex w < min b b' + 1
    · exact .inl ⟨hw.1, h3⟩
    · exact .inr ⟨by omega, hw.2, hw.1⟩

end CriticalFK.P2240
