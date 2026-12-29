import CriticalFK.P1120

/-! P1120: rerooting with TWO roots. The one missing datum is a comparison of a cell of `S` around `b`
with a cell of `T` around `a` which together cover the sphere. For `a = b` it is empty. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1120
open S10 P801 P1021 P1119

/-- STAR for separating cells. `P` avoids `a` and contains `b`, `R` avoids `b` and contains `a`, and the
complement of `R` lies inside `P`. Then a direct child of `P` contains this complement; it may be equal to it
only when `P` and `R` are the same region between two walls, hence have the same real height. -/
def SeparatorComparison (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (d : ℝ) : Prop :=
  ∀ P R t r, Occurs S P → Occurs T R → a ∉ P.side t → b ∈ P.side t → b ∉ R.side r → a ∈ R.side r →
    closure (R.side r.opp) ⊆ P.side t →
    ∃ X u, DirectChild S P t X ∧ X.side u ⊆ P.side t ∧
      (closure (R.side r.opp) ⊆ X.side u ∨
        R.side r.opp = X.side u ∧ realSideMean h P t = realSideMean k R r - d)

/-- The corrected text of `P1021.Gap2`. -/
def Gap2 : Prop :=
  ∀ (p : Bool) (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (j : ℤ),
    ValidSystem p S → ValidSystem p T → P801.RootExhaustion a S → P801.RootExhaustion b T →
    RootedSphereHierarchy a h S → RootedSphereHierarchy b k T →
    RootedComparison a b h k S T ((j : ℝ) * commonPeriod) →
    RootedComparison b a k h T S (-((j : ℝ) * commonPeriod)) →
    SeparatorComparison a b h k S T ((j : ℝ) * commonPeriod) →
    SeparatorComparison b a k h T S (-((j : ℝ) * commonPeriod)) →
    RootAvoidingDescendants a b h k S T ((j : ℝ) * commonPeriod) →
    RootAvoidingDescendants b a k h T S (-((j : ℝ) * commonPeriod)) →
    P208.SameLoops S T

/-- The corrected text of `P801.RerootingTopology`. -/
def Rerooting : Prop :=
  ∀ (p : Bool) (a b : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (j : ℤ),
    ValidSystem p S → ValidSystem p T → P801.RootExhaustion a S → P801.RootExhaustion b T →
    RootedSphereHierarchy a h S → RootedSphereHierarchy b k T →
    RootedComparison a b h k S T ((j : ℝ) * commonPeriod) →
    RootedComparison b a k h T S (-((j : ℝ) * commonPeriod)) →
    SeparatorComparison a b h k S T ((j : ℝ) * commonPeriod) →
    SeparatorComparison b a k h T S (-((j : ℝ) * commonPeriod)) →
    SmallCommonCells univ S T → P208.SameLoops S T

/-- With one root the new clause is empty. -/
theorem separator_one_root (a : ST3.Sphere) (h k : PlaneField) (S T : WallSystem) (d : ℝ) :
    SeparatorComparison a a h k S T d := fun _ _ _ _ _ _ h1 h2 => (h1 h2).elim

theorem closure_opp {W : S10.Wall} (hW : W.Valid) (s : Side) :
    closure (W.side s.opp) = (W.side s)ᶜ := by
  have h := P209.sides hW s
  rw [h.symm.closureA]
  ext x
  constructor
  · rintro (h1 | h1) h2
    · exact h.disj.le_bot ⟨h2, h1⟩
    · exact h.disjA.le_bot ⟨h2, h1⟩
  · intro h1
    by_cases hx : x ∈ W.loop.trace
    · exact .inr hx
    · exact .inl ((h.union ▸ hx : x ∈ W.side s ∪ W.side s.opp).resolve_left h1)

theorem cell_closure {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {a : ST3.Sphere}
    {A B : Set ST3.Sphere} (hA : Cell a S A) (hB : Cell a S B) (h : A ⊂ B) : closure A ⊆ B := by
  obtain ⟨V, u, hV, -, rfl⟩ := hA
  obtain ⟨W, t, hW, -, rfl⟩ := hB
  exact closure_of_inn hS hW (inn_of_ssubset hS hV hW h)

section
variable {p : Bool} {a b : ST3.Sphere} {h k : PlaneField} {S T : WallSystem} {d : ℝ}
  (hS : ValidSystem p S) (hT : ValidSystem p T)
  (ea : P801.RootExhaustion a S) (eb : P801.RootExhaustion b T)
  (hs : RootedSphereHierarchy a h S) (ht : RootedSphereHierarchy b k T)
include hS hT

/-- **The separating walls agree.** The complement of a cell of `S` around `b` is a cell of `T`;
its parent in `T` has the height of the cell. -/
theorem separator_matched (eb : P801.RootExhaustion b T)
    (hA : SeparatorComparison b a k h T S (-d)) {P : S10.Wall} {t : Side} (hP : Occurs S P)
    (haP : a ∉ P.side t) (hbP : b ∈ P.side t) :
    ∃ R r, Occurs T R ∧ b ∉ R.side r ∧ a ∈ R.side r ∧
      Parent (Cell b T) (P.side t.opp) (R.side r) ∧ Cell b T (P.side t.opp) ∧
      realSideMean k R r = realSideMean h P t + d := by
  have hPv := P202.valid_of hS hP
  have hcl := closure_opp hPv t
  have hbK : b ∉ closure (P.side t.opp) := by rw [hcl]; exact fun h => h hbP
  have haK : a ∈ closure (P.side t.opp) := by rw [hcl]; exact haP
  obtain ⟨R₀, r₀, hR₀, hbR₀, hK₀⟩ := eb _ isClosed_closure.isCompact hbK
  have hf := (cells_finite (a := b) hT (u := t.opp) (t := r₀) hPv (P202.valid_of hT hR₀)).subset
    (show {C | Cell b T C ∧ closure (P.side t.opp) ⊆ C ∧ C ⊆ R₀.side r₀} ⊆ _ from
      fun C h => ⟨h.1, subset_closure.trans h.2.1, h.2.2⟩)
  obtain ⟨M, ⟨⟨R, r, hR, hbR, rfl⟩, hK, hRR⟩, hmin⟩ := hf.exists_minimal
    ⟨_, ⟨R₀, r₀, hR₀, hbR₀, rfl⟩, hK₀, Subset.rfl⟩
  obtain ⟨X, u, hX, hXR, hor⟩ := hA R P r t hR hP hbR (hK haK) haP hbP hK
  obtain ⟨hXc, hXlt⟩ := star_cell hT hR hbR hX hXR
  rcases hor with h1 | ⟨h1, h2⟩
  · exact (hXlt.not_subset (hmin ⟨hXc, h1, hXR.trans hRR⟩ hXR)).elim
  · have hc : Cell b T (P.side t.opp) := h1 ▸ hXc
    refine ⟨R, r, hR, hbR, hK haK, ⟨⟨R, r, hR, hbR, rfl⟩, h1 ▸ hXlt, fun Z hZ hPZ hZR => ?_⟩, hc,
      by linarith⟩
    exact hZR.not_subset (hmin ⟨hZ, cell_closure hT hc hZ hPZ, hZR.subset.trans hRR⟩ hZR.subset)

include hs ht ea eb

/-- **A cell of `S` which avoids both roots is a cell of `T`.** -/
theorem free_matched (hc : RootedComparison a b h k S T d) (hc' : RootedComparison b a k h T S (-d))
    (hA : SeparatorComparison a b h k S T d) (hA' : SeparatorComparison b a k h T S (-d))
    (hD : RootAvoidingDescendants a b h k S T d) {W : S10.Wall} {s : Side} (hW : Occurs S W)
    (haW : a ∉ W.side s) (hbW : b ∉ W.side s) : Cell b T (W.side s) := by
  have hWv := P202.valid_of hS hW
  have hWs := P209.sides hWv s
  have hCc : Cell a S (W.side s) := ⟨W, s, hW, haW, rfl⟩
  -- the parent in the first system
  have haK : a ∉ closure (W.side s) := by
    rw [hWs.closureA]
    rintro (h1 | h1)
    · exact haW h1
    · exact root_off hS ea hW h1
  obtain ⟨P₀, t₀, hP₀, haP₀, hK₀⟩ := ea _ isClosed_closure.isCompact haK
  obtain ⟨_, hpar, -⟩ := exists_parent hS hCc ⟨P₀, t₀, hP₀, haP₀, rfl⟩ (ssubset_of_closure hWv hK₀)
  obtain ⟨P, t, hP, haP, rfl⟩ := hpar.cell
  have hPv := P202.valid_of hS hP
  have hCP := cell_closure hS hCc hpar.cell hpar.lt
  by_cases hbP : b ∈ P.side t
  swap
  · obtain ⟨X, u, hX, he, -⟩ := hD P t hP haP hbP W s hW (hWs.clA.trans hCP) hpar.lt.subset
    exact ⟨X, u, hX, he ▸ hbW, he.symm⟩
  obtain ⟨R, r, hR, hbR, haR, hRpar, hPo, hRm⟩ := separator_matched hS hT eb hA' hP haP hbP
  have hRv := P202.valid_of hT hR
  -- the complement of `R` is a cell of the first system, inside `P`
  obtain ⟨-, -, -, -, -, -, hRo, -⟩ := separator_matched (h := k) (k := h) (d := -d) hT hS ea
    (by rwa [neg_neg]) hR hbR haR
  have hRP : R.side r.opp ⊂ P.side t := by
    refine (?_ : R.side r.opp ⊆ P.side t).ssubset_of_ne fun e => ?_
    · rw [P209.sub_iff hPv (P209.side_open hRv _)]
      exact ((P209.sides hRv r).disj.mono_left hRpar.lt.subset).symm
    · have h1 : closure (P.side t) ⊆ (P.side t.opp)ᶜ := by
        have := closure_opp hPv t.opp
        rw [P209.opp_opp] at this
        exact this.subset
      obtain ⟨x, hx⟩ := (P202.trace_connected hPv).nonempty
      have hxR : x ∈ R.side r :=
        cell_closure hT hPo hRpar.cell hRpar.lt ((P209.sides hPv t).clB hx)
      have h2 := closure_opp hRv r
      rw [e] at h2
      exact (h2 ▸ (P209.sides hPv t).clA hx : x ∈ (R.side r)ᶜ) hxR
  have hCR : W.side s ⊆ R.side r := by
    rw [P209.sub_iff hRv (P209.side_open hWv s), disjoint_iff_inter_eq_empty]
    by_contra hn
    rcases cells_laminar hS hCc hRo (nonempty_iff_ne_empty.2 hn) with h1 | h1
    · by_cases he : W.side s = R.side r.opp
      · have : b ∈ closure (R.side r.opp) := by rw [closure_opp hRv]; exact hbR
        rw [← he, hWs.closureA] at this
        rcases this with h2 | h2
        · exact hbW h2
        · exact root_off hT eb hR (by
            rw [← (P209.sides hRv r.opp).frontierA, ← he, hWs.frontierA]; exact h2)
      · exact hpar.min _ hRo (h1.ssubset_of_ne he) hRP
    · have : b ∈ R.side r.opp :=
        ((P209.sides hRv r).union ▸ root_off hT eb hR : b ∈ R.side r ∪ R.side r.opp).resolve_left hbR
      exact hbW (h1 this)
  have hg := mul_pos (two_pos (α := ℝ)) heightGap_pos
  have hgap : ∀ x y : ℝ, (x = y + 2 * heightGap ∨ x = y - 2 * heightGap) →
      2 * heightGap ≤ |x - y| := by
    rintro x y (rfl | rfl)
    · rw [show y + 2 * heightGap - y = 2 * heightGap by ring, abs_of_pos hg]
    · rw [show y - 2 * heightGap - y = -(2 * heightGap) by ring, abs_neg, abs_of_pos hg]
  -- STAR: a child of `R` contains the cell
  have hPm := parent_mean hS hs hCc hpar
  rw [cellMean_eq hS hs.1 hP haP, cellMean_eq hS hs.1 hW haW] at hPm
  obtain ⟨X, u, hX, hCX, hXR⟩ := hc.1 W R s r hW hR haW hbR hCR (by
    rw [hRm, add_sub_cancel_right, abs_sub_comm]; exact hgap _ _ hPm)
  obtain ⟨hXc, hXlt⟩ := star_cell hT hR hbR hX hXR
  have hf := (cells_finite (a := b) hT (u := s) (t := r) hWv hRv).subset
    (show {C | Cell b T C ∧ W.side s ⊆ C ∧ C ⊂ R.side r} ⊆ _ from
      fun C h => ⟨h.1, h.2.1, h.2.2.subset⟩)
  obtain ⟨Z, ⟨hZ, hCZ, hZR⟩, hmax⟩ := hf.exists_maximal ⟨_, hXc, hCX, hXlt⟩
  have hZpar : Parent (Cell b T) Z (R.side r) := ⟨hRpar.cell, hZR, fun Y hY hZY hYR =>
    hZY.not_subset (hmax ⟨hY, hCZ.trans hZY.subset, hYR⟩ hZY.subset)⟩
  have hZm := parent_mean hT ht hZ hZpar
  obtain ⟨c, hcW⟩ := hWs.connA.nonempty
  have hcP : c ∉ P.side t.opp := fun h => (P209.sides hPv t).disj.le_bot ⟨hpar.lt.subset hcW, h⟩
  have haPo : a ∈ P.side t.opp :=
    ((P209.sides hPv t).union ▸ root_off hS ea hP : a ∈ P.side t ∪ P.side t.opp).resolve_left haP
  have hnot : ¬ P.side t.opp ⊆ Z := fun h1 =>
    hRpar.min Z hZ (h1.ssubset_of_ne fun e => hcP (e ▸ hCZ hcW)) hZR
  have hdis : Disjoint Z (P.side t.opp) := by
    rw [disjoint_iff_inter_eq_empty]
    by_contra hn
    rcases cells_laminar hT hZ hPo (nonempty_iff_ne_empty.2 hn) with h1 | h1
    · exact hcP (h1 (hCZ hcW))
    · exact hnot h1
  obtain ⟨V, v, hV, hbV, rfl⟩ := id hZ
  have haV : a ∉ V.side v := fun h1 => hdis.le_bot ⟨h1, haPo⟩
  have hZP : V.side v ⊆ P.side t := by
    rw [P209.sub_iff hPv (P209.side_open (P202.valid_of hT hV) v)]; exact hdis
  -- STAR in the other direction
  rw [cellMean_eq hT ht.1 hR hbR, cellMean_eq hT ht.1 hV hbV] at hZm
  obtain ⟨Y, w, hY, hZY, hYP⟩ := hc'.1 V P v t hV hP hbV haP hZP (by
    have := hgap _ _ hZm
    rwa [hRm, abs_sub_comm, ← sub_neg_eq_add] at this)
  obtain ⟨hYc, hYlt⟩ := star_cell hS hP haP hY hYP
  have he : W.side s = Y.side w := by
    by_contra hne
    exact hpar.min _ hYc ((hCZ.trans hZY).ssubset_of_ne hne) hYlt
  exact ⟨V, v, hV, hbV, (hZY.trans he.symm.subset).antisymm hCZ⟩

theorem loops_matched_two (hc : RootedComparison a b h k S T d)
    (hc' : RootedComparison b a k h T S (-d)) (hA : SeparatorComparison a b h k S T d)
    (hA' : SeparatorComparison b a k h T S (-d)) (hD : RootAvoidingDescendants a b h k S T d)
    {W : S10.Wall} (hW : Occurs S W) : ∃ X, Occurs T X ∧ W.loop = X.loop := by
  have hWv := P202.valid_of hS hW
  obtain ⟨s, hs'⟩ := exists_side_avoiding hWv a
  by_cases hb : b ∈ W.side s
  · obtain ⟨-, -, -, -, -, -, ⟨X, u, hX, -, he⟩, -⟩ := separator_matched hS hT eb hA' hW hs' hb
    exact ⟨X, hX, loop_eq_of_side_eq hWv (P202.valid_of hT hX) he.symm⟩
  · obtain ⟨X, u, hX, -, he⟩ := free_matched hS hT ea eb hs ht hc hc' hA hA' hD hW hs' hb
    exact ⟨X, hX, loop_eq_of_side_eq hWv (P202.valid_of hT hX) he.symm⟩
end

/-- **The corrected Gap2, with two roots.** -/
theorem Gap2_repaired : Gap2 := by
  intro p a b h k S T j hS hT ea eb hs ht hc hd hA hA' hST hTS
  refine ⟨fun W hW => loops_matched_two hS hT ea eb hs ht hc hd hA hA' hST hW, fun V hV => ?_⟩
  obtain ⟨W, hW, he⟩ := loops_matched_two hT hS eb ea ht hs hd (by rwa [neg_neg]) hA'
    (by rwa [neg_neg]) hTS hV
  exact ⟨W, hW, he.symm⟩

/-- **The corrected rerooting theorem, with two roots.** -/
theorem rerooting : Rerooting := by
  intro p a b h k S T j hS hT ea eb hs ht hc hd hA hA' hm
  obtain ⟨hST, hTS⟩ := P1119.Gap1_of p a b h k S T j hS hT ea eb hs ht hc hd hm
  exact Gap2_repaired p a b h k S T j hS hT ea eb hs ht hc hd hA hA' hST hTS

/-- The clause holds for one system compared with itself, as soon as the outer mean of each direct
child is the mean of its parent. So it is a necessary condition, not an extra restriction. -/
theorem separator_self {p : Bool} {a b : ST3.Sphere} {h : PlaneField} {S : WallSystem}
    (hS : ValidSystem p S)
    (hout : ∀ P t X u, Occurs S P → a ∉ P.side t → DirectChild S P t X → X.side u ⊆ P.side t →
      realSideMean h X u.opp = realSideMean h P t) : SeparatorComparison a b h h S S 0 := by
  intro P R t r hP hR haP _ _ _ hsub
  have hRv := P202.valid_of hS hR
  have hI := inn_of_ssubset hS hR hP (ssubset_of_closure hRv hsub)
  obtain ⟨X, u, hX, hXc, hRX⟩ := P209.exists_child hS hP hI
  refine ⟨X, u, hXc, hX.2.2, ?_⟩
  by_cases he : R.side r.opp = X.side u
  · right
    refine ⟨he, ?_⟩
    obtain rfl := eq_of_loop hS hR hX.1 (loop_eq_of_side_eq hRv (P202.valid_of hS hX.1) he)
    have := hout P t R r.opp hP haP hXc (subset_closure.trans hsub)
    rw [P209.opp_opp] at this
    rw [this, sub_zero]
  · exact .inl (closure_of_inn hS hX.1 (inn_of_ssubset hS hR hX.1 (hRX.ssubset_of_ne he)))

end CriticalFK.P1120
