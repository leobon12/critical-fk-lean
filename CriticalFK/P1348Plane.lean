import CriticalFK.P1211Geo
import CriticalFK.P202SideWindow

/-! P1348, 1: the complement of disjoint open cells with connected frontiers is connected in the
plane. No bound on diameters and no pole enters, so the point at infinity may lie on the carpet. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1348
open S10 P1065 P1211 P209

/-- **The carpet is connected.** -/
theorem connected_compl {ι : Type} {O : ι → Set ℂ} (ho : ∀ i, IsOpen (O i))
    (hd : ∀ i j, i ≠ j → Disjoint (O i) (O j)) (hf : ∀ i, IsConnected (frontier (O i)))
    (hne : (⋃ i, O i)ᶜ.Nonempty) : IsConnected (⋃ i, O i)ᶜ := by
  set C : Set ℂ := (⋃ i, O i)ᶜ with hC
  have hCc : IsClosed C := (isOpen_iUnion ho).isClosed_compl
  have hfC : ∀ i, frontier (O i) ⊆ C := by
    intro i z hz hzU
    obtain ⟨j, hj⟩ := mem_iUnion.1 hzU
    by_cases hij : i = j
    · subst hij
      exact (disjoint_frontier_iff_isOpen.2 (ho i)).le_bot ⟨hz, hj⟩
    · exact ((hd i j hij).closure_left (ho j)).le_bot ⟨frontier_subset_closure hz, hj⟩
  refine ⟨hne, isPreconnected_closed_iff.2 fun A B hA hB hAB hnA hnB => ?_⟩
  by_contra hn
  have hdis : ∀ z ∈ C, z ∈ A → z ∈ B → False := fun z h1 h2 h3 => hn ⟨z, h1, h2, h3⟩
  -- fill the cells of one part
  let F : Set ℂ → Set ℂ := fun A => (C ∩ A) ∪ ⋃ i, ⋃ (_ : frontier (O i) ⊆ A), O i
  have key : ∀ A B : Set ℂ, IsClosed A → IsClosed B → C ⊆ A ∪ B →
      (∀ z ∈ C, z ∈ A → z ∈ B → False) → IsClosed (F A) := by
    intro A B hA hB hAB hdis
    refine isClosed_of_closure_subset fun x hx => ?_
    by_cases hxC : x ∈ C
    · refine Or.inl ⟨hxC, ?_⟩
      have h1 : x ∈ closure (C ∩ A) := by
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 hx ε hε
        rcases hy with hy | hy
        · exact ⟨y, hy, hxy⟩
        · obtain ⟨i, hi, hyi⟩ : ∃ i, ∃ (_ : frontier (O i) ⊆ A), y ∈ O i := by
            simpa only [mem_iUnion] using hy
          have hxi : x ∉ O i := fun h => hxC (mem_iUnion.2 ⟨i, h⟩)
          have hs : (segment ℝ y x ∩ frontier (O i)).Nonempty := by
            by_contra he
            have h2 : segment ℝ y x ⊆ O i := by
              refine (convex_segment y x).isPreconnected.subset_of_closure_inter_subset (ho i)
                ⟨y, left_mem_segment ℝ y x, hyi⟩ ?_
              rintro z ⟨h3, h4⟩
              by_contra h5
              exact he ⟨z, h4, by rw [(ho i).frontier_eq]; exact ⟨h3, h5⟩⟩
            exact hxi (h2 (right_mem_segment ℝ y x))
          obtain ⟨z, hz, hzf⟩ := hs
          refine ⟨z, ⟨hfC i hzf, hi hzf⟩, ?_⟩
          have h3 : dist z x ≤ dist y x := by
            have := (convex_closedBall x (dist y x)).segment_subset
              (mem_closedBall.2 le_rfl) (mem_closedBall_self dist_nonneg) hz
            exact this
          rw [dist_comm]
          exact h3.trans_lt (by rwa [dist_comm])
      exact ((hCc.inter hA).closure_subset h1).2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 hxC)
      obtain ⟨y, hyi, hy⟩ := mem_closure_iff.1 hx (O i) (ho i) hi
      refine Or.inr (mem_iUnion₂.2 ⟨i, ?_, hi⟩)
      rcases hy with hy | hy
      · exact (hy.1 (mem_iUnion.2 ⟨i, hyi⟩)).elim
      · obtain ⟨j, hj, hyj⟩ : ∃ i, ∃ (_ : frontier (O i) ⊆ A), y ∈ O i := by
          simpa only [mem_iUnion] using hy
        by_cases hij : i = j
        · subst hij; exact hj
        · exact ((hd i j hij).le_bot ⟨hyi, hyj⟩).elim
  have hFA := key A B hA hB hAB hdis
  have hFB := key B A hB hA (by rwa [union_comm]) fun z h1 h2 h3 => hdis z h1 h3 h2
  have hcov : (univ : Set ℂ) ⊆ F A ∪ F B := by
    intro z _
    by_cases hz : z ∈ C
    · exact (hAB hz).imp (fun h => Or.inl ⟨hz, h⟩) fun h => Or.inl ⟨hz, h⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 hz)
      have h1 := isPreconnected_closed_iff.1 (hf i).isPreconnected A B hA hB ((hfC i).trans hAB)
      by_cases h2 : frontier (O i) ⊆ A
      · exact Or.inl (Or.inr (mem_iUnion₂.2 ⟨i, h2, hi⟩))
      · refine Or.inr (Or.inr (mem_iUnion₂.2 ⟨i, fun w hw => ?_, hi⟩))
        obtain ⟨v, hv, hvA⟩ := not_subset.1 h2
        have hvB := (hAB (hfC i hv)).resolve_left hvA
        by_contra hwB
        have hwA := (hAB (hfC i hw)).resolve_right hwB
        obtain ⟨t, ht, htA, htB⟩ := h1 ⟨w, hw, hwA⟩ ⟨v, hv, hvB⟩
        exact hdis t (hfC i ht) htA htB
  have hemp : F A ∩ F B = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun z ⟨h1, h2⟩ => ?_
    by_cases hz : z ∈ C
    · have g : ∀ A, z ∈ F A → z ∈ A := fun A h => by
        rcases h with h | h
        · exact h.2
        · obtain ⟨i, -, hi⟩ : ∃ i, ∃ (_ : frontier (O i) ⊆ A), z ∈ O i := by
            simpa only [mem_iUnion] using h
          exact (hz (mem_iUnion.2 ⟨i, hi⟩)).elim
      exact hdis z hz (g A h1) (g B h2)
    · have g : ∀ A, z ∈ F A → ∃ i, frontier (O i) ⊆ A ∧ z ∈ O i := fun A h => by
        rcases h with h | h
        · exact (hz h.1).elim
        · simpa only [mem_iUnion, exists_prop] using h
      obtain ⟨i, hi, hzi⟩ := g A h1
      obtain ⟨j, hj, hzj⟩ := g B h2
      have hij : i = j := by
        by_contra hij
        exact (hd i j hij).le_bot ⟨hzi, hzj⟩
      subst hij
      obtain ⟨w, hw⟩ := (hf i).nonempty
      exact hdis w (hfC i hw) (hi hw) (hj hw)
  obtain ⟨x, hx, hxA⟩ := hnA
  obtain ⟨y, hy, hyB⟩ := hnB
  obtain ⟨t, -, ht⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := ℂ)) (F A) (F B)
    hFA hFB hcov ⟨x, trivial, Or.inl ⟨hx, hxA⟩⟩ ⟨y, trivial, Or.inl ⟨hy, hyB⟩⟩
  rw [hemp] at ht
  exact ht

/-- The loop of a wall, read in the plane. -/
theorem plane_loop {X : S10.Wall} (hX : X.Valid) (hp : pole ∉ X.loop.trace) (u : Side) :
    frontier (pt ⁻¹' X.side u) = pt ⁻¹' X.loop.trace ∧ IsConnected (pt ⁻¹' X.loop.trace) := by
  have hi : IsOpenEmbedding (pt : ℂ → ST3.Sphere) := OnePoint.isOpenEmbedding_coe
  constructor
  · rw [← (sides hX u).frontierA, hi.isOpenMap.preimage_frontier_eq_frontier_preimage hi.continuous]
  · have hr : X.loop.trace ⊆ range (pt : ℂ → ST3.Sphere) := fun x hx => by
      cases x using OnePoint.rec with
      | infty => exact (hp hx).elim
      | coe z => exact ⟨z, rfl⟩
    have hc := P202.trace_connected hX
    refine ⟨?_, hi.isInducing.isPreconnected_image.1 ?_⟩
    · obtain ⟨x, hx⟩ := hc.nonempty
      obtain ⟨z, rfl⟩ := hr hx
      exact ⟨z, hx⟩
    · rw [image_preimage_eq_of_subset hr]
      exact hc.isPreconnected

/-- **The complement of the cells of the first layer is connected in the plane**, also when the
pole lies on the carpet. -/
theorem child_compl {p : Bool} {S : WallSystem} (hS : ValidSystem p S)
    (hp : ∀ W, Occurs S W → pole ∉ W.loop.trace) {W : S10.Wall} (hW : Occurs S W) (s : Side) :
    IsConnected (points (childWindow S W s))ᶜ := by
  let ι : Type := {q : (ℕ × Side) // ∃ X, ChildAt S W s q.1 X q.2}
  let X : ι → S10.Wall := fun q => Classical.choose q.2
  have hX : ∀ q : ι, ChildAt S W s q.1.1 (X q) q.1.2 := fun q => Classical.choose_spec q.2
  have hv : ∀ q : ι, (X q).Valid := fun q => (hS.1 _ ⟨_, (hX q).1⟩).1
  let O : ι → Set ℂ := fun q => pt ⁻¹' (X q).side q.1.2
  have e : points (childWindow S W s) = ⋃ q, O q := by
    rw [points_child hS]
    ext z
    simp only [mem_iUnion, mem_preimage]
    constructor
    · rintro ⟨n, Y, u, hY, hz⟩
      refine ⟨⟨(n, u), Y, hY⟩, ?_⟩
      have h1 := hX ⟨(n, u), Y, hY⟩
      have h2 : X ⟨(n, u), Y, hY⟩ = Y := Option.some.inj (h1.1.symm.trans hY.1)
      show pt z ∈ (X ⟨(n, u), Y, hY⟩).side u
      rw [h2]; exact hz
    · rintro ⟨q, hz⟩
      exact ⟨_, _, _, hX q, hz⟩
  rw [e]
  refine connected_compl (fun q => (sides (hv q) _).openA.preimage OnePoint.continuous_coe)
    (fun q r hqr => ?_) (fun q => ?_) ?_
  · refine disjoint_left.2 fun z h1 h2 => hqr ?_
    obtain ⟨-, e1, e2⟩ := child_unique hS hW (hX q) (hX r) h1 h2
    exact Subtype.ext (Prod.ext e2 e1)
  · obtain ⟨h1, h2⟩ := plane_loop (hv q) (hp _ ⟨_, (hX q).1⟩) q.1.2
    show IsConnected (frontier (pt ⁻¹' (X q).side q.1.2))
    rw [h1]; exact h2
  · obtain ⟨z, hz⟩ := (plane_loop (hS.1 W hW).1 (hp W hW) s).2.nonempty
    refine ⟨z, fun h => ?_⟩
    rw [← e, points_child hS] at h
    exact (sides (hS.1 W hW).1 s).disjA.le_bot ⟨region_sub h, hz⟩

end CriticalFK.P1348
