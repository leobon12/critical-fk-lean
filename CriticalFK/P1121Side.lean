import CriticalFK.P1121Real

/-! The canonical tree of an unbounded side of a wall is realized on the sphere,
with the pole in its cells, null carpets and both signs infinitely often. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint Bornology
open scoped Classical
namespace CriticalFK.P1121
open S10 P801 P1013

/-- **The exterior side of a wall.** -/
theorem exterior_side (hF : S43.U6_1a) (hB : BoundaryComparison) {W : S10.Wall} (hW : W.Valid)
    (hp : pole ∉ W.loop.trace) {s : Side} (hu : ¬ IsBounded (points (sideWindow W s))) :
    ∀ᵐ h ∂gffLaw (sideWindow W s) (fun _ => W.datum s), ∃ E : JordanHierarchy,
      E.tree.domain [] = W.side s ∧
      RealizesHierarchy (diskHierarchy (sideWindow W s) (W.datum s) h) E ∧ TreeRegular E := by
  have hps := pole_side hW hp hu
  have hSo := P209.side_open hW s
  have hUS := P209.points_sideWindow hW s
  obtain ⟨B, hAB, x, hx⟩ := P209.side_twoSides hW s
  obtain ⟨p, rfl⟩ : ∃ p : ℂ, pt p = x := by
    induction x using OnePoint.rec with
    | infty => exact (hAB.disj.le_bot ⟨hps, hx⟩).elim
    | coe p => exact ⟨p, rfl⟩
  have hpS : pt p ∉ closure (W.side s) := fun h =>
    (hAB.disj.closure_left hAB.openB).le_bot ⟨h, hx⟩
  obtain ⟨q, hq⟩ := ((countable_range rationalPoint).dense_compl ℂ).nonempty
  have hr : ∀ n, rationalPoint n ≠ q := fun n e => hq ⟨n, e⟩
  let D : Window := ⟨pt ⁻¹' ((M p q).symm ⁻¹' W.side s),
    (hSo.preimage (M p q).symm.continuous).preimage OnePoint.continuous_coe⟩
  have hsp : (M p q).symm pole = pt p := by rw [← M_p p q, Homeomorph.symm_apply_apply]
  have hDS : onSphere D = (M p q).symm ⁻¹' W.side s := by
    ext y
    induction y using OnePoint.rec with
    | infty =>
      refine iff_of_false (P201.pole_onSphere D) fun h => hpS (subset_closure ?_)
      rw [← hsp]; exact h
    | coe w => exact P201.mem_onSphere
  have h0 : q ∈ D := by
    show (M p q).symm (pt q) ∈ W.side s
    rw [Ms_q]; exact hps
  have hbd : IsBounded (points D) := by
    obtain ⟨n, hn⟩ := P209.exists_far
      ((isClosed_closure (s := W.side s)).isOpen_compl.preimage (M p q).symm.continuous)
      (show (M p q).symm pole ∈ (closure (W.side s))ᶜ by rw [hsp]; exact hpS)
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := n)).subset fun w hw => ?_
    rw [mem_ball_zero_iff]
    by_contra hc
    exact hn (not_lt.1 hc) (subset_closure hw)
  have hSc : IsPreconnected (W.side s)ᶜ := by
    rcases P202.side_dirichlet hW hp s with h | h
    · exact (hu h.2).elim
    have h1 := (P201.dirichlet_iff2.1 h).2.1.2
    have e : (W.side s)ᶜ = pt '' (points (sideWindow W s))ᶜ := by
      rw [hUS]
      ext y
      induction y using OnePoint.rec with
      | infty => exact iff_of_false (fun h => h hps) fun ⟨w, _, e⟩ => OnePoint.coe_ne_infty w e
      | coe w => exact ⟨fun h => ⟨w, h, rfl⟩, fun ⟨v, hv, e⟩ => OnePoint.coe_injective e ▸ hv⟩
    rw [e]
    exact h1.isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hD : S43.BoundedDisk D := by
    refine P201.dirichlet_iff1.2 ⟨⟨⟨q, h0⟩, ?_⟩, hbd, P38.connected_plane_compl_of_sphere hbd ?_⟩
    · have h1 : IsPreconnected (pt '' points D) := by
        show IsPreconnected (onSphere D)
        rw [hDS]
        exact (M p q).symm.isPreconnected_preimage.2 hAB.connA.isPreconnected
      exact (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image).1 h1
    · rw [hDS, ← preimage_compl]
      exact (M p q).symm.isPreconnected_preimage.2 hSc
  have hS : W.side s = M p q ⁻¹' onSphere D := by
    rw [hDS]; ext y; simp
  have hU : sideWindow W s = pull p q D := by
    refine TopologicalSpace.Opens.ext ?_
    ext z
    show z ∈ points (sideWindow W s) ↔ z ∈ points (pull p q D)
    rw [mem_pull, hUS, hS]; rfl
  exact ae_pull hF hB hr hD h0 (W.datum s) hU hS

end CriticalFK.P1121
