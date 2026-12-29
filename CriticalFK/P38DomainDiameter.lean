import CriticalFK.P38WindowBoundary
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UniformSpace.HeineCantor

/-! Diameter control for bounded plane domains, including domains with
irregular boundary. The compact plane chart converts small spherical
boundaries to small Euclidean cells uniformly inside a fixed bounded window. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P38
open ST3

theorem dist_le_diam_frontier {D : Set ℂ} (hD : Bornology.IsBounded D)
    {x y : ℂ} (hx : x ∈ closure D) (hy : y ∈ closure D) :
    dist x y ≤ Metric.diam (frontier D) := by
  have hb := hD.closure.subset (frontier_subset_closure : frontier D ⊆ closure D)
  have hfirst (a : ℂ) (ha : a ∈ frontier D) :
      ∀ z ∈ closure D, dist z a ≤ Metric.diam (frontier D) := by
    intro z hz
    simpa only [id_eq, dist_eq_norm] using Complex.norm_le_of_forall_mem_frontier_norm_le hD
      (differentiable_id.sub_const a).diffContOnCl
      (fun w hw => by simpa only [id_eq, dist_eq_norm] using Metric.dist_le_diam_of_mem hb hw ha) hz
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hD
    (differentiable_id.sub_const x).diffContOnCl
    (fun w hw => by simpa only [id_eq, dist_eq_norm, norm_sub_rev] using hfirst w hw x hx) hy
  simpa only [id_eq, dist_eq_norm, norm_sub_rev] using h

theorem diam_frontier_eq {D : Set ℂ} (hD : Bornology.IsBounded D) :
    Metric.diam (frontier D) = Metric.diam D := by
  apply le_antisymm
  · calc
      _ ≤ Metric.diam (closure D) := Metric.diam_mono frontier_subset_closure hD.closure
      _ = _ := Metric.diam_closure D
  · exact Metric.diam_le_of_forall_dist_le (Metric.diam_nonneg)
      (fun x hx y hy => dist_le_diam_frontier hD (subset_closure hx) (subset_closure hy))

theorem compact_chart_inverse_modulus {K : Set ℂ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K,
      dist (pt x) (pt y) < δ → dist x y < ε := by
  let e : K ≃ₜ pt '' K := OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage K
  haveI : CompactSpace (pt '' K) :=
    isCompact_iff_compactSpace.1 (hK.image OnePoint.continuous_coe)
  obtain ⟨δ, hδ, he⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous e.symm.continuous) ε hε
  refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
  have hh := he (a := e ⟨x, hx⟩) (b := e ⟨y, hy⟩) hxy
  simpa only [e.symm_apply_apply, Subtype.dist_eq] using hh

theorem small_spherical_frontier_small_plane {V : Window}
    (hV : Bornology.IsBounded (points V)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ W : Window, W ≤ V →
      Metric.diam (frontier (onSphere W)) ≤ δ → Metric.diam (points W) < ε := by
  obtain ⟨δ, hδ, hm⟩ := compact_chart_inverse_modulus hV.isCompact_closure
    (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, fun W hWV hd => ?_⟩
  have hW : Bornology.IsBounded (points W) := hV.subset hWV
  have hf : Metric.diam (frontier (points W)) ≤ ε / 2 := by
    apply Metric.diam_le_of_forall_dist_le (le_of_lt (half_pos hε))
    intro x hx y hy
    apply le_of_lt (hm x (closure_mono hWV (frontier_subset_closure hx))
      y (closure_mono hWV (frontier_subset_closure hy)) ?_)
    have hs := Metric.dist_le_diam_of_mem
      (isCompact_univ.isBounded.subset
        (subset_univ (frontier (onSphere W))))
      (show pt x ∈ frontier (onSphere W) by
        rw [frontier_onSphere_of_bounded hW]; exact mem_image_of_mem _ hx)
      (show pt y ∈ frontier (onSphere W) by
        rw [frontier_onSphere_of_bounded hW]; exact mem_image_of_mem _ hy)
    exact (hs.trans hd).trans_lt (half_lt_self hδ)
  rw [diam_frontier_eq hW] at hf
  exact hf.trans_lt (half_lt_self hε)

theorem small_plane_small_spherical {V : Window}
    (hV : Bornology.IsBounded (points V)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ W : Window, W ≤ V →
      Metric.diam (points W) ≤ δ → Metric.diam (onSphere W) < ε := by
  obtain ⟨δ, hδ, hm⟩ := Metric.uniformContinuousOn_iff.1
    (hV.isCompact_closure.uniformContinuousOn_of_continuous
      OnePoint.continuous_coe.continuousOn) (ε / 2) (half_pos hε)
  refine ⟨δ / 2, half_pos hδ, fun W hWV hd => ?_⟩
  have hh : Metric.diam (onSphere W) ≤ ε / 2 := by
    apply Metric.diam_le_of_forall_dist_le (le_of_lt (half_pos hε))
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact (hm x (subset_closure (hWV hx)) y (subset_closure (hWV hy))
      ((Metric.dist_le_diam_of_mem (hV.subset hWV) hx hy).trans hd
        |>.trans_lt (half_lt_self hδ))).le
  exact hh.trans_lt (half_lt_self hε)

theorem finite_large_cells_of_frontiers {ι : Type*} {V : Window}
    (hV : Bornology.IsBounded (points V)) (W : ι → Window)
    (hWV : ∀ i, W i ≤ V) (A : Set ι)
    (hf : ∀ ε > 0, {i | i ∈ A ∧ ε < Metric.diam (frontier (onSphere (W i)))}.Finite) :
    ∀ ε > 0, {i | i ∈ A ∧ ε ≤ Metric.diam (points (W i))}.Finite := by
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := small_spherical_frontier_small_plane hV hε
  apply (hf δ hδ).subset
  rintro i ⟨hi, he⟩
  exact ⟨hi, lt_of_not_ge fun hd => (hm (W i) (hWV i) hd).not_ge he⟩

#print axioms diam_frontier_eq
#print axioms compact_chart_inverse_modulus
#print axioms finite_large_cells_of_frontiers

end CriticalFK.P38
