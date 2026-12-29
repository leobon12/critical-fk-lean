import CriticalFK.P29RadialRadii
import CriticalFK.P29Differentiability

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

theorem radial_pointwise_lipschitz (f : OpenPartialHomeomorph ℂ ℂ)
    {A H : ℝ} (hA : 1 ≤ A) (hH : 0 ≤ H) (h : RadialControl f f.source A H)
    {Q : Set ℂ} (hs : Q ⊆ f.source) {x : ℂ} (hx : x ∈ interior Q)
    {M : ℝ≥0} (harea : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), closedBall x r ⊆ Q →
      volume (f '' closedBall x r) ≤ (M : ℝ≥0∞) * volume (closedBall x r)) :
    ∃ C : ℝ≥0, ∃ δ > (0 : ℝ), ∀ y : ℂ, dist y x < δ →
      dist (f y) (f x) ≤ (C : ℝ) * dist y x := by
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  obtain ⟨d, hd, hbound⟩ := h x (hs (interior_subset hx))
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ y ∈ closedBall x (r / A),
      dist (f y) (f x) ≤ H * (Real.sqrt (M : ℝ) * r) := by
    filter_upwards [harea, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hd hη))] with r ha hr hrsmall
    have hQ : closedBall x r ⊆ Q := fun y hy =>
      interior_subset (hball ((mem_closedBall.mp hy).trans_lt (hrsmall.trans_le (min_le_right _ _))))
    intro y hy
    have hh := radial_displacement_le_inner f
      (show x ∈ radialScaleSet f Q A H d from ⟨interior_subset hx, hbound⟩) hr
      (hrsmall.le.trans (min_le_left _ _)) (sphere_subset_closedBall.trans (hQ.trans hs)) hy
    exact hh.trans (mul_le_mul_of_nonneg_left
      (innerRadius_le_sqrt_mul_radius f hr (hQ.trans hs) (ha hQ)) hH)
  obtain ⟨δ, hδ, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  refine ⟨⟨A * H * Real.sqrt (M : ℝ), by positivity⟩, δ / A, div_pos hδ hA0, ?_⟩
  intro y hy
  by_cases heq : y = x
  · simp [heq]
  have hdxy : 0 < dist y x := dist_pos.mpr heq
  have hrδ : A * dist y x < δ := by nlinarith [(lt_div_iff₀ hA0).mp hy]
  have hh := hsmall ⟨mul_pos hA0 hdxy, hrδ⟩ y
    (by simp only [mem_closedBall, mul_div_cancel_left₀ _ hA0.ne', le_refl])
  change dist (f y) (f x) ≤ (A * H * Real.sqrt (M : ℝ)) * dist y x
  nlinarith

theorem ae_differentiableAt_of_radialControl (f : OpenPartialHomeomorph ℂ ℂ)
    {A H : ℝ} (hA : 1 ≤ A) (hH : 0 ≤ H) (h : RadialControl f f.source A H) :
    ∀ᵐ x ∂volume.restrict f.source, DifferentiableAt ℝ f x := by
  rw [ae_restrict_iff' f.open_source.measurableSet]
  apply ae_on_open_of_ae_on_compact f.open_source
  intro Q hQ hs
  apply ae_differentiableAt_of_ae_pointwise_lipschitz hQ (f.continuousOn.mono hs)
  filter_upwards [ae_eventually_image_volume_bound f hQ hs] with x hx hxQ
  obtain ⟨M, hM⟩ := hx
  exact radial_pointwise_lipschitz f hA hH h hs hxQ hM

end CriticalFK.P29
