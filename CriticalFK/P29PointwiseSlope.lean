import CriticalFK.P29Differential
import CriticalFK.P29ImageMeasure

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- The disk inclusion converts image-area control into a bound for the
minimum image radius. -/
theorem innerRadius_le_sqrt_mul_radius (f : OpenPartialHomeomorph ℂ ℂ)
    {x : ℂ} {r : ℝ} {M : ℝ≥0} (hr : 0 < r)
    (hsource : closedBall x r ⊆ f.source)
    (harea : volume (f '' closedBall x r) ≤
      (M : ℝ≥0∞) * volume (closedBall x r)) :
    (S16.innerRadius f x r).toReal ≤ Real.sqrt (M : ℝ) * r := by
  have hlo : volume (ball (f x) (S16.innerRadius f x r).toReal) ≤
      volume (f '' closedBall x r) :=
    measure_mono ((ball_innerRadius_subset_image_ball f hr hsource).trans
      (image_mono ball_subset_closedBall))
  have h := hlo.trans harea
  rw [Complex.volume_ball, Complex.volume_closedBall] at h
  have hreal := ENNReal.toReal_mono (by finiteness) h
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ENNReal.toReal_ofReal hr.le,
    NNReal.coe_real_pi] at hreal
  have hs : (S16.innerRadius f x r).toReal ^ 2 ≤ (M : ℝ) * r ^ 2 := by
    nlinarith [Real.pi_pos]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hr.le)
  rw [mul_pow, Real.sq_sqrt M.coe_nonneg]
  exact hs

theorem quarter_distance_le_sqrt_area_bound (f : OpenPartialHomeomorph ℂ ℂ)
    {x y : ℂ} {r : ℝ} {H M : ℝ≥0} (hr : 0 < r)
    (hsource : closedBall x r ⊆ f.source)
    (hy : y ∈ sphere x (r / 4))
    (hmetric : S16.outerRadius f x (r / 4) ≤
      (H : ℝ≥0∞) * S16.innerRadius f x r)
    (harea : volume (f '' closedBall x r) ≤
      (M : ℝ≥0∞) * volume (closedBall x r)) :
    dist (f y) (f x) ≤ (H : ℝ) * (Real.sqrt (M : ℝ) * r) := by
  obtain ⟨z, hz, hmin⟩ := innerRadius_attained hr.le
    (f.continuousOn.mono (sphere_subset_closedBall.trans hsource))
  have hrad : dist (f z) (f x) = (S16.innerRadius f x r).toReal := by
    rw [hmin, ENNReal.toReal_ofReal dist_nonneg]
  have hp := sphere_pair_dist_le hy hz hmetric
  rw [hrad] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    (innerRadius_le_sqrt_mul_radius f hr hsource harea) H.coe_nonneg)

/-- A finite image-area density and the metric bound imply a finite upper
pointwise Lipschitz constant. The radius and constant may depend on the center. -/
theorem pointwise_lipschitz_of_image_density (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} (hsource : Q ⊆ f.source) {x : ℂ} (hx : x ∈ interior Q)
    {K M : ℝ≥0} (h : S16.quarterEccentricity f x ≤ (K : ℝ≥0∞))
    (harea : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), closedBall x r ⊆ Q →
      volume (f '' closedBall x r) ≤ (M : ℝ≥0∞) * volume (closedBall x r)) :
    ∃ C : ℝ≥0, ∃ δ > (0 : ℝ), ∀ y : ℂ, dist y x < δ →
      dist (f y) (f x) ≤ (C : ℝ) * dist y x := by
  have hxs : x ∈ f.source := hsource (interior_subset hx)
  have hmetric := eventual_quarter_bound f hxs h (show K < K + 1 by simp)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < η :=
    nhdsWithin_le_nhds (Iio_mem_nhds hη)
  have hevent : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), ∀ y ∈ sphere x (r / 4),
      dist (f y) (f x) ≤ ((K : ℝ) + 1) * (Real.sqrt (M : ℝ) * r) := by
    filter_upwards [hmetric, harea, hsmall, self_mem_nhdsWithin] with r hm ha hrη hr
    change 0 < r at hr
    have hsub : closedBall x r ⊆ Q := fun y hy => interior_subset
      (hball ((mem_closedBall.mp hy).trans_lt hrη))
    intro y hy
    exact quarter_distance_le_sqrt_area_bound f hr (hsub.trans hsource) hy hm (ha hsub)
  obtain ⟨δ, hδ, hδbound⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hevent
  change 0 < δ at hδ
  refine ⟨⟨4 * ((K : ℝ) + 1) * Real.sqrt (M : ℝ), by positivity⟩,
    δ / 4, by positivity, ?_⟩
  intro y hy
  by_cases hyx : y = x
  · simp [hyx]
  have hdist : 0 < dist y x := dist_pos.mpr hyx
  have hrδ : 4 * dist y x < δ := by linarith
  have hp := hδbound ⟨by positivity, hrδ⟩ y
    (by simp only [mem_sphere]; ring)
  change dist (f y) (f x) ≤ (4 * ((K : ℝ) + 1) * Real.sqrt (M : ℝ)) * dist y x
  nlinarith

/-- The image-measure differentiation theorem supplies the preceding
pointwise condition at almost every point of every compact patch. -/
theorem ae_pointwise_lipschitz_on_compact (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ x ∈ f.source, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞))
    {Q : Set ℂ} (hQ : IsCompact Q) (hsource : Q ⊆ f.source) :
    ∀ᵐ x ∂(volume : Measure ℂ), x ∈ interior Q →
      ∃ C : ℝ≥0, ∃ δ > (0 : ℝ), ∀ y : ℂ, dist y x < δ →
        dist (f y) (f x) ≤ (C : ℝ) * dist y x := by
  filter_upwards [ae_eventually_image_volume_bound f hQ hsource] with x hx hxi
  obtain ⟨M, hM⟩ := hx
  exact pointwise_lipschitz_of_image_density f hsource hxi
    (h x (hsource (interior_subset hxi))) hM

end CriticalFK.P29
