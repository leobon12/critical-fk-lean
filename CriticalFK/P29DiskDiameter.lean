import CriticalFK.P29UniformScales

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

theorem image_disk_diam_le (f : OpenPartialHomeomorph ℂ ℂ)
    {x : ℂ} {r : ℝ} {H : ℝ≥0} (hr : 0 < r)
    (hsource : closedBall x (4 * r) ⊆ f.source)
    (hmetric : S16.outerRadius f x r ≤
      (H : ℝ≥0∞) * S16.innerRadius f x (4 * r)) :
    diam (f '' closedBall x r) ≤
      2 * (H : ℝ) * (S16.innerRadius f x (4 * r)).toReal := by
  have hh : ∀ u ∈ closedBall x r, dist (f u) (f x) ≤
      (H : ℝ) * (S16.innerRadius f x (4 * r)).toReal := by
    intro u hu
    apply quarter_closedBall_displacement_le f (by positivity) hsource
    · simpa using hu
    · simpa using hmetric
  apply diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have ht := dist_triangle (f u) (f x) (f v)
  have h₁ := hh u hu
  have h₂ := hh v hv
  rw [dist_comm (f v) (f x)] at h₂
  linarith

/-- Squared image diameter is paid for by the area of the fourfold disk. -/
theorem image_disk_diam_sq_le_area (f : OpenPartialHomeomorph ℂ ℂ)
    {x : ℂ} {r : ℝ} {H : ℝ≥0} (hr : 0 < r)
    (hsource : closedBall x (4 * r) ⊆ f.source)
    (hmetric : S16.outerRadius f x r ≤
      (H : ℝ≥0∞) * S16.innerRadius f x (4 * r)) :
    Real.pi * diam (f '' closedBall x r) ^ 2 ≤
      4 * (H : ℝ) ^ 2 * (volume (f '' closedBall x (4 * r))).toReal := by
  have hd := image_disk_diam_le f hr hsource hmetric
  have hs : diam (f '' closedBall x r) ^ 2 ≤
      (2 * (H : ℝ) * (S16.innerRadius f x (4 * r)).toReal) ^ 2 :=
    pow_le_pow_left₀ diam_nonneg hd 2
  have ha := innerRadius_sq_le_image_area f (by positivity) hsource
  have hs' := mul_le_mul_of_nonneg_left hs Real.pi_pos.le
  have ha' := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * (H : ℝ) ^ 2)
  nlinarith

end CriticalFK.P29
