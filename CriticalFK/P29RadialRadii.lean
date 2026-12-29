import CriticalFK.P29RadialControl
import CriticalFK.P29DiskDiameter

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

theorem radial_displacement_le_inner (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} {x y : ℂ} {A H δ r : ℝ}
    (hx : x ∈ radialScaleSet f Q A H δ) (hr : 0 < r) (hrδ : r ≤ δ)
    (hs : sphere x r ⊆ f.source) (hy : y ∈ closedBall x (r / A)) :
    dist (f y) (f x) ≤ H * (S16.innerRadius f x r).toReal := by
  obtain ⟨z, hz, hmin⟩ := innerRadius_attained hr.le (f.continuousOn.mono hs)
  have hz' : ‖z - x‖ = r := by simpa only [mem_sphere, dist_eq_norm] using hz
  have hy' : ‖y - x‖ ≤ ‖z - x‖ / A := by
    rw [hz']
    simpa only [dist_eq_norm] using mem_closedBall.mp hy
  have hh := hx.2 (y - x) (z - x) (by rwa [hz']) (by rwa [hz']) hy'
  simpa only [add_sub_cancel, hmin, ENNReal.toReal_ofReal dist_nonneg] using hh

theorem radial_image_disk_diam_le (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} {x : ℂ} {A H δ r : ℝ} (hA : 0 < A) (hH : 0 ≤ H)
    (hx : x ∈ radialScaleSet f Q A H δ) (hr : 0 < r) (hrδ : A * r ≤ δ)
    (hs : closedBall x (A * r) ⊆ f.source) :
    diam (f '' closedBall x r) ≤ 2 * H * (S16.innerRadius f x (A * r)).toReal := by
  have hb : ∀ y ∈ closedBall x r, dist (f y) (f x) ≤
      H * (S16.innerRadius f x (A * r)).toReal := by
    intro y hy
    exact radial_displacement_le_inner f hx (mul_pos hA hr) hrδ
      (sphere_subset_closedBall.trans hs) (by simpa only [mul_div_cancel_left₀ _ hA.ne'] using hy)
  apply diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
  have ht := dist_triangle (f u) (f x) (f v)
  have h₁ := hb u hu
  have h₂ := hb v hv
  rw [dist_comm (f v) (f x)] at h₂
  linarith

theorem radial_image_disk_diam_sq_le_area (f : OpenPartialHomeomorph ℂ ℂ)
    {Q : Set ℂ} {x : ℂ} {A H δ r : ℝ} (hA : 0 < A) (hH : 0 ≤ H)
    (hx : x ∈ radialScaleSet f Q A H δ) (hr : 0 < r) (hrδ : A * r ≤ δ)
    (hs : closedBall x (A * r) ⊆ f.source) :
    Real.pi * diam (f '' closedBall x r) ^ 2 ≤
      4 * H ^ 2 * (volume (f '' closedBall x (A * r))).toReal := by
  have hd := radial_image_disk_diam_le f hA hH hx hr hrδ hs
  have hsq := pow_le_pow_left₀ diam_nonneg hd 2
  have ha := innerRadius_sq_le_image_area f (mul_pos hA hr) hs
  have hsq' := mul_le_mul_of_nonneg_left hsq Real.pi_pos.le
  have ha' := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 4 * H ^ 2)
  nlinarith

end CriticalFK.P29
