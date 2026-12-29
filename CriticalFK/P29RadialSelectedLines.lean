import CriticalFK.P29RadialEnergySlices
import CriticalFK.P29SelectSlice

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- A strip of width `r` contains a side whose every increment is bounded
by twice the square root of the total two-dimensional energy. -/
theorem radial_exists_controlled_side (f : OpenPartialHomeomorph ℂ ℂ) {A : ℝ}
    (hA : 1 ≤ A) (H : ℝ≥0) (h : RadialControl f f.source A H)
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hs : closedBall c (6 * r) ⊆ f.source)
    {F : ℂ → ℝ} (hF : Integrable F) (hF0 : ∀ z, 0 ≤ F z)
    (hFd : ∀ z ∈ closedBall c (4 * r), ‖fderiv ℝ f z‖ ^ 2 ≤ F z)
    (i : Fin 2) {a b : ℝ} (hwidth : b - a = r)
    (hsub : Icc a b ⊆ Icc (transverse i c - 2 * r) (transverse i c + 2 * r)) :
    ∃ y ∈ Icc a b,
      ∀ u ∈ Icc (coordinate i c - 2 * r) (coordinate i c + 2 * r),
      ∀ v ∈ Icc (coordinate i c - 2 * r) (coordinate i c + 2 * r),
      dist (f (coordinateLine i y u)) (f (coordinateLine i y v)) ≤
        2 * Real.sqrt (∫ z, F z) := by
  obtain ⟨y, hy, hygood, hyenergy⟩ := exists_slice_energy_le hF hF0 i
    (show a < b by linarith) (radial_ae_line_energy_on_patch f hA H h hr hs hF hF0 hFd i)
  refine ⟨y, hy, fun u hu v hv => ?_⟩
  have hinc := hygood (hsub hy) u hu v hv
  rw [hwidth] at hyenergy
  have hE : 0 ≤ ∫ z, F z := integral_nonneg hF0
  have hsqrt := Real.sq_sqrt hE
  have hsq : dist (f (coordinateLine i y u)) (f (coordinateLine i y v)) ^ 2 ≤
      (2 * Real.sqrt (∫ z, F z)) ^ 2 := by nlinarith
  exact (sq_le_sq₀ dist_nonneg (by positivity)).mp hsq

end CriticalFK.P29
