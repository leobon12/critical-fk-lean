import CriticalFK.P29Differential
import CriticalFK.P29LinearAlgebra

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P29

theorem differential_distortion_bound (f : OpenPartialHomeomorph ℂ ℂ) {x : ℂ}
    (hx : x ∈ f.source) {K : ℝ≥0}
    (h : S16.quarterEccentricity f x ≤ (K : ℝ≥0∞))
    {A : ℂ →L[ℝ] ℂ} (hd : HasFDerivAt f A x) :
    ‖A‖ ^ 2 ≤ (4 * ((K : ℝ) + 1)) * |(S16.differentialMatrix A).det| := by
  apply opNorm_sq_le_mul_abs_det
  intro u v hu hv
  simpa only [NNReal.coe_add, NNReal.coe_one] using
    differential_direction_bound f hx h (show K < K + 1 by simp) hd hu hv

/-- This pointwise inequality uses the usual zero convention for `fderiv`
at nondifferentiability points. It does not assert differentiability there. -/
theorem fderiv_distortion_bound (f : OpenPartialHomeomorph ℂ ℂ) {x : ℂ}
    (hx : x ∈ f.source) {K : ℝ≥0}
    (h : S16.quarterEccentricity f x ≤ (K : ℝ≥0∞)) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ (4 * ((K : ℝ) + 1)) *
      |(S16.differentialMatrix (fderiv ℝ f x)).det| := by
  by_cases hd : DifferentiableAt ℝ f x
  · exact differential_distortion_bound f hx h hd.hasFDerivAt
  · simp [fderiv_zero_of_not_differentiableAt hd, S16.differentialMatrix]

/-- Assembly of the differential conclusions after differentiability and
inverse property (N). Those two analytic inputs are not part of the final
metric-criterion statement. -/
theorem differential_conclusions (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ x ∈ f.source, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞))
    (hd : ∀ᵐ x ∂volume.restrict f.source, DifferentiableAt ℝ f x)
    (hN : LusinNOn f.symm f.target) :
    ∀ᵐ x ∂volume.restrict f.source,
      DifferentiableAt ℝ f x ∧
      0 < |(S16.differentialMatrix (fderiv ℝ f x)).det| ∧
      ‖fderiv ℝ f x‖ ^ 2 ≤ (4 * ((K : ℝ) + 1)) *
        |(S16.differentialMatrix (fderiv ℝ f x)).det| := by
  filter_upwards [hd, ae_jacobian_ne_zero_of_inverse_lusinN f hd hN,
    ae_restrict_mem f.open_source.measurableSet] with x hdx hJ hx
  exact ⟨hdx, abs_pos.mpr hJ, differential_distortion_bound f hx (h x hx) hdx.hasFDerivAt⟩

end CriticalFK.P29
