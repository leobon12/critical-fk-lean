import CriticalFK.P29RadialCompactNull
import CriticalFK.P29LusinN
import CriticalFK.P29InverseControl

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- The covering proof of property (N) works for every fixed radius ratio. -/
theorem lusinN_of_radialControl (f : OpenPartialHomeomorph ℂ ℂ) {A : ℝ}
    (hA : 1 ≤ A) (H : ℝ≥0) (h : RadialControl f f.source A H) :
    LusinNOn f f.source := by
  apply lusinNOn_of_compact_null f
  intro E hE hs hn
  exact compact_image_null_of_radialControl f hA H h hE hs hn

/-- The inverse also preserves null sets; its radial control is obtained
by the elementary image-ball argument. -/
theorem inverse_lusinN_of_quarter_bound (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞)) :
    LusinNOn f.symm f.target := by
  exact lusinN_of_radialControl f.symm (by nlinarith [K.coe_nonneg]) 4
    (inverse_radialControl_of_quarter_bound f K h)

/-- The classical differential is nondegenerate almost everywhere, with
exactly the distortion constant in the criterion. -/
theorem differential_of_quarter_bound (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞)) :
    ∀ᵐ x ∂volume.restrict f.source,
      DifferentiableAt ℝ f x ∧
      0 < |(S16.differentialMatrix (fderiv ℝ f x)).det| ∧
      ‖fderiv ℝ f x‖ ^ 2 ≤ (4 * ((K : ℝ) + 1)) *
        |(S16.differentialMatrix (fderiv ℝ f x)).det| :=
  differential_conclusions f K h (ae_differentiableAt_of_quarter_bound f K h)
    (inverse_lusinN_of_quarter_bound f K h)

end CriticalFK.P29
