import CriticalFK.P29PatchGeometry
import CriticalFK.P29ComplexIBP
import CriticalFK.P29TestIntegrals

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- The classical derivative is a weak derivative against tests supported in a
disk with a sixfold buffer inside the source. -/
theorem weak_derivative_on_disk (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ z ∈ f.source, S16.quarterEccentricity f z ≤ (K : ℝ≥0∞))
    {c : ℂ} {r : ℝ} (hr : 0 < r) (hsource : closedBall c (6 * r) ⊆ f.source)
    {φ : ℂ → ℝ} (hφ : ContDiff ℝ (1 : ℕ∞) φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ ball c r) (i : Fin 2) :
    (∫ z, fderiv ℝ φ z (coordinateVector i) • f z) =
      -(∫ z, φ z • fderiv ℝ f z (coordinateVector i)) := by
  let Q := closedBall c (5 * r)
  have hQsource : Q ⊆ f.source :=
    (closedBall_subset_closedBall (by linarith : 5 * r ≤ 6 * r)).trans hsource
  have hφsource : tsupport φ ⊆ f.source :=
    hs.trans (ball_subset_closedBall.trans
      ((closedBall_subset_closedBall (by linarith : r ≤ 6 * r)).trans hsource))
  let ψ : ℂ → ℝ := fun z => fderiv ℝ φ z (coordinateVector i)
  have hψs : Function.support ψ ⊆ ball c r :=
    subset_closure.trans ((tsupport_fderiv_apply_subset ℝ (coordinateVector i)).trans hs)
  have hφs : Function.support φ ⊆ ball c r := subset_closure.trans hs
  have hleft := integrable_partial_test_smul f hφ hc hφsource (coordinateVector i)
  have hright := integrable_test_smul_derivative f K h hφ.continuous hc hφsource
    (coordinateVector i)
  rw [integral_complex_coordinate i _ hleft, integral_complex_coordinate i _ hright,
    ← integral_neg]
  apply integral_congr_ae
  have hd := ae_differentiableAt_of_quarter_bound f K h
  rw [ae_restrict_iff' f.open_source.measurableSet] at hd
  filter_upwards [ae_absolutelyContinuous_coordinate f (isCompact_closedBall c (5 * r))
    hQsource h hr (closedBall_patch_buffer f hsource) i,
    ae_complex_coordinate i hd,
    ae_integrable_complex_coordinate i hleft,
    ae_integrable_complex_coordinate i hright] with y hyAC hyd hyL hyR
  by_cases hy : y ∈ Icc (transverse i c - 2 * r) (transverse i c + 2 * r)
  · let a := coordinate i c - 2 * r
    let b := coordinate i c + 2 * r
    have hab : a ≤ b := by dsimp [a, b]; linarith
    have hballs : ∀ x ∈ uIcc a b, closedBall (coordinateLine i y x) r ⊆ Q := by
      intro x hx
      rw [uIcc_of_le hab] at hx
      exact coordinateLine_ball_buffer i hy hx
    apply line_integration_by_parts_complex (hyAC a b hballs)
      (hφ.comp (coordinateLine_contDiff i y)).contDiffOn.absolutelyContinuousOnInterval
      (coordinate_slice_support hr hφs i y) (coordinate_slice_support hr hψs i y)
    · filter_upwards [hyd] with x hxd hxI
      have hxC : x ∈ uIcc a b := uIoc_subset_uIcc hxI
      have hxsource : coordinateLine i y x ∈ f.source :=
        hQsource (hballs x hxC (mem_closedBall_self hr.le))
      exact (hxd hxsource).hasFDerivAt.comp_hasDerivAt x (coordinateLine_hasDerivAt i y x)
    · intro x _
      exact (hφ.differentiable (by simp) (coordinateLine i y x)).hasFDerivAt.comp_hasDerivAt
        x (coordinateLine_hasDerivAt i y x)
    · exact hyL
    · exact hyR
  · have hzφ : ∀ x, φ (coordinateLine i y x) = 0 :=
      coordinate_slice_zero hr hφs i hy
    have hzψ : ∀ x, ψ (coordinateLine i y x) = 0 :=
      coordinate_slice_zero hr hψs i hy
    change (∫ x : ℝ, ψ (coordinateLine i y x) • f (coordinateLine i y x)) = _
    simp only [hzφ, hzψ, zero_smul, integral_zero, neg_zero]

end CriticalFK.P29
