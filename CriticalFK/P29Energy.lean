import CriticalFK.P29DifferentialEstimate

noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- The total Jacobian on a compact set is at most the area of its image.
The zero convention at nondifferentiability points allows this inequality
without first proving almost-everywhere differentiability. -/
theorem lintegral_jacobian_le_image (f : OpenPartialHomeomorph ℂ ℂ)
    {E : Set ℂ} (hE : MeasurableSet E) (hsource : E ⊆ f.source) :
    (∫⁻ x in E, ENNReal.ofReal |(S16.differentialMatrix (fderiv ℝ f x)).det|) ≤
      volume (f '' E) := by
  let D := {x : ℂ | DifferentiableAt ℝ f x}
  have hD : MeasurableSet D := measurableSet_of_differentiableAt ℝ f
  have hzero : (∫⁻ x in E \ D,
      ENNReal.ofReal |(S16.differentialMatrix (fderiv ℝ f x)).det|) = 0 := by
    apply lintegral_eq_zero_of_ae_eq_zero
    filter_upwards [ae_restrict_mem (hE.diff hD)] with x hx
    simp [fderiv_zero_of_not_differentiableAt hx.2, S16.differentialMatrix]
  have heq : (∫⁻ x in E ∩ D,
      ENNReal.ofReal |(S16.differentialMatrix (fderiv ℝ f x)).det|) =
      volume (f '' (E ∩ D)) := by
    simp_rw [differentialMatrix_det]
    exact lintegral_abs_det_fderiv_eq_addHaar_image volume (hE.inter hD)
      (fun x hx => hx.2.hasFDerivAt.hasFDerivWithinAt)
      (f.injOn.mono (inter_subset_left.trans hsource))
  calc
    _ = (∫⁻ x in E ∩ D,
        ENNReal.ofReal |(S16.differentialMatrix (fderiv ℝ f x)).det|) := by
      have hsplit := lintegral_inter_add_sdiff (μ := volume)
        (fun x => ENNReal.ofReal |(S16.differentialMatrix (fderiv ℝ f x)).det|) E hD
      rw [hzero, add_zero] at hsplit
      exact hsplit.symm
    _ = volume (f '' (E ∩ D)) := heq
    _ ≤ volume (f '' E) := measure_mono (image_mono inter_subset_left)

/-- The metric condition already bounds the local L² energy of the classical
derivative. Identifying it with a weak derivative still requires ACL. -/
theorem integrableOn_sq_norm_fderiv (f : OpenPartialHomeomorph ℂ ℂ) (K : ℝ≥0)
    (h : ∀ x ∈ f.source, S16.quarterEccentricity f x ≤ (K : ℝ≥0∞))
    {E : Set ℂ} (hE : IsCompact E) (hsource : E ⊆ f.source) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 2) E volume := by
  let C : ℝ := 4 * ((K : ℝ) + 1)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hmeas : Measurable (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
    (measurable_fderiv ℝ f).norm.pow_const 2
  apply (lintegral_ofReal_ne_top_iff_integrable
    hmeas.aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _)).mp
  apply ne_of_lt
  calc
    (∫⁻ x in E, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2)) ≤
        ∫⁻ x in E, ENNReal.ofReal C *
          ENNReal.ofReal |(S16.differentialMatrix (fderiv ℝ f x)).det| := by
      apply setLIntegral_mono' hE.measurableSet
      intro x hx
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (fderiv_distortion_bound f (hsource hx) (h x (hsource hx)))
    _ = ENNReal.ofReal C *
        ∫⁻ x in E, ENNReal.ofReal |(S16.differentialMatrix (fderiv ℝ f x)).det| := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal C * volume (f '' E) :=
      mul_le_mul' le_rfl (lintegral_jacobian_le_image f hE.measurableSet hsource)
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hE.image_of_continuousOn (f.continuousOn.mono hsource)).measure_lt_top

end CriticalFK.P29
