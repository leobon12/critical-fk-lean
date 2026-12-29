import CriticalFK.P29RadialDifferential

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

/-- The differential distortion inequality bounds Dirichlet energy by image area. -/
theorem radial_integral_energy_le_image (f : OpenPartialHomeomorph ℂ ℂ)
    {A H : ℝ} (hA : 0 < A) (hH : 0 ≤ H) (h : RadialControl f f.source A H)
    {E : Set ℂ} (hE : IsCompact E) (hs : E ⊆ f.source) :
    (∫ z in E, ‖fderiv ℝ f z‖ ^ 2) ≤ A * H * (volume (f '' E)).toReal := by
  have hi := integrableOn_sq_norm_fderiv_of_radialControl f hA hH h hE hs
  have hC : 0 ≤ A * H := mul_nonneg hA.le hH
  have himfin : volume (f '' E) ≠ ∞ :=
    (hE.image_of_continuousOn (f.continuousOn.mono hs)).measure_ne_top
  have hh : ENNReal.ofReal (∫ z in E, ‖fderiv ℝ f z‖ ^ 2) ≤
      ENNReal.ofReal (A * H) * volume (f '' E) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
    calc
      _ ≤ ∫⁻ z in E, ENNReal.ofReal (A * H) *
          ENNReal.ofReal |(S16.differentialMatrix (fderiv ℝ f z)).det| := by
        apply setLIntegral_mono' hE.measurableSet
        intro z hz
        rw [← ENNReal.ofReal_mul hC]
        exact ENNReal.ofReal_le_ofReal (radial_fderiv_distortion_bound f hA h (hs hz))
      _ = ENNReal.ofReal (A * H) *
          ∫⁻ z in E, ENNReal.ofReal |(S16.differentialMatrix (fderiv ℝ f z)).det| := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ _ := mul_le_mul' le_rfl (lintegral_jacobian_le_image f hE.measurableSet hs)
  have hh' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top himfin) hh
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using hh'

end CriticalFK.P29
