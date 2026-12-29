import CriticalFK.P29RadialControl
import CriticalFK.P29Energy

noncomputable section
open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

namespace CriticalFK.P29

theorem radial_differential_direction_bound (f : ℂ → ℂ) {U : Set ℂ} {A H : ℝ}
    (hA : 0 < A) (h : RadialControl f U A H) {x : ℂ} (hx : x ∈ U)
    {D : ℂ →L[ℝ] ℂ} (hd : HasFDerivAt f D x) {u v : ℂ}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) : ‖D u‖ ≤ A * H * ‖D v‖ := by
  obtain ⟨δ, hδ, hb⟩ := h x hx
  have ht₁ := (hd.hasLineDerivAt (A⁻¹ • u)).tendsto_slope_zero_right.norm
  have ht₂ := (hd.hasLineDerivAt v).tendsto_slope_zero_right.norm
  have hev : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ),
      ‖r⁻¹ • (f (x + r • (A⁻¹ • u)) - f x)‖ ≤
        H * ‖r⁻¹ • (f (x + r • v) - f x)‖ := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with r hr hrδ
    have hrpos : 0 < r := hr
    have hnv : ‖r • v‖ = r := by simp [norm_smul, abs_of_pos hrpos, hv]
    have hnu : ‖r • (A⁻¹ • u)‖ = r / A := by
      simp [norm_smul, abs_of_pos hrpos, abs_of_pos hA, hu, div_eq_mul_inv]
    have hh := hb (r • (A⁻¹ • u)) (r • v) (by rwa [hnv])
      (by rw [hnv]; exact hrδ.le) (by rw [hnu, hnv])
    simpa only [norm_smul, Real.norm_eq_abs, dist_eq_norm, mul_left_comm] using
      mul_le_mul_of_nonneg_left hh (abs_nonneg r⁻¹)
  have hl := le_of_tendsto_of_tendsto ht₁ (tendsto_const_nhds.mul ht₂) hev
  simp only [map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hA] at hl
  have hm := mul_le_mul_of_nonneg_left hl hA.le
  rw [← mul_assoc, mul_inv_cancel₀ hA.ne', one_mul] at hm
  simpa only [mul_assoc] using hm

theorem radial_fderiv_distortion_bound (f : ℂ → ℂ) {U : Set ℂ} {A H : ℝ}
    (hA : 0 < A) (h : RadialControl f U A H) {x : ℂ} (hx : x ∈ U) :
    ‖fderiv ℝ f x‖ ^ 2 ≤ (A * H) * |(S16.differentialMatrix (fderiv ℝ f x)).det| := by
  by_cases hd : DifferentiableAt ℝ f x
  · apply opNorm_sq_le_mul_abs_det
    intro u v hu hv
    exact radial_differential_direction_bound f hA h hx hd.hasFDerivAt hu hv
  · simp [fderiv_zero_of_not_differentiableAt hd, S16.differentialMatrix]

theorem integrableOn_sq_norm_fderiv_of_radialControl (f : OpenPartialHomeomorph ℂ ℂ)
    {A H : ℝ} (hA : 0 < A) (hH : 0 ≤ H) (h : RadialControl f f.source A H)
    {E : Set ℂ} (hE : IsCompact E) (hs : E ⊆ f.source) :
    IntegrableOn (fun x => ‖fderiv ℝ f x‖ ^ 2) E volume := by
  have hC : 0 ≤ A * H := mul_nonneg hA.le hH
  have hmeas : Measurable (fun x => ‖fderiv ℝ f x‖ ^ 2) :=
    (measurable_fderiv ℝ f).norm.pow_const 2
  apply (lintegral_ofReal_ne_top_iff_integrable
    hmeas.aestronglyMeasurable (Eventually.of_forall fun _ => sq_nonneg _)).mp
  apply ne_of_lt
  calc
    (∫⁻ x in E, ENNReal.ofReal (‖fderiv ℝ f x‖ ^ 2)) ≤
        ∫⁻ x in E, ENNReal.ofReal (A * H) *
          ENNReal.ofReal |(S16.differentialMatrix (fderiv ℝ f x)).det| := by
      apply setLIntegral_mono' hE.measurableSet
      intro x hx
      rw [← ENNReal.ofReal_mul hC]
      exact ENNReal.ofReal_le_ofReal (radial_fderiv_distortion_bound f hA h (hs hx))
    _ = ENNReal.ofReal (A * H) *
        ∫⁻ x in E, ENNReal.ofReal |(S16.differentialMatrix (fderiv ℝ f x)).det| := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal (A * H) * volume (f '' E) :=
      mul_le_mul' le_rfl (lintegral_jacobian_le_image f hE.measurableSet hs)
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hE.image_of_continuousOn (f.continuousOn.mono hs)).measure_lt_top

end CriticalFK.P29
