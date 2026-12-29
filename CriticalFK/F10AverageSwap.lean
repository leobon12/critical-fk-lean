import CriticalFK.F10LoopAverage

/-! Fubini for bounded spectral kernels. -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.F10

theorem doubleDiskAverage_swap {K : ℝ → ℝ → ℝ} {M : ℝ}
    (hK : Measurable (Function.uncurry K))
    (hM : ∀ u ∈ Ioc (0 : ℝ) 1, ∀ v ∈ Ioc (0 : ℝ) 1, |K u v| ≤ M) :
    doubleDiskAverage (fun u v => K v u) = doubleDiskAverage K := by
  let ν : Measure ℝ := volume.restrict (Ioc 0 1)
  have hd : Integrable diskDensity ν := (diskDensity_continuous.intervalIntegrable 0 1).1
  have hmem : ∀ᵐ w ∂ν.prod ν, w.1 ∈ Ioc (0 : ℝ) 1 ∧ w.2 ∈ Ioc (0 : ℝ) 1 := by
    dsimp [ν]
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hI : Integrable (Function.uncurry (fun u v => diskDensity u * (diskDensity v * K u v)))
      (ν.prod ν) := by
    apply ((hd.mul_prod hd).mul_const M).mono'
    · exact ((diskDensity_continuous.measurable.comp measurable_fst).mul
        ((diskDensity_continuous.measurable.comp measurable_snd).mul hK)).aestronglyMeasurable
    · filter_upwards [hmem] with w hw
      have hu := diskDensity_nonneg ⟨hw.1.1.le, hw.1.2⟩
      have hv := diskDensity_nonneg ⟨hw.2.1.le, hw.2.2⟩
      simp only [Function.uncurry, Real.norm_eq_abs, abs_mul, abs_of_nonneg hu, abs_of_nonneg hv]
      nlinarith [mul_le_mul_of_nonneg_left (hM w.1 hw.1 w.2 hw.2) (mul_nonneg hu hv)]
  have h := integral_integral_swap hI
  simp_rw [integral_const_mul] at h
  simp_rw [show ∀ u v : ℝ, diskDensity u * (diskDensity v * K u v) =
    diskDensity v * (diskDensity u * K u v) by intros; ring,
    integral_const_mul] at h
  unfold doubleDiskAverage diskAverage
  simp only [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  change (∫ u, diskDensity u * ∫ v, diskDensity v * K v u ∂ν ∂ν) =
    (∫ u, diskDensity u * ∫ v, diskDensity v * K u v ∂ν ∂ν)
  exact h.symm

end CriticalFK.F10
