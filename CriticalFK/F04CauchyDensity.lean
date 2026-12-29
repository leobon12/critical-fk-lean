import CriticalFK.F04PathDefinitions

/-! # Exact density and the Lévy-density normalization in F04. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04

/-- The density in the paper's time units, without an implicit scale constant. -/
theorem cauchy_density (t : ℝ≥0) (u : ℝ) :
    cauchyPDFReal 0 (cauchyTimeScale t) u =
      (t : ℝ) / (2 * (u ^ 2 + (Real.pi / 2 * (t : ℝ)) ^ 2)) := by
  change Real.pi⁻¹ * (Real.pi / 2 * (t : ℝ)) *
    ((u - 0) ^ 2 + (Real.pi / 2 * (t : ℝ)) ^ 2)⁻¹ = _
  have hc : Real.pi⁻¹ * (Real.pi / 2 * (t : ℝ)) = (t : ℝ) / 2 := by
    field_simp
  rw [hc, sub_zero]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem cauchy_density_per_time {t : ℝ≥0} (ht : 0 < t) (u : ℝ) :
    cauchyPDFReal 0 (cauchyTimeScale t) u / (t : ℝ) =
      1 / (2 * (u ^ 2 + (Real.pi / 2 * (t : ℝ)) ^ 2)) := by
  rw [cauchy_density]
  have htn : (t : ℝ) ≠ 0 := ne_of_gt ht
  field_simp

/-- At every nonzero jump size the density per unit time converges to
`1 / (2 u²)`, checking the factor `π/2` in the Cauchy scale. -/
theorem cauchy_density_small_time {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun t : ℝ≥0 => cauchyPDFReal 0 (cauchyTimeScale t) u / (t : ℝ))
      (𝓝[>] 0) (𝓝 (1 / (2 * u ^ 2))) := by
  have hc : ContinuousAt (fun t : ℝ≥0 =>
      1 / (2 * (u ^ 2 + (Real.pi / 2 * (t : ℝ)) ^ 2))) 0 := by
    fun_prop (disch := simp [hu])
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0)))
  simp only [NNReal.coe_zero, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (cauchy_density_per_time ht u).symm

/-- A probability law at each fixed time, including the Dirac law at time zero. -/
theorem cauchy_pair_probability (t : ℝ≥0) :
    IsProbabilityMeasure ((cauchyMeasure 0 (cauchyTimeScale t)).prod
      (cauchyMeasure 0 (cauchyTimeScale t))) := inferInstance

end CriticalFK.F04
