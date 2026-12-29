import LQGMetric.Papers.MQ.RNMoment

noncomputable section
open MeasureTheory
open scoped ENNReal

namespace CriticalFK.P07.Gaussian

/-- Conditional Jensen for an explicit density and any measurable observation. -/
theorem map_density_secondMoment
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (μ ν : Measure Ω) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (D : Ω → ℝ≥0∞) (hD : Measurable D) (hν : ν = μ.withDensity D)
    (B : ℝ≥0∞) (hB : (∫⁻ x, D x ^ 2 ∂μ) ≤ B)
    (f : Ω → E) (hf : Measurable f) :
    ∃ q : E → ℝ≥0∞, Measurable q ∧
      ν.map f = (μ.map f).withDensity q ∧ (∫⁻ x, q x ^ 2 ∂μ.map f) ≤ B := by
  have hac : ν ≪ μ := by rw [hν]; exact withDensity_absolutelyContinuous _ _
  refine ⟨(ν.map f).rnDeriv (μ.map f), Measure.measurable_rnDeriv _ _,
    (Measure.withDensity_rnDeriv_eq _ _ (hac.map hf)).symm, ?_⟩
  have hmap := LQGMetric.MQ.lintegral_rnDeriv_map_rpow_le hac hf
    (by norm_num : (1 : ℝ) ≤ 2)
  simp only [ENNReal.rpow_two] at hmap
  apply hmap.trans
  have hRN : ν.rnDeriv μ =ᵐ[μ] D := by
    rw [hν]
    exact Measure.rnDeriv_withDensity μ hD
  exact (le_of_eq (lintegral_congr_ae (hRN.mono fun _ h => congrArg (· ^ 2) h))).trans hB

end CriticalFK.P07.Gaussian
