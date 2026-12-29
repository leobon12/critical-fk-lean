import CriticalFK.P31CosineIntegral

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma levyDensity_critical (c x : ℝ) : levyDensity c 1 false x = c / x ^ 2 := by
  simp only [levyDensity, positiveWeight_false, ite_self, mul_one]
  norm_num
  rw [div_eq_mul_inv]

lemma critical_cos_integrable {c : ℝ} (hc : 0 ≤ c) (ξ : ℝ) :
    Integrable (fun x => 1 - Real.cos (ξ * x)) (levyMeasure c 1 false) := by
  rw [levyMeasure, integrable_withDensity_iff_integrable_smul'
    (show Measurable (fun x => ENNReal.ofReal (levyDensity c 1 false x)) from
      ENNReal.measurable_ofReal.comp (measurable_levyDensity c 1 false))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun x => (ENNReal.ofReal (levyDensity c 1 false x)).toReal •
      (1 - Real.cos (ξ * x))) = fun x => c * ((1 - Real.cos (ξ * x)) / x ^ 2) := by
    funext x
    rw [levyDensity_critical, ENNReal.toReal_ofReal (div_nonneg hc (sq_nonneg x)), smul_eq_mul]
    ring
  rw [he]
  exact (cosine_integrable ξ).const_mul c

lemma critical_cos_integral {c : ℝ} (hc : 0 ≤ c) (ξ : ℝ) :
    (∫ x, 1 - Real.cos (ξ * x) ∂levyMeasure c 1 false) = Real.pi * c * |ξ| := by
  rw [levyMeasure, integral_withDensity_eq_integral_toReal_smul
    (show Measurable (fun x => ENNReal.ofReal (levyDensity c 1 false x)) from
      ENNReal.measurable_ofReal.comp (measurable_levyDensity c 1 false))
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he : (fun x => (ENNReal.ofReal (levyDensity c 1 false x)).toReal •
      (1 - Real.cos (ξ * x))) = fun x => c * ((1 - Real.cos (ξ * x)) / x ^ 2) := by
    funext x
    rw [levyDensity_critical, ENNReal.toReal_ofReal (div_nonneg hc (sq_nonneg x)), smul_eq_mul]
    ring
  rw [he, integral_const_mul, cosine_integral]
  ring

end CriticalFK.P31
