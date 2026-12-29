import CriticalFK.F04CauchySemigroup
import CriticalFK.F04CauchyKernelUniform

/-! # Bounded tests with quadratic symmetric increments.

The common envelope gives both a bounded generator and a uniform bound for
the error in the difference quotient. No stochastic generator is assumed.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.Semigroup

def generator (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ u, secondDifference f x u / (4 * u ^ 2)

def envelope (C K u : ℝ) : ℝ := (K + 4 * C) / 4 * (1 + u ^ 2)⁻¹

lemma integrable_envelope (C K : ℝ) : Integrable (envelope C K) :=
  integrable_inv_one_add_sq.const_mul _

lemma quotient_envelope {f : ℝ → ℝ} {C K : ℝ} (hC : ∀ x, |f x| ≤ C)
    (hK : 0 ≤ K) (hq : ∀ x u, |secondDifference f x u| ≤ K * u ^ 2) (x u : ℝ) :
    |secondDifference f x u / (4 * u ^ 2)| ≤ envelope C K u := by
  have hC0 : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0)
  by_cases hu : u = 0
  · subst u
    simp only [pow_two, mul_zero, div_zero, abs_zero, envelope, zero_mul, add_zero, inv_one,
      mul_one]
    positivity
  have hu2 : 0 < u ^ 2 := sq_pos_of_ne_zero hu
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * u ^ 2)]
  unfold envelope
  rw [← div_eq_mul_inv]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have h1 := hq x u
  have h2 := mul_le_mul_of_nonneg_right (secondDifference_bound hC x u) (sq_nonneg u)
  nlinarith

lemma measurable_quotient {f : ℝ → ℝ} (hm : Measurable f) (x : ℝ) :
    Measurable (fun u => secondDifference f x u / (4 * u ^ 2)) := by
  unfold secondDifference
  fun_prop

lemma integrable_quotient {f : ℝ → ℝ} (hm : Measurable f) {C K : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ x u, |secondDifference f x u| ≤ K * u ^ 2) (x : ℝ) :
    Integrable (fun u => secondDifference f x u / (4 * u ^ 2)) :=
  (integrable_envelope C K).mono' (measurable_quotient hm x).aestronglyMeasurable
    (ae_of_all _ fun u => quotient_envelope hC hK hq x u)

lemma difference_quotient_weight {t : ℝ≥0} (ht : 0 < t) {f : ℝ → ℝ}
    (hm : Measurable f) {C : ℝ} (hC : ∀ u, |f u| ≤ C) (x : ℝ) :
    (cauchy t f x - f x) / (t : ℝ) =
      ∫ u, KernelLimit.weight t u * (secondDifference f x u / (4 * u ^ 2)) := by
  rw [difference_quotient ht hm hC]
  apply integral_congr_ae
  filter_upwards [KernelLimit.ae_ne_zero] with u hu
  unfold KernelLimit.weight
  field_simp

theorem uniform_generator_error {f : ℝ → ℝ} (hm : Measurable f) {C K : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ x u, |secondDifference f x u| ≤ K * u ^ 2)
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    |(cauchy t f x - f x) / (t : ℝ) - generator f x| ≤
      KernelLimit.errorBound (envelope C K) t := by
  rw [difference_quotient_weight ht hm hC]
  exact KernelLimit.integral_error_le (measurable_quotient hm x).aestronglyMeasurable
    (integrable_envelope C K) (ae_of_all _ fun u => quotient_envelope hC hK hq x u) t

theorem difference_quotient_bound {f : ℝ → ℝ} (hm : Measurable f) {C K : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ x u, |secondDifference f x u| ≤ K * u ^ 2)
    {t : ℝ≥0} (ht : 0 < t) (x : ℝ) :
    |(cauchy t f x - f x) / (t : ℝ)| ≤ ∫ u, envelope C K u := by
  rw [difference_quotient_weight ht hm hC]
  exact KernelLimit.integral_weight_bound (measurable_quotient hm x).aestronglyMeasurable
    (integrable_envelope C K) (ae_of_all _ fun u => quotient_envelope hC hK hq x u) t

theorem continuous_generator {f : ℝ → ℝ} (hf : Continuous f) {C K : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hK : 0 ≤ K)
    (hq : ∀ x u, |secondDifference f x u| ≤ K * u ^ 2) : Continuous (generator f) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply tendsto_integral_filter_of_dominated_convergence (envelope C K)
  · exact Eventually.of_forall fun y => (measurable_quotient hf.measurable y).aestronglyMeasurable
  · exact Eventually.of_forall fun y => ae_of_all _ fun u => quotient_envelope hC hK hq y u
  · exact integrable_envelope C K
  · exact ae_of_all _ fun u => by
      apply ContinuousAt.tendsto
      unfold secondDifference
      fun_prop

#print axioms uniform_generator_error
#print axioms continuous_generator

end CriticalFK.F04.Semigroup
