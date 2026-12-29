import CriticalFK.F04CauchyKernelLimit

/-! # A common integrable envelope gives a uniform Cauchy-generator limit. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.KernelLimit

def errorBound (D : ℝ → ℝ) (t : ℝ≥0) : ℝ :=
  ∫ u, (1 - weight t u) * D u

lemma integrable_error {D : ℝ → ℝ} (hD : Integrable D) (t : ℝ≥0) :
    Integrable (fun u => (1 - weight t u) * D u) := by
  convert hD.sub (integrable_weight_mul hD t) using 1
  funext u
  change (1 - weight t u) * D u = D u - weight t u * D u
  ring

lemma errorBound_nonneg {D : ℝ → ℝ} (hD : ∀ᵐ u, 0 ≤ D u) (t : ℝ≥0) :
    0 ≤ errorBound D t := by
  apply integral_nonneg_of_ae
  filter_upwards [hD] with u hu
  exact mul_nonneg (sub_nonneg.mpr (weight_le_one t u)) hu

lemma errorBound_limit {D : ℝ → ℝ} (hD : Integrable D) :
    Tendsto (errorBound D) (𝓝[>] (0 : ℝ≥0)) (𝓝 0) := by
  have h := (tendsto_const_nhds (x := ∫ u, D u)).sub (weighted_integral_limit hD)
  rw [sub_self] at h
  convert h using 1
  funext t
  simp only [errorBound, sub_mul, one_mul]
  exact integral_sub hD (integrable_weight_mul hD t)

theorem integral_error_le {g D : ℝ → ℝ} (hg : AEStronglyMeasurable g)
    (hD : Integrable D) (hb : ∀ᵐ u, |g u| ≤ D u) (t : ℝ≥0) :
    |(∫ u, weight t u * g u) - ∫ u, g u| ≤ errorBound D t := by
  have hi : Integrable g := hD.mono' hg hb
  rw [← integral_sub (integrable_weight_mul hi t) hi]
  apply (abs_integral_le_integral_abs).trans
  apply integral_mono_ae ((integrable_weight_mul hi t).sub hi).abs (integrable_error hD t)
  filter_upwards [hb] with u hu
  change |weight t u * g u - g u| ≤ (1 - weight t u) * D u
  have he : weight t u * g u - g u = -(1 - weight t u) * g u := by ring
  rw [he, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr (weight_le_one t u))]
  exact mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (weight_le_one t u))

theorem integral_weight_bound {g D : ℝ → ℝ} (hg : AEStronglyMeasurable g)
    (hD : Integrable D) (hb : ∀ᵐ u, |g u| ≤ D u) (t : ℝ≥0) :
    |∫ u, weight t u * g u| ≤ ∫ u, D u := by
  have hi : Integrable g := hD.mono' hg hb
  apply abs_integral_le_integral_abs.trans
  apply integral_mono_ae (integrable_weight_mul hi t).abs hD
  filter_upwards [hb] with u hu
  rw [abs_mul, abs_of_nonneg (weight_nonneg t u)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (weight_le_one t u)).trans hu

#print axioms integral_error_le
#print axioms errorBound_limit

end CriticalFK.F04.KernelLimit
