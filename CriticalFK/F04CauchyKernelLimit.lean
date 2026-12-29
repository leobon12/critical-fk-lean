import CriticalFK.F04CauchyDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Convergence of the regularized Cauchy generator kernel. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.F04.KernelLimit

lemma ae_ne_zero : ∀ᵐ u : ℝ ∂volume, u ≠ 0 := by
  simp only [ae_iff, not_not, setOf_eq_eq_singleton, measure_singleton]

def weight (t : ℝ≥0) (u : ℝ) : ℝ :=
  u ^ 2 / (u ^ 2 + (Real.pi / 2 * (t : ℝ)) ^ 2)

lemma weight_nonneg (t : ℝ≥0) (u : ℝ) : 0 ≤ weight t u := by
  unfold weight
  positivity

lemma weight_le_one (t : ℝ≥0) (u : ℝ) : weight t u ≤ 1 := by
  unfold weight
  exact div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)

lemma measurable_weight (t : ℝ≥0) : Measurable (weight t) := by
  unfold weight
  fun_prop

lemma tendsto_weight {u : ℝ} (hu : u ≠ 0) :
    Tendsto (fun t => weight t u) (𝓝[>] (0 : ℝ≥0)) (𝓝 1) := by
  have hc : ContinuousAt (fun t : ℝ≥0 => weight t u) 0 := by
    unfold weight
    fun_prop (disch := simp [hu])
  simpa [weight, hu] using hc.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0 : ℝ≥0)))

lemma integrable_weight_mul {g : ℝ → ℝ} (hg : Integrable g) (t : ℝ≥0) :
    Integrable (fun u => weight t u * g u) := by
  apply hg.norm.mono' ((measurable_weight t).aestronglyMeasurable.mul hg.aestronglyMeasurable)
  exact ae_of_all _ fun u => by
    change ‖weight t u * g u‖ ≤ ‖g u‖
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg t u)]
    exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one t u)

theorem weighted_integral_limit {g : ℝ → ℝ} (hg : Integrable g) :
    Tendsto (fun t => ∫ u, weight t u * g u) (𝓝[>] (0 : ℝ≥0)) (𝓝 (∫ u, g u)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun u => ‖g u‖)
  · exact Eventually.of_forall fun t => (integrable_weight_mul hg t).aestronglyMeasurable
  · exact Eventually.of_forall fun t => ae_of_all _ fun u => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg t u)]
      exact mul_le_of_le_one_left (norm_nonneg _) (weight_le_one t u)
  · exact hg.norm
  · filter_upwards [ae_ne_zero] with u hu
    simpa only [one_mul] using (tendsto_weight hu).mul_const (g u)

theorem quotient_integral_limit {g : ℝ → ℝ}
    (hg : Integrable (fun u => g u / (2 * u ^ 2))) :
    Tendsto (fun t : ℝ≥0 => ∫ u, g u / (2 * (u ^ 2 + (Real.pi / 2 * (t : ℝ)) ^ 2)))
      (𝓝[>] 0) (𝓝 (∫ u, g u / (2 * u ^ 2))) := by
  apply (weighted_integral_limit hg).congr'
  apply Eventually.of_forall
  intro t
  apply integral_congr_ae
  filter_upwards [ae_ne_zero] with u hu
  unfold weight
  field_simp

#print axioms quotient_integral_limit

end CriticalFK.F04.KernelLimit
