import CriticalFK.P31CauchyKernel
import CriticalFK.P31ScalingLimits
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P31

lemma exp_quotient_limit (b : ℝ) :
    Tendsto (fun ε : ℝ => (1 - Real.exp (-ε * b)) / ε) (𝓝[>] 0) (𝓝 b) := by
  have hd : HasDerivAt (fun ε : ℝ => 1 - Real.exp (-ε * b)) b 0 := by
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
      (((hasDerivAt_id (0 : ℝ)).neg.mul_const b).exp) using 1 <;> first | rfl | norm_num [Pi.sub_apply]
  simpa only [zero_add, neg_zero, zero_mul, Real.exp_zero, sub_self,
    sub_zero, smul_eq_mul, div_eq_mul_inv, mul_comm, mul_zero] using hd.tendsto_slope_zero_right

lemma cosine_lintegral (ξ : ℝ) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((1 - Real.cos (ξ * x)) / x ^ 2)) =
      ENNReal.ofReal (Real.pi * |ξ|) := by
  let f : ℕ → ℝ → ℝ≥0∞ := fun n x =>
    ENNReal.ofReal ((1 - Real.cos (ξ * x)) / (x ^ 2 + cutoff n ^ 2))
  have hm : ∀ n, Measurable (f n) := fun n => by dsimp only [f]; fun_prop
  have hmono : ∀ x, Monotone fun n => f n x := by
    intro x n m hnm
    apply ENNReal.ofReal_le_ofReal
    have hcm := cutoff_pos m
    apply div_le_div_of_nonneg_left (sub_nonneg.mpr (Real.cos_le_one _))
      (by positivity : 0 < x ^ 2 + cutoff m ^ 2)
    have h := cutoff_antitone hnm
    nlinarith [cutoff_pos m, cutoff_pos n]
  have hlim : ∀ᵐ x : ℝ ∂volume, Tendsto (fun n => f n x) atTop
      (𝓝 (ENNReal.ofReal ((1 - Real.cos (ξ * x)) / x ^ 2))) := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
    apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    have hD := (tendsto_const_nhds (x := 1 - Real.cos (ξ * x))).div (tendsto_const_nhds.add (cutoff_tendsto.pow 2))
      (show x ^ 2 + (0 : ℝ) ^ 2 ≠ 0 by simpa using pow_ne_zero 2 hx)
    change Tendsto (fun n => (1 - Real.cos (ξ * x)) / (x ^ 2 + cutoff n ^ 2)) atTop
      (𝓝 ((1 - Real.cos (ξ * x)) / (x ^ 2 + (0 : ℝ) ^ 2))) at hD
    simpa only [zero_pow (by omega : (2 : ℕ) ≠ 0), add_zero] using hD
  have hM := lintegral_tendsto_of_tendsto_of_monotone (fun n => (hm n).aemeasurable)
    (ae_of_all _ hmono) hlim
  have he : ∀ n, (∫⁻ x, f n x) = ENNReal.ofReal
      (Real.pi * (1 - Real.exp (-cutoff n * |ξ|)) / cutoff n) := by
    intro n
    dsimp only [f]
    have hi := regularized_cos_integrable (ε := ⟨cutoff n, (cutoff_pos n).le⟩) (cutoff_pos n) ξ
    change Integrable (fun x : ℝ => (1 - Real.cos (ξ * x)) / (x ^ 2 + cutoff n ^ 2)) at hi
    rw [← ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun x => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (by positivity))]
    congr 1
    exact regularized_cos_integral (ε := ⟨cutoff n, (cutoff_pos n).le⟩) (cutoff_pos n) ξ
  have hE := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((exp_quotient_limit |ξ|).comp (cutoff_scaled_tendsto (a := 1) zero_lt_one) |>.const_mul Real.pi)
  simp only [div_one, Function.comp_def, ← mul_div_assoc] at hE
  exact tendsto_nhds_unique hM (by simpa only [he] using hE)

lemma cosine_integrable (ξ : ℝ) :
    Integrable (fun x : ℝ => (1 - Real.cos (ξ * x)) / x ^ 2) := by
  have hm : Measurable (fun x : ℝ => (1 - Real.cos (ξ * x)) / x ^ 2) := by fun_prop
  have hn : ∀ x : ℝ, 0 ≤ (1 - Real.cos (ξ * x)) / x ^ 2 :=
    fun x => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg x)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  simp only [Real.norm_eq_abs, abs_of_nonneg (hn _), cosine_lintegral]
  exact ENNReal.ofReal_lt_top

lemma cosine_integral (ξ : ℝ) :
    (∫ x : ℝ, (1 - Real.cos (ξ * x)) / x ^ 2) = Real.pi * |ξ| := by
  rw [integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => div_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (sq_nonneg x))
    (cosine_integrable ξ).aestronglyMeasurable, cosine_lintegral,
    ENNReal.toReal_ofReal (by positivity)]

end CriticalFK.P31
