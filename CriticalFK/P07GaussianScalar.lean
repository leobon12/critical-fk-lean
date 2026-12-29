import LFPPAnalyticity.Gaussian.GL1RealDensity
import LFPPAnalyticity.P02.GaussianQuadratic

noncomputable section
open MeasureTheory ProbabilityTheory

namespace CriticalFK.P07.Gaussian

/-- Density of variance `1 + δ` relative to variance one. -/
def density (δ x : ℝ) : ℝ :=
  (Real.sqrt (1 + δ))⁻¹ * Real.exp (δ / (2 * (1 + δ)) * x ^ 2)

theorem density_nonneg (δ x : ℝ) : 0 ≤ density δ x := by
  unfold density
  positivity

theorem measurable_density (δ : ℝ) : Measurable (density δ) := by
  unfold density
  fun_prop

theorem density_sq (δ x : ℝ) (hδ : -1 < δ) :
    density δ x ^ 2 = (1 + δ)⁻¹ * Real.exp (δ / (1 + δ) * x ^ 2) := by
  unfold density
  rw [mul_pow, ← Real.exp_nat_mul, inv_pow, Real.sq_sqrt (by linarith)]
  congr 2
  field_simp
  ring

theorem integrable_density_sq {δ : ℝ} (hlo : -1 < δ) (hhi : δ < 1) :
    Integrable (fun x => density δ x ^ 2) (gaussianReal 0 1) := by
  simp_rw [density_sq δ _ hlo]
  apply Integrable.const_mul
  apply LFPPAnalyticity.GaussianLikelihood.integrable_exp_sq
  apply (div_lt_iff₀ (by linarith : 0 < 1 + δ)).2
  linarith

/-- One eigenvalue `1 + δ` contributes exactly `(1 - δ²)^(-1/2)`.
Both sides of zero are allowed; the integrability threshold is strict. -/
theorem integral_density_sq {δ : ℝ} (hlo : -1 < δ) (hhi : δ < 1) :
    (∫ x, density δ x ^ 2 ∂gaussianReal 0 1) =
      (Real.sqrt (1 - δ ^ 2))⁻¹ := by
  simp_rw [density_sq δ _ hlo]
  rw [integral_const_mul, LFPPAnalyticity.GaussianLikelihood.integral_exp_sq
    ((div_lt_iff₀ (by linarith : 0 < 1 + δ)).2 (by linarith))]
  have hp : 0 < 1 + δ := by linarith
  have hm : 0 < 1 - δ := by linarith
  have he : 1 - 2 * (δ / (1 + δ)) = (1 - δ) / (1 + δ) := by
    field_simp
    ring
  rw [he, Real.sqrt_div hm.le, inv_div]
  have hs : Real.sqrt (1 + δ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp)
  have ht : Real.sqrt (1 - δ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hm)
  have hr : 1 - δ ^ 2 = (1 - δ) * (1 + δ) := by ring
  rw [hr, Real.sqrt_mul hm.le]
  have hh := Real.sq_sqrt hp.le
  field_simp
  nlinarith

/-- A quadratic, rather than linear, spectral cost. -/
theorem integral_density_sq_le {δ : ℝ} (hδ : |δ| ≤ 1 / 2) :
    (∫ x, density δ x ^ 2 ∂gaussianReal 0 1) ≤ Real.exp (δ ^ 2) := by
  have hlo : -1 < δ := by linarith [neg_abs_le δ]
  have hhi : δ < 1 := by linarith [le_abs_self δ]
  rw [integral_density_sq hlo hhi]
  have hsq : δ ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_self_le_mul_self (abs_nonneg δ) hδ, sq_abs δ]
  have hp : 0 < 1 - δ ^ 2 := by linarith
  rw [← Real.exp_log (Real.sqrt_pos.mpr hp), ← Real.exp_neg]
  apply Real.exp_le_exp.mpr
  rw [Real.log_sqrt hp.le]
  have hh := LFPPAnalyticity.P02.neg_log_one_sub_le (sq_nonneg δ)
    hsq (by norm_num : (1 / 4 : ℝ) < 1)
  norm_num at hh
  nlinarith [sq_nonneg δ]

end CriticalFK.P07.Gaussian
