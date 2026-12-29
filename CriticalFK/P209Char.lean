import CriticalFK.P201Fill

/-! P209: the derivative of the Gaussian character at 0 and a uniform bound (from an earlier version of P201Area). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical ENNReal

namespace CriticalFK.P209

theorem charG_deriv (a v : ℝ) : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ) *
    (charGaussian (((n + 1 : ℕ) : ℝ)⁻¹ * a) ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * v) - 1)) atTop
      (𝓝 (Complex.I * a)) := by
  have h1 : HasDerivAt (fun s : ℝ => charGaussian (s * a) (s ^ 2 * v)) (Complex.I * a) 0 := by
    have h2 : HasDerivAt (fun s : ℝ => Complex.I * ((s * a : ℝ) : ℂ) - ((s ^ 2 * v : ℝ) : ℂ) / 2)
        (Complex.I * a) 0 := by
      have h3 : HasDerivAt (fun s : ℝ => s * a) a 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const a
      have h4 : HasDerivAt (fun s : ℝ => s ^ 2 * v) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const v
      have h := (h3.ofReal_comp.const_mul Complex.I).sub (h4.ofReal_comp.div_const 2)
      refine HasDerivAt.congr_deriv h ?_
      simp
    have h5 := h2.cexp
    simpa [charGaussian] using h5
  have h6 := hasDerivAt_iff_tendsto_slope_zero.1 h1
  have h7 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ))⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp (tendsto_add_atTop_nat 1)
    · exact inv_ne_zero (by positivity)
  refine (h6.comp h7).congr fun n => ?_
  have h8 : charGaussian (0 * a) (0 ^ 2 * v) = 1 := by simp [charGaussian]
  show ((((n + 1 : ℕ) : ℝ))⁻¹)⁻¹ • (charGaussian ((0 + _) * a) ((0 + _) ^ 2 * v) - _) = _
  rw [h8, zero_add, inv_inv, Complex.real_smul]
  push_cast; rfl

theorem charG_bound {a v K : ℝ} (ha : |a| ≤ K) (hv : |v| ≤ K) (hK : 1 ≤ K) {n : ℕ} (hn : 2 * K ≤ n) :
    ‖((n + 1 : ℕ) : ℂ) * (charGaussian (((n + 1 : ℕ) : ℝ)⁻¹ * a) ((((n + 1 : ℕ) : ℝ)⁻¹) ^ 2 * v) - 1)‖
      ≤ 4 * K := by
  set s : ℝ := ((n + 1 : ℕ) : ℝ)⁻¹ with hs
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hs0 : 0 < s := inv_pos.2 hn0
  have hs1 : s * (2 * K) ≤ 1 := by
    rw [hs, inv_mul_le_iff₀ hn0]; push_cast; linarith
  have hsK : s ≤ 1 := by nlinarith
  have h1 : ‖Complex.I * ((s * a : ℝ) : ℂ) - ((s ^ 2 * v : ℝ) : ℂ) / 2‖ ≤ s * (2 * K) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs0, abs_of_nonneg (sq_nonneg s)]
    have h2 : s ^ 2 * |v| ≤ s * K := by
      have : s ^ 2 ≤ s := by nlinarith
      exact mul_le_mul this hv (abs_nonneg _) hs0.le
    have h3 : s * |a| ≤ s * K := mul_le_mul_of_nonneg_left ha hs0.le
    have h4 : ‖(2 : ℂ)‖ = 2 := by simp
    rw [h4]
    have : 0 ≤ s ^ 2 * |v| := by positivity
    linarith
  have h2 := Complex.norm_exp_sub_one_le (h1.trans hs1)
  rw [norm_mul, Complex.norm_natCast]
  have h3 : ‖charGaussian (s * a) (s ^ 2 * v) - 1‖ ≤ 2 * (s * (2 * K)) := h2.trans (by linarith)
  calc ((n + 1 : ℕ) : ℝ) * _ ≤ ((n + 1 : ℕ) : ℝ) * (2 * (s * (2 * K))) := by gcongr
    _ = 4 * K := by rw [hs]; field_simp; ring

end CriticalFK.P209
