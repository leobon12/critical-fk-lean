import CriticalFK.P201Moment
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
namespace CriticalFK.P208

theorem charGaussian_im (a v : ℝ) :
    (charGaussian a v).im = Real.exp (-v / 2) * Real.sin a := by
  simp [charGaussian, Complex.exp_im, neg_div]

/-- The imaginary difference quotient only needs a bound on the mean. -/
theorem charGaussian_im_div_bound {a v t : ℝ} (hv : 0 ≤ v) (ht : 0 < t) :
    |(charGaussian (t * a) (t ^ 2 * v)).im / t| ≤ |a| := by
  rw [charGaussian_im, abs_div, abs_mul, abs_of_pos ht,
    abs_of_pos (Real.exp_pos _)]
  have he : Real.exp (-(t ^ 2 * v) / 2) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) hv)) (by norm_num))
  have hs : |Real.sin (t * a)| ≤ t * |a| := by
    simpa only [abs_mul, abs_of_pos ht] using Real.abs_sin_le_abs (x := t * a)
  exact (div_le_iff₀ ht).2 (by
    nlinarith [mul_le_mul he hs (abs_nonneg (Real.sin (t * a))) (by norm_num : (0 : ℝ) ≤ 1)])

theorem charGaussian_im_div_tendsto (a v : ℝ) :
    Tendsto (fun n : ℕ => (charGaussian ((1 / ((n : ℝ) + 1)) * a)
      ((1 / ((n : ℝ) + 1)) ^ 2 * v)).im / (1 / ((n : ℝ) + 1)))
      atTop (𝓝 a) := by
  have ht : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht' : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨ht, Eventually.of_forall fun n =>
      (show 0 < 1 / ((n : ℝ) + 1) by positivity).ne'⟩
  have hs := ((Real.hasDerivAt_sin (0 * a)).comp 0 ((hasDerivAt_id 0).mul_const a))
  have hs' : HasDerivAt (fun t : ℝ => Real.sin (t * a)) a 0 := by
    simpa [Function.comp_def] using hs
  have hl : Tendsto (fun t : ℝ => Real.sin (t * a) / t) (𝓝[≠] 0) (𝓝 a) := by
    simpa [div_eq_inv_mul, smul_eq_mul] using hs'.tendsto_slope_zero
  have he : Tendsto (fun n : ℕ => Real.exp (-((1 / ((n : ℝ) + 1)) ^ 2 * v) / 2))
      atTop (𝓝 (1 : ℝ)) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
      (((ht.pow 2).mul_const v).neg.div_const 2)
  simpa only [charGaussian_im, mul_div_assoc, one_mul, Function.comp_def] using he.mul (hl.comp ht')

end CriticalFK.P208
