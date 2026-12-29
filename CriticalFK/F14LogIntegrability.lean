import CriticalFK.F14SpinePV
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.DSlope

namespace CriticalFK.F14
open Filter MeasureTheory Set
open scoped Topology

theorem logSquare_mul_zero :
    Tendsto (fun x : ℝ => Real.log x ^ 2 * x) (𝓝[>] 0) (𝓝 0) := by
  have h := (tendsto_log_mul_rpow_nhdsGT_zero (r := (1 / 2 : ℝ)) (by norm_num)).pow 2
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0)] at h
  apply h.congr'
  filter_upwards [eventually_mem_nhdsWithin] with x hx
  change 0 < x at hx
  rw [mul_pow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hx.le]

noncomputable def logSquarePrimitive (x : ℝ) : ℝ :=
  Real.log x ^ 2 * x - 2 * (Real.log x * x) + 2 * x

theorem logSquarePrimitive_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt logSquarePrimitive (Real.log x ^ 2) x := by
  have h := ((((Real.hasDerivAt_log hx).pow 2).mul (hasDerivAt_id x)).sub
    (((Real.hasDerivAt_log hx).mul (hasDerivAt_id x)).const_mul 2)).add
    ((hasDerivAt_id x).const_mul 2)
  convert! h using 1
  dsimp
  field_simp
  ring

theorem logSquarePrimitive_zero :
    Tendsto logSquarePrimitive (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun x : ℝ => Real.log x * x) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_log_mul_rpow_nhdsGT_zero (r := (1 : ℝ)) (by norm_num)
  have hid : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (logSquare_mul_zero.sub (hlog.const_mul 2)).add (hid.const_mul 2)
  unfold logSquarePrimitive
  simpa only [mul_zero, sub_zero, add_zero] using h

theorem logSquare_integrable_zero (b : ℝ) :
    IntegrableOn (fun x : ℝ => Real.log x ^ 2) (Ioc 0 b) := by
  apply intervalIntegral.integrableOn_deriv_of_nonneg
    (g := logSquarePrimitive)
  · intro x hx
    by_cases hz : x = 0
    · subst x
      have hc : ContinuousWithinAt logSquarePrimitive (Ioi 0) 0 := by
        simpa [ContinuousWithinAt, logSquarePrimitive] using logSquarePrimitive_zero
      exact (continuousWithinAt_Ioi_iff_Ici.mp hc).mono Icc_subset_Ici_self
    · exact (logSquarePrimitive_deriv hz).continuousAt.continuousWithinAt
  · intro x hx
    exact logSquarePrimitive_deriv (ne_of_gt hx.1)
  · intro x hx
    exact sq_nonneg _

noncomputable def logSquareTailPrimitive (x : ℝ) : ℝ :=
  -(Real.log x ^ 2 + 2 * Real.log x + 2) / x

theorem logSquareTailPrimitive_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt logSquareTailPrimitive (Real.log x ^ 2 / x ^ 2) x := by
  have h := (((((Real.hasDerivAt_log hx).pow 2).add
    ((Real.hasDerivAt_log hx).const_mul 2)).add_const 2).neg).div
    (hasDerivAt_id x) hx
  convert! h using 1
  dsimp
  field_simp
  ring

theorem logSquareTailPrimitive_atTop :
    Tendsto logSquareTailPrimitive atTop (𝓝 0) := by
  have h2 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 (by norm_num)
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
  have h0 : Tendsto (fun x : ℝ => 1 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 0 (by norm_num)
  have h := ((h2.add (h1.const_mul 2)).add (h0.const_mul 2)).neg
  simp only [mul_zero, add_zero, neg_zero] at h
  apply h.congr
  intro x
  unfold logSquareTailPrimitive
  ring

theorem logSquare_integrable_tail :
    IntegrableOn (fun x : ℝ => Real.log x ^ 2 / x ^ 2) (Ioi 1) := by
  apply integrableOn_Ioi_deriv_of_nonneg' (g := logSquareTailPrimitive)
    (fun x hx => logSquareTailPrimitive_deriv (by change 1 ≤ x at hx; linarith))
    (fun x hx => div_nonneg (sq_nonneg _) (sq_nonneg _))
  exact logSquareTailPrimitive_atTop

end CriticalFK.F14
