import CriticalFK.F02Definitions
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

/-! Pointwise convergence of the rescaled Cauchy kernel, proved from the
derivative of the complex logarithm. Domination is in F02HankelKernel. -/

noncomputable section

open Complex Filter
open scoped Topology

namespace CriticalFK.F02

theorem scaled_log_limit (w : ℂ) :
    Tendsto (fun n : ℕ => (n : ℂ) * log (1 + w / n)) atTop (𝓝 w) := by
  have hd : HasDerivAt (fun z : ℂ => log (1 + z * w)) w 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).mul_const w).const_add 1).clog
      (by simp [slitPlane])
  have hi : Tendsto (fun n : ℕ => (n : ℂ)⁻¹) atTop (𝓝[≠] (0 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_inv_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_ne_atTop 0] with n hn
    simpa using hn
  have ht := hd.tendsto_slope_zero.comp hi
  simpa [Function.comp_def, smul_eq_mul, div_eq_mul_inv, mul_comm] using ht

/-- The exponential kernel on the limiting Hankel contour. The sign is for
the outward coordinate `z = 1 + w/n`; in the coordinate `t = n(1-z)` it is `exp t`. -/
theorem hankel_scaled_kernel_limit (w : ℂ) :
    Tendsto (fun n : ℕ => ((1 + w / n) ^ (n + 1))⁻¹)
      atTop (𝓝 (exp (-w))) := by
  have hbase : Tendsto (fun n : ℕ => (1 : ℂ) + w / n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1)).add
      (tendsto_const_div_atTop_nhds_zero_nat w)
  have hlog : Tendsto (fun n : ℕ => log (1 + w / n)) atTop (𝓝 0) := by
    simpa using hbase.clog (by simp [slitPlane])
  have hsum : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℂ) * log (1 + w / n))
      atTop (𝓝 w) := by
    simpa [Nat.cast_add, add_mul] using (scaled_log_limit w).add hlog
  have he : Tendsto (fun n : ℕ => exp (-(((n + 1 : ℕ) : ℂ) * log (1 + w / n))))
      atTop (𝓝 (exp (-w))) := hsum.neg.cexp
  apply he.congr'
  filter_upwards [hbase.eventually (eventually_ne_nhds (one_ne_zero : (1 : ℂ) ≠ 0))]
    with n hn
  rw [exp_neg, exp_nat_mul, exp_log hn]

end CriticalFK.F02
