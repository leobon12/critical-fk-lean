import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! P384: a power series with nonnegative coefficients and finite first moment
at the end point: its derivative inside, and the limit of the derivative. -/
noncomputable section
open Filter Set
open scoped Topology
namespace CriticalFK.P384

variable {a : ℕ → ℝ} {R : ℝ}

theorem series_summable (ha : ∀ n, 0 ≤ a n) (hs : Summable fun n => a n * R ^ n)
    {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ R) : Summable fun n => a n * x ^ n :=
  hs.of_nonneg_of_le (fun n => mul_nonneg (ha n) (pow_nonneg hx0 n))
    fun n => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx n) (ha n)

theorem deriv_bound (ha : ∀ n, 0 ≤ a n) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ R) (n : ℕ) :
    ‖a n * (n * x ^ (n - 1))‖ ≤ a n * (n * R ^ (n - 1)) := by
  rw [Real.norm_eq_abs, abs_of_nonneg (by have := ha n; positivity)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx _)
    (Nat.cast_nonneg n)) (ha n)

theorem moment_shift (hR : 0 < R) (n : ℕ) :
    a n * (n * R ^ (n - 1)) = R⁻¹ * (a n * R ^ n * n) := by
  cases n with
  | zero => simp
  | succ n => rw [Nat.add_sub_cancel, pow_succ]; field_simp

theorem series_deriv (hR : 0 < R) (ha : ∀ n, 0 ≤ a n) (hs : Summable fun n => a n * R ^ n)
    (hm : Summable fun n => a n * R ^ n * n) {x : ℝ} (hx : x ∈ Ioo 0 R) :
    HasDerivAt (fun y => ∑' n, a n * y ^ n) (∑' n, a n * (n * x ^ (n - 1))) x := by
  have hm' : Summable fun n => a n * (n * R ^ (n - 1)) := by
    simp only [moment_shift hR]; exact hm.mul_left _
  exact hasDerivAt_tsum_of_isPreconnected hm' isOpen_Ioo (convex_Ioo 0 R).isPreconnected
    (fun n y _ => (hasDerivAt_pow n y).const_mul (a n))
    (fun n y hy => deriv_bound ha hy.1.le hy.2.le n) hx
    (series_summable ha hs hx.1.le hx.2.le) hx

theorem series_deriv_limit (hR : 0 < R) (ha : ∀ n, 0 ≤ a n)
    (hm : Summable fun n => a n * R ^ n * n) :
    Tendsto (fun x => ∑' n, a n * (n * x ^ (n - 1))) (𝓝[<] R)
      (𝓝 (R⁻¹ * ∑' n, a n * R ^ n * n)) := by
  have hm' : Summable fun n => a n * (n * R ^ (n - 1)) := by
    simp only [moment_shift hR]; exact hm.mul_left _
  rw [← tsum_mul_left]
  simp only [← moment_shift hR]
  refine tendsto_tsum_of_dominated_convergence hm' (fun n => ?_) ?_
  · have : Continuous fun x : ℝ => a n * (n * x ^ (n - 1)) := by fun_prop
    exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT hR] with x hx n
    exact deriv_bound ha hx.1.le hx.2.le n

/-- Change of variable x = 1/(2u). -/
theorem inv_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt (fun u : ℝ => 1 / (2 * u)) (-(1 / (2 * u)) / u) u := by
  have h := (hasDerivAt_inv hu.ne').const_mul (1 / 2)
  have e1 : (fun u : ℝ => 1 / (2 * u)) = fun u => 1 / 2 * u⁻¹ := by
    funext y; rw [one_div, mul_inv]; ring
  have e2 : -(1 / (2 * u)) / u = 1 / 2 * -(u ^ 2)⁻¹ := by field_simp
  rw [e1, e2]
  exact h

end CriticalFK.P384
