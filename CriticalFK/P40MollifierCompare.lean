import CriticalFK.P40CircleBounds
import CriticalFK.P40PlaneVariance

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint LQGMetric LQGMetric.CircleAvg
open IGBlueprint.Lib
namespace CriticalFK.P40

lemma comparisonTest_mass (z : ℂ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    ∫ x, (circleTest (U := ⊤) z r n - circBump n z r : TestC) x = 0 := by
  simp only [TestFunction.coe_sub, Pi.sub_apply]
  rw [integral_sub (integrable_testC _) (integrable_testC _),
    (circleTest_mass hr (subset_univ _)).2, integral_circBump, sub_self]

lemma comparison_logPot {r : ℝ} (hr : 0 < r) (z x : ℂ) (n : ℕ) :
    |logPot (circleTest (U := ⊤) z r n - circBump n z r : TestC) x| ≤
      (((n : ℝ) + 1)⁻¹ + (2 : ℝ)⁻¹ ^ n) / r := by
  rw [logPot_sub, logPot_circBump]
  have h1 := abs_logPot_circleTest (U := ⊤) (z := z) hr (subset_univ _) x (n := n)
  have h2 := abs_integral_bump_circLog_sub_le hr n z x
  rw [abs_le] at h1 h2 ⊢
  rw [add_div]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma comparison_variance (z : ℂ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    |logCov (circleTest (U := ⊤) z r n - circBump n z r : TestC)
      (circleTest (U := ⊤) z r n - circBump n z r : TestC)| ≤
        2 * ((((n : ℝ) + 1)⁻¹ + (2 : ℝ)⁻¹ ^ n) / r) := by
  let p : TestC := circleTest (U := ⊤) z r n
  let q := circBump n z r
  let c := (((n : ℝ) + 1)⁻¹ + (2 : ℝ)⁻¹ ^ n) / r
  have hp : ∀ x, 0 ≤ p x := (circleTest_mass hr (subset_univ _)).1
  have hq : ∀ x, 0 ≤ q x := circBump_nonneg n z r
  have hb : ∀ x, ‖(p - q : TestC) x * logPot (p - q : TestC) x‖ ≤ (p x + q x) * c := by
    intro x
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    apply mul_le_mul _ (comparison_logPot hr z x n) (abs_nonneg _) (add_nonneg (hp x) (hq x))
    change |p x - q x| ≤ p x + q x
    simpa only [abs_of_nonneg (hp x), abs_of_nonneg (hq x)] using abs_sub (p x) (q x)
  rw [logCov_eq_integral_logPot, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (((integrable_testC p).add (integrable_testC q)).mul_const c)
    (ae_of_all _ hb)).trans (le_of_eq ?_)
  rw [integral_mul_const]
  change (∫ x, p x + q x) * c = _
  rw [integral_add (integrable_testC p) (integrable_testC q)]
  change ((∫ x, circleTest (U := ⊤) z r n x) + ∫ x, circBump n z r x) * c = _
  rw [(circleTest_mass hr (subset_univ _)).2, integral_circBump]
  norm_num [c]

lemma comparison_variance_limit (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n => logCov (circleTest (U := ⊤) z r n - circBump n z r : TestC)
      (circleTest (U := ⊤) z r n - circBump n z r : TestC)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (a := fun n : ℕ => 2 * ((((n : ℝ) + 1)⁻¹ + (2 : ℝ)⁻¹ ^ n) / r)) (fun n => ?_) ?_
  · simpa only [Real.norm_eq_abs] using comparison_variance z hr n
  · simpa using ((N76_1CirclePatch.scales_limit.add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num))).div_const r).const_mul 2

end CriticalFK.P40
