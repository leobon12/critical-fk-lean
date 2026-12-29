import CriticalFK.P40CircleLog
import IGBlueprint.Lib.N76_1FinRead
import IGBlueprint.Lib.N76_1FinDirLaw
import IGBlueprint.Lib.N76_1EnergyCompare

noncomputable section
open MeasureTheory Set Filter Topology Metric IGBlueprint LQGMetric LQGMetric.CircleAvg
open IGBlueprint.Lib

namespace CriticalFK.P40

def planeTest {U : Window} (φ : Test U) : TestC :=
  ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩

lemma logPot_circleTest {U : Window} {z : ℂ} {r : ℝ} {n : ℕ}
    (hr : 0 < r) (h : closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points U) (x : ℂ) :
    logPot (circleTest (U := U) z r n) x =
      -(∫ u, circLog z r (x - ((n : ℝ) + 1)⁻¹ • u) ∂N76_1Fin.beta) := by
  simp only [logPot, N76_1Fin.circleTest_apply hr h, neg_mul]
  rw [integral_neg]
  congr 1
  simpa only [mul_comm, circLog_eq_log_max hr] using
    N76_1Fin.integral_kernel_log (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹) z hr x

lemma abs_logPot_circleTest {U : Window} {z : ℂ} {r : ℝ} {n : ℕ}
    (hr : 0 < r) (h : closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points U) (x : ℂ) :
    |logPot (circleTest (U := U) z r n) x + circLog z r x| ≤ ((n : ℝ) + 1)⁻¹ / r := by
  rw [logPot_circleTest hr h]
  have hm : AEStronglyMeasurable
      (fun u : ℂ => circLog z r (x - ((n : ℝ) + 1)⁻¹ • u)) N76_1Fin.beta :=
    ((continuous_circLog hr.ne' z).comp (by fun_prop)).aestronglyMeasurable
  have hb := N76_1Fin.avg_close hm (c := circLog z r x) (ε := ((n : ℝ) + 1)⁻¹ / r) (by
    filter_upwards [N76_1BumpScale.unit_bump_ae] with u hu
    refine (abs_circLog_sub_le hr z _ x).trans ?_
    gcongr
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
    exact mul_le_of_le_one_right (by positivity) hu)
  simpa only [neg_add_eq_sub, abs_sub_comm] using hb

lemma logCov_circleTest_error {U : Window} {z w : ℂ} {r s : ℝ} {n : ℕ}
    (hr : 0 < r) (hs : 0 < s)
    (hz : closedBall z (r + ((n : ℝ) + 1)⁻¹) ⊆ points U)
    (hw : closedBall w (s + ((n : ℝ) + 1)⁻¹) ⊆ points U) :
    |logCov (circleTest (U := U) z r n) (circleTest (U := U) w s n) +
      ∫ x, circLog w s x * circleTest (U := U) z r n x| ≤ ((n : ℝ) + 1)⁻¹ / s := by
  let p := planeTest (circleTest (U := U) z r n)
  let q := planeTest (circleTest (U := U) w s n)
  let f : C(ℂ, ℝ) := ⟨circLog w s, continuous_circLog hs.ne' w⟩
  have hp : ∀ x, 0 ≤ p x := fun x => by
    change 0 ≤ circleTest (U := U) z r n x
    rw [N76_1Fin.circleTest_apply hr hz]
    exact N76_1Fin.circleKernel_nonneg (by positivity) _ _
  have hmass : ∫ x, p x = 1 := by
    change ∫ x, circleTest (U := U) z r n x = 1
    simp_rw [N76_1Fin.circleTest_apply hr hz]
    exact N76_1Fin.integral_circleKernel (by positivity) z r
  have he : ∀ x, |logPot q x + f x| ≤ ((n : ℝ) + 1)⁻¹ / s :=
    abs_logPot_circleTest hs hw
  have hi : Integrable (fun x => p x * (logPot q x + f x)) :=
    Integrable.mono' ((integrable_testC p).mul_const (((n : ℝ) + 1)⁻¹ / s))
      ((p.continuous.measurable.mul ((measurable_logPot q).add f.continuous.measurable)).aestronglyMeasurable)
      (ae_of_all _ fun x => by
        rw [norm_mul, Real.norm_eq_abs (p x), abs_of_nonneg (hp x), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (he x) (hp x))
  have hid : logCov p q + ∫ x, f x * p x = ∫ x, p x * (logPot q x + f x) := by
    rw [logCov_eq_integral_logPot]
    have hf := integrable_test_mul p f
    have hlog : Integrable (fun x => p x * logPot q x) :=
      (hi.sub hf).congr (ae_of_all _ fun x => by dsimp; ring)
    simp_rw [mul_add, mul_comm (f _)]
    exact (integral_add hlog hf).symm
  change |logCov p q + ∫ x, f x * p x| ≤ _
  rw [hid, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrable_testC p).mul_const (((n : ℝ) + 1)⁻¹ / s))
    (ae_of_all _ fun x => ?_)).trans ?_
  · rw [norm_mul, Real.norm_eq_abs (p x), abs_of_nonneg (hp x), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (he x) (hp x)
  · rw [integral_mul_const, hmass, one_mul]

lemma tendsto_logCov_circleTest {U : Window} {z w : ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hz : closedBall z r ⊆ points U)
    (hw : closedBall w s ⊆ points U) :
    Tendsto (fun n => logCov (circleTest (U := U) z r n) (circleTest (U := U) w s n))
      atTop (𝓝 (-circCov z r w s)) := by
  obtain ⟨ρ, hrρ, hρ⟩ := N76_1Fin.exists_larger ⟨hr, hz⟩
  have hav := N76_1Fin.tendsto_average (continuous_circLog hs.ne' w).continuousOn hr hrρ hρ
  have he : Tendsto (fun n => logCov (circleTest (U := U) z r n) (circleTest (U := U) w s n) +
      ∫ x, circLog w s x * circleTest (U := U) z r n x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using N76_1CirclePatch.scales_limit.div_const s)
    filter_upwards [N76_1Fin.eventually_ball hr hz, N76_1Fin.eventually_ball hs hw] with n hn hn'
    simpa only [Real.norm_eq_abs] using logCov_circleTest_error hr hs hn hn'
  simpa only [zero_sub, add_sub_cancel_right, circCov] using he.sub hav

lemma tendsto_logCov_circleDiff {U : Window} {z w : ℂ} {r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hz : closedBall z r ⊆ points U)
    (hw : closedBall w s ⊆ points U) :
    Tendsto (fun n => logCov (circleTest (U := U) z r n - circleTest w s n : Test U)
      (circleTest (U := U) z r n - circleTest w s n : Test U)) atTop
      (𝓝 (incCov z r w s z r w s)) := by
  have h := ((tendsto_logCov_circleTest hr hr hz hz).sub
    (tendsto_logCov_circleTest hr hs hz hw)).sub
    (tendsto_logCov_circleTest hs hr hw hz) |>.add
    (tendsto_logCov_circleTest hs hs hw hw)
  convert h using 1
  · funext n
    exact N76_1EnergyCompare.logCov_sub_self (planeTest (circleTest (U := U) z r n))
      (planeTest (circleTest (U := U) w s n))
  · simp only [incCov]; congr 1; ring

end CriticalFK.P40
