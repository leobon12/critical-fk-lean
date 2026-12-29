import CriticalFK.F10TailKernel
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The difference between the two spectral tails has a smaller order. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CriticalFK.F10

def tailDifferenceKernel (n : ℕ) (u : ℝ) : ℝ :=
  (1 / (1 + (Real.pi / 2) * u)) ^ (n + 4) - criticalBase u ^ n

def tailDifferenceDominator (u : ℝ) : ℝ :=
  (936 / Real.pi) * diskLogKernel u + (25 / 2) * diskDensity u

theorem tailDifferenceDominator_integrable :
    IntervalIntegrable tailDifferenceDominator volume 0 1 :=
  (diskLogKernel_intervalIntegrable.const_mul _).add
    (diskDensity_continuous.intervalIntegrable 0 1 |>.const_mul _)

theorem tailDifferenceKernel_bound (n : ℕ) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    |(n : ℝ) ^ 2 * (diskDensity u * tailDifferenceKernel n u)| ≤
      tailDifferenceDominator u := by
  have ht : 0 < (Real.pi / 2) * u := by positivity [Real.pi_pos, hu.1]
  have ht2 : (Real.pi / 2) * u ≤ 8 / 5 := by
    calc
      _ ≤ Real.pi / 2 := mul_le_of_le_one_right (by positivity [Real.pi_pos]) hu.2
      _ ≤ _ := by linarith [Real.pi_lt_d2]
  have h := mul_le_mul_of_nonneg_left
    (rational_difference_scaled_bound ht (by linarith) (by norm_num : (0 : ℝ) ≤ 3 / 5)
      (by norm_num) (by linarith) n)
    (diskDensity_nonneg ⟨hu.1.le, hu.2⟩)
  norm_num only [show (2 : ℝ) / (1 - 3 / 5) ^ 2 = 25 / 2 by norm_num] at h
  have he : diskDensity u * (234 / ((Real.pi / 2) * u) + 25 / 2) =
      tailDifferenceDominator u := by
    unfold tailDifferenceDominator diskDensity
    field_simp [hu.1.ne']
    ring
  rw [he] at h
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul,
    abs_of_nonneg (diskDensity_nonneg ⟨hu.1.le, hu.2⟩)]
  simpa only [tailDifferenceKernel, criticalBase, mul_assoc, mul_left_comm] using h

theorem tailDifferenceKernel_scaled_tendsto {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * (diskDensity u * tailDifferenceKernel n u))
      atTop (𝓝 0) := by
  let r := 1 / (1 + (Real.pi / 2) * u)
  have hr : 0 ≤ r := by dsimp [r]; positivity [Real.pi_pos, hu.1]
  have hr1 : r < 1 := by
    apply (div_lt_one (by positivity [Real.pi_pos, hu.1])).mpr
    have hpos : 0 < (Real.pi / 2) * u := by positivity [Real.pi_pos, hu.1]
    linarith
  have h₁ := (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr1).mul_const (r ^ 4)
  have h₂ := tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (criticalBase_abs_lt_one hu)
  have h := (h₁.sub h₂).const_mul (diskDensity u)
  norm_num only [zero_mul, sub_zero, mul_zero] at h
  convert h using 1
  funext n
  dsimp only [tailDifferenceKernel, r]
  rw [pow_add]
  ring

theorem tailDifference_average_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * diskAverage (tailDifferenceKernel n))
      atTop (𝓝 0) := by
  have h := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc (0 : ℝ) 1))
    (F := fun n u => (n : ℝ) ^ 2 * (diskDensity u * tailDifferenceKernel n u))
    (f := fun _ => (0 : ℝ)) tailDifferenceDominator
    (fun n => by
      apply Measurable.aestronglyMeasurable
      unfold tailDifferenceKernel
      exact measurable_const.mul (diskDensity_continuous.measurable.mul (by fun_prop)))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      tailDifferenceDominator_integrable)
    (fun n => by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      simpa only [Real.norm_eq_abs] using tailDifferenceKernel_bound n hu)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact tailDifferenceKernel_scaled_tendsto hu)
  simpa only [diskAverage, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_const_mul, integral_zero] using h

end CriticalFK.F10
