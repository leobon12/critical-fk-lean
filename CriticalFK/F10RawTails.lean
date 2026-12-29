import CriticalFK.F10TailSeries

/-! Matching logarithmic tails and summable asymmetry for the actual law. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace CriticalFK.F10

theorem tailDifference_average_formula (n : ℕ) :
    diskAverage (tailDifferenceKernel n) =
      4 * ((rawWeight ((n : ℤ) + 2)).toReal - (rawWeight (-(n : ℤ) - 2)).toReal) := by
  have hq := rawWeight_nonnegative_spectral (n + 2)
  push_cast at hq
  rw [hq, rawWeight_negative_spectral]
  have hr : IntervalIntegrable (fun u => diskDensity u *
      (1 / (1 + (Real.pi / 2) * u)) ^ (n + 4)) volume 0 1 := by
    apply diskAverage_integrable (M := 1) (by fun_prop)
    intro u hu
    have hr : 0 ≤ 1 / (1 + (Real.pi / 2) * u) := by positivity [Real.pi_pos, hu.1]
    have hr1 : 1 / (1 + (Real.pi / 2) * u) ≤ 1 := by
      apply (div_le_one (by positivity [Real.pi_pos, hu.1])).mpr
      have := mul_nonneg (by positivity : 0 ≤ Real.pi / 2) hu.1.le
      linarith
    rw [abs_of_nonneg (pow_nonneg hr _)]
    exact pow_le_one₀ hr hr1
  have hx : IntervalIntegrable (fun u => diskDensity u * criticalBase u ^ n) volume 0 1 :=
    (diskDensity_continuous.mul (criticalBase_continuous.pow n)).intervalIntegrable 0 1
  unfold tailDifferenceKernel
  rw [diskAverage_sub hr hx, diskAverage_criticalBase]
  have he : (fun u : ℝ => (1 / (1 + (Real.pi / 2) * u)) ^ (n + 4)) =
      fun u => 1 / (1 + (Real.pi / 2) * u) ^ (n + 2 + 2) := by
    funext u
    rw [div_pow, one_pow]
  rw [he]
  ring

theorem rawWeight_asymmetry_summable :
    Summable (fun n : ℕ => ((n : ℝ) + 2) *
      ((rawWeight ((n : ℤ) + 2)).toReal - (rawWeight (-(n : ℤ) - 2)).toReal)) := by
  have h := tailDifference_weighted_summable.mul_left (1 / 4 : ℝ)
  convert! h using 1
  funext n
  rw [tailDifference_average_formula]
  ring

theorem rawWeight_asymmetry_scaled_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 2 *
      ((rawWeight ((n : ℤ) + 2)).toReal - (rawWeight (-(n : ℤ) - 2)).toReal))
      atTop (𝓝 0) := by
  have h := tailDifference_average_tendsto.const_mul (1 / 4 : ℝ)
  norm_num only [mul_zero] at h
  convert! h using 1
  funext n
  rw [tailDifference_average_formula]
  ring

theorem rawWeight_negative_asymptotic :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) *
      (rawWeight (-(n : ℤ) - 2)).toReal) atTop (𝓝 (2 / Real.pi ^ 2)) := by
  have h := criticalMoment_asymptotic.const_mul (1 / 4 : ℝ)
  convert! h using 1
  · funext n
    rw [rawWeight_negative_spectral]
    ring
  · ring

theorem rawWeight_positive_asymptotic :
    Tendsto (fun n : ℕ => ((n : ℝ) ^ 2 / Real.log n) *
      (rawWeight ((n : ℤ) + 2)).toReal) atTop (𝓝 (2 / Real.pi ^ 2)) := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h := (rawWeight_asymmetry_scaled_tendsto.div_atTop hlog).add
    rawWeight_negative_asymptotic
  norm_num only [zero_add] at h
  convert! h using 1
  funext n
  ring

end CriticalFK.F10
