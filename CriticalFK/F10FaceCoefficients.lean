import CriticalFK.F10FaceSeries

/-! The finite diagonal of the face series in terms of the candidate moments. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CriticalFK.F10

@[fun_prop] theorem criticalBase_continuous : Continuous criticalBase := by
  unfold criticalBase
  fun_prop

theorem diskAverage_criticalBase (n : ℕ) :
    diskAverage (fun u => criticalBase u ^ n) = criticalMoment n := rfl

theorem diskAverage_criticalBase_sub (n : ℕ) :
    diskAverage (fun u => criticalBase u ^ n - criticalBase u ^ (n + 1)) =
      criticalMoment n - criticalMoment (n + 1) := by
  rw [diskAverage_sub, diskAverage_criticalBase, diskAverage_criticalBase]
  · exact (diskDensity_continuous.mul (criticalBase_continuous.pow n)).intervalIntegrable _ _
  · exact (diskDensity_continuous.mul (criticalBase_continuous.pow (n + 1))).intervalIntegrable _ _

theorem faceSeriesKernel_diagonal (p n : ℕ) (u v : ℝ) :
    faceSeriesKernel p n u v = ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (1 / 2) ^ (n + 1)) *
        ((criticalBase u ^ (p + k) - criticalBase u ^ (p + k + 1)) *
          criticalBase v ^ (n - k)) := by
  unfold faceSeriesKernel
  rw [show (Real.pi / 2) * u / 2 = (1 - criticalBase u) / 2 by
    unfold criticalBase; ring]
  simp only [div_pow, add_pow, Finset.sum_div, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [pow_add, pow_succ, one_pow]
  field_simp

theorem faceSeriesKernel_doubleAverage (p n : ℕ) :
    doubleDiskAverage (faceSeriesKernel p n) = ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (1 / 2) ^ (n + 1)) *
        ((criticalMoment (p + k) - criticalMoment (p + k + 1)) * criticalMoment (n - k)) := by
  have he : faceSeriesKernel p n = fun u v => ∑ k ∈ Finset.range (n + 1),
      ((n.choose k : ℝ) * (1 / 2) ^ (n + 1)) *
        ((criticalBase u ^ (p + k) - criticalBase u ^ (p + k + 1)) *
          criticalBase v ^ (n - k)) := by
    funext u v
    exact faceSeriesKernel_diagonal p n u v
  rw [he, doubleDiskAverage_sum_continuous]
  · apply Finset.sum_congr rfl
    intro k _
    rw [doubleDiskAverage_smul, doubleDiskAverage_separable,
      diskAverage_criticalBase_sub, diskAverage_criticalBase]
  · intro k
    unfold Function.uncurry
    fun_prop (disch := exact criticalBase_continuous)

end CriticalFK.F10
