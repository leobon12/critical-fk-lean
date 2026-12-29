import CriticalFK.F10DiskAverage
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Dominated series under the spectral average. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CriticalFK.F10

theorem diskAverage_hasSum_of_dominated {F B : ℕ → ℝ → ℝ} {f b : ℝ → ℝ}
    (hF : ∀ n, Measurable (F n))
    (hbound : ∀ n, ∀ u ∈ Ioc (0 : ℝ) 1, |F n u| ≤ B n u)
    (hB : ∀ u ∈ Ioc (0 : ℝ) 1, HasSum (fun n => B n u) (b u))
    (hb : IntervalIntegrable (fun u => diskDensity u * b u) volume 0 1)
    (hlim : ∀ u ∈ Ioc (0 : ℝ) 1, HasSum (fun n => F n u) (f u)) :
    HasSum (fun n => diskAverage (F n)) (diskAverage f) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (bound := fun n u => diskDensity u * B n u)
  · intro n
    exact (diskDensity_continuous.measurable.mul (hF n)).aestronglyMeasurable
  · intro n
    filter_upwards [] with u hu
    have hu' : u ∈ Ioc (0 : ℝ) 1 := by simpa using hu
    have hd := diskDensity_nonneg ⟨hu'.1.le, hu'.2⟩
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hd] using
      mul_le_mul_of_nonneg_left (hbound n u hu') hd
  · filter_upwards [] with u hu
    exact ((hB u (by simpa using hu)).mul_left (diskDensity u)).summable
  · apply hb.congr
    intro u hu
    exact ((hB u (by simpa using hu)).mul_left (diskDensity u)).tsum_eq.symm
  · filter_upwards [] with u hu
    exact (hlim u (by simpa using hu)).mul_left (diskDensity u)

end CriticalFK.F10
