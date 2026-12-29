import CriticalFK.F10SpectralSplit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Absolute summation and normalization of the spectral candidate. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CriticalFK.F10

theorem disk_geometric_hasSum {a u : ℝ} (ha : 0 < a) (ha2 : a < 2)
    (hu : 0 < u) (hu1 : u ≤ 1) :
    HasSum (fun n : ℕ => diskDensity u * (1 - a * u) ^ n)
      ((2 / a) * diskLogKernel u) := by
  have hmul : a * u < 2 := (mul_le_of_le_one_right ha.le hu1).trans_lt ha2
  have hnorm : |1 - a * u| < 1 := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
  convert (hasSum_geometric_of_abs_lt_one hnorm).mul_left (diskDensity u) using 1
  · rfl
  · simp only [diskDensity]
    field_simp
    ring

theorem spectral_geometric_majorant {a u : ℝ} (ha : 1 ≤ a) (ha2 : a < 2)
    (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    |1 - a * u| ≤ 1 - (2 - a) * u ∧ 0 ≤ 1 - (2 - a) * u := by
  have hab : 0 ≤ 2 - a := by linarith
  have hbu : (2 - a) * u ≤ 1 :=
    (mul_le_of_le_one_right hab hu1).trans (by linarith)
  constructor
  · apply abs_le.mpr
    constructor <;> nlinarith
  · linarith

theorem spectralMoment_hasSum {a : ℝ} (ha : 1 ≤ a) (ha2 : a < 2) :
    HasSum (spectralMoment a) (Real.pi / a) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < 2 - a := by linarith
  have hb2 : 2 - a < 2 := by linarith
  let B : ℕ → ℝ → ℝ := fun n u => diskDensity u * (1 - (2 - a) * u) ^ n
  have hBsum : ∀ u ∈ Ioc (0 : ℝ) 1,
      HasSum (fun n => B n u) ((2 / (2 - a)) * diskLogKernel u) :=
    fun u hu => disk_geometric_hasSum hb0 hb2 hu.1 hu.2
  have hBint : IntervalIntegrable (fun u => ∑' n, B n u) volume 0 1 := by
    apply (diskLogKernel_intervalIntegrable.const_mul (2 / (2 - a))).congr
    intro u hu
    have hu' : u ∈ Ioc (0 : ℝ) 1 := by simpa using hu
    exact (hBsum u hu').tsum_eq.symm
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := 1)
    (F := fun n u => diskDensity u * (1 - a * u) ^ n)
    (f := fun u => (2 / a) * diskLogKernel u) B
    (fun n => (diskDensity_continuous.mul (by fun_prop)).aestronglyMeasurable)
    (fun n => Filter.Eventually.of_forall (fun u hu => by
      have hu' : u ∈ Ioc (0 : ℝ) 1 := by simpa using hu
      have hD := diskDensity_nonneg ⟨hu'.1.le, hu'.2⟩
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hD, norm_pow, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (spectral_geometric_majorant ha ha2 hu'.1.le hu'.2).1 n)
        hD))
    (Filter.Eventually.of_forall (fun u hu => (hBsum u (by simpa using hu)).summable))
    hBint
    (Filter.Eventually.of_forall (fun u hu => by
      have hu' : u ∈ Ioc (0 : ℝ) 1 := by simpa using hu
      exact disk_geometric_hasSum ha0 ha2 hu'.1 hu'.2))
  rw [intervalIntegral.integral_const_mul, diskLogKernel_integral] at h
  have heq : 2 / a * (Real.pi / 2) = Real.pi / a := by ring
  rw [heq] at h
  exact h

theorem criticalMoment_hasSum : HasSum criticalMoment 2 := by
  have h := spectralMoment_hasSum
    (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi / 2)
    (by linarith [Real.pi_lt_four] : Real.pi / 2 < 2)
  convert h using 1
  · rfl
  · field_simp [Real.pi_ne_zero]

end CriticalFK.F10
