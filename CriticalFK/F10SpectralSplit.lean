import CriticalFK.F10MomentEstimate
import Mathlib.Analysis.Real.Pi.Bounds

/-! Splitting the spectral moments at the zero of their geometric factor. -/
noncomputable section
open Set MeasureTheory
namespace CriticalFK.F10

def spectralMoment (a : ℝ) (n : ℕ) : ℝ :=
  ∫ u in (0 : ℝ)..1, diskDensity u * (1 - a * u) ^ n

theorem positive_spectral_integral {a : ℝ} (ha : 0 < a) (n : ℕ) :
    (∫ u in (0 : ℝ)..(1 / a), diskDensity u * (1 - a * u) ^ n) =
      (2 / a ^ 2) * positiveMomentCore a n := by
  have hs := intervalIntegral.inv_mul_integral_comp_div
    (a := (0 : ℝ)) (b := 1)
    (f := fun u : ℝ => diskDensity u * (1 - a * u) ^ n) a
  rw [zero_div] at hs
  rw [← hs, ← intervalIntegral.integral_const_mul]
  unfold positiveMomentCore
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  by_cases hx : x = 0
  · simp [hx, diskDensity]
  · dsimp [diskDensity, diskLogKernel]
    rw [Real.log_div hx ha.ne']
    have hax : a * (x / a) = x := by field_simp
    rw [hax]
    field_simp
    ring

theorem spectral_tail_abs_le {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    |∫ u in (1 / a)..(1 : ℝ), diskDensity u * (1 - a * u) ^ n| ≤ (a - 1) ^ n := by
  have ha0 : 0 < a := by linarith
  have haI : 1 / a ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one ha0).mpr ha⟩
  have hmass : (∫ u in (1 / a)..(1 : ℝ), diskDensity u) ≤ 1 := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (diskDensity_continuous.intervalIntegrable (0 : ℝ) (1 / a))
      (diskDensity_continuous.intervalIntegrable (1 / a) 1)
    rw [diskDensity_integral] at hsplit
    have hpos : 0 ≤ ∫ u in (0 : ℝ)..(1 / a), diskDensity u := by
      apply intervalIntegral.integral_nonneg haI.1
      intro u hu
      exact diskDensity_nonneg ⟨hu.1, hu.2.trans haI.2⟩
    linarith
  have hbound : ∀ u ∈ Icc (1 / a) (1 : ℝ),
      ‖diskDensity u * (1 - a * u) ^ n‖ ≤ diskDensity u * (a - 1) ^ n := by
    intro u hu
    have hu0 : 0 ≤ u := haI.1.trans hu.1
    have hau : 1 ≤ a * u := by
      have := (div_le_iff₀ ha0).mp hu.1
      nlinarith
    have hnorm : |1 - a * u| ≤ a - 1 := by
      rw [abs_of_nonpos (by linarith)]
      nlinarith [hu.2]
    rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (diskDensity_nonneg ⟨hu0, hu.2⟩),
      norm_pow, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hnorm n)
      (diskDensity_nonneg ⟨hu0, hu.2⟩)
  calc
    _ = ‖∫ u in (1 / a)..(1 : ℝ), diskDensity u * (1 - a * u) ^ n‖ := by
      rw [Real.norm_eq_abs]
    _ ≤ ∫ u in (1 / a)..(1 : ℝ), diskDensity u * (a - 1) ^ n := by
      apply intervalIntegral.norm_integral_le_of_norm_le haI.2
      · exact Filter.Eventually.of_forall (fun u hu => hbound u ⟨hu.1.le, hu.2⟩)
      · exact (diskDensity_continuous.mul_const _).intervalIntegrable _ _
    _ = (∫ u in (1 / a)..(1 : ℝ), diskDensity u) * (a - 1) ^ n :=
      intervalIntegral.integral_mul_const _ _
    _ ≤ (a - 1) ^ n := by
      simpa using mul_le_mul_of_nonneg_right hmass (pow_nonneg (by linarith) n)

theorem spectralMoment_core_error {a : ℝ} (ha : 1 ≤ a) (n : ℕ) :
    |spectralMoment a n - (2 / a ^ 2) * positiveMomentCore a n| ≤ (a - 1) ^ n := by
  have hc : Continuous (fun u : ℝ => diskDensity u * (1 - a * u) ^ n) :=
    diskDensity_continuous.mul (by fun_prop)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable (0 : ℝ) (1 / a)) (hc.intervalIntegrable (1 / a) 1)
  rw [positive_spectral_integral (by linarith : 0 < a)] at hsplit
  change |(∫ u in (0 : ℝ)..1, diskDensity u * (1 - a * u) ^ n) - _| ≤ _
  rw [← hsplit, add_sub_cancel_left]
  exact spectral_tail_abs_le ha n

theorem criticalMoment_core_error (n : ℕ) :
    |criticalMoment n - (8 / Real.pi ^ 2) * positiveMomentCore (Real.pi / 2) n| ≤
      (Real.pi / 2 - 1) ^ n := by
  have h := spectralMoment_core_error (a := Real.pi / 2) (by linarith [Real.pi_gt_three]) n
  convert h using 1 <;> unfold spectralMoment criticalMoment
  congr 2
  ring

end CriticalFK.F10
