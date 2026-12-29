import CriticalFK.F10DiskDensity

/-! Exact polynomial moments of the logarithmic spectral density. -/
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace CriticalFK.F10

def logMoment (n : ℕ) : ℝ := ∫ u in (0 : ℝ)..1, u ^ n * diskLogKernel u

theorem logMoment_integrable (n : ℕ) :
    IntervalIntegrable (fun u : ℝ => u ^ n * diskLogKernel u) volume 0 1 :=
  diskLogKernel_intervalIntegrable.continuousOn_mul (by fun_prop)

theorem logMoment_zero : logMoment 0 = Real.pi / 2 := by
  simpa [logMoment] using diskLogKernel_integral

theorem logMoment_one : logMoment 1 = 1 / 2 := by
  have h := diskDensity_integral
  simp only [diskDensity, mul_assoc, intervalIntegral.integral_const_mul] at h
  simpa [logMoment] using (show (∫ u in (0 : ℝ)..1, u * diskLogKernel u) = 1 / 2 by
    linarith)

def logMomentPrimitive (n : ℕ) (u : ℝ) : ℝ :=
  u ^ (n + 3) * diskLogKernel u -
    ((n + 1 : ℝ) / (n + 2)) * (u ^ (n + 1) * diskLogKernel u) -
    (u ^ (n + 1) * Real.sqrt (1 - u ^ 2)) / (n + 2)

theorem logMomentPrimitive_continuous (n : ℕ) : Continuous (logMomentPrimitive n) := by
  have h (k : ℕ) : Continuous (fun u : ℝ => u ^ (k + 1) * diskLogKernel u) := by
    convert (continuous_id.pow k).mul continuous_u_diskLogKernel using 1
    funext u
    simp [pow_succ, mul_assoc]
  exact ((h (n + 2)).sub ((h n).const_mul _)).sub (by fun_prop)

theorem hasDerivAt_pow_logKernel (n : ℕ) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun u : ℝ => u ^ (n + 1) * diskLogKernel u)
      ((n + 1 : ℝ) * u ^ n * diskLogKernel u -
        u ^ n / Real.sqrt (1 - u ^ 2)) u := by
  convert! ((hasDerivAt_id u).pow (n + 1)).mul (hasDerivAt_diskLogKernel hu hu1)
    using 1 <;> simp
  rw [pow_succ]
  field_simp
  ring

theorem hasDerivAt_logMomentPrimitive (n : ℕ) {u : ℝ} (hu : 0 < u) (hu1 : u < 1) :
    HasDerivAt (logMomentPrimitive n)
      ((n + 3 : ℝ) * (u ^ (n + 2) * diskLogKernel u) -
        ((n + 1 : ℝ) ^ 2 / (n + 2)) * (u ^ n * diskLogKernel u)) u := by
  have hs : 0 < Real.sqrt (1 - u ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
  have h := ((hasDerivAt_pow_logKernel (n + 2) hu hu1).sub
    ((hasDerivAt_pow_logKernel n hu hu1).const_mul ((n + 1 : ℝ) / (n + 2)))).sub
    ((((hasDerivAt_id u).pow (n + 1)).mul (hasDerivAt_disk_sqrt hu hu1)).div_const
      (n + 2 : ℝ))
  convert! h using 1
  simp only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.add_sub_cancel, mul_one,
    id_eq, Pi.pow_apply, Pi.mul_apply]
  rw [show (n : ℝ) + 2 + 1 = n + 3 by ring]
  simp only [pow_succ]
  field_simp
  ring_nf
  rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - u ^ 2)]
  ring

theorem logMoment_recurrence (n : ℕ) :
    logMoment (n + 2) = ((n + 1 : ℝ) ^ 2 / ((n + 2) * (n + 3))) * logMoment n := by
  have hI := ((logMoment_integrable (n + 2)).const_mul (n + 3 : ℝ)).sub
    ((logMoment_integrable n).const_mul ((n + 1 : ℝ) ^ 2 / (n + 2)))
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    (logMomentPrimitive_continuous n).continuousOn
    (fun u hu => hasDerivAt_logMomentPrimitive n hu.1 hu.2) hI
  rw [intervalIntegral.integral_sub ((logMoment_integrable (n + 2)).const_mul _)
    ((logMoment_integrable n).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  simp [logMomentPrimitive, diskLogKernel] at h
  change (n + 3 : ℝ) * logMoment (n + 2) -
    ((n + 1 : ℝ) ^ 2 / (n + 2)) * logMoment n = 0 at h
  have hn : (n + 3 : ℝ) ≠ 0 := by positivity
  apply (mul_left_cancel₀ hn)
  field_simp at h ⊢
  nlinarith [h]

theorem diskDensity_monomial (n : ℕ) :
    (∫ u in (0 : ℝ)..1, diskDensity u * u ^ n) = 2 * logMoment (n + 1) := by
  rw [logMoment, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u _
  simp only [diskDensity, pow_succ]
  ring

theorem criticalMoment_polynomial (n : ℕ) :
    criticalMoment n = ∑ k ∈ Finset.range (n + 1),
      (n.choose k : ℝ) * (-(Real.pi / 2)) ^ k * (2 * logMoment (k + 1)) := by
  have heq : (fun u : ℝ => diskDensity u * (1 - (Real.pi / 2) * u) ^ n) =
      fun u : ℝ => ∑ k ∈ Finset.range (n + 1),
        ((n.choose k : ℝ) * (-(Real.pi / 2)) ^ k) * (diskDensity u * u ^ k) := by
    funext u
    rw [show 1 - (Real.pi / 2) * u = -(Real.pi / 2) * u + 1 by ring,
      add_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [mul_pow, one_pow, mul_one]
    ring
  unfold criticalMoment
  rw [heq, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul, diskDensity_monomial]
  · intro k _
    exact ((diskDensity_continuous.mul (continuous_id.pow k)).const_mul _).intervalIntegrable _ _

end CriticalFK.F10
