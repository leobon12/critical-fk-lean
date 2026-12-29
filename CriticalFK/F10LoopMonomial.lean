import CriticalFK.F10LoopAverage

/-! The weak loop equation for odd monomials. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CriticalFK.F10

def diskLoopResidual (f d : ℝ → ℝ) : ℝ :=
  diskAverage (fun u => (1 - (Real.pi / 2) * u) * f u) -
    (1 / (4 * Real.pi)) * doubleDiskAverage (loopKernel f d)

theorem diskAverage_monomial (n : ℕ) :
    diskAverage (fun u => u ^ n) = 2 * logMoment (n + 1) :=
  diskDensity_monomial n

theorem diskAverage_affine_monomial (n : ℕ) :
    diskAverage (fun u => (1 - (Real.pi / 2) * u) * u ^ n) =
      2 * logMoment (n + 1) - Real.pi * logMoment (n + 2) := by
  have he : (fun u : ℝ => (1 - (Real.pi / 2) * u) * u ^ n) =
      fun u => u ^ n - (Real.pi / 2) * u ^ (n + 1) := by
    funext u; rw [pow_succ]; ring
  rw [he, diskAverage_sub, diskAverage_smul, diskAverage_monomial, diskAverage_monomial]
  · ring
  · exact (diskDensity_continuous.mul (continuous_id.pow n)).intervalIntegrable _ _
  · exact (diskDensity_continuous.mul ((continuous_id.pow (n + 1)).const_mul _)).intervalIntegrable _ _

theorem doubleDiskAverage_odd_monomial (n : ℕ) :
    doubleDiskAverage (loopKernel (fun x => x ^ (2 * n + 1))
      (fun x => (2 * n + 1) * x ^ (2 * n))) =
      -8 * ∑ k ∈ Finset.range n, logMoment (2 * (k + 1)) * logMoment (2 * (n - k)) := by
  have he : doubleDiskAverage (loopKernel (fun x => x ^ (2 * n + 1))
      (fun x => (2 * n + 1) * x ^ (2 * n))) =
      doubleDiskAverage (fun u v => -2 * ∑ k ∈ Finset.range n,
        u ^ (2 * k + 1) * v ^ (2 * (n - 1 - k) + 1)) := by
    apply doubleDiskAverage_congr
    intro u hu v hv
    rw [loopKernel_odd_monomial n hu.1 hv.1, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    simp only [pow_succ, pow_mul]
    ring
  rw [he, doubleDiskAverage_smul, doubleDiskAverage_sum (M := fun _ => 1)]
  · simp only [doubleDiskAverage_separable, diskAverage_monomial, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k < n := Finset.mem_range.mp hk
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      show 2 * (n - 1 - k) + 1 + 1 = 2 * (n - k) by omega]
    ring
  · intro k _
    exact (measurable_fst.pow_const _).mul (measurable_snd.pow_const _)
  · intro k _ u hu v hv
    rw [abs_mul, abs_of_nonneg (pow_nonneg hu.1.le _),
      abs_of_nonneg (pow_nonneg hv.1.le _)]
    exact mul_le_one₀ (pow_le_one₀ hu.1.le hu.2) (pow_nonneg hv.1.le _)
      (pow_le_one₀ hv.1.le hv.2)

theorem diskLoopResidual_odd_monomial (n : ℕ) :
    diskLoopResidual (fun x => x ^ (2 * n + 1))
      (fun x => (2 * n + 1) * x ^ (2 * n)) = 0 := by
  rw [diskLoopResidual, diskAverage_affine_monomial, doubleDiskAverage_odd_monomial,
    show 2 * n + 1 + 1 = 2 * n + 2 by omega,
    show 2 * n + 1 + 2 = 2 * n + 3 by omega, logMoment_loop_identity]
  ring

end CriticalFK.F10
