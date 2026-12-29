import CriticalFK.F03DensityTotalIntegral
import CriticalFK.F03QuadraticDensityIntegral
import CriticalFK.F03Density

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology

namespace CriticalFK.F03

lemma disk_moment_expansion {A B c : ℝ} (hA : 0 < A) (hAB : A < B) :
    diskMoment A B c 1 = c * densityMass A B (inversionDensity A B) -
      (∫ t in A..B, inversionDensity A B t) / 2 ∧
    diskMoment A B c 2 = c ^ 2 * densityMass A B (inversionDensity A B) -
      c * (∫ t in A..B, inversionDensity A B t) + diskMoment A B 0 2 := by
  have hu (t : ℝ) (ht : t ∈ Icc A B) : 0 < sqrt t := sqrt_pos.mpr (hA.trans_le ht.1)
  have hr := inversionDensity_continuous hA hAB
  have h0 : ContinuousOn (fun t => inversionDensity A B t / (2 * sqrt t)) (Icc A B) :=
    hr.continuousOn.div (continuous_const.mul continuous_sqrt).continuousOn
      (fun t ht => mul_ne_zero (by norm_num) (hu t ht).ne')
  have h2 : ContinuousOn (fun t => (0 - sqrt t) ^ 2 * inversionDensity A B t / (2 * sqrt t))
      (Icc A B) := by
    exact (((continuous_const.sub continuous_sqrt).pow 2).mul hr).continuousOn.div
      (continuous_const.mul continuous_sqrt).continuousOn
      (fun t ht => mul_ne_zero (by norm_num) (hu t ht).ne')
  have hi0 := h0.intervalIntegrable_of_Icc (μ := volume) hAB.le
  have hir := hr.intervalIntegrable (μ := volume) A B
  have hi2 := h2.intervalIntegrable_of_Icc (μ := volume) hAB.le
  constructor
  · unfold diskMoment densityMass
    calc
      _ = ∫ t in A..B, c * (inversionDensity A B t / (2 * sqrt t)) - inversionDensity A B t / 2 := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hAB.le]
        intro t ht
        simp only [pow_one]
        field_simp [(hu t ht).ne'] <;> ring
      _ = _ := by
        rw [intervalIntegral.integral_sub (hi0.const_mul c) (hir.div_const 2),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  · unfold diskMoment densityMass
    calc
      _ = ∫ t in A..B, (c ^ 2 * (inversionDensity A B t / (2 * sqrt t)) -
          c * inversionDensity A B t) + (0 - sqrt t) ^ 2 * inversionDensity A B t / (2 * sqrt t) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hAB.le]
        intro t ht
        field_simp [(hu t ht).ne'] <;> ring
      _ = _ := by
        rw [intervalIntegral.integral_add ((hi0.const_mul (c ^ 2)).sub (hir.const_mul c)) hi2,
          intervalIntegral.integral_sub (hi0.const_mul (c ^ 2)) (hir.const_mul c),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Closed formulas avoid moving-endpoint differentiation and give explicit analytic continuations. -/
theorem disk_moments_closed_form {A B c : ℝ} (hA : 0 < A) (hAB : A < B)
    (hmean : moment A B 1 = c) (hnorm : c ^ 2 - A * B * moment A B (-1) ^ 2 = 8) :
    diskMoment A B c 1 = c + (c * moment A B 2 - moment A B 3) / 4 ∧
    diskMoment A B c 2 = c ^ 2 + (c ^ 2 * moment A B 2 - c * moment A B 3) / 4 := by
  have hm := (explicit_normalization_iff hA hAB hmean).mpr hnorm
  obtain ⟨h1, h2⟩ := disk_moment_expansion (c := c) hA hAB
  rw [hm, inversionDensity_total_integral hA hAB, hmean] at h1
  rw [hm, inversionDensity_total_integral hA hAB, diskMoment_zero_two hA hAB, hmean] at h2
  constructor <;> linarith

end CriticalFK.F03
