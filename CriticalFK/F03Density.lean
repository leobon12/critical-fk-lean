import CriticalFK.F03Mass

noncomputable section
open Real Set

namespace CriticalFK.F03

/-- The candidate density has exactly the regularity and sign required on the cut. -/
theorem explicit_density_properties {A B : ℝ} (hA : 0 < A) (hAB : A < B) :
    Continuous (inversionDensity A B) ∧ inversionDensity A B A = 0 ∧
      inversionDensity A B B = 0 ∧ ∀ t ∈ Ioo A B, 0 < inversionDensity A B t := by
  refine ⟨inversionDensity_continuous hA hAB, ?_, ?_, ?_⟩
  · simp [inversionDensity, cutRoot]
  · simp [inversionDensity, cutRoot]
  · intro t ht
    have hu := arcSqrt_continuous A B
    have hp : ∀ θ, 0 < arcSqrt A B θ + sqrt t := fun θ =>
      add_pos_of_pos_of_nonneg (arcSqrt_pos hA hAB.le θ) (sqrt_nonneg t)
    have hk : Continuous (fun θ => 1 / (arcSqrt A B θ + sqrt t)) :=
      continuous_const.div (hu.add continuous_const) (fun θ => ne_of_gt (hp θ))
    have hbound : 1 / (sqrt B + sqrt t) ≤
        angleAverage (fun θ => 1 / (arcSqrt A B θ + sqrt t)) := by
      rw [← angleAverage_const (1 / (sqrt B + sqrt t))]
      apply angleAverage_mono continuous_const hk
      intro θ _
      apply one_div_le_one_div_of_le (hp θ)
      linarith [arcSqrt_upper hA.le hAB.le θ]
    have hlow : 0 < 1 / (sqrt B + sqrt t) := one_div_pos.mpr
      (add_pos_of_pos_of_nonneg (sqrt_pos.mpr (hA.trans hAB)) (sqrt_nonneg t))
    apply mul_pos _ (hlow.trans_le hbound)
    exact div_pos (sqrt_pos.mpr (mul_pos (sub_pos.mpr ht.1) (sub_pos.mpr ht.2)))
      (mul_pos (by norm_num) pi_pos)

/-- Exact normalization of the candidate density, independent of Hilbert inversion. -/
theorem explicit_normalization_iff {A B c : ℝ} (hA : 0 < A) (hAB : A < B)
    (hmean : moment A B 1 = c) :
    densityMass A B (inversionDensity A B) = 1 ↔
      c ^ 2 - A * B * moment A B (-1) ^ 2 = 8 := by
  rw [inversion_density_mass hA hAB, hmean]
  constructor <;> intro h <;> linarith

end CriticalFK.F03
