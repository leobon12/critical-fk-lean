import CriticalFK.F11Records

namespace CriticalFK.F11

/-- The growth interface is inhabited by the exact dyadic model. -/
theorem dyadic_lowerGrowth (ξ : ℝ) :
    LowerGrowth (fun j => (2 : ℝ) ^ (ξ * (j : ℝ))) ξ := by
  intro σ _hσ hσξ
  refine ⟨1, zero_lt_one, 0, ?_⟩
  intro j _hj
  rw [one_mul]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  exact mul_le_mul_of_nonneg_right hσξ.le (Nat.cast_nonneg j)

/-- At exact dyadic scales the paper's offset bound is an equality,
including the zero offset and the earliest admissible index. -/
theorem dyadic_record_ratio (ξ : ℝ) {i j : ℕ} (hi : i ≤ j) :
    (2 : ℝ) ^ (ξ * ((j - i : ℕ) : ℝ)) / (2 : ℝ) ^ (ξ * (j : ℝ)) =
      shellWeight ξ i := by
  rw [← Real.rpow_sub (by norm_num), Nat.cast_sub hi, shellWeight]
  congr 1
  ring

#print axioms dyadic_lowerGrowth
#print axioms dyadic_record_ratio

end CriticalFK.F11
