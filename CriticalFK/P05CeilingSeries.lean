import CriticalFK.P05CeilingScale

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace CriticalFK.P05

def ceilingWeight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1) ^ (3 / 2 : ℝ)
lemma ceilingWeight_nonneg (n : ℕ) : 0 ≤ ceilingWeight n := by
  dsimp [ceilingWeight]
  positivity
lemma summable_ceilingWeight : Summable ceilingWeight := by
  have hs := (Real.summable_one_div_nat_add_rpow 1 (3 / 2)).2 (by norm_num)
  apply hs.congr
  intro n
  simp [ceilingWeight, abs_of_pos (show 0 < (n : ℝ) + 1 by positivity)]

lemma ceiling_density (n : ℕ) (L : ℝ) :
    (Real.sqrt (2 * Real.pi * (ceilingTime n : ℝ)))⁻¹ *
      (2 * L / (ceilingTime n : ℝ)) =
      (2 / (Real.sqrt (2 * Real.pi * Real.log 2) * Real.log 2)) * L * ceilingWeight n := by
  have hp : 0 < (n : ℝ) + 1 := by positivity
  have hw : ((n : ℝ) + 1) ^ (3 / 2 : ℝ) =
      Real.sqrt ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
      Real.rpow_add hp, Real.rpow_one, ← Real.sqrt_eq_rpow]
  change (Real.sqrt (2 * Real.pi * (((n : ℝ) + 1) * Real.log 2)))⁻¹ *
    (2 * L / (((n : ℝ) + 1) * Real.log 2)) = _
  unfold ceilingWeight
  rw [show 2 * Real.pi * (((n : ℝ) + 1) * Real.log 2) =
      (2 * Real.pi * Real.log 2) * ((n : ℝ) + 1) by ring,
    Real.sqrt_mul (by positivity), hw]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end CriticalFK.P05
