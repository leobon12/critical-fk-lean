import CriticalFK.P41Weight

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P41
open S31 MoT.S04L1

lemma pKill_factor (δ t R y : ℝ) (ht : 0 < t) :
    pKill 1 δ t R y = (Real.sqrt (2 * Real.pi * t))⁻¹ *
      Real.exp (-((y - R) - δ * t) ^ 2 / (2 * t)) *
        (1 - Real.exp (-2 * R * y / t)) := by
  have h1 : (δ * (y - R) - δ ^ 2 * t / 2) + (-(y - R) ^ 2 / (2 * t)) =
      -((y - R) - δ * t) ^ 2 / (2 * t) := by field_simp; ring
  have h2 : (δ * (y - R) - δ ^ 2 * t / 2) + (-(y + R) ^ 2 / (2 * t)) =
      -((y - R) - δ * t) ^ 2 / (2 * t) + (-2 * R * y / t) := by
    field_simp
    ring
  unfold pKill gKer
  simp only [one_mul, div_one, mul_one]
  rw [mul_sub, mul_left_comm (Real.exp _) _ (Real.exp _),
    mul_left_comm (Real.exp _) _ (Real.exp _), mul_assoc, mul_assoc,
    ← Real.exp_add, ← Real.exp_add, h1, h2, Real.exp_add]
  ring

lemma pKill_uniform_bound (δ : ℝ) {t R y : ℝ} (ht : 0 < t) (hR : 0 < R) (hy : 0 < y) :
    0 ≤ pKill 1 δ t R y ∧
      pKill 1 δ t R y ≤ 2 * R * y / (t * Real.sqrt (2 * Real.pi * t)) := by
  rw [pKill_factor δ t R y ht]
  have he : Real.exp (-2 * R * y / t) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [mul_pos hR hy]) ht.le)
  have hb : 0 ≤ 1 - Real.exp (-2 * R * y / t) := sub_nonneg.mpr he
  have he' : Real.exp (-((y - R) - δ * t) ^ 2 / (2 * t)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  have hb' : 1 - Real.exp (-2 * R * y / t) ≤ 2 * R * y / t := by
    have := Real.add_one_le_exp (-2 * R * y / t)
    rw [show -2 * R * y / t = -(2 * R * y / t) by ring] at this ⊢
    linarith
  constructor
  · positivity
  · calc
      _ ≤ (Real.sqrt (2 * Real.pi * t))⁻¹ * (2 * R * y / t) := by
        have hprod := mul_le_mul he' hb' hb (by norm_num : (0 : ℝ) ≤ 1)
        simpa only [one_mul, mul_assoc] using
          mul_le_mul_of_nonneg_left hprod (inv_nonneg.mpr (Real.sqrt_nonneg _))
      _ = _ := by ring

end CriticalFK.P41
