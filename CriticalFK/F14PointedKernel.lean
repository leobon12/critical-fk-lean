import CriticalFK.F14StoppedPointed
import CriticalFK.F14CodeAggregation

namespace CriticalFK.F14
open scoped ENNReal

/-- The linearized disk recursion, with the exact vertex potential removed. -/
noncomputable def pointedStepCoefficient (p : ℕ) (a : Step) (g : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  if a.Valid p then bridgeScale * (2⁻¹ : ℝ≥0∞) ^ a.exposure *
    (normalizedPartition (a.next p) * g a.child +
      normalizedPartition a.child * g (a.next p)) else 0

lemma weighted_oneStep_test (p : ℕ) (hp : 0 < p) (a : Step) (g : ℕ → ℝ≥0∞) :
    oneStepMass p a * (vertexPotential a.child * g a.child +
      vertexPotential (a.next p) * g (a.next p)) =
      vertexPotential p * pointedStepCoefficient p a g := by
  by_cases ha : a.Valid p
  · rw [oneStepMass_likelihood p hp, if_pos ha,
      ENNReal.ofReal_mul (markedRawWeight_nonneg a),
      ENNReal.ofReal_div_of_pos (criticalF_pos partition_finite p), rawWeight_ennreal ha,
      pointedStepCoefficient, if_pos ha]
    change (bridgeScale * (2⁻¹ : ℝ≥0∞) ^ a.exposure * normalizedPartition a.child *
      (normalizedPartition (a.next p) / normalizedPartition p)) *
      ((normalizedPartition a.child)⁻¹ * g a.child +
        (normalizedPartition (a.next p))⁻¹ * g (a.next p)) = _
    have hx := ENNReal.mul_inv_cancel (normalizedPartition_ne_zero partition_finite a.child)
      (normalizedPartition_ne_top a.child)
    have hy := ENNReal.mul_inv_cancel (normalizedPartition_ne_zero partition_finite (a.next p))
      (normalizedPartition_ne_top (a.next p))
    simp only [div_eq_mul_inv, vertexPotential]
    calc
      _ = (normalizedPartition p)⁻¹ * (bridgeScale * (2⁻¹ : ℝ≥0∞) ^ a.exposure *
          (normalizedPartition (a.next p) *
            (normalizedPartition a.child * (normalizedPartition a.child)⁻¹) * g a.child +
            normalizedPartition a.child *
            (normalizedPartition (a.next p) * (normalizedPartition (a.next p))⁻¹) *
              g (a.next p))) := by ring
      _ = _ := by rw [hx, hy]; ring
  · simp [oneStepMass_likelihood p hp, pointedStepCoefficient, ha]

lemma pointedStepCoefficient_bridge (p : ℕ) (hp : 0 < p) (g : ℕ → ℝ≥0∞) :
    (∑' side, ∑' j, pointedStepCoefficient p (.bridge side j) g) =
      2 * bridgeScale * ∑ j ∈ Finset.range (p - 1),
        normalizedPartition (p - j - 2) * g j := by
  have he (side : Side) (j : ℕ) : pointedStepCoefficient p (.bridge side j) g =
      bridgeScale * (if (Step.bridge side j).Valid p then
        (normalizedPartition (p - j - 2) * g j +
          normalizedPartition (p - (p - j - 2) - 2) * g (p - j - 2)) else 0) := by
    by_cases hv : (Step.bridge side j).Valid p
    · have hj : j + 2 ≤ p := hv.1
      have hi : p - (p - j - 2) - 2 = j := by omega
      simp [pointedStepCoefficient, hv, Step.exposure, Step.child, Step.next, hi]
    · simp [pointedStepCoefficient, hv]
  simp_rw [he, ENNReal.tsum_mul_left]
  rw [bridge_balanced_sum p hp]
  ring

lemma pointedStepCoefficient_face (p : ℕ) (hp : 0 < p) (g : ℕ → ℝ≥0∞) :
    (∑' side, ∑' runs, pointedStepCoefficient p (.face side runs) g) =
      2 * bridgeScale * ∑' k, ∑' j, (F10.nbKernel k j : ℝ≥0∞) *
        (normalizedPartition (p + k - 1) * g j +
          normalizedPartition j * g (p + k - 1)) := by
  have he (side : Side) (runs : List ℕ) : pointedStepCoefficient p (.face side runs) g =
      bridgeScale * (if 0 < runs.length then runWeight runs *
        (normalizedPartition (p + (runs.length - 1) - 1) * g runs.sum +
          normalizedPartition runs.sum * g (p + (runs.length - 1) - 1)) else 0) := by
    by_cases hl : 0 < runs.length
    · have hv : (Step.face side runs).Valid p := by simp [Step.Valid]; omega
      have hi : p + (runs.length - 1) - 1 = p + runs.length - 2 := by omega
      simp only [pointedStepCoefficient, if_pos hv, if_pos hl, Step.exposure,
        Step.child, Step.next, hi, runWeight, mul_assoc]
    · have hv : ¬ (Step.face side runs).Valid p := by simp [Step.Valid]; omega
      simp [pointedStepCoefficient, hv, hl]
  simp_rw [he, ENNReal.tsum_mul_left,
    runWeight_joint_test (fun k j => normalizedPartition (p + k - 1) * g j +
      normalizedPartition j * g (p + k - 1))]
  rw [tsum_side]
  ring

lemma bridgeScale_quarter : 2 * bridgeScale = (4 : ℝ≥0∞)⁻¹ := by
  have he : criticalC⁻¹ ^ 2 = (8 : ℝ)⁻¹ := by
    rw [inv_pow, criticalC_sq]
  rw [bridgeScale, he, ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 8)]
  norm_num only [ENNReal.ofReal_ofNat]
  rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ENNReal.mul_inv (.inl (by norm_num))
    (.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-- Exact pointed one-step operator. The bridge part no longer contains a
balanced-side restriction because both children are included. -/
lemma pointedStepCoefficient_sum (p : ℕ) (hp : 0 < p) (g : ℕ → ℝ≥0∞) :
    (∑' a, pointedStepCoefficient p a g) =
      (4 : ℝ≥0∞)⁻¹ * (∑ j ∈ Finset.range (p - 1), normalizedPartition (p - j - 2) * g j) +
      (4 : ℝ≥0∞)⁻¹ * ∑' k, ∑' j, (F10.nbKernel k j : ℝ≥0∞) *
        (normalizedPartition (p + k - 1) * g j +
          normalizedPartition j * g (p + k - 1)) := by
  rw [tsum_step, pointedStepCoefficient_bridge p hp, pointedStepCoefficient_face p hp,
    bridgeScale_quarter]

lemma pointedStepCoefficient_one (p : ℕ) (hp : 0 < p) :
    (∑' a, pointedStepCoefficient p a (fun _ => 1)) = 1 := by
  have he (a : Step) : pointedStepCoefficient p a (fun _ => 1) = branchCoefficient p a := by
    simp [pointedStepCoefficient, branchCoefficient, add_comm]
  simp_rw [he]
  rw [branchCoefficient_sum p hp, raw_alphabet_normalized]

end CriticalFK.F14
