import CriticalFK.F14PointedBound
import CriticalFK.F14AlphabetSums

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def normalizedPartition (p : ℕ) : ℝ≥0∞ := ENNReal.ofReal (criticalF p)
noncomputable def vertexPotential (p : ℕ) : ℝ≥0∞ := (normalizedPartition p)⁻¹
noncomputable def bridgeScale : ℝ≥0∞ := ENNReal.ofReal (criticalC⁻¹ ^ 2)

noncomputable def branchCoefficient (p : ℕ) (a : Step) : ℝ≥0∞ :=
  if a.Valid p then bridgeScale * (2⁻¹ : ℝ≥0∞) ^ a.exposure *
    (normalizedPartition a.child + normalizedPartition (a.next p)) else 0

theorem normalizedPartition_ne_zero (hf : ∀ p, partition p < ⊤) (p : ℕ) :
    normalizedPartition p ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (criticalF_pos hf p))

theorem normalizedPartition_ne_top (p : ℕ) : normalizedPartition p ≠ ⊤ :=
  ENNReal.ofReal_ne_top

theorem normalizedPartition_zero : normalizedPartition 0 = 1 := by
  simp [normalizedPartition, criticalF, partition_zero]

theorem normalizedPartition_eq (hf : ∀ p, partition p < ⊤) (p : ℕ) :
    normalizedPartition p = (ENNReal.ofReal (criticalC ^ p))⁻¹ * partition p := by
  unfold normalizedPartition criticalF
  rw [ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr criticalC_pos.le) _),
    ENNReal.ofReal_toReal (ne_of_lt (hf p)),
    inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos criticalC_pos p)]

theorem vertexPotential_zero : vertexPotential 0 = 1 := by
  simp [vertexPotential, normalizedPartition_zero]

theorem rawWeight_ennreal {p : ℕ} {a : Step} (ha : a.Valid p) :
    ENNReal.ofReal (markedRawWeight a) = bridgeScale *
      (2⁻¹ : ℝ≥0∞) ^ a.exposure * normalizedPartition a.child := by
  rw [markedRawWeight_exposure ha,
    ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (pow_nonneg (by norm_num) _)),
    ENNReal.ofReal_mul (sq_nonneg _)]
  have hh : ENNReal.ofReal ((1 / 2 : ℝ) ^ a.exposure) =
      (2⁻¹ : ℝ≥0∞) ^ a.exposure := by
    rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    congr 1
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [hh]
  rfl

theorem weighted_oneStep_potential (hf : ∀ p, partition p < ⊤)
    (p : ℕ) (hp : 0 < p) (a : Step) :
    oneStepMass p a * (vertexPotential a.child + vertexPotential (a.next p)) =
      branchCoefficient p a / normalizedPartition p := by
  by_cases ha : a.Valid p
  · rw [oneStepMass_likelihood p hp, if_pos ha,
      ENNReal.ofReal_mul (markedRawWeight_nonneg a),
      ENNReal.ofReal_div_of_pos (criticalF_pos hf p), rawWeight_ennreal ha,
      branchCoefficient, if_pos ha]
    change (bridgeScale * (2⁻¹ : ℝ≥0∞) ^ a.exposure * normalizedPartition a.child *
      (normalizedPartition (a.next p) / normalizedPartition p)) *
      ((normalizedPartition a.child)⁻¹ + (normalizedPartition (a.next p))⁻¹) = _
    have hx := ENNReal.mul_inv_cancel (normalizedPartition_ne_zero hf a.child)
      (normalizedPartition_ne_top a.child)
    have hy := ENNReal.mul_inv_cancel (normalizedPartition_ne_zero hf (a.next p))
      (normalizedPartition_ne_top (a.next p))
    simp only [div_eq_mul_inv]
    calc
      _ = bridgeScale * (2⁻¹ : ℝ≥0∞) ^ a.exposure *
          (normalizedPartition (a.next p) *
            (normalizedPartition a.child * (normalizedPartition a.child)⁻¹) +
            normalizedPartition a.child *
            (normalizedPartition (a.next p) * (normalizedPartition (a.next p))⁻¹)) *
          (normalizedPartition p)⁻¹ := by ring
      _ = _ := by rw [hx, hy]; ring
  · simp [oneStepMass_likelihood p hp, branchCoefficient, ha]

end CriticalFK.F14
