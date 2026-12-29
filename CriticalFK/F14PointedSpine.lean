import CriticalFK.F14SpineMass

namespace CriticalFK.F14
open scoped ENNReal

/-- The exactly conservative child law obtained from the vertex potential. -/
noncomputable def pointedSpineKernel (p q : ℕ) : ℝ≥0∞ :=
  normalizedPartition p * (vertexPotential q * expectedChildCount p q)

lemma pointedSpineKernel_sum (p : ℕ) : (∑' q, pointedSpineKernel p q) = 1 := by
  simp only [pointedSpineKernel, ENNReal.tsum_mul_left, expectedChildCount_pointed]
  exact ENNReal.mul_inv_cancel (normalizedPartition_ne_zero partition_finite p)
    (normalizedPartition_ne_top p)

lemma pointedSpineKernel_finite (p q : ℕ) : pointedSpineKernel p q ≠ ⊤ := by
  exact ne_top_of_le_ne_top (by rw [pointedSpineKernel_sum]; norm_num)
    (ENNReal.le_tsum q)

lemma pointedSpineKernel_real_hasSum (p : ℕ) :
    HasSum (fun q => (pointedSpineKernel p q).toReal) 1 := by
  have h := ENNReal.hasSum_toReal (show (∑' q, pointedSpineKernel p q) ≠ ⊤ by
    rw [pointedSpineKernel_sum]; norm_num)
  rw [← ENNReal.tsum_toReal_eq (pointedSpineKernel_finite p), pointedSpineKernel_sum] at h
  simpa using h

lemma pointedSpineKernel_test (p : ℕ) (g : ℕ → ℝ≥0∞) :
    (∑' q, pointedSpineKernel p q * g q) =
      normalizedPartition p * segmentChildMoment p (segmentBudget p) p
        (fun q => vertexPotential q * g q) := by
  unfold pointedSpineKernel
  have he (q : ℕ) : normalizedPartition p * (vertexPotential q * expectedChildCount p q) * g q =
      normalizedPartition p * ((vertexPotential q * g q) * expectedChildCount p q) := by ring
  simp_rw [he, ENNReal.tsum_mul_left, expectedChildCount_moment]
  rfl

lemma pointedSpineKernel_zero_bound (p : ℕ) :
    pointedSpineKernel p 0 ≤ normalizedPartition p * (segmentBudget p + 1 : ℕ) := by
  have hz : vertexPotential 0 = 1 := by simp [vertexPotential, normalizedPartition_zero]
  rw [pointedSpineKernel, hz, one_mul]
  apply mul_le_mul_of_nonneg_left _ zero_le
  exact (ENNReal.le_tsum 0).trans (expectedChildCount_total_le p)

lemma spineKernel_pointed_bound (p q : ℕ) (hp : 0 < p) :
    spineKernel p q ≤ (2 * vertexPotential p / diskMeanVolume p) * pointedSpineKernel p q := by
  by_cases hq : 0 < q
  · have hv : diskMeanVolume q ≤ 2 * vertexPotential q := by
      rw [← mean_volume_pointed_identity q]
      exact le_add_right le_rfl
    rw [spineKernel, if_pos ⟨hp, hq⟩, pointedSpineKernel]
    have hc : vertexPotential p * normalizedPartition p = 1 :=
      ENNReal.inv_mul_cancel (normalizedPartition_ne_zero partition_finite p)
        (normalizedPartition_ne_top p)
    calc
      _ ≤ (2 * vertexPotential q / diskMeanVolume p) * expectedChildCount p q :=
        mul_le_mul_of_nonneg_right (ENNReal.div_le_div_right hv _) zero_le
      _ = _ := by
        simp only [div_eq_mul_inv]
        conv_rhs => rw [show 2 * vertexPotential p * (diskMeanVolume p)⁻¹ *
          (normalizedPartition p * (vertexPotential q * expectedChildCount p q)) =
          2 * (vertexPotential p * normalizedPartition p) * (diskMeanVolume p)⁻¹ *
            vertexPotential q * expectedChildCount p q by ring, hc]
        ring
  · simp [spineKernel, hq]

end CriticalFK.F14
