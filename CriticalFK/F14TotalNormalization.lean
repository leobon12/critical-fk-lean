import CriticalFK.F14NormalizedCodes
import CriticalFK.F14CriticalBound

namespace CriticalFK.F14
open scoped ENNReal

theorem normalizedCodeWeight_fixed (d : DiskCode) :
    diskLayer normalizedCodeWeight d = normalizedCodeWeight d := by
  cases d <;> rfl

theorem normalizedCodeWeight_sum : (∑' d, normalizedCodeWeight d) = 2 := by
  let S := ∑' d, normalizedCodeWeight d
  have hS : S ≠ ⊤ := ne_top_of_le_ne_top (by simp) normalizedCodeWeight_sum_le
  have he : S = 1 + (4 : ℝ≥0∞)⁻¹ * S ^ 2 := by
    simpa only [normalizedCodeWeight_fixed] using diskLayer_sum normalizedCodeWeight
  have hr := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_add (by simp)
    (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hS)),
    ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv] at hr
  norm_num at hr
  have hreal : S.toReal = 2 := by nlinarith [sq_nonneg (S.toReal - 2)]
  change S = 2
  rw [← ENNReal.ofReal_toReal hS, hreal]
  norm_num

theorem normalizedPartition_as_codes (p : ℕ) :
    normalizedPartition p = ∑' d : DiskCode,
      if d.perimeter = p then normalizedCodeWeight d else 0 := by
  unfold normalizedPartition criticalF
  rw [ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr criticalC_pos.le) _),
    ENNReal.ofReal_pow (inv_nonneg.mpr criticalC_pos.le),
    ENNReal.ofReal_toReal (ne_of_lt (partition_finite p)), partition,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro d
  split_ifs with h
  · rw [normalizedCodeWeight_eq, h]
  · simp

theorem normalizedPartition_sum : (∑' p, normalizedPartition p) = 2 := by
  simp_rw [normalizedPartition_as_codes]
  rw [ENNReal.tsum_comm]
  have he (d : DiskCode) :
      (∑' p, if d.perimeter = p then normalizedCodeWeight d else 0) = normalizedCodeWeight d := by
    rw [tsum_eq_single d.perimeter]
    · simp
    · intro p hp; simp [Ne.symm hp]
  simp only [he, normalizedCodeWeight_sum]

theorem bridgeScale_eq : bridgeScale = (8 : ℝ≥0∞)⁻¹ := by
  rw [bridgeScale, ENNReal.ofReal_pow (inv_nonneg.mpr criticalC_pos.le)]
  exact criticalCinv_ennreal_sq

theorem raw_alphabet_normalized : (∑' a, ENNReal.ofReal (markedRawWeight a)) = 1 := by
  rw [raw_alphabet_sum, normalizedPartition_sum, bridgeScale_eq]
  calc
    (4 : ℝ≥0∞) * 8⁻¹ * 2 = 8⁻¹ * 8 := by ring
    _ = 1 := ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

theorem vertexPotential_harmonic (p : ℕ) (hp : 0 < p) :
    (∑' a, oneStepMass p a *
      (vertexPotential a.child + vertexPotential (a.next p))) = vertexPotential p := by
  simp_rw [weighted_oneStep_potential partition_finite p hp,
    div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [branchCoefficient_sum p hp, raw_alphabet_normalized, one_mul]
  rfl

theorem pointedPartition_bound (p : ℕ) :
    pointedPartition p ≤ ENNReal.ofReal (criticalC ^ p) := by
  have hb := pointedMean_le_superharmonic partition_finite vertexPotential
    (by rw [vertexPotential_zero]) (fun p hp => (vertexPotential_harmonic p hp).le) p
  have hz := ne_of_gt (partition_positive p)
  have ht := ne_of_lt (partition_finite p)
  have he : vertexPotential p * partition p = ENNReal.ofReal (criticalC ^ p) := by
    rw [vertexPotential, normalizedPartition_eq partition_finite p,
      ENNReal.mul_inv (.inl (by simp)) (.inr hz), inv_inv]
    rw [mul_assoc, ENNReal.inv_mul_cancel hz ht, mul_one]
  have hm := mul_le_mul_of_nonneg_right hb (show 0 ≤ partition p from bot_le)
  rwa [ENNReal.div_mul_cancel hz ht, he] at hm

theorem mean_volume_finite (p : ℕ) : diskMeanVolume p < ⊤ :=
  mean_volume_finite_of_pointed p
    (lt_of_le_of_lt (pointedPartition_bound p) ENNReal.ofReal_lt_top)

theorem mean_volume_positive (p : ℕ) (hp : 0 < p) : 0 < diskMeanVolume p :=
  mean_volume_positive_of_partition_finite p hp (partition_finite p)

end CriticalFK.F14
