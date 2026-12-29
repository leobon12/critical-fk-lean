import CriticalFK.F14BranchSums
import CriticalFK.F14RawLaw

namespace CriticalFK.F14
open Filter
open scoped Topology ENNReal

theorem raw_bridge_sum (side : Side) :
    (∑' j, ENNReal.ofReal (markedRawWeight (.bridge side j))) =
      bridgeScale * ∑' j, normalizedPartition j := by
  simp only [markedRawWeight, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.tsum_mul_left, bridgeScale, normalizedPartition]

theorem raw_face_sum (side : Side) :
    (∑' runs, ENNReal.ofReal (markedRawWeight (.face side runs))) =
      bridgeScale * ∑' j, normalizedPartition j := by
  rw [tsum_list_cons _ (by simp [markedRawWeight])]
  have he (n : ℕ) (ns : List ℕ) :
      ENNReal.ofReal (markedRawWeight (.face side (n :: ns))) =
        bridgeScale * runWeight (n :: ns) * normalizedPartition (n + ns.sum) := by
    have hv : (Step.face side (n :: ns)).Valid 1 := by
      simp [Step.Valid]; omega
    rw [rawWeight_ennreal hv]
    rfl
  simp_rw [he, mul_assoc, ENNReal.tsum_mul_left, runWeight_sum_test]

theorem raw_alphabet_sum : (∑' a, ENNReal.ofReal (markedRawWeight a)) =
    4 * bridgeScale * ∑' j, normalizedPartition j := by
  rw [tsum_step]
  simp_rw [raw_bridge_sum, raw_face_sum]
  rw [tsum_side]
  ring

theorem ennreal_prefix_tail (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ j ∈ Finset.range n, f j) + (∑' k, f (k + n)) = ∑' j, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := tsum_eq_zero_add' (f := fun k => f (k + n)) ENNReal.summable
    simp only [zero_add, Nat.add_assoc] at ht
    rw [Nat.add_comm 1 n] at ht
    rw [Finset.sum_range_succ, add_assoc, ← ht]
    exact ih

theorem branchCoefficient_sum (p : ℕ) (hp : 0 < p) :
    (∑' a, branchCoefficient p a) = ∑' a, ENNReal.ofReal (markedRawWeight a) := by
  rw [tsum_step, branch_bridge_sum p hp, branch_face_sum p hp, raw_alphabet_sum]
  have hidx (k : ℕ) : p + k - 1 = k + (p - 1) := by omega
  simp_rw [hidx]
  have ht := ennreal_prefix_tail normalizedPartition (p - 1)
  calc
    _ = 2 * bridgeScale *
        ((∑ j ∈ Finset.range (p - 1), normalizedPartition j) +
          ∑' k, normalizedPartition (k + (p - 1))) +
        2 * bridgeScale * ∑' j, normalizedPartition j := by ring
    _ = _ := by rw [ht]; ring

theorem vertexPotential_superharmonic
    (ha : Tendsto (fun p : ℕ => criticalF p / logProfile p) atTop (𝓝 1))
    (hf : ∀ p, partition p < ⊤) (p : ℕ) (hp : 0 < p) :
    (∑' a, oneStepMass p a *
      (vertexPotential a.child + vertexPotential (a.next p))) ≤ vertexPotential p := by
  simp_rw [weighted_oneStep_potential hf p hp, div_eq_mul_inv, ENNReal.tsum_mul_right]
  rw [branchCoefficient_sum p hp]
  exact (mul_le_mul_of_nonneg_right (markedRawWeight_sum_le_one ha) bot_le).trans_eq
    (one_mul _)

theorem pointedPartition_bound_of_partition
    (ha : Tendsto (fun p : ℕ => criticalF p / logProfile p) atTop (𝓝 1))
    (hf : ∀ p, partition p < ⊤) (p : ℕ) :
    pointedPartition p ≤ ENNReal.ofReal (criticalC ^ p) := by
  have hb := pointedMean_le_superharmonic hf vertexPotential
    (by rw [vertexPotential_zero]) (vertexPotential_superharmonic ha hf) p
  have hz := ne_of_gt (partition_positive p)
  have ht := ne_of_lt (hf p)
  have he : vertexPotential p * partition p = ENNReal.ofReal (criticalC ^ p) := by
    rw [vertexPotential, normalizedPartition_eq hf p,
      ENNReal.mul_inv (.inl (by simp)) (.inr hz), inv_inv]
    rw [mul_assoc, ENNReal.inv_mul_cancel hz ht, mul_one]
  have hm : pointedPartition p / partition p * partition p ≤ vertexPotential p * partition p :=
    mul_le_mul_of_nonneg_right hb bot_le
  rwa [ENNReal.div_mul_cancel hz ht, he] at hm

/-- Finiteness of the first volume moment needs no derivative formula for the partition function. -/
theorem mean_volume_finite_of_partition
    (ha : Tendsto (fun p : ℕ => criticalF p /
      (8 * Real.log p / (Real.pi ^ 2 * (p : ℝ) ^ 2))) atTop (𝓝 1))
    (hf : ∀ p, partition p < ⊤) (p : ℕ) : diskMeanVolume p < ⊤ := by
  apply mean_volume_finite_of_pointed
  exact lt_of_le_of_lt (pointedPartition_bound_of_partition ha hf p)
    (ENNReal.ofReal_lt_top)

end CriticalFK.F14
