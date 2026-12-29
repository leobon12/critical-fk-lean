import CriticalFK.F14PointedOne
import CriticalFK.F14OneStepPair

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def pointedMean (p : ℕ) : ℝ≥0∞ := pointedPartition p / partition p

lemma pointedMean_le (p : ℕ) : pointedMean p ≤ vertexPotential p :=
  pointedMean_le_superharmonic partition_finite vertexPotential
    (by rw [vertexPotential_zero]) (fun q hq => (vertexPotential_harmonic q hq).le) p

lemma pointedMean_zero : pointedMean 0 = 1 := by
  rw [pointedMean, ← pointedMean_eq]
  simp only [diskMass_zero, ite_mul, one_mul, zero_mul]
  rw [tsum_eq_single DiskCode.point]
  · simp [DiskCode.nodes]
  · intro d hd
    simp [hd]

lemma pointedMean_harmonic (p : ℕ) (hp : 0 < p) :
    (∑' a, oneStepMass p a * (pointedMean a.child + pointedMean (a.next p))) = pointedMean p := by
  simp only [pointedMean, ← pointedMean_eq]
  rw [← oneStep_two_moments partition_finite p hp]
  apply tsum_congr
  intro d
  by_cases hz : diskMass p d = 0
  · simp [hz]
  · have hn : d ≠ .point := by
      intro he
      have hper := (diskMass_ne_zero hz).2
      rw [he, DiskCode.perimeter] at hper
      omega
    congr 1
    have he : d.detached.nodes + 1 + (d.retained.nodes + 1) = d.nodes + 1 := by
      cases d with
      | point => exact (hn rfl).elim
      | bridge a b =>
        simp only [DiskCode.detached, DiskCode.retained, DiskCode.nodes]
        split_ifs <;> omega
      | ring p s ns a b => simp [DiskCode.detached, DiskCode.retained, DiskCode.nodes]; omega
    exact_mod_cast he

lemma vertexPotential_mul_partition (p : ℕ) :
    vertexPotential p * partition p = ENNReal.ofReal (criticalC ^ p) := by
  rw [vertexPotential, normalizedPartition_eq partition_finite p,
    ENNReal.mul_inv (.inl (by simp)) (.inr (ne_of_gt (partition_positive p))), inv_inv]
  rw [mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt (partition_positive p))
    (ne_of_lt (partition_finite p)), mul_one]

lemma pointedPartition_one : pointedPartition 1 = ENNReal.ofReal criticalC := by
  have h := codeCoeff_pointed_one
  rw [codeCoeff_pointed_sum, pow_one, ENNReal.ofReal_inv_of_pos criticalC_pos] at h
  calc
    pointedPartition 1 = ENNReal.ofReal criticalC *
        ((ENNReal.ofReal criticalC)⁻¹ * pointedPartition 1) := by
      rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr criticalC_pos)
        ENNReal.ofReal_ne_top, one_mul]
    _ = _ := by rw [h, mul_one]

lemma pointedMean_one : pointedMean 1 = vertexPotential 1 := by
  apply (ENNReal.mul_left_inj (ne_of_gt (partition_positive 1)) (ne_of_lt (partition_finite 1))).mp
  rw [pointedMean, ENNReal.div_mul_cancel (ne_of_gt (partition_positive 1))
    (ne_of_lt (partition_finite 1)), pointedPartition_one, vertexPotential_mul_partition, pow_one]

lemma ennreal_eq_of_tsum_eq {α : Type*} {f g : α → ℝ≥0∞}
    (hf : (∑' i, f i) ≠ ⊤) (hle : ∀ i, f i ≤ g i)
    (he : (∑' i, f i) = ∑' i, g i) (i : α) : f i = g i := by
  by_contra hn
  have hlt := ENNReal.tsum_lt_tsum hf hle (lt_of_le_of_ne (hle i) hn)
  rw [he] at hlt
  exact (lt_irrefl _ hlt)

lemma pointedMean_eq_vertexPotential (p : ℕ) : pointedMean p = vertexPotential p := by
  let a : Step := .face .left [p]
  have hv : a.Valid 1 := by simp [a, Step.Valid]
  have hm0 : oneStepMass 1 a ≠ 0 := by
    rw [oneStepMass_formula 1 (by omega), if_pos hv]
    exact ENNReal.div_ne_zero.mpr ⟨mul_ne_zero (mul_ne_zero
      (pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr criticalX_pos))
      (ne_of_gt (partition_positive _))) (ne_of_gt (partition_positive _)),
      (ne_of_lt (partition_finite 1))⟩
  have hmt : oneStepMass 1 a ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (budgetWordMass_le_one 1 1 [a])
  have hs : (∑' a, oneStepMass 1 a * (pointedMean a.child + pointedMean (a.next 1))) =
      ∑' a, oneStepMass 1 a * (vertexPotential a.child + vertexPotential (a.next 1)) := by
    rw [pointedMean_harmonic 1 (by omega), vertexPotential_harmonic 1 (by omega), pointedMean_one]
  have hf : (∑' a, oneStepMass 1 a * (pointedMean a.child + pointedMean (a.next 1))) ≠ ⊤ := by
    rw [pointedMean_harmonic 1 (by omega), pointedMean_one, vertexPotential]
    exact ENNReal.inv_ne_top.mpr (normalizedPartition_ne_zero partition_finite 1)
  have he := ennreal_eq_of_tsum_eq hf
    (fun a => mul_le_mul_of_nonneg_left (add_le_add (pointedMean_le _) (pointedMean_le _)) zero_le)
    hs a
  have h := (ENNReal.mul_right_inj hm0 hmt).mp he
  simpa only [a, Step.child, Step.next, List.sum_cons, List.sum_nil, add_zero,
    List.length_cons, List.length_nil, Nat.reduceAdd, Nat.reduceSub, pointedMean_zero,
    vertexPotential_zero, ENNReal.add_left_inj (by simp : (1 : ℝ≥0∞) ≠ ⊤)] using h

/-- Exact pointed enumeration for every perimeter. -/
theorem pointedPartition_exact (p : ℕ) : pointedPartition p = ENNReal.ofReal (criticalC ^ p) := by
  have h := congrArg (fun x => x * partition p) (pointedMean_eq_vertexPotential p)
  simpa only [pointedMean, ENNReal.div_mul_cancel (ne_of_gt (partition_positive p))
    (ne_of_lt (partition_finite p)), vertexPotential_mul_partition] using h

end CriticalFK.F14
