import CriticalFK.F14PointedKernel

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def retainedCoefficient (s : ℕ) (a : Step) : ℝ≥0∞ :=
  if a.Valid s then bridgeScale * (2⁻¹ : ℝ≥0∞) ^ a.exposure * normalizedPartition a.child else 0

noncomputable def detachedCoefficient (s : ℕ) (a : Step) : ℝ≥0∞ :=
  if a.Valid s then bridgeScale * (2⁻¹ : ℝ≥0∞) ^ a.exposure * normalizedPartition (a.next s) else 0

lemma pointedStepCoefficient_split (s : ℕ) (a : Step) (g : ℕ → ℝ≥0∞) :
    pointedStepCoefficient s a g =
      detachedCoefficient s a * g a.child + retainedCoefficient s a * g (a.next s) := by
  unfold pointedStepCoefficient detachedCoefficient retainedCoefficient
  split_ifs <;> ring

lemma retained_detached_sum (s : ℕ) (hs : 0 < s) :
    (∑' a, detachedCoefficient s a) + (∑' a, retainedCoefficient s a) = 1 := by
  have h := pointedStepCoefficient_one s hs
  simp only [pointedStepCoefficient_split, mul_one, ENNReal.tsum_add] at h
  exact h

lemma retained_sum_le_one (s : ℕ) (hs : 0 < s) : (∑' a, retainedCoefficient s a) ≤ 1 := by
  rw [← retained_detached_sum s hs]
  exact le_add_left le_rfl

lemma weighted_oneStep_retained (s : ℕ) (hs : 0 < s) (a : Step) :
    normalizedPartition s * oneStepMass s a * vertexPotential (a.next s) = retainedCoefficient s a := by
  by_cases ha : a.Valid s
  · rw [oneStepMass_likelihood s hs, if_pos ha,
      ENNReal.ofReal_mul (markedRawWeight_nonneg a),
      ENNReal.ofReal_div_of_pos (criticalF_pos partition_finite s), rawWeight_ennreal ha]
    change normalizedPartition s * (_ * (normalizedPartition (a.next s) / normalizedPartition s)) *
      (normalizedPartition (a.next s))⁻¹ = _
    have hx := ENNReal.mul_inv_cancel (normalizedPartition_ne_zero partition_finite s) (normalizedPartition_ne_top s)
    have hy := ENNReal.mul_inv_cancel (normalizedPartition_ne_zero partition_finite (a.next s))
      (normalizedPartition_ne_top (a.next s))
    rw [retainedCoefficient, if_pos ha, div_eq_mul_inv]
    calc
      _ = (normalizedPartition s * (normalizedPartition s)⁻¹) *
          (normalizedPartition (a.next s) * (normalizedPartition (a.next s))⁻¹) *
          (bridgeScale * (2⁻¹ : ℝ≥0∞) ^ a.exposure * normalizedPartition a.child) := by ring
      _ = _ := by rw [hx, hy]; ring
  · simp [oneStepMass_likelihood s hs, retainedCoefficient, ha]

lemma weighted_oneStep_detached (s : ℕ) (hs : 0 < s) (a : Step) :
    normalizedPartition s * oneStepMass s a * vertexPotential a.child = detachedCoefficient s a := by
  by_cases ha : a.Valid s
  · rw [oneStepMass_likelihood s hs, if_pos ha,
      ENNReal.ofReal_mul (markedRawWeight_nonneg a),
      ENNReal.ofReal_div_of_pos (criticalF_pos partition_finite s), rawWeight_ennreal ha]
    change normalizedPartition s * (_ * (normalizedPartition (a.next s) / normalizedPartition s)) *
      (normalizedPartition a.child)⁻¹ = _
    have hx := ENNReal.mul_inv_cancel (normalizedPartition_ne_zero partition_finite s) (normalizedPartition_ne_top s)
    have hy := ENNReal.mul_inv_cancel (normalizedPartition_ne_zero partition_finite a.child)
      (normalizedPartition_ne_top a.child)
    rw [detachedCoefficient, if_pos ha, div_eq_mul_inv]
    calc
      _ = (normalizedPartition s * (normalizedPartition s)⁻¹) *
          (normalizedPartition a.child * (normalizedPartition a.child)⁻¹) *
          (bridgeScale * (2⁻¹ : ℝ≥0∞) ^ a.exposure * normalizedPartition (a.next s)) := by ring
      _ = _ := by rw [hx, hy]; ring
  · simp [oneStepMass_likelihood s hs, detachedCoefficient, ha]

noncomputable def pointedSegmentMoment (p t s : ℕ) (g : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  normalizedPartition s * segmentChildMoment p t s (fun q => vertexPotential q * g q)

lemma segmentChildMoment_monotone (p t s : ℕ) : Monotone (segmentChildMoment p t s) := by
  intro g h hgh
  unfold segmentChildMoment
  apply ENNReal.tsum_le_tsum
  intro d
  apply mul_le_mul_of_nonneg_left _ zero_le
  induction (runSegment p t d).fillings with
  | nil => simp
  | cons a ds ih => simpa only [List.map_cons, List.sum_cons] using add_le_add (hgh a.perimeter) ih

lemma pointedSegmentMoment_le_one (p t s : ℕ) (g : ℕ → ℝ≥0∞) (hg : ∀ q, g q ≤ 1) :
    pointedSegmentMoment p t s g ≤ 1 := by
  have he := segmentChildMoment_harmonic p t s vertexPotential vertexPotential_harmonic
  calc
    _ ≤ normalizedPartition s * segmentChildMoment p t s vertexPotential := by
      apply mul_le_mul_of_nonneg_left _ zero_le
      apply segmentChildMoment_monotone
      intro q
      simpa using mul_le_mul_of_nonneg_left (hg q) (show (0 : ℝ≥0∞) ≤ vertexPotential q from zero_le)
    _ = 1 := by rw [he]; exact ENNReal.mul_inv_cancel (normalizedPartition_ne_zero partition_finite s) (normalizedPartition_ne_top s)

lemma pointedSegmentMoment_zero (p s : ℕ) (g : ℕ → ℝ≥0∞) : pointedSegmentMoment p 0 s g = g s := by
  rw [pointedSegmentMoment, segmentChildMoment_zero partition_finite, ← mul_assoc]
  rw [show normalizedPartition s * vertexPotential s = 1 from
    ENNReal.mul_inv_cancel (normalizedPartition_ne_zero partition_finite s) (normalizedPartition_ne_top s), one_mul]

lemma pointedSegmentMoment_succ (p t s : ℕ) (g : ℕ → ℝ≥0∞) :
    pointedSegmentMoment p (t + 1) s g = if InBand p s ∧ 0 < s then
      (∑' a, detachedCoefficient s a * g a.child) +
      ∑' a, retainedCoefficient s a * pointedSegmentMoment p t (a.next s) g else g s := by
  rw [pointedSegmentMoment, segmentChildMoment_succ partition_finite]
  split_ifs with hs
  · simp only [mul_add, ENNReal.tsum_add, mul_add, ← ENNReal.tsum_mul_left]
    congr 1
    · apply tsum_congr
      intro a
      rw [← mul_assoc, ← mul_assoc, weighted_oneStep_detached s hs.2]
    · apply tsum_congr
      intro a
      have hn := weighted_oneStep_retained s hs.2 a
      have he : retainedCoefficient s a * normalizedPartition (a.next s) = normalizedPartition s * oneStepMass s a := by
        rw [← hn, mul_assoc, vertexPotential,
          ENNReal.inv_mul_cancel (normalizedPartition_ne_zero partition_finite (a.next s)) (normalizedPartition_ne_top (a.next s)), mul_one]
      rw [pointedSegmentMoment, ← mul_assoc, ← he, mul_assoc]
  · rw [← mul_assoc, show normalizedPartition s * vertexPotential s = 1 from
      ENNReal.mul_inv_cancel (normalizedPartition_ne_zero partition_finite s) (normalizedPartition_ne_top s), one_mul]

end CriticalFK.F14
