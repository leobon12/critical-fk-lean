import CriticalFK.F14StoppedMoments

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def budgetJointMass (p t : ℕ) (w : Word) (ds : List DiskCode) : ℝ≥0∞ :=
  segmentFiberWeight p t p w ds / partition p

noncomputable def budgetWordMass (p t : ℕ) (w : Word) : ℝ≥0∞ :=
  ∑' d : DiskCode, if (runSegment p t d).word = w then diskMass p d else 0

theorem budgetJointMass_sum (p t : ℕ) (w : Word) (ds : List DiskCode) :
    budgetJointMass p t w ds = ∑' d : DiskCode,
      if (runSegment p t d).word = w ∧ (runSegment p t d).fillings = ds
      then diskMass p d else 0 := by
  classical
  simp only [budgetJointMass, segmentFiberWeight, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro d
  split_ifs <;> simp [diskMass, perimeterWeight, div_eq_mul_inv]

theorem budgetWordMass_sum (p t : ℕ) (w : Word) :
    budgetWordMass p t w = ∑' ds, budgetJointMass p t w ds := by
  classical
  simp only [budgetJointMass_sum]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro d
  rw [tsum_eq_single (runSegment p t d).fillings]
  · simp
  · intro ds hds
    simp [Ne.symm hds]

theorem budgetJointMass_formula (p t : ℕ) (hp : 0 < p) (w : Word)
    (hw : IsSegmentFrom p t p w) (ds : List DiskCode) :
    budgetJointMass p t w ds =
      (ENNReal.ofReal criticalX ^ wordExposure w / partition p) *
        tupleWeight perimeterWeight (children p w) ds := by
  rw [budgetJointMass, segmentFiberWeight_formula p t p hp w hw]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem budgetWordMass_formula (p t : ℕ) (hp : 0 < p) (w : Word)
    (hw : IsSegmentFrom p t p w) :
    budgetWordMass p t w =
      (ENNReal.ofReal criticalX ^ wordExposure w / partition p) *
        ((children p w).map partition).prod := by
  rw [budgetWordMass_sum]
  simp_rw [budgetJointMass_formula p t hp w hw, ENNReal.tsum_mul_left,
    tsum_tupleWeight]
  rfl

theorem budgetJointMass_invalid (p t : ℕ) (hp : 0 < p) (w : Word)
    (hw : ¬ IsSegmentFrom p t p w) (ds : List DiskCode) :
    budgetJointMass p t w ds = 0 := by
  rw [budgetJointMass, segmentFiberWeight_invalid p t p hp w hw]
  simp

theorem budgetWordMass_invalid (p t : ℕ) (hp : 0 < p) (w : Word)
    (hw : ¬ IsSegmentFrom p t p w) : budgetWordMass p t w = 0 := by
  rw [budgetWordMass_sum]
  simp [budgetJointMass_invalid p t hp w hw]

theorem budgetWordMass_le_one (p t : ℕ) (w : Word) : budgetWordMass p t w ≤ 1 := by
  apply le_trans _ (diskMass_sum_le_one p)
  apply ENNReal.tsum_le_tsum
  intro d
  split_ifs <;> simp

theorem budget_fillings (p t : ℕ) (hp : 0 < p) (w : Word) (ds : List DiskCode) :
    budgetJointMass p t w ds = budgetWordMass p t w * fillingProduct (children p w) ds := by
  by_cases hw : IsSegmentFrom p t p w
  · rw [budgetJointMass_formula p t hp w hw, budgetWordMass_formula p t hp w hw,
      fillingProduct_eq_div]
    apply normalized_product_identity
    · exact partitionProduct_ne_zero _
    · rw [← budgetWordMass_formula p t hp w hw]
      exact budgetWordMass_le_one p t w
  · rw [budgetJointMass_invalid p t hp w hw, budgetWordMass_invalid p t hp w hw,
      zero_mul]

theorem budgetJoint_expectation (p t : ℕ) (F : Word → List DiskCode → ℝ≥0∞) :
    (∑' w, ∑' ds, budgetJointMass p t w ds * F w ds) =
      ∑' d, diskMass p d * F (runSegment p t d).word (runSegment p t d).fillings := by
  classical
  rw [← ENNReal.tsum_prod]
  simp only [budgetJointMass_sum, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro d
  rw [tsum_eq_single ((runSegment p t d).word, (runSegment p t d).fillings)]
  · simp
  · intro x hx
    have h : ¬ ((runSegment p t d).word = x.1 ∧ (runSegment p t d).fillings = x.2) := by
      intro h
      exact hx (Prod.ext h.1.symm h.2.symm)
    simp [h]

theorem budget_additive_moment (hf : ∀ p, partition p < ⊤)
    (p t : ℕ) (hp : 0 < p) (v : DiskCode → ℝ≥0∞) :
    (∑' d, diskMass p d * ((runSegment p t d).fillings.map v).sum) =
    ∑' w, budgetWordMass p t w *
      ((children p w).map (fun q => ∑' d, diskMass q d * v d)).sum := by
  rw [← budgetJoint_expectation p t (fun _ ds => (ds.map v).sum)]
  apply tsum_congr
  intro w
  simp_rw [budget_fillings p t hp w, fillingProduct_tuple, mul_assoc,
    ENNReal.tsum_mul_left]
  rw [tupleWeight_moment diskMass v (children p w)
    (fun q _ => diskMass_sum q (ne_of_lt (hf q)))]

end CriticalFK.F14
