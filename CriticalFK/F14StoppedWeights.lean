import CriticalFK.F14ProductSums

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def segmentFiberWeight (p t s : ℕ) (w : Word) (ds : List DiskCode) :
    ℝ≥0∞ :=
  ∑' d : DiskCode, if (runSegment p t d).word = w ∧
    (runSegment p t d).fillings = ds then perimeterWeight s d else 0

theorem segmentFiberWeight_of_disk (p t : ℕ) (d : DiskCode)
    (hd : d.WellFormed) :
    segmentFiberWeight p t d.perimeter (runSegment p t d).word
      (runSegment p t d).fillings = diskWeight d := by
  classical
  unfold segmentFiberWeight
  rw [tsum_eq_single d]
  · simp [perimeterWeight]
  · intro e hne
    by_cases h : (runSegment p t e).word = (runSegment p t d).word ∧
        (runSegment p t e).fillings = (runSegment p t d).fillings
    · rw [if_pos h]
      by_contra hm
      obtain ⟨he, hep⟩ := (perimeterWeight_ne_zero _ _).mp hm
      exact hne (segment_pair_injective p t e d he hd hep h.1 h.2)
    · simp [h]

theorem segmentFiberWeight_formula (p t s : ℕ) (hp : 0 < p) (w : Word)
    (hw : IsSegmentFrom p t s w) (ds : List DiskCode) :
    segmentFiberWeight p t s w ds =
      ENNReal.ofReal criticalX ^ wordExposure w *
        tupleWeight perimeterWeight (children s w) ds := by
  classical
  by_cases hf : CompatibleFillings (children s w) ds
  · obtain ⟨d, hd, hdp, hdw, hdf⟩ := segment_of_compatible p t s hp w hw ds hf
    rw [← hdp, ← hdw, ← hdf, segmentFiberWeight_of_disk p t d hd,
      segment_weight_factorization p t d hd, segment_exposure]
    rw [tupleWeight_of_compatible (compatible_segment p t d hd)]
  · have hzero : tupleWeight perimeterWeight (children s w) ds = 0 := by
      simpa only [not_ne_iff] using mt (tupleWeight_compatible _ _).mp hf
    rw [hzero, mul_zero]
    apply ENNReal.tsum_eq_zero.mpr
    intro d
    split_ifs with h
    · by_contra hm
      obtain ⟨hd, hdp⟩ := (perimeterWeight_ne_zero _ _).mp hm
      have hc := compatible_segment p t d hd
      rw [hdp, h.1, h.2] at hc
      exact hf hc
    · rfl

theorem segmentFiberWeight_invalid (p t s : ℕ) (hp : 0 < p) (w : Word)
    (hw : ¬ IsSegmentFrom p t s w) (ds : List DiskCode) :
    segmentFiberWeight p t s w ds = 0 := by
  classical
  apply ENNReal.tsum_eq_zero.mpr
  intro d
  split_ifs with h
  · by_contra hm
    obtain ⟨hd, hdp⟩ := (perimeterWeight_ne_zero _ _).mp hm
    have hv := segment_from p t d hp hd
    rw [hdp, h.1] at hv
    exact hw hv
  · rfl

theorem segmentJointMass_eq_fiber (p : ℕ) (w : Word) (ds : List DiskCode) :
    segmentJointMass p w ds =
      segmentFiberWeight p (segmentBudget p) p w ds / partition p := by
  classical
  simp only [segmentJointMass, segmentFiberWeight, div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro d
  split_ifs <;> simp [diskMass, perimeterWeight, div_eq_mul_inv]

theorem segmentJointMass_formula (p : ℕ) (hp : 0 < p) (w : Word)
    (hw : IsSegmentFrom p (segmentBudget p) p w) (ds : List DiskCode) :
    segmentJointMass p w ds =
      (ENNReal.ofReal criticalX ^ wordExposure w / partition p) *
        tupleWeight perimeterWeight (children p w) ds := by
  rw [segmentJointMass_eq_fiber, segmentFiberWeight_formula p _ p hp w hw]
  simp only [div_eq_mul_inv]
  ac_rfl

theorem segmentJointMass_invalid (p : ℕ) (hp : 0 < p) (w : Word)
    (hw : ¬ IsSegmentFrom p (segmentBudget p) p w) (ds : List DiskCode) :
    segmentJointMass p w ds = 0 := by
  rw [segmentJointMass_eq_fiber, segmentFiberWeight_invalid p _ p hp w hw]
  simp

theorem segmentWordMass_eq_sum (p : ℕ) (w : Word) :
    segmentWordMass p w = ∑' ds, segmentJointMass p w ds := by
  classical
  unfold segmentWordMass segmentJointMass
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro d
  rw [tsum_eq_single (runSegment p (segmentBudget p) d).fillings]
  · simp
  · intro ds hds
    simp [Ne.symm hds]

theorem segmentWordMass_formula (p : ℕ) (hp : 0 < p) (w : Word)
    (hw : IsSegmentFrom p (segmentBudget p) p w) :
    segmentWordMass p w =
      (ENNReal.ofReal criticalX ^ wordExposure w / partition p) *
        ((children p w).map partition).prod := by
  rw [segmentWordMass_eq_sum]
  simp_rw [segmentJointMass_formula p hp w hw, ENNReal.tsum_mul_left,
    tsum_tupleWeight]
  rfl

theorem segmentWordMass_invalid (p : ℕ) (hp : 0 < p) (w : Word)
    (hw : ¬ IsSegmentFrom p (segmentBudget p) p w) :
    segmentWordMass p w = 0 := by
  rw [segmentWordMass_eq_sum]
  simp [segmentJointMass_invalid p hp w hw]

theorem diskMass_sum_le_one (p : ℕ) : (∑' d, diskMass p d) ≤ 1 := by
  simp only [diskMass, div_eq_mul_inv, ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_le_one (partition p)

theorem segmentWordMass_le_one (p : ℕ) (w : Word) : segmentWordMass p w ≤ 1 := by
  apply le_trans _ (diskMass_sum_le_one p)
  apply ENNReal.tsum_le_tsum
  intro d
  split_ifs <;> simp

theorem normalized_product_identity (a b c : ℝ≥0∞) (hb : b ≠ 0)
    (hc : c * b ≤ 1) : c * a = (c * b) * (a / b) := by
  by_cases hbt : b = ⊤
  · subst b
    have hz : c = 0 := by
      by_contra hne
      simp [ENNReal.mul_top hne] at hc
    simp [hz]
  · rw [div_eq_mul_inv]
    calc c * a = (c * a) * (b * b⁻¹) := by rw [ENNReal.mul_inv_cancel hb hbt, mul_one]
      _ = c * b * (a * b⁻¹) := by ac_rfl

theorem stopped_word_fillings (p : ℕ) (hp : 0 < p)
    (w : Word) (ds : List DiskCode) :
    segmentJointMass p w ds =
      segmentWordMass p w * fillingProduct (children p w) ds := by
  by_cases hw : IsSegmentFrom p (segmentBudget p) p w
  · rw [segmentJointMass_formula p hp w hw, segmentWordMass_formula p hp w hw,
      fillingProduct_eq_div]
    apply normalized_product_identity
    · exact partitionProduct_ne_zero _
    · rw [← segmentWordMass_formula p hp w hw]
      exact segmentWordMass_le_one p w
  · rw [segmentJointMass_invalid p hp w hw, segmentWordMass_invalid p hp w hw,
      zero_mul]

end CriticalFK.F14
