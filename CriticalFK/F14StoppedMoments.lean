import CriticalFK.F14StoppedWeights

namespace CriticalFK.F14
open scoped ENNReal

theorem diskMass_ne_zero {p : ℕ} {d : DiskCode} (h : diskMass p d ≠ 0) :
    d.WellFormed ∧ d.perimeter = p := by
  apply (perimeterWeight_ne_zero p d).mp
  intro he
  apply h
  change perimeterWeight p d / partition p = 0
  rw [he, ENNReal.zero_div]

theorem diskMass_sum (p : ℕ) (h : partition p ≠ ⊤) :
    (∑' d, diskMass p d) = 1 := by
  simp only [diskMass, div_eq_mul_inv, ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel (ne_of_gt (partition_positive p)) h

theorem partition_finite_of_product (qs : List ℕ)
    (h : (qs.map partition).prod ≠ ⊤) : ∀ q ∈ qs, partition q ≠ ⊤ := by
  induction qs with
  | nil => simp
  | cons q qs ih =>
    have hh : partition q * (qs.map partition).prod ≠ ⊤ := h
    have hq : partition q ≠ ⊤ := by
      intro he
      exact hh (ENNReal.mul_eq_top.mpr (.inr ⟨he, partitionProduct_ne_zero qs⟩))
    have hqs : (qs.map partition).prod ≠ ⊤ := by
      intro he
      exact hh (ENNReal.mul_eq_top.mpr (.inl ⟨ne_of_gt (partition_positive q), he⟩))
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact hq
    · exact ih hqs r hr

theorem positive_word_children_finite (p : ℕ) (hp : 0 < p) (w : Word)
    (hw : segmentWordMass p w ≠ 0) :
    ∀ q ∈ children p w, partition q ≠ ⊤ := by
  have hs : IsSegmentFrom p (segmentBudget p) p w := by
    by_contra hn
    exact hw (segmentWordMass_invalid p hp w hn)
  apply partition_finite_of_product
  have hf := segmentWordMass_formula p hp w hs
  have hc : ENNReal.ofReal criticalX ^ wordExposure w / partition p ≠ 0 := by
    intro hc
    rw [hc, zero_mul] at hf
    exact hw hf
  intro ht
  have htop : segmentWordMass p w = ⊤ := by
    rw [hf, ht, ENNReal.mul_top hc]
  have hle := segmentWordMass_le_one p w
  rw [htop] at hle
  exact (not_le_of_gt (show (1 : ℝ≥0∞) < ⊤ by simp)) hle

theorem fillingProduct_tuple (qs : List ℕ) (ds : List DiskCode) :
    fillingProduct qs ds = tupleWeight diskMass qs ds := by
  induction qs generalizing ds with
  | nil => cases ds <;> rfl
  | cons q qs ih =>
    cases ds with
    | nil => rfl
    | cons d ds => simp only [fillingProduct, tupleWeight, ih]

theorem segmentJoint_expectation (p : ℕ) (F : Word → List DiskCode → ℝ≥0∞) :
    (∑' w, ∑' ds, segmentJointMass p w ds * F w ds) =
      ∑' d, diskMass p d *
        F (runSegment p (segmentBudget p) d).word
          (runSegment p (segmentBudget p) d).fillings := by
  classical
  rw [← ENNReal.tsum_prod]
  simp only [segmentJointMass, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro d
  rw [tsum_eq_single ((runSegment p (segmentBudget p) d).word,
    (runSegment p (segmentBudget p) d).fillings)]
  · simp
  · intro x hx
    have h : ¬ ((runSegment p (segmentBudget p) d).word = x.1 ∧
        (runSegment p (segmentBudget p) d).fillings = x.2) := by
      intro h
      exact hx (Prod.ext h.1.symm h.2.symm)
    simp [h]

theorem stopped_additive_moment (p : ℕ) (hp : 0 < p) (v : DiskCode → ℝ≥0∞) :
    (∑' d, diskMass p d *
      ((runSegment p (segmentBudget p) d).fillings.map v).sum) =
    ∑' w, segmentWordMass p w *
      ((children p w).map (fun q => ∑' d, diskMass q d * v d)).sum := by
  rw [← segmentJoint_expectation p (fun _ ds => (ds.map v).sum)]
  apply tsum_congr
  intro w
  simp_rw [stopped_word_fillings p hp w, fillingProduct_tuple, mul_assoc,
    ENNReal.tsum_mul_left]
  by_cases hw : segmentWordMass p w = 0
  · simp [hw]
  · rw [tupleWeight_moment diskMass v (children p w)
      (fun q hq => diskMass_sum q (positive_word_children_finite p hp w hw q hq))]

theorem word_expectation (p : ℕ) (F : Word → ℝ≥0∞) :
    (∑' w, segmentWordMass p w * F w) =
      ∑' d, diskMass p d * F (runSegment p (segmentBudget p) d).word := by
  classical
  exact tsum_pushforward (diskMass p) (fun d => (runSegment p (segmentBudget p) d).word) F

theorem expected_child_perimeters (p : ℕ) (V : ℕ → ℝ≥0∞) :
    (∑' d, diskMass p d * ((runSegment p (segmentBudget p) d).fillings.map
      (fun e => V e.perimeter)).sum) =
      ∑' w, segmentWordMass p w * ((children p w).map V).sum := by
  rw [word_expectation]
  apply tsum_congr
  intro d
  by_cases hd : diskMass p d = 0
  · simp [hd]
  · obtain ⟨hw, hper⟩ := diskMass_ne_zero hd
    have hc := run_segment_children p (segmentBudget p) d hw
    rw [hper] at hc
    rw [← hc, List.map_map]
    rfl

theorem list_sum_natCast (ds : List DiskCode) :
    (ds.map (fun d => (d.volume : ℝ≥0∞))).sum =
      ((ds.map DiskCode.volume).sum : ℝ≥0∞) := by
  induction ds with
  | nil => simp
  | cons d ds ih => simp [ih]

theorem expected_child_volume_identity (p : ℕ) (hp : 0 < p) :
    (∑' d, diskMass p d * ((runSegment p (segmentBudget p) d).fillings.map
      (fun e => diskMeanVolume e.perimeter)).sum) =
    ∑' d, diskMass p d *
      (((runSegment p (segmentBudget p) d).fillings.map DiskCode.volume).sum : ℝ≥0∞) := by
  rw [expected_child_perimeters]
  have h := stopped_additive_moment p hp (fun d => (d.volume : ℝ≥0∞))
  simp only [list_sum_natCast] at h
  exact h.symm

theorem list_count_moment (qs : List ℕ) (V : ℕ → ℝ≥0∞) :
    (∑' q, V q * ((qs.filter (fun r => r = q)).length : ℝ≥0∞)) =
      (qs.map V).sum := by
  induction qs with
  | nil => simp
  | cons a qs ih =>
    have he (q : ℕ) : V q * (((a :: qs).filter (fun r => r = q)).length : ℝ≥0∞) =
        (if q = a then V a else 0) + V q * ((qs.filter (fun r => r = q)).length : ℝ≥0∞) := by
      by_cases h : q = a
      · subst q
        simp [mul_add, add_comm]
      · simp [Ne.symm h, h]
    simp_rw [he, ENNReal.tsum_add, ih]
    simp

theorem expectedChildCount_moment (p : ℕ) (V : ℕ → ℝ≥0∞) :
    (∑' q, V q * expectedChildCount p q) =
      ∑' d, diskMass p d * ((runSegment p (segmentBudget p) d).fillings.map
        (fun e => V e.perimeter)).sum := by
  simp only [expectedChildCount, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  apply tsum_congr
  intro d
  simp_rw [mul_left_comm (V _), ENNReal.tsum_mul_left]
  congr 1
  have h := list_count_moment ((runSegment p (segmentBudget p) d).fillings.map
    DiskCode.perimeter) V
  simpa [childCount, List.filter_map, List.map_map, Function.comp_def] using h

theorem expectedChildCount_volume_le (p : ℕ) (hp : 0 < p) :
    (∑' q, diskMeanVolume q * expectedChildCount p q) ≤ diskMeanVolume p := by
  rw [expectedChildCount_moment, expected_child_volume_identity p hp]
  exact expected_unexamined_volume_le p (segmentBudget p)

theorem spine_substochastic (p : ℕ) : ∑' q, spineKernel p q ≤ 1 := by
  by_cases hp : 0 < p
  · calc
      (∑' q, spineKernel p q) ≤
          ∑' q, diskMeanVolume q / diskMeanVolume p * expectedChildCount p q := by
        apply ENNReal.tsum_le_tsum
        intro q
        unfold spineKernel
        split_ifs <;> simp
      _ = (∑' q, diskMeanVolume q * expectedChildCount p q) / diskMeanVolume p := by
        simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
        apply tsum_congr
        intro q
        ac_rfl
      _ ≤ diskMeanVolume p / diskMeanVolume p := by
        exact ENNReal.div_le_div_right (expectedChildCount_volume_le p hp) _
      _ ≤ 1 := ENNReal.div_self_le_one
  · simp [spineKernel, hp]

end CriticalFK.F14
