import CriticalFK.F14StoppedMoments
import CriticalFK.F14Likelihood

namespace CriticalFK.F14
open scoped ENNReal

theorem positive_volume_witness (p : ℕ) (hp : 0 < p) :
    ∃ d : DiskCode, d.WellFormed ∧ d.perimeter = p ∧ 0 < d.volume := by
  obtain ⟨d, hd, hdp⟩ := witness p
  refine ⟨.ring p .left [0, 0] .point d, ?_, rfl, ?_⟩
  · simp [DiskCode.WellFormed, DiskCode.perimeter, hdp, hd, hp]
  · simp [DiskCode.volume]

theorem mean_volume_positive_of_partition_finite (p : ℕ) (hp : 0 < p)
    (hf : partition p < ⊤) : 0 < diskMeanVolume p := by
  obtain ⟨d, hd, hdp, hv⟩ := positive_volume_witness p hp
  have hw : diskWeight d ≠ 0 := by
    rw [diskWeight, if_pos hd]
    exact pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr criticalX_pos))
  have hm : diskMass p d ≠ 0 := by
    simp only [diskMass, if_pos hdp, ne_eq, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨hw, ne_of_lt hf⟩
  have ht : 0 < diskMass p d * (d.volume : ℝ≥0∞) := by
    apply pos_iff_ne_zero.mpr
    exact mul_ne_zero hm (by exact_mod_cast (ne_of_gt hv))
  exact ht.trans_le (ENNReal.le_tsum (f := fun e => diskMass p e * (e.volume : ℝ≥0∞)) d)

noncomputable def exposedMeanVolume (p : ℕ) : ℝ≥0∞ :=
  ∑' d : DiskCode, diskMass p d * (runSegment p (segmentBudget p) d).exposed

theorem expected_volume_balance (p : ℕ) (hp : 0 < p) :
    (∑' q, diskMeanVolume q * expectedChildCount p q) + exposedMeanVolume p =
      diskMeanVolume p := by
  rw [expectedChildCount_moment, expected_child_volume_identity p hp]
  unfold exposedMeanVolume diskMeanVolume
  rw [← ENNReal.tsum_add]
  apply tsum_congr
  intro d
  rw [← mul_add, ← Nat.cast_add, segment_volume]

theorem spine_test_identity (p : ℕ) (hp : 0 < p) (f : ℕ → ℝ≥0∞) :
    (∑' q, spineKernel p q * f q) =
      (∑' d, diskMass p d * ((runSegment p (segmentBudget p) d).fillings.map
        (fun e => diskMeanVolume e.perimeter * f e.perimeter)).sum) / diskMeanVolume p := by
  rw [← expectedChildCount_moment p (fun q => diskMeanVolume q * f q)]
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro q
  by_cases hq : 0 < q
  · simp only [spineKernel, if_pos (show 0 < p ∧ 0 < q from ⟨hp, hq⟩), div_eq_mul_inv]
    ac_rfl
  · have hzero : q = 0 := by omega
    subst q
    simp [spineKernel, mean_volume_zero]

theorem spine_mass_identity (p : ℕ) (hp : 0 < p) :
    (∑' q, spineKernel p q) =
      (∑' q, diskMeanVolume q * expectedChildCount p q) / diskMeanVolume p := by
  have h := spine_test_identity p hp (fun _ => 1)
  simpa only [mul_one, ← expectedChildCount_moment] using h

theorem spine_mass_exposure_balance (p : ℕ) (hp : 0 < p)
    (hv : diskMeanVolume p ≠ 0) (hf : diskMeanVolume p ≠ ⊤) :
    (∑' q, spineKernel p q) + exposedMeanVolume p / diskMeanVolume p = 1 := by
  rw [spine_mass_identity p hp, ← ENNReal.add_div,
    expected_volume_balance p hp, ENNReal.div_self hv hf]

end CriticalFK.F14
