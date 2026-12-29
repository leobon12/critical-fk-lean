import CriticalFK.F14VolumeExact
import CriticalFK.F14StoppedPotential

namespace CriticalFK.F14
open scoped ENNReal

theorem segmentChildMoment_harmonic (p t s : ℕ) (W : ℕ → ℝ≥0∞)
    (hW : ∀ q, 0 < q → ∑' a, oneStepMass q a * (W a.child + W (a.next q)) = W q) :
    segmentChildMoment p t s W = W s := by
  induction t generalizing s with
  | zero => exact segmentChildMoment_zero partition_finite p s W
  | succ t ih =>
    rw [segmentChildMoment_succ partition_finite]
    split_ifs with hs
    · simp_rw [ih]
      exact hW s hs.2
    · rfl

theorem expectedChildCount_pointed (p : ℕ) :
    (∑' q, vertexPotential q * expectedChildCount p q) = vertexPotential p := by
  rw [expectedChildCount_moment]
  exact segmentChildMoment_harmonic p (segmentBudget p) p vertexPotential vertexPotential_harmonic

theorem runSegment_fillings_length (p t : ℕ) (d : DiskCode) :
    (runSegment p t d).fillings.length ≤ t + 1 := by
  induction t generalizing d with
  | zero => simp [runSegment]
  | succ t ih =>
    simp only [runSegment]
    split_ifs
    · simpa only [SegmentOutput.prepend, List.length_cons] using Nat.add_le_add_right (ih d.retained) 1
    · simp

theorem expectedChildCount_total_le (p : ℕ) :
    (∑' q, expectedChildCount p q) ≤ (segmentBudget p + 1 : ℕ) := by
  have he := expectedChildCount_moment p (fun _ => 1)
  simp only [one_mul, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one] at he
  rw [he]
  calc
    _ ≤ ∑' d, diskMass p d * (segmentBudget p + 1 : ℕ) := by
      apply ENNReal.tsum_le_tsum
      intro d
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast runSegment_fillings_length p (segmentBudget p) d) zero_le
    _ = _ := by rw [ENNReal.tsum_mul_right, diskMass_sum p (ne_of_lt (partition_finite p)), one_mul]

noncomputable def childBoundaryMoment (p : ℕ) : ℝ≥0∞ :=
  ∑' q : ℕ, ((q : ℝ≥0∞) + 2) * expectedChildCount p q

theorem expected_volume_boundary_balance (p : ℕ) :
    (∑' q, diskMeanVolume q * expectedChildCount p q) + childBoundaryMoment p =
      2 * vertexPotential p := by
  rw [childBoundaryMoment, ← ENNReal.tsum_add]
  simp_rw [← add_mul, mean_volume_pointed_identity, mul_assoc]
  rw [ENNReal.tsum_mul_left, expectedChildCount_pointed]

theorem childBoundaryMoment_finite (p : ℕ) : childBoundaryMoment p ≠ ⊤ := by
  apply ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp : (2 : ℝ≥0∞) ≠ ⊤) (vertexPotential_finite p))
  rw [← expected_volume_boundary_balance]
  exact le_add_left le_rfl

end CriticalFK.F14
