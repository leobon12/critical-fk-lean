import CriticalFK.S03StatementsAnalytic
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
open Real MeasureTheory Filter Set
open scoped Topology ENNReal BigOperators

namespace CriticalFK.P76
open S03

lemma diskPartition_mono (p : ℕ) : Monotone (diskPartition p) := by
  intro x y hxy
  apply ENNReal.tsum_le_tsum
  intro D
  unfold diskWeight
  gcongr

lemma subcritical_partition_ne_top (h : CriticalFK.S03.U3_criticalDisk)
    (p : ℕ) {x : ℝ} (hx : x ≤ X) : diskPartition p x ≠ ⊤ :=
  ne_top_of_le_ne_top (h.1 p).2.1 (diskPartition_mono p hx)

lemma subcritical_F_le (h : CriticalFK.S03.U3_criticalDisk)
    (p : ℕ) {x : ℝ} (hx : x ≤ X) : F p x ≤ F p X := by
  exact ENNReal.toReal_mono (h.1 p).2.1 (diskPartition_mono p hx)

lemma marked_geometric_bound {r : ℝ≥0∞} (hr : r < 1) (n : ℕ) :
    (n+1 : ℝ≥0∞)*r^n ≤ (1-r)⁻¹ := by
  calc
    _ = ∑ k ∈ Finset.range (n+1), r^n := by simp
    _ ≤ ∑ k ∈ Finset.range (n+1), r^k := by
      apply Finset.sum_le_sum
      intro k hk
      exact pow_le_pow_right_of_le_one' hr.le (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
    _ ≤ ∑' k : ℕ, r^k := ENNReal.sum_le_tsum _
    _ = _ := ENNReal.tsum_geometric r

/-- Marking a triangle or the distinguished extra point is summable at every
strictly subcritical activity. This is the size bound used for pointed admissibility. -/
theorem subcritical_marked_partition_finite (h : CriticalFK.S03.U3_criticalDisk)
    (p : ℕ) {x : ℝ} (hx : 0 ≤ x) (hxX : x < X) :
    (∑' D : Disk p, (diskVolume D+1 : ℝ≥0∞)*diskWeight x D) ≠ ⊤ := by
  have hX : 0 < X := by unfold X; positivity
  let r : ℝ≥0∞ := ENNReal.ofReal (x/X)
  have hr : r < 1 := by
    exact ENNReal.ofReal_lt_one.mpr ((div_lt_one hX).mpr hxX)
  have hfac : ENNReal.ofReal x = r*ENNReal.ofReal X := by
    dsimp [r]
    rw [← ENNReal.ofReal_mul (div_nonneg hx hX.le), div_mul_cancel₀ _ hX.ne']
  have hweight (D : Disk p) : diskWeight x D = r^diskVolume D * diskWeight X D := by
    unfold diskWeight
    rw [hfac, mul_pow]
    ring
  have hle : (∑' D : Disk p, (diskVolume D+1 : ℝ≥0∞)*diskWeight x D) ≤
      (1-r)⁻¹ * diskPartition p X := by
    rw [diskPartition, ← ENNReal.tsum_mul_left]
    apply ENNReal.tsum_le_tsum
    intro D
    rw [hweight, ← mul_assoc]
    exact mul_le_mul (marked_geometric_bound hr (diskVolume D)) le_rfl (by positivity) (by positivity)
  apply ne_top_of_le_ne_top _ hle
  exact ENNReal.mul_ne_top (by simpa using (ne_of_gt (tsub_pos_iff_lt.mpr hr))) (h.1 p).2.1

end CriticalFK.P76
