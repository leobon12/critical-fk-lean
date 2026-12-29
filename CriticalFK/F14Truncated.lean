import CriticalFK.F14DiskLayers

namespace CriticalFK.F14
open scoped ENNReal

def DiskCode.depth : DiskCode → ℕ
  | .point => 0
  | .bridge a b | .ring _ _ _ a b => max a.depth b.depth + 1

noncomputable def normalizedCodeWeight : DiskCode → ℝ≥0∞
  | .point => 1
  | .bridge a b => (8 : ℝ≥0∞)⁻¹ * normalizedCodeWeight a * normalizedCodeWeight b
  | .ring p _ ns a b => if RingCompatible p ns a b then
      (8 : ℝ≥0∞)⁻¹ * runWeight ns * normalizedCodeWeight a * normalizedCodeWeight b else 0

noncomputable def truncatedCodeWeight (n : ℕ) (d : DiskCode) : ℝ≥0∞ :=
  if d.depth ≤ n then normalizedCodeWeight d else 0

theorem truncatedCodeWeight_zero : (∑' d, truncatedCodeWeight 0 d) = 1 := by
  rw [tsum_eq_single DiskCode.point]
  · simp [truncatedCodeWeight, DiskCode.depth, normalizedCodeWeight]
  · intro d hd
    cases d <;> simp_all [truncatedCodeWeight, DiskCode.depth]

theorem truncatedCodeWeight_succ (n : ℕ) (d : DiskCode) :
    truncatedCodeWeight (n + 1) d = diskLayer (truncatedCodeWeight n) d := by
  cases d with
  | point => simp [truncatedCodeWeight, DiskCode.depth, normalizedCodeWeight, diskLayer]
  | bridge a b =>
    simp only [truncatedCodeWeight, DiskCode.depth, Nat.add_le_add_iff_right, max_le_iff,
      diskLayer, normalizedCodeWeight]
    split_ifs <;> simp_all
  | ring p s ns a b =>
    simp only [truncatedCodeWeight, DiskCode.depth, Nat.add_le_add_iff_right, max_le_iff,
      diskLayer, normalizedCodeWeight]
    split_ifs <;> simp_all

theorem truncatedCodeWeight_sum_le (n : ℕ) : (∑' d, truncatedCodeWeight n d) ≤ 2 := by
  induction n with
  | zero => rw [truncatedCodeWeight_zero]; norm_num
  | succ n ih =>
    simp_rw [truncatedCodeWeight_succ]
    rw [diskLayer_sum]
    calc
      _ ≤ 1 + (4 : ℝ≥0∞)⁻¹ * 2 ^ 2 := by gcongr
      _ = 2 := by norm_num [ENNReal.inv_mul_cancel]

/-- The minimal solution stays below an explicit scalar supersolution. -/
theorem normalizedCodeWeight_sum_le : (∑' d, normalizedCodeWeight d) ≤ 2 := by
  rw [ENNReal.tsum_eq_iSup_sum]
  apply iSup_le
  intro s
  let n := s.sup DiskCode.depth
  calc
    _ = ∑ d ∈ s, truncatedCodeWeight n d := by
      apply Finset.sum_congr rfl
      intro d hd
      simp [truncatedCodeWeight, show d.depth ≤ n from Finset.le_sup hd]
    _ ≤ ∑' d, truncatedCodeWeight n d := ENNReal.sum_le_tsum _
    _ ≤ 2 := truncatedCodeWeight_sum_le n

end CriticalFK.F14
