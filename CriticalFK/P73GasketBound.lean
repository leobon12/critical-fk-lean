import CriticalFK.P73CriticalMajorant
import CriticalFK.P73Reductions

noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.P73
open S03

theorem criticalScale_ne_zero (j : ℕ) : criticalScale j ≠ 0 := by
  exact pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr P70.units_constants.2.1)

theorem gasketWeight_mono (j : ℕ) : Monotone (gasketWeight j) := by
  intro x y hxy
  simp only [gasketWeight]
  split_ifs
  · rfl
  · gcongr
    exact diskPartition_mono _ hxy

theorem scaled_gasket_bound (h : ∀ p, diskPartition p X ≤ criticalMajorant p)
    (j : ℕ) (hj : 0 < j) : criticalScale j * gasketWeight j X ≤ 4 := by
  have hkernel (l : ℕ) : (F10.nbKernel (j-1) l : ℝ≥0∞) ≤ 1 := by
    simpa only [F10.tsum_nbKernel] using
      (ENNReal.le_tsum (f := fun k => (F10.nbKernel k l : ℝ≥0∞)) (j-1))
  have hscale (l : ℕ) :
      criticalScale j * ENNReal.ofReal X ^ (j+l) * criticalScale l =
        (1/2 : ℝ≥0∞) ^ (j+l) := by
    rw [← criticalScale_fugacity, mul_pow]
    unfold criticalScale
    rw [pow_add]
    ring
  calc
    _ = ∑' l : ℕ, 2 * (Nat.choose (j+l-1) l : ℝ≥0∞) *
        (criticalScale j * ENNReal.ofReal X ^ (j+l) * diskPartition l X) := by
      simp only [gasketWeight, Nat.ne_of_gt hj, ↓reduceIte]
      simp_rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro l
      ring
    _ ≤ ∑' l : ℕ, 2 * (Nat.choose (j+l-1) l : ℝ≥0∞) *
        (criticalScale j * ENNReal.ofReal X ^ (j+l) * criticalMajorant l) := by
      apply ENNReal.tsum_le_tsum
      intro l
      gcongr
      exact h l
    _ = 2 * ∑' l : ℕ, (F10.nbKernel (j-1) l : ℝ≥0∞) * F10.diskCoeff l := by
      rw [← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro l
      rw [criticalMajorant, ← mul_assoc (criticalScale j * _), hscale,
        F10.coe_nbKernel, show j-1+l = j+l-1 by omega,
        show j+l-1+1 = j+l by omega]
      ring
    _ ≤ 2 * ∑' l : ℕ, F10.diskCoeff l := by
      gcongr with l
      exact mul_le_of_le_one_left' (hkernel l)
    _ = 4 := by rw [F10.diskCoeff_sum]; norm_num

theorem DiskDecomposition.gasket_finite (d : DiskDecomposition)
    (j : ℕ) (hj : 0 < j) (x : ℝ) (hX : x ≤ X) : gasketWeight j x ≠ ⊤ := by
  have hb := scaled_gasket_bound (d.critical_bound) j hj
  have hf : criticalScale j * gasketWeight j X ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) hb
  have hg := (ENNReal.lt_top_of_mul_ne_top_right hf (criticalScale_ne_zero j)).ne
  exact ne_top_of_le_ne_top hg (gasketWeight_mono j hX)

/-- Gasket finiteness and the exact ring formula from occurrence surgery. -/
theorem DiskDecomposition.gasketWeights (d : DiskDecomposition) : S03.U3_gasketWeights :=
  gasketWeights_iff_finite.mpr (fun j hj x _hx hX => d.gasket_finite j hj x hX)

theorem DiskDecomposition.recursion (d : DiskDecomposition) (hd : S03.U3_disk) : S03.E3_3 :=
  (E3_3_iff_extended d.gasketWeights hd).mpr (fun p hp x _hx => d.extended p hp x)

#print axioms DiskDecomposition.gasketWeights
#print axioms DiskDecomposition.recursion
end CriticalFK.P73
