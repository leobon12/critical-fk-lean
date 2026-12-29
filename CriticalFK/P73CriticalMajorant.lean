import CriticalFK.P73Exhaustion
import CriticalFK.F10DiskFixedPoint
import CriticalFK.P70Units

noncomputable section
open scoped ENNReal BigOperators
namespace CriticalFK.P73
open S03

def criticalScale (p : ℕ) : ℝ≥0∞ := ENNReal.ofReal cStar ^ p
def criticalMajorant (p : ℕ) : ℝ≥0∞ := criticalScale p * F10.diskCoeff p

theorem criticalScale_square : ENNReal.ofReal cStar ^ 2 = 8 := by
  rw [← ENNReal.ofReal_pow P70.units_constants.2.1.le,
    P70.units_constants.2.2.2.1]
  norm_num

theorem criticalScale_fugacity : ENNReal.ofReal cStar * ENNReal.ofReal X = 1/2 := by
  rw [← ENNReal.ofReal_mul P70.units_constants.2.1.le,
    P70.units_constants.2.2.2.2]
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem criticalScale_bridge (p i : ℕ) (hi : i < p-1) :
    criticalScale i * criticalScale (p-2-i) = criticalScale p * (1/8) := by
  have hp : p = i + (p-2-i) + 2 := by omega
  have he : criticalScale p =
      8 * (criticalScale i * criticalScale (p-2-i)) := by
    unfold criticalScale
    conv_lhs => rw [hp, pow_add, pow_add, criticalScale_square]
    ring
  rw [he, mul_comm 8, mul_assoc]
  simp only [one_div, ENNReal.mul_inv_cancel (by norm_num : (8 : ℝ≥0∞) ≠ 0)
    (by simp), mul_one]

theorem criticalScale_ring (p j l : ℕ) (hp : 0 < p) :
    2 * ENNReal.ofReal X ^ (j+1+l) * criticalScale l * criticalScale (p+j-1) =
      criticalScale p * ((1/4) * (1/2) ^ (j+l+1)) := by
  have he : ENNReal.ofReal cStar ^ 2 *
      (criticalScale l * criticalScale (p+j-1)) =
      criticalScale p * ENNReal.ofReal cStar ^ (j+1+l) := by
    unfold criticalScale
    simp only [← pow_add]
    congr 1
    omega
  calc
    _ = ((1/4 : ℝ≥0∞)*8) *
        (ENNReal.ofReal X ^ (j+1+l) * criticalScale l * criticalScale (p+j-1)) := by
      have h : (1/4 : ℝ≥0∞)*8 = 2 := by
        rw [show (8 : ℝ≥0∞) = 4 * 2 by norm_num, ← mul_assoc, one_div,
          ENNReal.inv_mul_cancel (by norm_num) (by simp), one_mul]
      rw [h]
      ring
    _ = (1/4) * ENNReal.ofReal X ^ (j+1+l) *
        (ENNReal.ofReal cStar ^ 2 *
          (criticalScale l * criticalScale (p+j-1))) := by
      rw [criticalScale_square]
      ring
    _ = criticalScale p * ((1/4) *
        (ENNReal.ofReal cStar * ENNReal.ofReal X) ^ (j+1+l)) := by
      rw [he, mul_pow]
      ring
    _ = _ := by rw [criticalScale_fugacity, show j+1+l = j+l+1 by omega]

theorem rawDiskStep_scale (b : ℕ → ℝ≥0∞) (p : ℕ) :
    rawDiskStep X (fun i => criticalScale i * b i) p =
      criticalScale p * F10.diskStep b p := by
  by_cases hp : p = 0
  · simp [hp, rawDiskStep, F10.diskStep, criticalScale]
  have hp' := Nat.pos_of_ne_zero hp
  simp only [rawDiskStep, F10.diskStep, hp, ↓reduceIte, mul_add]
  congr 1
  · rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    calc
      _ = (criticalScale i * criticalScale (p-2-i)) * (b i * b (p-2-i)) := by ring
      _ = _ := by rw [criticalScale_bridge p i (Finset.mem_range.mp hi)]
  · simp_rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro j
    apply tsum_congr
    intro l
    calc
      _ = (2 * ENNReal.ofReal X ^ (j+1+l) * criticalScale l * criticalScale (p+j-1)) *
          ((Nat.choose (j+l) l : ℝ≥0∞) * b l * b (p+j-1)) := by ring
      _ = _ := by rw [criticalScale_ring p j l hp']; ring

theorem criticalMajorant_fixed : rawDiskStep X criticalMajorant = criticalMajorant := by
  funext p
  change rawDiskStep X (fun i => criticalScale i * F10.diskCoeff i) p = _
  rw [rawDiskStep_scale, F10.diskCoeff_fixed]
  rfl

theorem criticalMajorant_ne_top (p : ℕ) : criticalMajorant p ≠ ⊤ := by
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (by simp)) (F10.diskCoeff_ne_top p)

theorem DiskDecomposition.critical_bound (d : DiskDecomposition) (p : ℕ) :
    diskPartition p X ≤ criticalMajorant p := by
  exact d.partition_le_prefixed X criticalMajorant (le_of_eq criticalMajorant_fixed) p

theorem diskPartition_mono (p : ℕ) : Monotone (diskPartition p) := by
  intro x y hxy
  apply ENNReal.tsum_le_tsum
  intro D
  exact mul_le_mul le_rfl (pow_le_pow_left₀ zero_le (ENNReal.ofReal_le_ofReal hxy) _)
    zero_le zero_le

theorem DiskDecomposition.disk_finite (d : DiskDecomposition)
    (p : ℕ) (x : ℝ) (hX : x ≤ X) : diskPartition p x ≠ ⊤ :=
  ne_top_of_le_ne_top (criticalMajorant_ne_top p)
    ((diskPartition_mono p hX).trans (d.critical_bound p))

#print axioms DiskDecomposition.critical_bound
#print axioms DiskDecomposition.disk_finite
end CriticalFK.P73
