import CriticalFK.F14PointedKernel
import CriticalFK.F14TutteBridge
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace CriticalFK.F14
open scoped ENNReal

lemma raw_weight_negative (j : ℕ) :
    F10.rawWeight (-(j : ℤ) - 2) = (4 : ℝ≥0∞)⁻¹ * normalizedPartition j := by
  rw [F10.rawWeight, if_pos (by omega)]
  rw [show (-(-(j : ℤ) - 2) - 2).toNat = j by omega,
    ← normalizedPartition_eq_diskCoeff]
  simp only [one_div]

lemma raw_weight_face (k : ℕ) :
    F10.rawWeight ((k : ℤ) - 1) = (4 : ℝ≥0∞)⁻¹ *
      ∑' j, (F10.nbKernel k j : ℝ≥0∞) * normalizedPartition j := by
  rw [F10.rawWeight, if_neg (by omega)]
  simp only [show ((k : ℤ) - 1 + 1).toNat = k by omega,
    F10.coe_nbKernel, normalizedPartition_eq_diskCoeff]
  simp only [one_div]

lemma raw_weight_test (H : ℤ → ℝ≥0∞) :
    (∑' z : ℤ, F10.rawWeight z * H z) =
      (4 : ℝ≥0∞)⁻¹ * (∑' j, normalizedPartition j * H (-(j : ℤ) - 2)) +
      (4 : ℝ≥0∞)⁻¹ * ∑' k, ∑' j,
        (F10.nbKernel k j : ℝ≥0∞) * normalizedPartition j * H ((k : ℤ) - 1) := by
  have he := (Equiv.addRight (-1 : ℤ)).tsum_eq (fun z => F10.rawWeight z * H z)
  have hs := tsum_of_nat_of_neg_add_one (f := fun z : ℤ => F10.rawWeight (z - 1) * H (z - 1))
    ENNReal.summable ENNReal.summable
  simp only [Equiv.coe_addRight, sub_eq_add_neg] at hs he
  rw [← he, hs]
  have hn (j : ℕ) : -((j : ℤ) + 1) + -1 = -(j : ℤ) - 2 := by omega
  simp only [hn, ← sub_eq_add_neg, raw_weight_face, raw_weight_negative]
  simp only [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  rw [add_comm]
  congr 1
  congr 1
  apply tsum_congr
  intro k
  rw [← ENNReal.tsum_mul_right]
  exact tsum_congr fun j => by ring

lemma pointed_bridge_reverse (p : ℕ) (g : ℕ → ℝ≥0∞) :
    (∑ j ∈ Finset.range (p - 1), normalizedPartition (p - j - 2) * g j) =
      ∑ j ∈ Finset.range (p - 1), normalizedPartition j * g (p - j - 2) := by
  rw [← Finset.sum_range_reflect (fun j => normalizedPartition (p - j - 2) * g j) (p - 1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have h1 : p - 1 - 1 - j = p - j - 2 := by omega
  have h2 : p - (p - 1 - 1 - j) - 2 = j := by omega
  rw [h1, show p - (p - j - 2) - 2 = j by omega]

lemma pointed_operator_three_terms (p : ℕ) (hp : 0 < p) (g : ℕ → ℝ≥0∞) :
    (∑' a, pointedStepCoefficient p a g) =
      (4 : ℝ≥0∞)⁻¹ * (∑ j ∈ Finset.range (p - 1), normalizedPartition j * g (p - j - 2)) +
      (4 : ℝ≥0∞)⁻¹ * (∑' k, ∑' j, (F10.nbKernel k j : ℝ≥0∞) *
        normalizedPartition j * g (p + k - 1)) +
      (4 : ℝ≥0∞)⁻¹ * ∑' k, normalizedPartition (p + k - 1) *
        ∑' j, (F10.nbKernel k j : ℝ≥0∞) * g j := by
  rw [pointedStepCoefficient_sum p hp, pointed_bridge_reverse]
  simp only [mul_add, ENNReal.tsum_add]
  have he (k : ℕ) : (∑' j, (F10.nbKernel k j : ℝ≥0∞) *
      (normalizedPartition (p + k - 1) * g j)) =
      normalizedPartition (p + k - 1) * ∑' j, (F10.nbKernel k j : ℝ≥0∞) * g j := by
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun j => by ring
  simp_rw [he]
  simp only [mul_assoc]
  ring

end CriticalFK.F14
