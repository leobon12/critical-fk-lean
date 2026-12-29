import CriticalFK.F14PointedReflection
import CriticalFK.F14TsumSplit
import CriticalFK.F10Definitions

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def killedNatTest (g : ℕ → ℝ≥0∞) (s : ℤ) : ℝ≥0∞ :=
  if 0 ≤ s then g s.toNat else 0

lemma killedNatTest_nat (g : ℕ → ℝ≥0∞) (s : ℕ) : killedNatTest g s = g s := by
  simp [killedNatTest]

lemma killed_operator_face (n k : ℕ) (g : ℕ → ℝ≥0∞) :
    killedNatTest g ((n + 1 : ℕ) + ((k : ℤ) - 1)) = g (n + k) := by
  rw [show ((n + 1 : ℕ) : ℤ) + ((k : ℤ) - 1) = ((n + k : ℕ) : ℤ) by push_cast; ring,
    killedNatTest_nat]

lemma killed_operator_negative (n : ℕ) (g : ℕ → ℝ≥0∞) :
    (∑' j, normalizedPartition j * killedNatTest g ((n + 1 : ℕ) + (-(j : ℤ) - 2))) =
      ∑ j ∈ Finset.range n, normalizedPartition j * g (n - j - 1) := by
  have hh : (∑ j ∈ Finset.range n, normalizedPartition j *
      killedNatTest g ((n + 1 : ℕ) + (-(j : ℤ) - 2))) =
      ∑ j ∈ Finset.range n, normalizedPartition j * g (n - j - 1) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjn := Finset.mem_range.mp hj
    have he : ((n + 1 : ℕ) : ℤ) + (-(j : ℤ) - 2) = ((n - j - 1 : ℕ) : ℤ) := by omega
    rw [he, killedNatTest_nat]
  have ht (k : ℕ) : normalizedPartition (k + n) *
      killedNatTest g ((n + 1 : ℕ) + (-((k + n : ℕ) : ℤ) - 2)) = 0 := by
    rw [killedNatTest, if_neg (by omega), mul_zero]
  simpa using ennreal_tsum_split_congr _ _ (fun _ => 0) n hh ht

/-- The pointed transition separates into the killed raw walk and the new
pointed child. No integrability assumption is needed for this identity. -/
lemma pointed_operator_killed (n : ℕ) (g : ℕ → ℝ≥0∞) :
    (∑' a, pointedStepCoefficient (n + 1) a g) =
      (∑' z : ℤ, F10.rawWeight z * killedNatTest g ((n + 1 : ℕ) + z)) +
      (4 : ℝ≥0∞)⁻¹ * ∑' k, normalizedPartition (n + k) *
        ∑' j, (F10.nbKernel k j : ℝ≥0∞) * g j := by
  rw [pointed_operator_three_terms (n + 1) (by omega), raw_weight_test,
    killed_operator_negative]
  simp only [killed_operator_face, Nat.add_sub_cancel,
    show ∀ k : ℕ, n + 1 + k - 1 = n + k by omega,
    show ∀ j : ℕ, n + 1 - j - 2 = n - j - 1 by omega]

noncomputable def natPowerWeight (θ : ℝ) (q : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (((q : ℝ) + 1) ^ θ)

lemma natPowerWeight_finite (θ : ℝ) (q : ℕ) : natPowerWeight θ q ≠ ⊤ :=
  ENNReal.ofReal_ne_top

lemma killedNatTest_inverse_power (θ : ℝ) (s : ℤ) :
    killedNatTest (natPowerWeight (-θ)) s = F10.recordBarrier θ s := by
  by_cases hs : 0 ≤ s
  · have he : (s.toNat : ℝ) = (s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hs
    simp [killedNatTest, F10.recordBarrier, hs, natPowerWeight, he, add_comm]
  · simp [killedNatTest, F10.recordBarrier, hs]

end CriticalFK.F14
