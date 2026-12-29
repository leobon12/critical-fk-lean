import CriticalFK.F14RawMixture

namespace CriticalFK.F14
open Filter
open scoped ENNReal Topology

theorem criticalF_hasSum : HasSum criticalF 2 := by
  have h := ENNReal.hasSum_toReal
    (show (∑' p, normalizedPartition p) ≠ ⊤ by rw [normalizedPartition_sum]; simp)
  rw [← ENNReal.tsum_toReal_eq (fun p => normalizedPartition_ne_top p),
    normalizedPartition_sum] at h
  simpa only [normalizedPartition, ENNReal.toReal_ofReal
    (le_of_lt (criticalF_pos partition_finite _)), ENNReal.toReal_ofNat] using h

theorem criticalF_partial_sum_le_two (N : ℕ) :
    (∑ j ∈ Finset.range N, criticalF j) ≤ 2 := by
  rw [← criticalF_hasSum.tsum_eq]
  exact Summable.sum_le_tsum (Finset.range N)
    (fun j _ => (criticalF_pos partition_finite j).le) criticalF_hasSum.summable

theorem runLaw_shifted_one_hasSum (k : ℕ) :
    HasSum (fun ns : List ℕ => (runLaw k ns).toReal * ((ns.sum : ℝ) - 1))
      ((k : ℝ) - 1) := by
  convert (runLaw_hasSum_one k).sub (runLaw_hasSum_zero k) using 1 <;>
    first | rfl | (funext ns; ring)

theorem runLaw_shifted_two_hasSum (k : ℕ) :
    HasSum (fun ns : List ℕ => (runLaw k ns).toReal * ((ns.sum : ℝ) - 1) ^ 2)
      (((k : ℝ) - 1) ^ 2 + 2 * k) := by
  have h := ((runLaw_hasSum_two k).sub
    ((runLaw_hasSum_one k).mul_left 2)).add (runLaw_hasSum_zero k)
  convert h using 1 <;> first | rfl | (funext ns; ring) | ring

/-- A finite component of the signed raw law, before summing the mixing
perimeter. This definition is used only with integrable tests below. -/
noncomputable def rawPairTest (j : ℕ) (h : ℝ → ℝ) : ℝ :=
  criticalF j / 4 * (h (-(j : ℝ) - 2) +
    ∑' ns : List ℕ, (runLaw (j + 1) ns).toReal * h ((ns.sum : ℝ) - 1))

theorem rawPairTest_one (j : ℕ) : rawPairTest j (fun _ => 1) = criticalF j / 2 := by
  simp only [rawPairTest, mul_one, (runLaw_hasSum_zero (j + 1)).tsum_eq]
  ring

theorem rawPairTest_mean (j : ℕ) : rawPairTest j id = -(criticalF j / 2) := by
  simp only [rawPairTest, id_eq, (runLaw_shifted_one_hasSum (j + 1)).tsum_eq,
    Nat.cast_add, Nat.cast_one]
  ring

theorem rawPairTest_centered_mean (j : ℕ) :
    rawPairTest j (fun x => x + 1) = 0 := by
  simp only [rawPairTest, sub_add_cancel, (runLaw_hasSum_one (j + 1)).tsum_eq,
    Nat.cast_add, Nat.cast_one]
  ring

theorem rawPairTest_second (j : ℕ) :
    rawPairTest j (fun x => x ^ 2) =
      criticalF j / 2 * ((j : ℝ) ^ 2 + 3 * j + 3) := by
  simp only [rawPairTest, (runLaw_shifted_two_hasSum (j + 1)).tsum_eq,
    Nat.cast_add, Nat.cast_one]
  ring

theorem rawPairTest_centered_second (j : ℕ) :
    rawPairTest j (fun x => (x + 1) ^ 2) =
      criticalF j / 2 * ((j : ℝ) + 1) * ((j : ℝ) + 2) := by
  simp only [rawPairTest, sub_add_cancel, (runLaw_hasSum_two (j + 1)).tsum_eq,
    Nat.cast_add, Nat.cast_one]
  ring

/-- Cutting off the mixing perimeter preserves cancellation exactly. -/
theorem rawPairTest_truncated_mean (N : ℕ) :
    (∑ j ∈ Finset.range N, rawPairTest j id) =
      -(∑ j ∈ Finset.range N, criticalF j) / 2 := by
  simp only [rawPairTest_mean, Finset.sum_neg_distrib, ← Finset.sum_div]
  ring

theorem rawPairTest_truncated_mean_bound (N : ℕ) :
    |∑ j ∈ Finset.range N, rawPairTest j id| ≤ 1 := by
  rw [rawPairTest_truncated_mean, abs_div, abs_neg, abs_of_nonneg
    (Finset.sum_nonneg (fun j _ => (criticalF_pos partition_finite j).le))]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [criticalF_partial_sum_le_two N]

theorem rawPairTest_truncated_mean_limit :
    Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N, rawPairTest j id)
      atTop (𝓝 (-1)) := by
  have h := (criticalF_hasSum.tendsto_sum_nat.neg).div_const 2
  norm_num at h
  simpa only [rawPairTest_truncated_mean] using h

theorem rawPairTest_truncated_centered_mean (N : ℕ) :
    (∑ j ∈ Finset.range N, rawPairTest j (fun x => x + 1)) = 0 := by
  simp only [rawPairTest_centered_mean, Finset.sum_const_zero]

theorem rawPairTest_truncated_centered_second (N : ℕ) :
    (∑ j ∈ Finset.range N, rawPairTest j (fun x => (x + 1) ^ 2)) =
      (∑ j ∈ Finset.range N,
        criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2)) / 2 := by
  simp only [rawPairTest_centered_second, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  ring

end CriticalFK.F14
