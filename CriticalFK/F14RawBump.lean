import CriticalFK.F14RawQuadratics

namespace CriticalFK.F14
open Real

lemma raw_bump_truncated_lower {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ j : ℕ, criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ A * log ((j : ℝ) + 2))
    {p : ℕ} (hp : 0 < p) (N : ℕ) (x : ℝ) :
    perimeterBump p x ≤ (∑ j ∈ Finset.range N,
      rawPairTest j (fun z => perimeterBump p (x + z))) +
      (∑' k, criticalF (k + N)) / 2 + 8 / (p : ℝ) +
      16 / (p : ℝ) ^ 2 * (A * N * log ((N : ℝ) + 2) / 2 + 1) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have ht : 0 ≤ ∑' k, criticalF (k + N) := tsum_nonneg fun k => (criticalF_pos partition_finite _).le
  have hlog : 0 ≤ log ((N : ℝ) + 2) := log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hv : 0 ≤ A * N * log ((N : ℝ) + 2) / 2 + 1 := by positivity
  by_cases hx : perimeterBump p x = 0
  · rw [hx]
    have hz : 0 ≤ ∑ j ∈ Finset.range N, rawPairTest j (fun z => perimeterBump p (x + z)) :=
      Finset.sum_nonneg fun j _ => rawPairTest_nonneg j _ (fun z => perimeterBump_nonneg _ _)
    positivity
  have hxpos : 0 < perimeterBump p x := lt_of_le_of_ne (perimeterBump_nonneg p x) (Ne.symm hx)
  let a := perimeterBump p x
  let b := -32 * (x / p - 1) / p
  let c := -16 / (p : ℝ) ^ 2
  have hquad (j : ℕ) := rawPairTest_quadratic_le j (fun z => perimeterBump p (x + z))
    (fun z => ⟨perimeterBump_nonneg _ _, perimeterBump_le_one _ _⟩) a b c
    (fun z => by
      have h := perimeterBump_quadratic_lower hxpos z
      dsimp [a, b, c]
      convert h using 1 <;> ring)
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range N) => hquad j)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hmass : (∑ j ∈ Finset.range N, rawPairTest j (fun _ => 1)) =
      1 - (∑' k, criticalF (k + N)) / 2 := by
    simp only [rawPairTest_one, ← Finset.sum_div]
    have h := criticalF_hasSum.summable.sum_add_tsum_nat_add N
    rw [criticalF_hasSum.tsum_eq] at h
    linarith
  have hmean : -(8 / (p : ℝ)) ≤ b * ∑ j ∈ Finset.range N, rawPairTest j id := by
    have hbabs : |b| ≤ 8 / (p : ℝ) := by
      dsimp [b]
      rw [abs_div, abs_of_pos hp0, show -32 * (x / p - 1) = -(32 * (x / p - 1)) by ring, abs_neg]
      exact div_le_div_of_nonneg_right (perimeterBump_slope_bound hxpos) hp0.le
    have hm := rawPairTest_truncated_mean_bound N
    have hh : |b * ∑ j ∈ Finset.range N, rawPairTest j id| ≤ 8 / (p : ℝ) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hm (abs_nonneg b)).trans (by simpa using hbabs)
    exact (abs_le.mp hh).1
  have hvar := mul_le_mul_of_nonneg_left (rawPairTest_truncated_second_bound hA hb N)
    (show 0 ≤ 16 / (p : ℝ) ^ 2 by positivity)
  have hatail : a * ((∑' k, criticalF (k + N)) / 2) ≤ (∑' k, criticalF (k + N)) / 2 := by
    simpa using mul_le_mul_of_nonneg_right (perimeterBump_le_one p x) (div_nonneg ht (by norm_num))
  rw [hmass] at hsum
  dsimp [c] at hsum
  rw [neg_div] at hsum
  change a ≤ _
  linear_combination hsum + hvar + hmean + hatail

end CriticalFK.F14
