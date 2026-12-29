import CriticalFK.F14QuadraticBump
import CriticalFK.F14RunExpectation

namespace CriticalFK.F14
open Real

lemma runLaw_bounded_real_test (k : ℕ) (F : ℝ → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) :
    Summable (fun ns : List ℕ => (runLaw k ns).toReal * F ((ns.sum : ℝ) - 1)) := by
  apply runLaw_bounded_summable k (fun n => F ((n : ℝ) - 1))
  intro n
  rw [abs_of_nonneg (hF _).1]
  exact (hF _).2

lemma rawPairTest_quadratic (j : ℕ) (a b c : ℝ) :
    rawPairTest j (fun x => a + b * x + c * x ^ 2) =
      a * rawPairTest j (fun _ => 1) + b * rawPairTest j id + c * rawPairTest j (fun x => x ^ 2) := by
  have h₀ := (runLaw_hasSum_zero (j + 1)).mul_right a
  have h₁ := (runLaw_shifted_one_hasSum (j + 1)).mul_left b
  have h₂ := (runLaw_shifted_two_hasSum (j + 1)).mul_left c
  have he : (∑' ns : List ℕ, (runLaw (j + 1) ns).toReal *
      (a + b * ((ns.sum : ℝ) - 1) + c * ((ns.sum : ℝ) - 1) ^ 2)) =
      a + b * ((j + 1 : ℕ) - 1 : ℝ) + c * ((((j + 1 : ℕ) : ℝ) - 1) ^ 2 + 2 * (j + 1 : ℕ)) := by
    have h := (h₀.add h₁).add h₂
    have hh : (fun ns : List ℕ => (runLaw (j + 1) ns).toReal *
        (a + b * ((ns.sum : ℝ) - 1) + c * ((ns.sum : ℝ) - 1) ^ 2)) =
        (fun ns => (runLaw (j + 1) ns).toReal * a +
          b * ((runLaw (j + 1) ns).toReal * ((ns.sum : ℝ) - 1)) +
          c * ((runLaw (j + 1) ns).toReal * ((ns.sum : ℝ) - 1) ^ 2)) := by funext ns; ring
    rw [hh, h.tsum_eq]
    ring
  rw [rawPairTest, he, rawPairTest_one, rawPairTest_mean, rawPairTest_second]
  push_cast
  ring

lemma rawPairTest_quadratic_le (j : ℕ) (F : ℝ → ℝ)
    (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1) (a b c : ℝ)
    (hb : ∀ x, a + b * x + c * x ^ 2 ≤ F x) :
    a * rawPairTest j (fun _ => 1) + b * rawPairTest j id +
      c * rawPairTest j (fun x => x ^ 2) ≤ rawPairTest j F := by
  rw [← rawPairTest_quadratic, rawPairTest, rawPairTest]
  have hf := criticalF_pos partition_finite j
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add (hb _)
  have h₀ := (runLaw_hasSum_zero (j + 1)).summable.mul_right a
  have h₁ := (runLaw_shifted_one_hasSum (j + 1)).summable.mul_left b
  have h₂ := (runLaw_shifted_two_hasSum (j + 1)).summable.mul_left c
  have hs : Summable (fun ns : List ℕ => (runLaw (j + 1) ns).toReal *
      (a + b * ((ns.sum : ℝ) - 1) + c * ((ns.sum : ℝ) - 1) ^ 2)) := by
    apply ((h₀.add h₁).add h₂).congr
    intro ns
    ring
  apply hs.tsum_le_tsum _ (runLaw_bounded_real_test (j + 1) F hF)
  intro ns
  exact mul_le_mul_of_nonneg_left (hb _) ENNReal.toReal_nonneg

lemma rawPairTest_nonneg (j : ℕ) (F : ℝ → ℝ) (hF : ∀ x, 0 ≤ F x) : 0 ≤ rawPairTest j F := by
  unfold rawPairTest
  have hf := (criticalF_pos partition_finite j).le
  exact mul_nonneg (div_nonneg hf (by norm_num))
    (add_nonneg (hF _) (tsum_nonneg fun ns => mul_nonneg ENNReal.toReal_nonneg (hF _)))

lemma rawPairTest_truncated_second_bound {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ j : ℕ, criticalF j * ((j : ℝ) + 1) * ((j : ℝ) + 2) ≤ A * log ((j : ℝ) + 2))
    (N : ℕ) : (∑ j ∈ Finset.range N, rawPairTest j (fun x => x ^ 2)) ≤
      A * N * log ((N : ℝ) + 2) / 2 + 1 := by
  have he (j : ℕ) : rawPairTest j (fun x => x ^ 2) =
      rawPairTest j (fun x => (x + 1) ^ 2) + criticalF j / 2 := by
    rw [rawPairTest_second, rawPairTest_centered_second]
    ring
  simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_div]
  have h := rawPairTest_truncated_variance_bound hA hb N
  linarith [criticalF_partial_sum_le_two N]

end CriticalFK.F14
