import CriticalFK.F14RunMoments

namespace CriticalFK.F14
open scoped ENNReal

theorem geometricRun_moment (m : ℕ) :
    (∑' n : ℕ, geometricRun n * (n : ℝ≥0∞) ^ m) =
      ENNReal.ofReal ((∑ j ∈ Finset.range (m + 1),
        (Nat.stirlingSecond m j : ℝ) * j.factorial * (1 / 2 : ℝ) ^ j /
          (1 - 1 / 2 : ℝ) ^ (j + 1)) * (1 / 2)) := by
  have h := (hasSum_pow_mul_geometric_of_norm_lt_one m
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2 : ℝ)
  have he (n : ℕ) : ((n : ℝ) ^ m * (1 / 2 : ℝ) ^ n) * (1 / 2) =
      (1 / 2 : ℝ) ^ (n + 1) * (n : ℝ) ^ m := by rw [pow_succ]; ring
  simp only [he] at h
  have hn (n : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * (n : ℝ) ^ m := by positivity
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * (n : ℝ) ^ m) := by
      apply tsum_congr
      intro n
      rw [geometricRun_ofReal, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal _ := (ENNReal.ofReal_tsum_of_nonneg hn h.summable).symm
    _ = _ := congrArg ENNReal.ofReal h.tsum_eq

theorem geometricRun_third : (∑' n : ℕ, geometricRun n * (n : ℝ≥0∞) ^ 3) = 13 := by
  rw [geometricRun_moment]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond]

theorem geometricRun_fourth : (∑' n : ℕ, geometricRun n * (n : ℝ≥0∞) ^ 4) = 75 := by
  rw [geometricRun_moment]
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond]

theorem runLaw_product_sum (k : ℕ) (f g : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑' ns : List ℕ,
      geometricRun n * runLaw k ns * (f n * g ns.sum)) =
      (∑' n, geometricRun n * f n) * (∑' ns, runLaw k ns * g ns.sum) := by
  have he (n : ℕ) (ns : List ℕ) :
      geometricRun n * runLaw k ns * (f n * g ns.sum) =
        (geometricRun n * f n) * (runLaw k ns * g ns.sum) := by ring
  simp only [he, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

theorem runLaw_third (k : ℕ) :
    (∑' runs, runLaw k runs * (runs.sum : ℝ≥0∞) ^ 3) =
      (k : ℝ≥0∞) ^ 3 + 6 * (k : ℝ≥0∞) ^ 2 + 6 * k := by
  induction k with
  | zero =>
    rw [tsum_eq_single ([] : List ℕ)]
    · simp
    · intro ns hns
      cases ns with
      | nil => exact (hns rfl).elim
      | cons n ns => simp [runLaw, tupleWeight]
  | succ k ih =>
    rw [tsum_list_cons _ (by simp [runLaw_nil])]
    simp only [runLaw_cons, List.sum_cons, Nat.cast_add]
    have he (n : ℕ) (ns : List ℕ) :
        geometricRun n * runLaw k ns * ((n : ℝ≥0∞) + ns.sum) ^ 3 =
          geometricRun n * (n : ℝ≥0∞) ^ 3 * runLaw k ns +
          3 * (geometricRun n * (n : ℝ≥0∞) ^ 2) * (runLaw k ns * ns.sum) +
          3 * (geometricRun n * n) * (runLaw k ns * (ns.sum : ℝ≥0∞) ^ 2) +
          geometricRun n * (runLaw k ns * (ns.sum : ℝ≥0∞) ^ 3) := by ring
    simp only [he, ENNReal.tsum_add, ENNReal.tsum_mul_left, runLaw_sum, mul_one,
      runLaw_mean, runLaw_second, ih, ENNReal.tsum_mul_right,
      geometricRun_mean, geometricRun_second, geometricRun_third]
    have hg : (∑' n, geometricRun n) = 1 := geometric_run_sum
    rw [hg]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

theorem runLaw_fourth (k : ℕ) :
    (∑' runs, runLaw k runs * (runs.sum : ℝ≥0∞) ^ 4) =
      (k : ℝ≥0∞) ^ 4 + 12 * (k : ℝ≥0∞) ^ 3 +
        36 * (k : ℝ≥0∞) ^ 2 + 26 * k := by
  induction k with
  | zero =>
    rw [tsum_eq_single ([] : List ℕ)]
    · simp
    · intro ns hns
      cases ns with
      | nil => exact (hns rfl).elim
      | cons n ns => simp [runLaw, tupleWeight]
  | succ k ih =>
    rw [tsum_list_cons _ (by simp [runLaw_nil])]
    simp only [runLaw_cons, List.sum_cons, Nat.cast_add]
    have he (n : ℕ) (ns : List ℕ) :
        geometricRun n * runLaw k ns * ((n : ℝ≥0∞) + ns.sum) ^ 4 =
          geometricRun n * (n : ℝ≥0∞) ^ 4 * runLaw k ns +
          4 * (geometricRun n * (n : ℝ≥0∞) ^ 3) * (runLaw k ns * ns.sum) +
          6 * (geometricRun n * (n : ℝ≥0∞) ^ 2) * (runLaw k ns * (ns.sum : ℝ≥0∞) ^ 2) +
          4 * (geometricRun n * n) * (runLaw k ns * (ns.sum : ℝ≥0∞) ^ 3) +
          geometricRun n * (runLaw k ns * (ns.sum : ℝ≥0∞) ^ 4) := by ring
    simp only [he, ENNReal.tsum_add, ENNReal.tsum_mul_left, runLaw_sum, mul_one,
      runLaw_mean, runLaw_second, runLaw_third, ih, ENNReal.tsum_mul_right,
      geometricRun_mean, geometricRun_second, geometricRun_third, geometricRun_fourth]
    have hg : (∑' n, geometricRun n) = 1 := geometric_run_sum
    rw [hg]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

end CriticalFK.F14
