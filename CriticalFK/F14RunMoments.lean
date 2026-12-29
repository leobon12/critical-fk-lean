import CriticalFK.F14RunSums
import Mathlib.Analysis.SpecificLimits.Normed

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def geometricRun (n : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ (n + 1)

theorem geometricRun_ofReal (n : ℕ) :
    geometricRun n = ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
  simp [geometricRun, ENNReal.ofReal_pow, ENNReal.inv_pow]

theorem geometricRun_mean : (∑' n : ℕ, geometricRun n * n) = 1 := by
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2 : ℝ)
  have he (n : ℕ) : ((n : ℝ) * (1 / 2 : ℝ) ^ n) * (1 / 2) =
      (1 / 2 : ℝ) ^ (n + 1) * n := by rw [pow_succ]; ring
  simp only [he] at h
  have hn (n : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * n := by positivity
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * n) := by
      apply tsum_congr
      intro n
      rw [geometricRun_ofReal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal _ := (ENNReal.ofReal_tsum_of_nonneg hn h.summable).symm
    _ = 1 := by rw [h.tsum_eq]; norm_num

theorem geometricRun_second : (∑' n : ℕ, geometricRun n * (n : ℝ≥0∞) ^ 2) = 3 := by
  have h := (hasSum_sq_mul_geometric_of_norm_lt_one
    (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_right (1 / 2 : ℝ)
  have he (n : ℕ) : ((n : ℝ) ^ 2 * (1 / 2 : ℝ) ^ n) * (1 / 2) =
      (1 / 2 : ℝ) ^ (n + 1) * (n : ℝ) ^ 2 := by rw [pow_succ]; ring
  simp only [he] at h
  have hn (n : ℕ) : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * (n : ℝ) ^ 2 := by positivity
  calc
    _ = ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1) * (n : ℝ) ^ 2) := by
      apply tsum_congr
      intro n
      rw [geometricRun_ofReal, ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_pow (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    _ = ENNReal.ofReal _ := (ENNReal.ofReal_tsum_of_nonneg hn h.summable).symm
    _ = 3 := by rw [h.tsum_eq]; norm_num

/-- A probability distribution on the full run vector at fixed outer length. -/
noncomputable def runLaw (k : ℕ) (runs : List ℕ) : ℝ≥0∞ :=
  tupleWeight (fun (_ : Unit) n => geometricRun n) (List.replicate k ()) runs

theorem runLaw_eq (k : ℕ) (runs : List ℕ) :
    runLaw k runs = if runs.length = k then runWeight runs else 0 := runWeight_tuple k runs

theorem runLaw_sum (k : ℕ) : (∑' runs, runLaw k runs) = 1 := by
  simp only [runLaw_eq, runWeight_length_sum]

theorem runLaw_cons (k n : ℕ) (ns : List ℕ) :
    runLaw (k + 1) (n :: ns) = geometricRun n * runLaw k ns := by
  simp only [runLaw, List.replicate_succ, tupleWeight]

theorem runLaw_nil (k : ℕ) : runLaw (k + 1) [] = 0 := by
  simp [runLaw, List.replicate_succ, tupleWeight]

theorem runLaw_mean (k : ℕ) : (∑' runs, runLaw k runs * (runs.sum : ℝ≥0∞)) = k := by
  have h := tupleWeight_moment (fun (_ : Unit) n => geometricRun n)
    (fun n : ℕ => (n : ℝ≥0∞)) (List.replicate k ()) (fun _ _ => geometric_run_sum)
  simp only [geometricRun_mean, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, mul_one] at h
  have he (ns : List ℕ) : (ns.map (fun (n : ℕ) => (n : ℝ≥0∞))).sum = ((ns.sum : ℕ) : ℝ≥0∞) := by
    induction ns with
    | nil => simp
    | cons n ns ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
  simpa only [runLaw, he] using h

theorem runLaw_second (k : ℕ) :
    (∑' runs, runLaw k runs * (runs.sum : ℝ≥0∞) ^ 2) = (k : ℝ≥0∞) ^ 2 + 2 * k := by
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
        geometricRun n * runLaw k ns * ((n : ℝ≥0∞) + ns.sum) ^ 2 =
          geometricRun n * (n : ℝ≥0∞) ^ 2 * runLaw k ns +
          2 * (geometricRun n * n) * (runLaw k ns * ns.sum) +
          geometricRun n * (runLaw k ns * (ns.sum : ℝ≥0∞) ^ 2) := by ring
    simp only [he, ENNReal.tsum_add, ENNReal.tsum_mul_left, runLaw_sum, mul_one,
      runLaw_mean, ih, ENNReal.tsum_mul_right, geometricRun_mean, geometricRun_second]
    have hg : (∑' n, geometricRun n) = 1 := geometric_run_sum
    rw [hg]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

end CriticalFK.F14
