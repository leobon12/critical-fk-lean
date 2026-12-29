import CriticalFK.F14RunDuality

namespace CriticalFK.F14
open scoped ENNReal

theorem geometric_run_sum : (∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ (n + 1)) = 1 := by
  rw [ENNReal.tsum_geometric_add_one]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by simp)

theorem runWeight_tuple (k : ℕ) (runs : List ℕ) :
    tupleWeight (fun (_ : Unit) n => (2⁻¹ : ℝ≥0∞) ^ (n + 1))
      (List.replicate k ()) runs = if runs.length = k then runWeight runs else 0 := by
  induction k generalizing runs with
  | zero => cases runs <;> simp [tupleWeight, runWeight]
  | succ k ih =>
    cases runs with
    | nil => simp [tupleWeight, List.replicate_succ]
    | cons n ns =>
      simp only [List.replicate_succ, tupleWeight, ih, List.length_cons,
        Nat.add_left_inj]
      by_cases hn : ns.length = k
      · simp only [hn, if_pos]
        unfold runWeight
        rw [← pow_add]
        congr 1
        simp
        omega
      · simp [hn]

theorem runWeight_length_sum (k : ℕ) :
    (∑' runs : List ℕ, if runs.length = k then runWeight runs else 0) = 1 := by
  simp_rw [← runWeight_tuple]
  apply tsum_tupleWeight_one
  intro u hu
  exact geometric_run_sum

theorem runWeight_cons (n : ℕ) (ns : List ℕ) :
    runWeight (n :: ns) = (2⁻¹ : ℝ≥0∞) ^ (n + 1) * runWeight ns := by
  unfold runWeight
  rw [← pow_add]
  congr 1
  simp
  omega

theorem runWeight_length_test (f : ℕ → ℝ≥0∞) :
    (∑' runs : List ℕ, runWeight runs * f runs.length) = ∑' k, f k := by
  rw [← tsum_pushforward runWeight List.length f]
  simp only [runWeight_length_sum, one_mul]

theorem runWeight_sum_test (f : ℕ → ℝ≥0∞) :
    (∑' n : ℕ, ∑' ns : List ℕ, runWeight (n :: ns) * f (n + ns.sum)) = ∑' k, f k := by
  rw [sum_run_duality]
  simp_rw [runWeight_cons, mul_assoc, ENNReal.tsum_mul_left,
    ENNReal.tsum_mul_right, geometric_run_sum, one_mul]
  exact runWeight_length_test f

end CriticalFK.F14
