import CriticalFK.F14RunMoments

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def runCumulative (k r : ℕ) : ℝ≥0∞ :=
  ∑' ns : List ℕ, if ns.sum ≤ r then runLaw k ns else 0

theorem runCumulative_zero (r : ℕ) : runCumulative 0 r = 1 := by
  rw [runCumulative, tsum_eq_single ([] : List ℕ)]
  · simp [runLaw, tupleWeight]
  · intro ns hns
    cases ns with
    | nil => exact (hns rfl).elim
    | cons n ns => simp [runLaw, tupleWeight]

theorem runCumulative_cons (k r : ℕ) :
    runCumulative (k + 1) r = ∑' n : ℕ, geometricRun n *
      ∑' ns : List ℕ, if n + ns.sum ≤ r then runLaw k ns else 0 := by
  unfold runCumulative
  rw [tsum_list_cons _ (by simp [runLaw_nil])]
  apply tsum_congr
  intro n
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro ns
  simp only [List.sum_cons, runLaw_cons]
  split_ifs <;> simp

theorem geometricRun_zero : geometricRun 0 = (2⁻¹ : ℝ≥0∞) := by simp [geometricRun]

theorem geometricRun_succ (n : ℕ) : geometricRun (n + 1) =
    (2⁻¹ : ℝ≥0∞) * geometricRun n := by simp [geometricRun, pow_succ, mul_comm]

theorem runCumulative_at_zero (k : ℕ) : runCumulative k 0 = (2⁻¹ : ℝ≥0∞) ^ k := by
  induction k with
  | zero => simp [runCumulative_zero]
  | succ k ih =>
    rw [runCumulative_cons, tsum_eq_single 0]
    · simp only [geometricRun_zero, zero_add]
      change 2⁻¹ * runCumulative k 0 = _
      rw [ih, pow_succ, mul_comm]
    · intro n hn
      have hfalse (ns : List ℕ) : ¬ n + ns.sum ≤ 0 := by omega
      simp [hfalse]

theorem runCumulative_rec (k r : ℕ) :
    runCumulative (k + 1) (r + 1) = (2⁻¹ : ℝ≥0∞) *
      (runCumulative k (r + 1) + runCumulative (k + 1) r) := by
  rw [runCumulative_cons, tsum_eq_zero_add' ENNReal.summable]
  simp only [geometricRun_zero, zero_add]
  have he (n : ℕ) (ns : List ℕ) :
      (n + 1 + ns.sum ≤ r + 1) ↔ (n + ns.sum ≤ r) := by omega
  simp only [he, geometricRun_succ, mul_assoc, ENNReal.tsum_mul_left]
  rw [← runCumulative_cons]
  change 2⁻¹ * runCumulative k (r + 1) + 2⁻¹ * runCumulative (k + 1) r = _
  rw [mul_add]

theorem runCumulative_one (r : ℕ) :
    runCumulative 1 r + (2⁻¹ : ℝ≥0∞) ^ (r + 1) = 1 := by
  induction r with
  | zero => rw [runCumulative_at_zero]; norm_num [← two_mul, ENNReal.mul_inv_cancel]
  | succ r ih =>
    rw [runCumulative_rec 0 r, runCumulative_zero]
    calc
      _ = (2⁻¹ : ℝ≥0∞) * (1 + (runCumulative 1 r + 2⁻¹ ^ (r + 1))) := by
        rw [pow_succ]; ring
      _ = 1 := by rw [ih]; norm_num [ENNReal.inv_mul_cancel]

/-- The two complementary races of heads against tails. -/
theorem runCumulative_complement (l r : ℕ) :
    runCumulative (l + 1) r + runCumulative (r + 1) l = 1 := by
  induction l generalizing r with
  | zero => simpa only [zero_add, runCumulative_at_zero] using runCumulative_one r
  | succ l ih =>
    induction r with
    | zero => simpa only [zero_add, runCumulative_at_zero, add_comm] using runCumulative_one (l + 1)
    | succ r ir =>
      rw [runCumulative_rec (l + 1) r, runCumulative_rec (r + 1) l]
      calc
        _ = (2⁻¹ : ℝ≥0∞) *
          ((runCumulative (l + 1) (r + 1) + runCumulative (r + 1 + 1) l) +
            (runCumulative (l + 1 + 1) r + runCumulative (r + 1) (l + 1))) := by ring
        _ = 1 := by rw [ih (r + 1), ir]; norm_num [ENNReal.inv_mul_cancel]

end CriticalFK.F14
