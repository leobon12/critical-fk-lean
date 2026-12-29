import CriticalFK.F14RunCDF
import CriticalFK.F10BinomialKernel

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def runSumMass (k j : ℕ) : ℝ≥0∞ :=
  ∑' ns : List ℕ, if ns.sum = j then runLaw k ns else 0

theorem runSumMass_zero (j : ℕ) : runSumMass 0 j = if j = 0 then 1 else 0 := by
  rw [runSumMass, tsum_eq_single ([] : List ℕ)]
  · simp [runLaw, tupleWeight, eq_comm]
  · intro ns hns
    cases ns with
    | nil => exact (hns rfl).elim
    | cons n ns => simp [runLaw, tupleWeight]

theorem runSumMass_cons (k j : ℕ) :
    runSumMass (k + 1) j = ∑' n : ℕ, geometricRun n *
      ∑' ns : List ℕ, if n + ns.sum = j then runLaw k ns else 0 := by
  unfold runSumMass
  rw [tsum_list_cons _ (by simp [runLaw_nil])]
  apply tsum_congr
  intro n
  rw [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro ns
  simp only [List.sum_cons, runLaw_cons]
  split_ifs <;> simp

theorem runSumMass_at_zero (k : ℕ) : runSumMass k 0 = (2⁻¹ : ℝ≥0∞) ^ k := by
  induction k with
  | zero => simp [runSumMass_zero]
  | succ k ih =>
    rw [runSumMass_cons, tsum_eq_single 0]
    · simp only [geometricRun_zero, zero_add]
      change 2⁻¹ * runSumMass k 0 = _
      rw [ih, pow_succ, mul_comm]
    · intro n hn
      have hfalse (ns : List ℕ) : ¬ n + ns.sum = 0 := by omega
      simp only [hfalse, if_false, tsum_zero, mul_zero]

theorem runSumMass_rec (k j : ℕ) :
    runSumMass (k + 1) (j + 1) = (2⁻¹ : ℝ≥0∞) *
      (runSumMass k (j + 1) + runSumMass (k + 1) j) := by
  rw [runSumMass_cons, tsum_eq_zero_add' ENNReal.summable]
  simp only [geometricRun_zero, zero_add]
  have he (n : ℕ) (ns : List ℕ) :
      (n + 1 + ns.sum = j + 1) ↔ (n + ns.sum = j) := by omega
  simp only [he, geometricRun_succ, mul_assoc, ENNReal.tsum_mul_left]
  rw [← runSumMass_cons]
  change 2⁻¹ * runSumMass k (j + 1) + 2⁻¹ * runSumMass (k + 1) j = _
  rw [mul_add]

theorem runSumMass_one (j : ℕ) : runSumMass 1 j = (2⁻¹ : ℝ≥0∞) ^ (j + 1) := by
  induction j with
  | zero => simp [runSumMass_at_zero]
  | succ j ih =>
    rw [runSumMass_rec 0 j, runSumMass_zero, if_neg (by omega), zero_add, ih,
      pow_succ, mul_comm]
    simp only [pow_succ]

theorem runSumMass_kernel (k j : ℕ) :
    runSumMass (k + 1) j = (F10.nbKernel k j : ℝ≥0∞) := by
  induction k generalizing j with
  | zero => simp [runSumMass_one, F10.nbKernel_zero, ENNReal.coe_pow, ENNReal.inv_pow]
  | succ k ih =>
    induction j with
    | zero => simp [runSumMass_at_zero, F10.nbKernel_right_zero, ENNReal.coe_pow, ENNReal.inv_pow]
    | succ j hj =>
      rw [runSumMass_rec (k + 1) j, ih, hj, F10.nbKernel_pascal]
      simp only [ENNReal.coe_mul, ENNReal.coe_add]
      norm_num

theorem runLaw_sum_test (k : ℕ) (f : ℕ → ℝ≥0∞) :
    (∑' ns, runLaw (k + 1) ns * f ns.sum) =
      ∑' j, (F10.nbKernel k j : ℝ≥0∞) * f j := by
  rw [← tsum_pushforward (runLaw (k + 1)) List.sum f]
  change (∑' j, runSumMass (k + 1) j * f j) = _
  simp only [runSumMass_kernel]

end CriticalFK.F14
