import CriticalFK.F14RunCDF

namespace CriticalFK.F14
open scoped ENNReal

noncomputable def ringPairFactor (l r : ℕ) : ℝ≥0∞ :=
  ∑' ns : List ℕ, if 0 < ns.length ∧ ns.sum = l ∧ ns.length ≤ r + 1
    then runWeight ns else 0

theorem ringPairFactor_cumulative (l r : ℕ) :
    ringPairFactor l r = runCumulative (l + 1) r := by
  rw [ringPairFactor, tsum_list_cons _ (by simp)]
  rw [← ENNReal.tsum_prod]
  have hd := dualRunsEquiv.tsum_eq (fun x : ℕ × List ℕ =>
    if 0 < (x.1 :: x.2).length ∧ (x.1 :: x.2).sum = l ∧
        (x.1 :: x.2).length ≤ r + 1 then runWeight (x.1 :: x.2) else 0)
  rw [← hd]
  change (∑' x : ℕ × List ℕ,
    if 0 < ((dualRuns x).1 :: (dualRuns x).2).length ∧
      ((dualRuns x).1 :: (dualRuns x).2).sum = l ∧
      ((dualRuns x).1 :: (dualRuns x).2).length ≤ r + 1
      then runWeight ((dualRuns x).1 :: (dualRuns x).2) else 0) = _
  have he (x : ℕ × List ℕ) :
      (0 < ((dualRuns x).1 :: (dualRuns x).2).length ∧
        ((dualRuns x).1 :: (dualRuns x).2).sum = l ∧
        ((dualRuns x).1 :: (dualRuns x).2).length ≤ r + 1) ↔
      x.2.length = l ∧ x.1 + x.2.sum ≤ r := by
    simp only [List.length_cons, List.sum_cons, (dualRuns_counts x).1, (dualRuns_counts x).2]
    omega
  simp_rw [he, runWeight_dual]
  rw [ENNReal.tsum_prod']
  unfold runCumulative
  rw [tsum_list_cons _ (by simp [runLaw_nil])]
  apply tsum_congr
  intro n
  apply tsum_congr
  intro ns
  rw [runLaw_eq]
  simp only [List.sum_cons, List.length_cons, Nat.add_right_cancel_iff]
  split_ifs <;> simp_all

theorem ringPairFactor_complement (l r : ℕ) :
    ringPairFactor l r + ringPairFactor r l = 1 := by
  simp only [ringPairFactor_cumulative, runCumulative_complement]

theorem ringPairFactor_weighted {A : Type*} (p : A → ℕ) (f : A → ℝ≥0∞) :
    (∑' a, ∑' b, 2 * ringPairFactor (p a) (p b) * f a * f b) =
      (∑' a, f a) ^ 2 := by
  let T := ∑' a, ∑' b, ringPairFactor (p a) (p b) * f a * f b
  have hsym : T = ∑' a, ∑' b, ringPairFactor (p b) (p a) * f a * f b := by
    dsimp [T]
    rw [ENNReal.tsum_comm]
    apply tsum_congr
    intro a
    apply tsum_congr
    intro b
    ring
  have hdouble : T + T = (∑' a, f a) ^ 2 := by
    conv_lhs => rhs; rw [hsym]
    simp only [T, ← ENNReal.tsum_add]
    have he (a b : A) :
        ringPairFactor (p a) (p b) * f a * f b +
          ringPairFactor (p b) (p a) * f a * f b = f a * f b := by
      rw [← add_mul, ← add_mul, ringPairFactor_complement, one_mul]
    simp only [he, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, pow_two]
  calc
    _ = T + T := by
      simp only [T, ← ENNReal.tsum_add]
      apply tsum_congr
      intro a
      apply tsum_congr
      intro b
      ring
    _ = _ := hdouble

end CriticalFK.F14
