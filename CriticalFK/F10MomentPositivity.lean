import CriticalFK.F10LogMoments
import CriticalFK.F10SpectralSplit

/-! Nonnegativity of every coefficient of the critical spectral candidate. -/
noncomputable section
open Set MeasureTheory
open scoped BigOperators
namespace CriticalFK.F10

theorem spectralMoment_even_nonneg (a : ℝ) (n : ℕ) : 0 ≤ spectralMoment a (2 * n) := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro u hu
  exact mul_nonneg (diskDensity_nonneg hu) (pow_nonneg (sq_nonneg (1 - a * u)) n |>.trans_eq
    (by rw [← pow_mul]))

theorem geometric_tail_below_beta (n : ℕ) (hn : 11 ≤ n) :
    (3 / 5 : ℝ) ^ n ≤ (3 / 4 : ℝ) / ((n + 1) * (n + 2)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hnR : (11 : ℝ) ≤ n := by exact_mod_cast hn
    rw [pow_succ]
    calc
      _ ≤ ((3 / 4 : ℝ) / ((n + 1) * (n + 2))) * (3 / 5) :=
        mul_le_mul_of_nonneg_right ih (by norm_num)
      _ ≤ _ := by
        push_cast
        field_simp
        nlinarith

theorem spectralMoment_large_nonneg {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 8 / 5)
    (n : ℕ) (hn : 11 ≤ n) : 0 ≤ spectralMoment a n := by
  have hsum : 2 ≤ ∑ k ∈ Finset.range (n + 2), (1 : ℝ) / (k + 1) := by
    have hmono : (∑ k ∈ Finset.range 4, (1 : ℝ) / (k + 1)) ≤
        ∑ k ∈ Finset.range (n + 2), (1 : ℝ) / (k + 1) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
      intro k _ _
      positivity
    exact (by norm_num [Finset.sum_range_succ] :
      (2 : ℝ) ≤ ∑ k ∈ Finset.range 4, (1 : ℝ) / (k + 1)).trans hmono
  have hcore := (positiveMomentCore_bounds ha n).1
  have hlog := Real.log_nonneg ha
  have hD : 0 < ((n : ℝ) + 1) * (n + 2) := by positivity
  have hc : 1 / (((n : ℝ) + 1) * (n + 2)) ≤ positiveMomentCore a n := by
    apply le_trans _ hcore
    exact div_le_div_of_nonneg_right (by linarith) hD.le
  have ha0 : 0 < a := by linarith
  have hcoef : (3 / 4 : ℝ) ≤ 2 / a ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ha0)).mpr
    nlinarith
  have hmain : (3 / 4 : ℝ) / ((n + 1) * (n + 2)) ≤
      (2 / a ^ 2) * positiveMomentCore a n := by
    calc
      _ = (3 / 4 : ℝ) * (1 / ((n + 1) * (n + 2))) := by ring
      _ ≤ _ := mul_le_mul hcoef hc (by positivity) (by positivity)
  have htail : (a - 1) ^ n ≤ (3 / 4 : ℝ) / ((n + 1) * (n + 2)) :=
    (pow_le_pow_left₀ (by linarith) (by linarith : a - 1 ≤ 3 / 5) n).trans
      (geometric_tail_below_beta n hn)
  have herr := (abs_le.mp (spectralMoment_core_error ha n)).1
  linarith

theorem criticalMoment_small_odd_nonneg (n : ℕ)
    (hn : n = 1 ∨ n = 3 ∨ n = 5 ∨ n = 7 ∨ n = 9) : 0 ≤ criticalMoment n := by
  have h2 := logMoment_recurrence 0
  have h3 := logMoment_recurrence 1
  have h4 := logMoment_recurrence 2
  have h5 := logMoment_recurrence 3
  have h6 := logMoment_recurrence 4
  have h7 := logMoment_recurrence 5
  have h8 := logMoment_recurrence 6
  have h9 := logMoment_recurrence 7
  have h10 := logMoment_recurrence 8
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  have hp (k : ℕ) : (3.141592 : ℝ) ^ k ≤ Real.pi ^ k ∧
      Real.pi ^ k ≤ (3.141593 : ℝ) ^ k :=
    ⟨pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le k,
      pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le k⟩
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    norm_num [criticalMoment_polynomial, Finset.sum_range_succ, Nat.choose,
      h10, h9, h8, h7, h6, h5, h4, h3, h2, logMoment_one, logMoment_zero] <;>
    nlinarith only [(hp 2).1, (hp 2).2, (hp 4).1, (hp 4).2,
      (hp 6).1, (hp 6).2, (hp 8).1, (hp 8).2, (hp 10).1, (hp 10).2]

theorem criticalMoment_nonneg (n : ℕ) : 0 ≤ criticalMoment n := by
  by_cases hn : 11 ≤ n
  · exact spectralMoment_large_nonneg
      (by linarith [Real.pi_gt_three] : 1 ≤ Real.pi / 2)
      (by linarith [Real.pi_lt_d2] : Real.pi / 2 ≤ 8 / 5) n hn
  · by_cases hmod : n % 2 = 0
    · have heq : n = 2 * (n / 2) := by omega
      rw [heq]
      exact spectralMoment_even_nonneg (Real.pi / 2) (n / 2)
    · exact criticalMoment_small_odd_nonneg n (by omega)

end CriticalFK.F10
