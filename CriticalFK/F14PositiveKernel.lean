import CriticalFK.F10BarrierPairing
import CriticalFK.F14NBPowers

namespace CriticalFK.F14
open Real

lemma positive_quarter_difference {t : ℝ} (ht : 0 ≤ t) :
    |(1 + t) ^ (1 / 4 : ℝ) - 1| ≤ t := by
  have hl : 1 ≤ (1 + t) ^ (1 / 4 : ℝ) := one_le_rpow (by linarith) (by norm_num)
  have hu := _root_.rpow_one_add_le_one_add_mul_self (s := t) (by linarith)
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
  rw [abs_of_nonneg (by linarith)]
  linarith

lemma symmetric_positive_quarter_bound {t : ℝ} (ht : 0 ≤ t) :
    F10.symmetricBarrierKernel (-(1 / 4 : ℝ)) t ≤
      if 1 ≤ t then 2 * t ^ (1 / 4 : ℝ) else 0 := by
  unfold F10.symmetricBarrierKernel
  simp only [neg_neg]
  by_cases ht1 : 1 ≤ t
  · rw [if_neg (by linarith : ¬t < 1), if_pos ht1]
    have hpow : (1 + t) ^ (1 / 4 : ℝ) ≤ 2 * t ^ (1 / 4 : ℝ) := by
      calc
        _ ≤ (2 * t) ^ (1 / 4 : ℝ) := rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = (2 : ℝ) ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) := mul_rpow (by norm_num) ht
        _ ≤ 2 * t ^ (1 / 4 : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (rpow_nonneg ht _)
          simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 / 4 : ℝ) ≤ 1)
    linarith
  · rw [if_pos (by linarith : t < 1), if_neg ht1]
    have hp := _root_.rpow_one_add_le_one_add_mul_self (s := t) (by linarith)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    have hm := _root_.rpow_one_add_le_one_add_mul_self (s := -t) (by linarith)
      (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1)
    simp only [← sub_eq_add_neg] at hm
    linarith

lemma asymmetric_positive_quarter_bound {N : ℕ} (hN : 0 < N) (n : ℕ) :
    |F10.asymmetricBarrierTerm (-(1 / 4 : ℝ)) N n| ≤ |F10.rawDriftPair n| / N := by
  rw [F10.asymmetricBarrierTerm, neg_neg, abs_mul]
  apply (mul_le_mul_of_nonneg_left (positive_quarter_difference (show 0 ≤ (n : ℝ) / N by positivity))
    (abs_nonneg _)).trans_eq
  simp only [F10.rawDriftPair, abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  ring

lemma asymmetric_positive_quarter_summable (N : ℕ) :
    Summable (F10.asymmetricBarrierTerm (-(1 / 4 : ℝ)) N) := by
  by_cases hN : N = 0
  · subst N
    have he : F10.asymmetricBarrierTerm (-(1 / 4 : ℝ)) 0 = fun _ : ℕ => (0 : ℝ) := by
      funext n
      simp [F10.asymmetricBarrierTerm]
    rw [he]
    exact summable_zero
  apply Summable.of_norm_bounded (F10.rawDriftPair_norm_summable.div_const (N : ℝ))
  intro n
  simpa only [Real.norm_eq_abs] using asymmetric_positive_quarter_bound (Nat.pos_of_ne_zero hN) n

lemma asymmetric_positive_quarter_sum {N : ℕ} (hN : 0 < N) :
    (∑' n, F10.asymmetricBarrierTerm (-(1 / 4 : ℝ)) N n) ≤ F10.rawDriftBound / N := by
  calc
    _ ≤ ∑' n, |F10.rawDriftPair n| / N := by
      apply (asymmetric_positive_quarter_summable N).tsum_le_tsum _
        (F10.rawDriftPair_norm_summable.div_const _)
      intro n
      exact (le_abs_self _).trans (asymmetric_positive_quarter_bound hN n)
    _ = (∑' n, |F10.rawDriftPair n|) / N := tsum_div_const
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      unfold F10.rawDriftBound
      linarith

lemma positive_barrier_monotone {θ : ℝ} (hθ : 0 ≤ θ) :
    Monotone (F10.realRecordBarrier (-θ)) := by
  intro s t hst
  by_cases hs : 0 ≤ s
  · have ht : 0 ≤ t := hs.trans hst
    simp only [F10.realRecordBarrier, if_pos hs, if_pos ht, neg_neg]
    apply rpow_le_rpow _ _ hθ
    · have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs
      linarith
    · have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
      linarith
  · simp only [F10.realRecordBarrier, if_neg hs]
    exact F10.realRecordBarrier_nonneg _ _

end CriticalFK.F14
