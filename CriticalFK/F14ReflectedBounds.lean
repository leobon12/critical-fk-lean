import CriticalFK.F14ReflectedLog

namespace CriticalFK.F14
open Real Set Filter MeasureTheory
open scoped Topology

lemma reflectedLog_compact_bound {t : ℝ} (ht : 0 ≤ t) (ht4 : t ≤ 4) :
    |reflectedLog t| ≤ log 5 + log 3 + 2 * |1 - t| ^ (-(1 / 2 : ℝ)) := by
  have hlog3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  have hpow : 0 ≤ |1 - t| ^ (-(1 / 2 : ℝ)) := rpow_nonneg (abs_nonneg _) _
  have hm : |log (1 - t)| ≤ log 3 + 2 * |1 - t| ^ (-(1 / 2 : ℝ)) := by
    rw [← log_abs (1 - t)]
    by_cases hz : |1 - t| = 0
    · simp only [hz, log_zero, abs_zero]
      positivity
    have hpos : 0 < |1 - t| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hz)
    by_cases hsmall : |1 - t| ≤ 1
    · exact (abs_log_small_bound hpos hsmall).trans (le_add_of_nonneg_left hlog3)
    · have hlarge : 1 ≤ |1 - t| := le_of_lt (lt_of_not_ge hsmall)
      rw [abs_of_nonneg (log_nonneg hlarge)]
      exact (log_le_log hpos (abs_le.mpr ⟨by linarith, by linarith⟩)).trans
        (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ |log (1 + t)| + |log (1 - t)| := abs_add_le _ _
    _ ≤ log 5 + (log 3 + 2 * |1 - t| ^ (-(1 / 2 : ℝ))) := by
      apply add_le_add _ hm
      rw [abs_of_nonneg (log_nonneg (by linarith))]
      exact log_le_log (by linarith) (by linarith)
    _ = _ := by ring

lemma floor_scaled_gap {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 1 < t)
    (hne : (⌊t * N⌋₊ : ℝ) / N ≠ 1) :
    (t - 1) / 2 ≤ (⌊t * N⌋₊ : ℝ) / N - 1 := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hnle : N ≤ ⌊t * N⌋₊ := Nat.le_floor (by nlinarith)
  have hgt : N < ⌊t * N⌋₊ := by
    apply lt_of_le_of_ne hnle
    intro he
    apply hne
    rw [← he, div_self hn.ne']
  have hgap : (N : ℝ) + 1 ≤ (⌊t * N⌋₊ : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hgt)
  have hf := Nat.lt_floor_add_one (t * N)
  rw [le_sub_iff_add_le, le_div_iff₀ hn]
  nlinarith

lemma floor_inverse_half_gap {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 1 < t) :
    |1 - (⌊t * N⌋₊ : ℝ) / N| ^ (-(1 / 2 : ℝ)) ≤
      (2 : ℝ) ^ (1 / 2 : ℝ) * (t - 1) ^ (-(1 / 2 : ℝ)) := by
  by_cases he : (⌊t * N⌋₊ : ℝ) / N = 1
  · rw [he, sub_self, abs_zero, zero_rpow (by norm_num)]
    positivity
  have hg := floor_scaled_gap hN ht he
  have hgt : 0 < (⌊t * N⌋₊ : ℝ) / N - 1 := by linarith
  rw [abs_of_neg (by linarith), neg_sub]
  calc
    _ ≤ ((t - 1) / 2) ^ (-(1 / 2 : ℝ)) :=
      rpow_le_rpow_of_nonpos (by linarith) hg (by norm_num)
    _ = _ := by
      rw [div_rpow (by linarith : 0 ≤ t - 1) (by norm_num : (0 : ℝ) ≤ 2),
        rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]

lemma log_add_one_quarter_bound {t : ℝ} (ht : 1 ≤ t) :
    log (t + 1) ≤ (log 2 + 4) * t ^ (1 / 4 : ℝ) := by
  have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hp : 1 ≤ t ^ (1 / 4 : ℝ) := one_le_rpow ht (by norm_num)
  have hlog := log_le_rpow_div ht0.le (by norm_num : (0 : ℝ) < 1 / 4)
  have hlog2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  calc
    _ ≤ log (2 * t) := log_le_log (by positivity) (by linarith)
    _ = log 2 + log t := log_mul (by norm_num) ht0.ne'
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hp hlog2]

lemma logarithmic_square_tail_integrable :
    IntegrableOn (fun t : ℝ =>
      (1 + log (t + 1) / log 2) / t ^ 2 * (2 * log (t + 1))) (Ioi 1) := by
  let D : ℝ := log 2 + 4
  let B : ℝ := 1 + D / log 2
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hD : 0 ≤ D := by dsimp [D]; linarith
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hi : IntegrableOn (fun t : ℝ => t ^ (-(3 / 2 : ℝ))) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)
  apply (hi.const_mul (2 * B * D)).mono' (by apply Measurable.aestronglyMeasurable; fun_prop)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 1 < t at ht
  have ht0 : 0 < t := by linarith
  have hlog := log_add_one_quarter_bound ht.le
  have hlog0 : 0 ≤ log (t + 1) := log_nonneg (by linarith)
  have hp : 1 ≤ t ^ (1 / 4 : ℝ) := one_le_rpow ht.le (by norm_num)
  have hb : 1 + log (t + 1) / log 2 ≤ B * t ^ (1 / 4 : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hl2).mp
    dsimp [B, D]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hp hl2.le]
  have he : 2 * B * D * t ^ (-(3 / 2 : ℝ)) =
      (B * t ^ (1 / 4 : ℝ)) / t ^ 2 * (2 * (D * t ^ (1 / 4 : ℝ))) := by
    rw [show (B * t ^ (1 / 4 : ℝ)) / t ^ 2 * (2 * (D * t ^ (1 / 4 : ℝ))) =
      2 * B * D * (t ^ (1 / 4 : ℝ) * t ^ (1 / 4 : ℝ) / t ^ 2) by ring,
      ← rpow_add ht0, ← rpow_natCast t 2, ← rpow_sub ht0]
    norm_num
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), he]
  apply mul_le_mul (div_le_div_of_nonneg_right hb (sq_nonneg _))
    (mul_le_mul_of_nonneg_left hlog (by norm_num)) (by positivity) (by positivity)

end CriticalFK.F14
