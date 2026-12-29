import CriticalFK.F14ReflectedBounds

namespace CriticalFK.F14
open Real Set MeasureTheory F10

noncomputable def floorReflectedLog (f : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  floorScaledWeight f N t * reflectedLog ((⌊t * N⌋₊ : ℝ) / N)

noncomputable def reflectedLogDominator (C t : ℝ) : ℝ :=
  (Ioo (0 : ℝ) 1).indicator
      (fun t => 4 * C + 32 * C * (log 5 + log 3 + 2 * (1 - t) ^ (-(1 / 2 : ℝ)))) t +
    (Ioc (1 : ℝ) 4).indicator
      (fun t => (4 * C * (1 + log 5 / log 2)) *
        (log 5 + log 3 + 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (t - 1) ^ (-(1 / 2 : ℝ)))) t +
    (Ioi (4 : ℝ)).indicator
      (fun t => 4 * C * ((1 + log (t + 1) / log 2) / t ^ 2 * (2 * log (t + 1)))) t

lemma reflectedLogDominator_integrable (C : ℝ) : Integrable (reflectedLogDominator C) := by
  have hp (b : ℝ) : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2 : ℝ))) volume 0 b :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hm : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
    simpa using ((hp 1).comp_sub_left 1).symm
  have hplus : IntervalIntegrable (fun t : ℝ => (t - 1) ^ (-(1 / 2 : ℝ))) volume 1 4 := by
    convert! (hp 3).comp_sub_right 1 using 1 <;> norm_num
  have ha : IntegrableOn (fun t : ℝ =>
      4 * C + 32 * C * (log 5 + log 3 + 2 * (1 - t) ^ (-(1 / 2 : ℝ)))) (Ioo 0 1) := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
    exact intervalIntegrable_const.add ((intervalIntegrable_const.add (hm.const_mul 2)).const_mul _)
  have hb : IntegrableOn (fun t : ℝ => (4 * C * (1 + log 5 / log 2)) *
      (log 5 + log 3 + 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (t - 1) ^ (-(1 / 2 : ℝ)))) (Ioc 1 4) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (1 : ℝ) ≤ 4)).mp
    exact (intervalIntegrable_const.add (hplus.const_mul _)).const_mul _
  have hci : IntegrableOn (fun t : ℝ => 4 * C *
      ((1 + log (t + 1) / log 2) / t ^ 2 * (2 * log (t + 1)))) (Ioi 1) :=
    logarithmic_square_tail_integrable.const_mul (4 * C)
  have hc := hci.mono_set
    (show Ioi (4 : ℝ) ⊆ Ioi 1 by intro t ht; change 1 < t; linarith [ht.out])
  exact ((ha.integrable_indicator measurableSet_Ioo).add
    (hb.integrable_indicator measurableSet_Ioc)).add (hc.integrable_indicator measurableSet_Ioi)

lemma floorReflectedLog_bound (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C)
    (henv : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * log (n + 2))
    {N : ℕ} (hN : 4 ≤ N) {t : ℝ} (ht : 0 < t) (ht1 : t ≠ 1) :
    |floorReflectedLog f N t| ≤ reflectedLogDominator C t := by
  have hw := floorScaledWeight_nonneg f hf (show 2 ≤ N by omega) t
  have hb := floor_scaled_bounds (show 2 ≤ N by omega) ht.le
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  have hl3 : 0 ≤ log 3 := log_nonneg (by norm_num)
  have hl5 : 0 ≤ log 5 := log_nonneg (by norm_num)
  rw [floorReflectedLog, abs_mul, abs_of_nonneg hw]
  rcases lt_or_gt_of_ne ht1 with hlt | hgt
  · have hi : t ∈ Ioo (0 : ℝ) 1 := ⟨ht, hlt⟩
    have hnot : t ∉ Ioc (1 : ℝ) 4 := by intro h; linarith [h.1]
    have hnot' : t ∉ Ioi (4 : ℝ) := by simp only [mem_Ioi]; linarith
    simp only [reflectedLogDominator, indicator_of_mem hi, indicator_of_notMem hnot,
      indicator_of_notMem hnot', add_zero]
    have hp : 0 ≤ (1 - t) ^ (-(1 / 2 : ℝ)) := rpow_nonneg (by linarith) _
    by_cases hs : t ≤ 1 / 2
    · have hq := reflectedLog_quadratic hb.1 (hb.2.trans hs)
      have hwq := floorScaledWeight_quadratic f henv hC (show 2 ≤ N by omega) ht.le hlt.le
      calc
        _ ≤ floorScaledWeight f N t * (2 * ((⌊t * N⌋₊ : ℝ) / N) ^ 2) :=
          mul_le_mul_of_nonneg_left hq hw
        _ ≤ 4 * C := by nlinarith
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have hmid := floorScaledWeight_middle f hf hC henv hN (lt_of_not_ge hs) hlt.le
      have hk : |reflectedLog ((⌊t * N⌋₊ : ℝ) / N)| ≤
          log 5 + log 3 + 2 * (1 - t) ^ (-(1 / 2 : ℝ)) := by
        apply (reflectedLog_compact_bound hb.1 (by linarith [hb.2])).trans
        apply add_le_add le_rfl
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [abs_of_pos (by linarith [hb.2])]
        exact rpow_le_rpow_of_nonpos (by linarith) (by linarith [hb.2]) (by norm_num)
      calc
        _ ≤ (32 * C) * (log 5 + log 3 + 2 * (1 - t) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hmid hk (abs_nonneg _) (by positivity)
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
  · by_cases ht4 : t ≤ 4
    · have hi : t ∈ Ioc (1 : ℝ) 4 := ⟨hgt, ht4⟩
      have hnot : t ∉ Ioo (0 : ℝ) 1 := by intro h; linarith [h.2]
      have hnot' : t ∉ Ioi (4 : ℝ) := not_lt.mpr ht4
      simp only [reflectedLogDominator, indicator_of_mem hi, indicator_of_notMem hnot,
        indicator_of_notMem hnot', zero_add, add_zero]
      have hw' : floorScaledWeight f N t ≤ 4 * C * (1 + log 5 / log 2) := by
        apply (floorScaledWeight_large f hf hC henv (show 2 ≤ N by omega) hgt.le).trans
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply (div_le_iff₀ (sq_pos_of_pos ht)).mpr
        have hlog := div_le_div_of_nonneg_right
          (log_le_log (by linarith : 0 < t + 1) (by linarith : t + 1 ≤ 5)) hl2.le
        have hsq : 1 ≤ t ^ 2 := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ log 5 / log 2 by positivity)]
      have hk : |reflectedLog ((⌊t * N⌋₊ : ℝ) / N)| ≤
          log 5 + log 3 + 2 * (2 : ℝ) ^ (1 / 2 : ℝ) * (t - 1) ^ (-(1 / 2 : ℝ)) := by
        apply (reflectedLog_compact_bound hb.1 (hb.2.trans ht4)).trans
        have h := mul_le_mul_of_nonneg_left (floor_inverse_half_gap (show 0 < N by omega) hgt)
          (show (0 : ℝ) ≤ 2 by norm_num)
        linarith
      exact mul_le_mul hw' hk (abs_nonneg _) (by positivity)
    · have hi : t ∈ Ioi (4 : ℝ) := lt_of_not_ge ht4
      have hnot : t ∉ Ioo (0 : ℝ) 1 := by intro h; linarith [h.2]
      have hnot' : t ∉ Ioc (1 : ℝ) 4 := by intro h; exact ht4 h.2
      simp only [reflectedLogDominator, indicator_of_mem hi, indicator_of_notMem hnot,
        indicator_of_notMem hnot', zero_add]
      have hlo := floor_scaled_lower (show 2 ≤ N by omega) hgt.le
      have hk := reflectedLog_far_bound (show 2 ≤ (⌊t * N⌋₊ : ℝ) / N by linarith)
      have hlog := log_le_log (show 0 < (⌊t * N⌋₊ : ℝ) / N + 1 by positivity)
        (show (⌊t * N⌋₊ : ℝ) / N + 1 ≤ t + 1 by linarith [hb.2])
      calc
        _ ≤ (4 * C * ((1 + log (t + 1) / log 2) / t ^ 2)) * (2 * log (t + 1)) :=
          mul_le_mul (floorScaledWeight_large f hf hC henv (show 2 ≤ N by omega) hgt.le)
            (hk.trans (by linarith)) (abs_nonneg _)
            (by positivity [log_nonneg (show 1 ≤ t + 1 by linarith)])
        _ = _ := by ring

end CriticalFK.F14
