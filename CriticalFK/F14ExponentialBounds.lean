import CriticalFK.F14SpineExponential

namespace CriticalFK.F14
open Real Filter
open scoped ENNReal Topology

lemma abs_le_quarter_exp (x : ℝ) : |x| ≤ 4 * exp ((1 / 4 : ℝ) * |x|) := by
  have h := add_one_le_exp ((1 / 4 : ℝ) * |x|)
  linarith

lemma square_le_quarter_exp (x : ℝ) : x ^ 2 ≤ 32 * exp ((1 / 4 : ℝ) * |x|) := by
  have h := pow_div_factorial_le_exp ((1 / 4 : ℝ) * |x|) (by positivity : 0 ≤ (1 / 4 : ℝ) * |x|) 2
  norm_num [mul_pow, sq_abs] at h
  linarith

lemma real_weighted_hasSum {w : ℕ → ℝ≥0∞} {f : ℕ → ℝ}
    (hf : ∀ q, 0 ≤ f q) (hs : (∑' q, w q * ENNReal.ofReal (f q)) ≠ ⊤) :
    HasSum (fun q => (w q).toReal * f q)
      (∑' q, w q * ENNReal.ofReal (f q)).toReal := by
  have h := ENNReal.hasSum_toReal hs
  rw [← ENNReal.tsum_toReal_eq (fun q => ENNReal.ne_top_of_tsum_ne_top hs q)] at h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hf _)] using h

lemma real_weighted_bound {w : ℕ → ℝ≥0∞} {f : ℕ → ℝ} {C : ℝ≥0∞}
    (hf : ∀ q, 0 ≤ f q) (hC : C ≠ ⊤)
    (hb : (∑' q, w q * ENNReal.ofReal (f q)) ≤ C) :
    Summable (fun q => (w q).toReal * f q) ∧
      (∑' q, (w q).toReal * f q) ≤ C.toReal := by
  have h := real_weighted_hasSum hf (ne_top_of_le_ne_top hC hb)
  exact ⟨h.summable, h.tsum_eq.trans_le (ENNReal.toReal_mono hC hb)⟩

lemma weighted_exponential_second_bound {w : ℕ → ℝ≥0∞} {x : ℕ → ℝ} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hb : (∑' q, w q * ENNReal.ofReal (exp ((1 / 4 : ℝ) * |x q|))) ≤ C) :
    Summable (fun q => (w q).toReal * (x q) ^ 2) ∧
      (∑' q, (w q).toReal * (x q) ^ 2) ≤ 32 * C.toReal := by
  have hs : (∑' q, w q * ENNReal.ofReal ((x q) ^ 2)) ≤ 32 * C := by
    calc
      _ ≤ ∑' q, w q * (32 * ENNReal.ofReal (exp ((1 / 4 : ℝ) * |x q|))) := by
        apply ENNReal.tsum_le_tsum
        intro q
        apply mul_le_mul_of_nonneg_left _ zero_le
        simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 32), ENNReal.ofReal_ofNat]
          using ENNReal.ofReal_le_ofReal (square_le_quarter_exp (x q))
      _ = 32 * ∑' q, w q * ENNReal.ofReal (exp ((1 / 4 : ℝ) * |x q|)) := by
        simp_rw [mul_left_comm (w _), ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb zero_le
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat] using
    real_weighted_bound (fun q => sq_nonneg (x q)) (by finiteness : (32 * C : ℝ≥0∞) ≠ ⊤) hs

lemma weighted_exponential_absolute_summable {w : ℕ → ℝ≥0∞} {x : ℕ → ℝ} {C : ℝ≥0∞}
    (hC : C ≠ ⊤) (hb : (∑' q, w q * ENNReal.ofReal (exp ((1 / 4 : ℝ) * |x q|))) ≤ C) :
    Summable (fun q => (w q).toReal * x q) := by
  have h := (real_weighted_bound (fun q => (exp_pos _).le) hC hb).1.mul_left 4
  apply Summable.of_norm_bounded h
  intro q
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  have he := mul_le_mul_of_nonneg_left (abs_le_quarter_exp (x q)) (w q).toReal_nonneg
  simpa only [mul_left_comm] using he

lemma pointed_log_second_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℕ in atTop,
      Summable (fun q => (pointedSpineKernel p q).toReal * log ((q : ℝ) / p) ^ 2) ∧
      (∑' q, (pointedSpineKernel p q).toReal * log ((q : ℝ) / p) ^ 2) ≤ C := by
  obtain ⟨C, hC, hb⟩ := pointed_quarter_exponential_moment
  exact ⟨32 * C.toReal, by positivity, hb.mono fun p hp => weighted_exponential_second_bound hC.ne hp⟩

lemma spine_log_second_upper :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ p : ℕ in atTop,
      Summable (fun q => (spineKernel p q).toReal * log ((q : ℝ) / p) ^ 2) ∧
      (∑' q, (spineKernel p q).toReal * log ((q : ℝ) / p) ^ 2) ≤ C := by
  obtain ⟨C, hC, hb⟩ := pointed_quarter_exponential_moment
  refine ⟨64 * C.toReal, by positivity, ?_⟩
  filter_upwards [hb, spineKernel_le_twice_pointed] with p hp hk
  have hs : (∑' q, spineKernel p q * ENNReal.ofReal (exp ((1 / 4 : ℝ) * |log ((q : ℝ) / p)|))) ≤ 2 * C := by
    calc
      _ ≤ ∑' q, (2 * pointedSpineKernel p q) * ENNReal.ofReal (exp ((1 / 4 : ℝ) * |log ((q : ℝ) / p)|)) :=
        ENNReal.tsum_le_tsum fun q => mul_le_mul_of_nonneg_right (hk q) zero_le
      _ = 2 * ∑' q, pointedSpineKernel p q * ENNReal.ofReal (exp ((1 / 4 : ℝ) * |log ((q : ℝ) / p)|)) := by
        simp only [mul_assoc, ENNReal.tsum_mul_left]
      _ ≤ _ := mul_le_mul_of_nonneg_left hp zero_le
  have h := weighted_exponential_second_bound (by finiteness : (2 * C : ℝ≥0∞) ≠ ⊤) hs
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← mul_assoc, show (32 : ℝ) * 2 = 64 by norm_num] using h

end CriticalFK.F14
