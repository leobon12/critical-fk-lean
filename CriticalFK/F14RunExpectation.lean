import CriticalFK.F14RunConcentration

namespace CriticalFK.F14
open scoped ENNReal

theorem runDeviationMass_real (k : ℕ) (t : ℝ) :
    (runDeviationMass k t).toReal =
      ∑' ns : List ℕ, if t ≤ |(ns.sum : ℝ) - k| then (runLaw k ns).toReal else 0 := by
  unfold runDeviationMass
  rw [ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro ns
    split_ifs <;> simp
  · intro ns
    split_ifs <;> simp [runLaw_ne_top]

theorem runLaw_bounded_summable (k : ℕ) (f : ℕ → ℝ)
    {B : ℝ} (hf : ∀ n, |f n| ≤ B) :
    Summable (fun ns => (runLaw k ns).toReal * f ns.sum) := by
  apply Summable.of_norm_bounded ((runLaw_hasSum_zero k).summable.mul_right B)
  intro ns
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hf ns.sum) ENNReal.toReal_nonneg

theorem runDeviationMass_summable (k : ℕ) (t : ℝ) :
    Summable (fun ns : List ℕ =>
      if t ≤ |(ns.sum : ℝ) - k| then (runLaw k ns).toReal else 0) := by
  apply Summable.of_nonneg_of_le _ _ (runLaw_hasSum_zero k).summable
  · intro ns; split_ifs <;> positivity
  · intro ns; split_ifs <;> simp [ENNReal.toReal_nonneg]

/-- A bounded test is close to its value at the typical perimeter; the
exceptional contribution is explicit and uses the fourth-moment tail. -/
theorem runLaw_relative_error (f : ℕ → ℝ) (hf0 : ∀ n, 0 ≤ f n)
    (hf1 : ∀ n, f n ≤ 1) (k : ℕ) (hk : 0 < k) (hfk : 0 < f k)
    {δ ε : ℝ} (hε : 0 ≤ ε)
    (hnear : ∀ n : ℕ, |(n : ℝ) / k - 1| < δ → |f n / f k - 1| ≤ ε) :
    |(∑' ns, (runLaw k ns).toReal * f ns.sum) / f k - 1| ≤
      ε + (1 / f k + 1) * (runDeviationMass k (δ * k)).toReal := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hbound (n : ℕ) : |f n / f k - 1| ≤ 1 / f k + 1 := by
    calc
      _ ≤ |f n / f k| + |(1 : ℝ)| := abs_sub _ _
      _ = f n / f k + 1 := by rw [abs_of_nonneg (div_nonneg (hf0 n) hfk.le)]; norm_num
      _ ≤ _ := by linarith [div_le_div_of_nonneg_right (hf1 n) hfk.le]
  have hs := runLaw_bounded_summable k (fun n => f n / f k - 1) hbound
  have hsabs := hs.abs
  have he : (∑' ns, (runLaw k ns).toReal * f ns.sum) / f k - 1 =
      ∑' ns, (runLaw k ns).toReal * (f ns.sum / f k - 1) := by
    have hsf := runLaw_bounded_summable k f (fun n => by rw [abs_of_nonneg (hf0 n)]; exact hf1 n)
    simp only [mul_sub, ← mul_div_assoc, mul_one]
    rw [Summable.tsum_sub (hsf.div_const _) (runLaw_hasSum_zero k).summable,
      tsum_div_const, (runLaw_hasSum_zero k).tsum_eq]
  rw [he]
  calc
    _ ≤ ∑' ns, |(runLaw k ns).toReal * (f ns.sum / f k - 1)| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f := fun ns => (runLaw k ns).toReal * (f ns.sum / f k - 1))
        (by simpa only [Real.norm_eq_abs] using hsabs)
    _ ≤ (∑' ns : List ℕ, (ε * (runLaw k ns).toReal +
        (1 / f k + 1) * (if δ * k ≤ |(ns.sum : ℝ) - k| then (runLaw k ns).toReal else 0))) := by
      apply Summable.tsum_le_tsum _ hsabs
        (((runLaw_hasSum_zero k).summable.mul_left ε).add
          ((runDeviationMass_summable k (δ * k)).mul_left (1 / f k + 1)))
      intro ns
      rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
      by_cases hb : δ * k ≤ |(ns.sum : ℝ) - k|
      · rw [if_pos hb]
        nlinarith [mul_nonneg hε (show 0 ≤ (runLaw k ns).toReal from ENNReal.toReal_nonneg),
          mul_le_mul_of_nonneg_left (hbound ns.sum) (show 0 ≤ (runLaw k ns).toReal from ENNReal.toReal_nonneg)]
      · rw [if_neg hb, mul_zero, add_zero]
        have hr : |(ns.sum : ℝ) / k - 1| < δ := by
          have heq : (ns.sum : ℝ) / k - 1 = ((ns.sum : ℝ) - k) / k := by field_simp
          rw [heq, abs_div, abs_of_pos hkR]
          exact (div_lt_iff₀ hkR).mpr (lt_of_not_ge hb)
        nlinarith [mul_le_mul_of_nonneg_left (hnear ns.sum hr)
          (show 0 ≤ (runLaw k ns).toReal from ENNReal.toReal_nonneg)]
    _ = _ := by
      rw [Summable.tsum_add ((runLaw_hasSum_zero k).summable.mul_left ε)
        ((runDeviationMass_summable k (δ * k)).mul_left (1 / f k + 1)),
        tsum_mul_left, tsum_mul_left, (runLaw_hasSum_zero k).tsum_eq,
        ← runDeviationMass_real, mul_one]

end CriticalFK.F14
