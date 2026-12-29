import CriticalFK.F14RunHigher

namespace CriticalFK.F14
open scoped ENNReal

theorem runLaw_power_hasSum (k m : ℕ) (v : ℝ) (hv : 0 ≤ v)
    (h : (∑' ns, runLaw k ns * (ns.sum : ℝ≥0∞) ^ m) = ENNReal.ofReal v) :
    HasSum (fun ns : List ℕ => (runLaw k ns).toReal * (ns.sum : ℝ) ^ m) v := by
  have hf : (∑' ns, runLaw k ns * (ns.sum : ℝ≥0∞) ^ m) ≠ ⊤ := by rw [h]; simp
  have hh := ENNReal.hasSum_toReal hf
  rw [← ENNReal.tsum_toReal_eq (fun ns => ne_top_of_le_ne_top hf (ENNReal.le_tsum ns)),
    h, ENNReal.toReal_ofReal hv] at hh
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast] using hh

theorem runLaw_hasSum_zero (k : ℕ) :
    HasSum (fun ns => (runLaw k ns).toReal) 1 := by
  have h := runLaw_power_hasSum k 0 1 (by norm_num) (by simp [runLaw_sum])
  simpa using h

theorem runLaw_hasSum_one (k : ℕ) :
    HasSum (fun ns => (runLaw k ns).toReal * (ns.sum : ℝ)) (k : ℝ) := by
  have h := runLaw_power_hasSum k 1 k (by positivity) (by simpa only [pow_one, ENNReal.ofReal_natCast] using runLaw_mean k)
  simpa using h

theorem runLaw_hasSum_two (k : ℕ) :
    HasSum (fun ns => (runLaw k ns).toReal * (ns.sum : ℝ) ^ 2)
      ((k : ℝ) ^ 2 + 2 * k) := by
  apply runLaw_power_hasSum _ _ _ (by positivity)
  rw [runLaw_second]
  norm_cast

theorem runLaw_hasSum_three (k : ℕ) :
    HasSum (fun ns => (runLaw k ns).toReal * (ns.sum : ℝ) ^ 3)
      ((k : ℝ) ^ 3 + 6 * (k : ℝ) ^ 2 + 6 * k) := by
  apply runLaw_power_hasSum _ _ _ (by positivity)
  rw [runLaw_third]
  norm_cast

theorem runLaw_hasSum_four (k : ℕ) :
    HasSum (fun ns => (runLaw k ns).toReal * (ns.sum : ℝ) ^ 4)
      ((k : ℝ) ^ 4 + 12 * (k : ℝ) ^ 3 + 36 * (k : ℝ) ^ 2 + 26 * k) := by
  apply runLaw_power_hasSum _ _ _ (by positivity)
  rw [runLaw_fourth]
  norm_cast

theorem runLaw_centered_two_hasSum (k : ℕ) :
    HasSum (fun ns => (runLaw k ns).toReal * ((ns.sum : ℝ) - k) ^ 2) (2 * k) := by
  have h := ((runLaw_hasSum_two k).sub
    ((runLaw_hasSum_one k).mul_left (2 * (k : ℝ)))).add
      ((runLaw_hasSum_zero k).mul_left ((k : ℝ) ^ 2))
  convert h using 1 <;> try funext ns
  all_goals first | rfl | ring

theorem runLaw_centered_four_hasSum (k : ℕ) :
    HasSum (fun ns => (runLaw k ns).toReal * ((ns.sum : ℝ) - k) ^ 4)
      (12 * (k : ℝ) ^ 2 + 26 * k) := by
  have h := ((((runLaw_hasSum_four k).sub
    ((runLaw_hasSum_three k).mul_left (4 * (k : ℝ)))).add
    ((runLaw_hasSum_two k).mul_left (6 * (k : ℝ) ^ 2))).sub
    ((runLaw_hasSum_one k).mul_left (4 * (k : ℝ) ^ 3))).add
    ((runLaw_hasSum_zero k).mul_left ((k : ℝ) ^ 4))
  convert h using 1 <;> try funext ns
  all_goals first | rfl | ring

theorem runLaw_ne_top (k : ℕ) (ns : List ℕ) : runLaw k ns ≠ ⊤ := by
  apply ne_top_of_le_ne_top (show (1 : ℝ≥0∞) ≠ ⊤ by simp)
  exact (ENNReal.le_tsum (f := runLaw k) ns).trans_eq (runLaw_sum k)

theorem runLaw_ofReal_sum (k : ℕ) (f : List ℕ → ℝ) (hf : ∀ ns, 0 ≤ f ns)
    (hs : Summable (fun ns => (runLaw k ns).toReal * f ns)) :
    (∑' ns, runLaw k ns * ENNReal.ofReal (f ns)) =
      ENNReal.ofReal (∑' ns, (runLaw k ns).toReal * f ns) := by
  rw [ENNReal.ofReal_tsum_of_nonneg (fun ns => mul_nonneg ENNReal.toReal_nonneg (hf ns)) hs]
  apply tsum_congr
  intro ns
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (runLaw_ne_top k ns)]

theorem runLaw_variance (k : ℕ) :
    (∑' ns, runLaw k ns * ENNReal.ofReal (((ns.sum : ℝ) - k) ^ 2)) = 2 * k := by
  rw [runLaw_ofReal_sum _ _ (fun _ => sq_nonneg _) (runLaw_centered_two_hasSum k).summable,
    (runLaw_centered_two_hasSum k).tsum_eq]
  simp [ENNReal.ofReal_mul]

theorem runLaw_fourth_central (k : ℕ) :
    (∑' ns, runLaw k ns * ENNReal.ofReal (((ns.sum : ℝ) - k) ^ 4)) =
      12 * (k : ℝ≥0∞) ^ 2 + 26 * k := by
  rw [runLaw_ofReal_sum _ _ (fun _ => by positivity) (runLaw_centered_four_hasSum k).summable,
    (runLaw_centered_four_hasSum k).tsum_eq]
  norm_cast

end CriticalFK.F14
