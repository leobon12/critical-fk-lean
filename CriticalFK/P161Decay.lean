import CriticalFK.P161Weights

/-! The critical weights decay slower than every exponential. -/
noncomputable section
open scoped NNReal ENNReal BigOperators
namespace CriticalFK.P161

lemma sq_geometric_ne_top {r : ℝ} (h0 : 0 < r) (h1 : r < 1) (K : ℝ) :
    (∑' p : ℕ, ENNReal.ofReal (K * ((p : ℝ) ^ 2 * r ^ p))) ≠ ⊤ := by
  have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) (r := r) 2
    (by rwa [Real.norm_eq_abs, abs_of_pos h0])
  exact (h.mul_left K).tsum_ofReal_ne_top

lemma sq_term_le {x r : ℝ} (p : ℕ) (h : x / 8 ≤ r ^ (p + 2)) :
    (p : ℝ≥0∞) ^ 2 * ENNReal.ofReal x ≤
      ENNReal.ofReal (8 * r ^ 2 * ((p : ℝ) ^ 2 * r ^ p)) := by
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg p),
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [pow_add] at h
  have h2 : x ≤ 8 * (r ^ p * r ^ 2) := by linarith
  calc (p : ℝ) ^ 2 * x ≤ (p : ℝ) ^ 2 * (8 * (r ^ p * r ^ 2)) :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = _ := by ring

lemma exists_large_weight {f : ℕ → ℝ}
    (hf : (∑' p : ℕ, (p : ℝ≥0∞) ^ 2 * ENNReal.ofReal (f p)) = ⊤)
    {r : ℝ} (h0 : 0 < r) (h1 : r < 1) : ∃ p, r ^ (p + 2) < f p / 8 := by
  by_contra hcon
  have hcon : ∀ p, f p / 8 ≤ r ^ (p + 2) := fun p => not_lt.mp fun h => hcon ⟨p, h⟩
  have hle := ENNReal.tsum_le_tsum fun p => sq_term_le p (hcon p)
  rw [hf] at hle
  exact sq_geometric_ne_top h0 h1 _ (top_le_iff.mp hle)

/-- A supermultiplicative sequence with one large value has a geometric lower bound. -/
lemma lower_of_super {h : ℕ → ℝ} (hpos : ∀ n, 0 < h n) {r : ℝ} (h0 : 0 < r) {p : ℕ}
    (hsup : ∀ n, h n * h p ≤ h (n + p + 2)) (hp : r ^ (p + 2) < h p) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c * r ^ n ≤ h n := by
  obtain ⟨n₀, -, hn₀⟩ := Finset.exists_min_image (Finset.range (p + 2))
    (fun n => h n / r ^ n) ⟨0, by simp⟩
  refine ⟨h n₀ / r ^ n₀, div_pos (hpos _) (pow_pos h0 _), fun n => ?_⟩
  have hc : 0 < h n₀ / r ^ n₀ := div_pos (hpos _) (pow_pos h0 _)
  generalize h n₀ / r ^ n₀ = c at hn₀ hc
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < p + 2
    · exact (le_div_iff₀ (pow_pos h0 n)).mp (hn₀ n (Finset.mem_range.mpr hn))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
      have h2 := hsup m
      rw [show m + p + 2 = p + 2 + m by omega] at h2
      calc c * r ^ (p + 2 + m) = (c * r ^ m) * r ^ (p + 2) := by ring
        _ ≤ h m * h p := mul_le_mul (ih _ (by omega)) hp.le (pow_nonneg h0.le _) (hpos _).le
        _ ≤ _ := h2

theorem f_lower (hr : S03.E3_3) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, c * r ^ n ≤ S03.f n := by
  obtain ⟨p, hp⟩ := exists_large_weight (second_moment_top (nu_fixed hr) (nu_sum hr)) h0 h1
  obtain ⟨c, hc, h⟩ := lower_of_super (h := fun n => S03.f n / 8)
    (fun n => div_pos (f_pos hr n) (by norm_num)) h0 (fun n => f_super hr n p) hp
  exact ⟨c, hc, fun n => (h n).trans (by have := f_pos hr n; linarith)⟩

end CriticalFK.P161
