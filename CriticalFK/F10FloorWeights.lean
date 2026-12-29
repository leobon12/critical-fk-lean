import CriticalFK.F10FloorBounds

/-! Bounds for step-function interpolations of a logarithmic lattice law. -/
noncomputable section
namespace CriticalFK.F10

def floorScaledWeight (f : ℕ → ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ((N : ℝ) ^ 2 / Real.log N) * f ⌊t * N⌋₊

theorem floorScaledWeight_nonneg (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n)
    {N : ℕ} (hN : 2 ≤ N) (t : ℝ) : 0 ≤ floorScaledWeight f N t := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  exact mul_nonneg (div_nonneg (sq_nonneg _) (Real.log_pos hn).le) (hf _)

theorem floorScaledWeight_quadratic (f : ℕ → ℝ) {C : ℝ}
    (henv : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * Real.log (n + 2)) (hC : 0 ≤ C)
    {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    floorScaledWeight f N t * ((⌊t * N⌋₊ : ℝ) / N) ^ 2 ≤ 2 * C := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp : (N : ℝ) ≠ 0 := by positivity
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos hn
  have heq : floorScaledWeight f N t * ((⌊t * N⌋₊ : ℝ) / N) ^ 2 =
      (⌊t * N⌋₊ : ℝ) ^ 2 * f ⌊t * N⌋₊ / Real.log N := by
    unfold floorScaledWeight
    field_simp
  rw [heq]
  apply (div_le_iff₀ hl).mpr
  calc
    _ ≤ C * Real.log ((⌊t * N⌋₊ : ℝ) + 2) := henv _
    _ ≤ C * (2 * Real.log N) := mul_le_mul_of_nonneg_left (floor_log_bound_small hN ht ht1) hC
    _ = _ := by ring

theorem floorScaledWeight_away (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C)
    (henv : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * Real.log (n + 2))
    {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 0 < t) (htN : 2 ≤ t * N) :
    floorScaledWeight f N t ≤
      4 * C * (Real.log ((⌊t * N⌋₊ : ℝ) + 2) / Real.log N) / t ^ 2 := by
  have hn : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hNp : (0 : ℝ) < N := by linarith
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos hn
  have hlo := floor_scaled_lower_of_two_le (show 0 < N by omega) htN
  have hflo : 0 ≤ (⌊t * N⌋₊ : ℝ) / N := by positivity
  have hsq : t ^ 2 ≤ 4 * ((⌊t * N⌋₊ : ℝ) / N) ^ 2 := by nlinarith
  have hquad : floorScaledWeight f N t * ((⌊t * N⌋₊ : ℝ) / N) ^ 2 ≤
      C * Real.log ((⌊t * N⌋₊ : ℝ) + 2) / Real.log N := by
    have heq : floorScaledWeight f N t * ((⌊t * N⌋₊ : ℝ) / N) ^ 2 =
        (⌊t * N⌋₊ : ℝ) ^ 2 * f ⌊t * N⌋₊ / Real.log N := by
      unfold floorScaledWeight
      field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right (henv _) hl.le
  apply (le_div_iff₀ (sq_pos_of_pos ht)).mpr
  calc
    _ ≤ floorScaledWeight f N t * (4 * ((⌊t * N⌋₊ : ℝ) / N) ^ 2) :=
      mul_le_mul_of_nonneg_left hsq (floorScaledWeight_nonneg f hf hN t)
    _ = 4 * (floorScaledWeight f N t * ((⌊t * N⌋₊ : ℝ) / N) ^ 2) := by ring
    _ ≤ 4 * (C * Real.log ((⌊t * N⌋₊ : ℝ) + 2) / Real.log N) :=
      mul_le_mul_of_nonneg_left hquad (by norm_num)
    _ = _ := by ring

theorem floorScaledWeight_middle (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C)
    (henv : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * Real.log (n + 2))
    {N : ℕ} (hN : 4 ≤ N) {t : ℝ} (ht : 1 / 2 < t) (ht1 : t ≤ 1) :
    floorScaledWeight f N t ≤ 32 * C := by
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have ht0 : 0 < t := by linarith
  have hl : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlog : Real.log ((⌊t * N⌋₊ : ℝ) + 2) / Real.log N ≤ 2 :=
    (div_le_iff₀ hl).mpr (by simpa [mul_comm] using floor_log_bound_small (by omega) ht0.le ht1)
  have hb := floorScaledWeight_away f hf hC henv (by omega) ht0 (by nlinarith : 2 ≤ t * N)
  apply hb.trans
  apply (div_le_iff₀ (sq_pos_of_pos ht0)).mpr
  calc
    _ ≤ 4 * C * 2 := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ ≤ 32 * C * t ^ 2 := by nlinarith [mul_nonneg hC (show 0 ≤ t ^ 2 - 1 / 4 by nlinarith)]

theorem floorScaledWeight_large (f : ℕ → ℝ) {C : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hC : 0 ≤ C)
    (henv : ∀ n : ℕ, (n : ℝ) ^ 2 * f n ≤ C * Real.log (n + 2))
    {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht : 1 ≤ t) :
    floorScaledWeight f N t ≤
      4 * C * ((1 + Real.log (t + 1) / Real.log 2) / t ^ 2) := by
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ht0 : 0 < t := by linarith
  apply (floorScaledWeight_away f hf hC henv hN ht0 (by nlinarith)).trans
  calc
    _ ≤ (4 * C * (1 + Real.log (t + 1) / Real.log 2)) / t ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (floor_log_bound_large hN ht0.le) (by positivity : 0 ≤ 4 * C)) (sq_nonneg _)
    _ = _ := by ring

end CriticalFK.F10
