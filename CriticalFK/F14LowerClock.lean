import CriticalFK.F14BumpClock

namespace CriticalFK.F14
open Real Filter
open scoped Topology

lemma logClock_eventually_large (M : ℝ) (hM : 0 ≤ M) :
    ∀ᶠ p : ℕ in atTop, M ≤ logClock p := by
  have ht : Tendsto (fun p : ℕ => log (p : ℝ) / p) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hh := ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (M + 1) by positivity))
  filter_upwards [hh, eventually_ge_atTop 2] with p hp hp2
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hl : 0 < log (p : ℝ) := log_pos (by exact_mod_cast (show 1 < p by omega))
  have hm : 0 < M + 1 := by linarith
  rw [div_lt_div_iff₀ hp0 hm, one_mul] at hp
  unfold logClock
  apply (le_div_iff₀ hl).mpr
  nlinarith

lemma segmentBudget_clock_lower {p : ℕ} (hp : 2 ≤ p) :
    logClock p ≤ (segmentBudget p : ℝ) := by
  have hc := logClock_ge_one hp
  have hfloor := Nat.lt_floor_add_one (timeUnit p)
  have hb : (⌊timeUnit p⌋₊ : ℝ) ≤ (segmentBudget p : ℝ) := by
    exact_mod_cast (le_max_right 1 ⌊timeUnit p⌋₊)
  have he : timeUnit p = (π ^ 2 / 2) * logClock p := by simp [timeUnit, logClock, mul_div_assoc]
  rw [he] at hfloor hb
  have hpi : (2 : ℝ) ≤ π ^ 2 / 2 := by nlinarith [pi_gt_three]
  have hm := mul_le_mul_of_nonneg_right hpi (show 0 ≤ logClock p by linarith)
  linarith

lemma lower_clock_cutoff {x C b : ℝ} (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hx : 2 * (C + 1) ≤ x) :
    (⌊x / (C + 1)⌋₊ : ℝ) ≤ x ∧
    (⌊x / (C + 1)⌋₊ : ℝ) * (C / x) ≤ 1 ∧
    b / (4 * (C + 1)) ≤ (b / x) / 2 * (⌊x / (C + 1)⌋₊ : ℝ) := by
  have hCp : 0 < C + 1 := by linarith
  have hx0 : 0 < x := by linarith
  have hf := Nat.floor_le (div_nonneg hx0.le hCp.le)
  have hfl := Nat.lt_floor_add_one (x / (C + 1))
  have hl : x / (2 * (C + 1)) ≤ (⌊x / (C + 1)⌋₊ : ℝ) := by
    have hge : 2 ≤ x / (C + 1) := (le_div_iff₀ hCp).mpr hx
    have he : x / (2 * (C + 1)) = (x / (C + 1)) / 2 := by field_simp
    rw [he]
    linarith
  refine ⟨hf.trans ?_, ?_, ?_⟩
  · apply (div_le_iff₀ hCp).mpr
    nlinarith
  · have hh := mul_le_mul_of_nonneg_right hf (div_nonneg hC hx0.le)
    apply hh.trans
    rw [show x / (C + 1) * (C / x) = C / (C + 1) by field_simp]
    exact (div_le_one hCp).mpr (by linarith)
  · have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ (b / x) / 2 by positivity)
    calc
      _ = (b / x) / 2 * (x / (2 * (C + 1))) := by field_simp; ring
      _ ≤ _ := hh

end CriticalFK.F14
